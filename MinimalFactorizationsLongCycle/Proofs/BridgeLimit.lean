/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees

import MinimalFactorizationsLongCycle.Proofs.BridgeLimitAuxLattice
import MinimalFactorizationsLongCycle.Proofs.BridgeLimitAuxLimitGrid
import MinimalFactorizationsLongCycle.Proofs.BridgeLimitAuxBlocks
import MinimalFactorizationsLongCycle.Proofs.BridgeLimitAuxTightness
import MinimalFactorizationsLongCycle.Proofs.BridgeLimitAuxFringe
import MinimalFactorizationsLongCycle.Proofs.BridgeLimitAuxFringeBounds
import MinimalFactorizationsLongCycle.Proofs.BridgeLimitAuxTerminal
import MinimalFactorizationsLongCycle.Proofs.LocalLimits
public import MinimalFactorizationsLongCycle.Proofs.LevyLaw
import BGW.Multitype.TwoType.BorelZeroDensity
import BGW.Probability.Feller.PathLawConvergence
import BGW.Probability.Rounding
import BGW.ContinuumTrees.BridgeConvergence.TriangularTightnessBase
import BGW.Laminations.FactorizationBrownianReductionsAuxCoding
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Moments.Basic

/-!
# Convergence to the bridge (Lemmas 3.11 to 3.16, Proposition 3.7)

Root and branching estimates, a black-row concentration bound, and the
black characteristic-function bound. The final section gives endpoint and
path-space lemmas used for convergence to the inverse-Gaussian bridge.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.Multitype.TwoType BGW.Multitype.TwoType.LongCycleFactorization
open BGW.Probability.WeightedBridge
open BGW.Skorokhod
open BGW.ContinuumTrees.BrownianD (wienerD ae_mem_range_ofContinuous_wienerD)
open BGW.Probability.BridgeConvergence
open scoped Topology NNReal ENNReal BigOperators BGW.Multitype.TwoType

namespace MinimalFactorizationsLongCycle.Proofs

private theorem blackParameter_eq {n k : ℕ} (hk : k ≤ n) :
    (parameter (n - k) (k + 1) .even : ℝ) = ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
  simp only [parameter, NNReal.coe_div, NNReal.coe_natCast]
  rw [show n - k + (k + 1) = n + 1 by omega]
  push_cast
  rfl

private theorem black_atom {n k : ℕ} (hk : k < n) (j : ℕ) :
    (paperOffspring n k .even j).toReal = (row (parameter (n-k) (k+1) .even) j : ℝ) := by
  rw [paperOffspring, rowPMF_apply _ (parameter_lt_one (Nat.sub_pos_of_lt hk) (by omega) _),
    ENNReal.coe_toReal]

private theorem summable_pmf_toReal (μ : PMF ℕ) :
    Summable (fun j : ℕ => (μ j).toReal) := by
  apply ENNReal.summable_toReal
  rw [μ.tsum_coe]
  simp

private theorem tsum_pmf_toReal (μ : PMF ℕ) : ∑' j : ℕ, (μ j).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun j => PMF.apply_ne_top μ j), μ.tsum_coe]
  simp

private theorem countNormalizer_real (w : VertexType → ℕ → ℝ≥0)
    {N A : ℕ} (hN : 0 < N) :
    (countNormalizer w .even N A : ℝ) =
      (1 / (N : ℝ)) * normalizer (w .even) N A * normalizer (w .odd) A (N - 1) := by
  have he := congrArg (fun q : ℝ≥0 => (q : ℝ))
    ((natCast_mul_countNormalizer_eq_twoCoordinateNormalizer w A hN).trans
      (twoCoordinateNormalizer_eq_mul w N A (N - 1)))
  push_cast at he
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  linarith only [he]

private theorem rootOne_count_normalizer (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hN : 0 < N) :
    (∑ t : CountCell .even N A,
      if t.1.tree.rootDegree = 1 then twoTypeWeight w t.1 else 0) =
      w .even 1 * countNormalizer (fun c => if c = .even then w .odd else w .even)
        .even A (N - 1) := by
  classical
  let R := { t : CountCell .even N A // t.1.tree.rootDegree = 1 }
  let w' : VertexType → ℕ → ℝ≥0 := fun c => if c = .even then w .odd else w .even
  have hpar (u : PlaneTree) :
      parityDegrees (.node [u]) = (1 :: (parityDegrees u).2, (parityDegrees u).1) := by
    simp [parityDegrees_node]
  let graft : CountCell .even A (N - 1) → R := fun t => by
    have ht := t.2
    have ht' : t.1 = ⟨t.1.tree, .even⟩ := TwoTypeTree.ext rfl ht.1
    have hA := ht.2.1
    have hN' := ht.2.2
    rw [ht', count_mk_even_even] at hA
    rw [ht', count_mk_even_odd] at hN'
    refine ⟨⟨⟨.node [t.1.tree], .even⟩, rfl, ?_, ?_⟩, rfl⟩
    · simp [hpar, hN', Nat.sub_add_cancel hN]
    · simp [hpar, hA]
  have hgraft : Function.Bijective graft := by
    constructor
    · intro s t h
      have ht := congrArg (fun x : R => x.1.1.tree.children) h
      change [s.1.tree] = [t.1.tree] at ht
      exact Subtype.ext (TwoTypeTree.ext (List.cons.inj ht).1 (s.2.1.trans t.2.1.symm))
    · rintro ⟨⟨⟨tr, r⟩, hr, h0, h1⟩, hd⟩
      cases hr
      cases tr with
      | node children =>
        have hl : children.length = 1 := by simpa only [PlaneTree.rootDegree_node] using hd
        obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
        have hA : (parityDegrees u).1.length = A := by simpa [hpar] using h1
        have hN' : (parityDegrees u).2.length = N - 1 := by
          have h := h0
          simp only [count_mk_even_even, hpar, List.length_cons] at h
          omega
        exact ⟨⟨⟨u, .even⟩, rfl, hA, hN'⟩, rfl⟩
  let e := Equiv.ofBijective graft hgraft
  have hsum : (∑ t : CountCell .even N A,
      if t.1.tree.rootDegree = 1 then twoTypeWeight w t.1 else 0) =
      ∑ t : R, twoTypeWeight w t.1.1 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter
      (fun t : CountCell .even N A => t.1.tree.rootDegree = 1))
        (fun t => Finset.mem_filter_univ t) _
  rw [hsum, ← Equiv.sum_comp e, countNormalizer, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have ht : t.1 = ⟨t.1.tree, .even⟩ := TwoTypeTree.ext rfl t.2.1
  change twoTypeWeight w ⟨.node [t.1.tree], .even⟩ =
    w .even 1 * twoTypeWeight w' t.1
  rw [ht, ← rootTwoTypeWeight_eq_twoTypeWeight w, rootTwoTypeWeight_mk_even,
    ← rootTwoTypeWeight_eq_twoTypeWeight w', rootTwoTypeWeight_mk_even]
  simp only [PlaneTree.rootDegree_node, List.length_singleton, hpar, List.tail_cons, w',
    ite_true, show VertexType.odd ≠ VertexType.even by decide, ite_false]
  rw [parityDegrees_fst_eq_cons t.1.tree, List.map_cons, List.prod_cons, List.tail_cons]
  ac_rfl

private theorem treeProbability_map_finite {α : Type*} [Fintype α]
    (M : PMF α) (f : α → PlaneTree) (S : Set PlaneTree) :
    open Classical in
    paperTreeProbability (M.map f) S = ∑ t : α, if f t ∈ S then (M t).toReal else 0 := by
  classical
  rw [paperTreeProbability, PMF.toOuterMeasure_map_apply]
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro t _
    by_cases ht : f t ∈ S <;> simp [ht]
  · intro t _
    by_cases ht : f t ∈ S <;> simp [ht, PMF.apply_ne_top]

private theorem ordinary_rootOne_real {n k : ℕ} (hk : k < n) :
    let N := n - k
    let A := k + 1
    let w := rows (n - k) (k + 1)
    paperTreeProbability (paperTreeLaw n k) {t | t.rootDegree = 1} =
      (w .even 1 : ℝ) * (1 / (A : ℝ)) * normalizer (w .odd) A (N - 1) *
        normalizer (w .even) (N - 1) (A - 1) / countNormalizer w .even N A := by
  classical
  dsimp only
  let N := n - k
  let A := k + 1
  let w := paperOffspringWeights n k
  rw [paperTreeLaw, dite_eq_left hk, treeProbability_map_finite]
  simp only [Set.mem_ofPred_eq, paperOffspringWeights]
  simp only [countPMF_apply, ENNReal.toReal_div, ENNReal.coe_toReal]
  simp_rw [← show ∀ (P : Prop) [Decidable P] (x y : ℝ),
    (if P then x else 0) / y = (if P then x / y else 0) from
      fun P _ x y => by rw [ite_div, zero_div]]
  rw [← Finset.sum_div]
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ))
    (rootOne_count_normalizer w N A (Nat.sub_pos_of_lt hk))
  simp only [NNReal.coe_sum, NNReal.coe_mul] at h
  have he : (∑ t : CountCell .even N A, if t.1.tree.rootDegree = 1 then
        (twoTypeWeight w t.1 : ℝ) else 0) =
      ∑ t : CountCell .even N A, ((if t.1.tree.rootDegree = 1 then
        twoTypeWeight w t.1 else 0 : ℝ≥0) : ℝ) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t.1.tree.rootDegree = 1 <;> simp [ht]
  change ((∑ t : CountCell .even N A, if t.1.tree.rootDegree = 1 then
    (twoTypeWeight w t.1 : ℝ) else 0) / _) = _
  rw [he, h, countNormalizer_real _ (by positivity : 0 < A)]
  simp only [ite_true, show VertexType.odd ≠ VertexType.even by decide, ite_false]
  dsimp only [w, N, A, paperOffspringWeights]
  ring

private theorem normalizer_row_real (p : ℝ≥0) (hp : p < 1) {L : ℕ} (hL : 0 < L)
    (b : ℕ) :
    (normalizer (row p) L b : ℝ) =
      let q := (p : ℝ) * ((L : ℝ) + b)
      (L : ℝ) / ((L : ℝ) + b) * (Real.exp (-q) * q ^ b / b.factorial) := by
  have hw : stepWeights (rowPMF p) = row p := by
    funext j
    apply NNReal.coe_injective
    change ((rowPMF p j).toNNReal : ℝ) = _
    rw [rowPMF_apply _ hp, ENNReal.toNNReal_coe]
  rw [← hw, rowNormalizer_eq_borelTannerAtom _ hp hL, borelTannerAtom, Real.coe_toNNReal]
  · push_cast
    rfl
  · positivity

private theorem rootOne_black_ratio {N A : ℕ} (hN : 1 < N) (hA : 1 < A) :
    let p := parameter N A .even
    let r := 1 - 2 / ((N : ℝ) + A)
    (row p 1 : ℝ) * ((N : ℝ) / A) * normalizer (row p) (N - 1) (A - 1) =
      (normalizer (row p) N A : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + A) * r ^ (A - 2)) := by
  dsimp only
  let p := parameter N A .even
  let r := 1 - 2 / ((N : ℝ) + A)
  let a := (A : ℝ)
  let b := (N : ℝ)
  have ha : 1 < a := by dsimp [a]; exact_mod_cast hA
  have hb : 1 < b := by dsimp [b]; exact_mod_cast hN
  have hab : 0 < b + a := by linarith
  have hrden : 0 < b + a - 2 := by linarith
  have hp := parameter_lt_one (show 0 < N by omega) (show 0 < A by omega) VertexType.even
  have hpEq : (p : ℝ) = a / (b + a) := by
    simp [p, a, b, parameter, Nat.cast_add]
  have hq : (p : ℝ) * (b + a) = a := by rw [hpEq, div_mul_cancel₀ _ hab.ne']
  have hq' : (p : ℝ) * (b - 1 + (a - 1)) = a * r := by
    rw [hpEq]
    dsimp [r, a, b] at *
    field_simp
    ring
  have he : -(2 * (p : ℝ)) + -(a * r) = -a := by
    rw [hpEq]
    dsimp [r, a, b] at *
    field_simp
    ring
  change (row p 1 : ℝ) * (b / a) * normalizer (row p) (N - 1) (A - 1) =
    (normalizer (row p) N A : ℝ) * ((b - 1) / (b + a) * r ^ (A - 2))
  rw [normalizer_row_real _ hp (show 0 < N - 1 by omega), normalizer_row_real _ hp (show 0 < N by omega)]
  dsimp only
  rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_sub (show 1 ≤ A by omega), Nat.cast_one,
    hq, hq', coe_row]
  simp only [Nat.cast_one, pow_one]
  rw [show (1 + (1 : ℝ)) / ((1 + 1 : ℕ).factorial : ℝ) = 1 by norm_num, mul_one]
  have hrow : Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) =
      (p : ℝ) * Real.exp (-(2 * (p : ℝ))) := by
    rw [← mul_left_comm, ← Real.exp_add, show -(p : ℝ) + -(p : ℝ) = -(2 * (p : ℝ)) by ring]
  rw [hrow, show A.factorial = (A - 1 + 1) * (A - 1).factorial by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ A by omega)]
    exact Nat.factorial_succ _]
  -- Keep the powers in terms of the common exponent A - 2.
  have hf : ((A - 1 + 1 : ℕ) : ℝ) = a := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ A)]
  have hpow : A - 1 = A - 2 + 1 := by omega
  simp only [Nat.cast_mul, hf]
  rw [show a ^ A = a ^ (A - 1) * a by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ A by omega)], show (a * r) ^ (A - 1) = a ^ (A - 1) * (r ^ (A - 2) * r) by
    rw [mul_pow, ← pow_succ, ← hpow]]
  have hfac : (0 : ℝ) < ((A - 1).factorial : ℝ) := by positivity
  have hr : r = (b + a - 2) / (b + a) := by
    change 1 - 2 / (b + a) = _
    field_simp
  rw [← show Real.exp (-(2 * (p : ℝ))) * Real.exp (-(a * r)) = Real.exp (-a) by
    rw [← Real.exp_add, he]]
  rw [hpEq]
  generalize heR : r ^ (A - 2) = R
  rw [hr, show b - 1 + (a - 1) = b + a - 2 by ring]
  dsimp only [a, b] at *
  field_simp [hab.ne', ha.ne', hfac.ne', hrden.ne']

private theorem rootOne_exact {n k : ℕ} (hk : k < n) (hN : 1 < n - k) (hA : 1 ≤ k) :
    paperTreeProbability (paperTreeLaw n k) {t | t.rootDegree = 1} =
      (((n - k : ℕ) : ℝ) - 1) / ((n : ℝ) + 1) *
        (1 - 2 / ((n : ℝ) + 1)) ^ (k + 1 - 2) := by
  let N := n - k
  let A := k + 1
  let w := paperOffspringWeights n k
  let r := 1 - 2 / ((N : ℝ) + A)
  have hratio := rootOne_black_ratio hN (show 1 < A by omega)
  have heq : (N : ℝ) + A = (n : ℝ) + 1 := by
    exact_mod_cast (show N + A = n + 1 by dsimp [N, A]; omega)
  rw [ordinary_rootOne_real hk]
  change _ = (((N : ℝ) - 1) / ((n : ℝ) + 1)) * (1 - 2 / ((n : ℝ) + 1)) ^ (A - 2)
  rw [← heq]
  have hc : (0 : ℝ) < countNormalizer w .even N A := by
    exact_mod_cast borelCountNormalizer_pos hk
  apply (div_eq_iff hc.ne').mpr
  rw [countNormalizer_real w (show 0 < N by omega)]
  have hratio' : (w .even 1 : ℝ) * ((N : ℝ) / A) * normalizer (w .even) (N - 1) (A - 1) =
      (normalizer (w .even) N A : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + A) * r ^ (A - 2)) := hratio
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  calc
    _ = (1 / (N : ℝ)) * ((w .even 1 : ℝ) * ((N : ℝ) / A) *
        normalizer (w .even) (N - 1) (A - 1)) * normalizer (w .odd) A (N - 1) := by
      change (w .even 1 : ℝ) * (1 / (A : ℝ)) * normalizer (w .odd) A (N - 1) *
        normalizer (w .even) (N - 1) (A - 1) = _
      field_simp
    _ = _ := by rw [hratio']; ring

private theorem finiteScale_ratio_zero {K : ℕ → ℕ} {c : ℝ}
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply (hscale.div_atTop hsqrt).congr fun n => ?_
  rw [div_div, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Lemma 3.12(i) (`lem:root`). The one-child root probability is a ratio of two
black Borel–Tanner atoms because the white factors cancel. -/
theorem lemma3_12_i (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperTreeProbability (paperTreeLaw n (K n))
      {t | t.rootDegree = 1}) atTop (𝓝 1) := by
  have hpos := hscale.eventually (lt_mem_nhds hc)
  have hzero := finiteScale_ratio_zero hscale
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN : ∀ᶠ n in atTop, 1 < n - K n := by
    filter_upwards [hzero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      eventually_ge_atTop (4 : ℕ), hpos] with n hn hn4 _
    have hn' : 0 < (n : ℝ) := by positivity
    have hh := (div_lt_iff₀ hn').mp hn
    have hnK : 2 * K n < n := by exact_mod_cast (show 2 * (K n : ℝ) < n by linarith)
    omega
  let r (n : ℕ) := 1 - 2 / ((n : ℝ) + 1)
  have hsmall : Tendsto (fun n => ((K n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => ((K n : ℝ) + 2) / n) atTop (𝓝 0) := by
      simpa only [add_div, add_zero] using hzero.add
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hnR)
    have hden : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR)
    have ht := hh.div hden one_ne_zero
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    change (((K n : ℝ) + 2) / n) / (1 + 1 / (n : ℝ)) = _
    field_simp
  have hfront : Tendsto (fun n => (((n - K n : ℕ) : ℝ) - 1) / ((n : ℝ) + 1))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hh := hK n hn
    rw [Nat.cast_sub (show K n ≤ n by omega)]
    field_simp
    ring
  have hpow : Tendsto (fun n => r n ^ (K n + 1 - 2)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsmall.const_mul (2 : ℝ))
    rw [mul_zero, sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have hl : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
      have hk : ((K n + 1 - 2 : ℕ) : ℝ) ≤ (K n : ℝ) + 2 := by
        exact_mod_cast (show K n + 1 - 2 ≤ K n + 2 by omega)
      have hr : -1 ≤ -(2 / ((n : ℝ) + 1)) := by
        have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have := (div_le_one (show 0 < (n : ℝ) + 1 by positivity)).mpr
          (show (2 : ℝ) ≤ (n : ℝ) + 1 by linarith)
        linarith
      have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 / ((n : ℝ) + 1)) by linarith)
        (K n + 1 - 2)
      change 1 - 2 * (((K n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ r n ^ _
      rw [show 2 * (((K n : ℝ) + 2) / ((n : ℝ) + 1)) =
        ((K n : ℝ) + 2) * (2 / ((n : ℝ) + 1)) by ring]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hk hl) 1).trans
        (by simpa only [r, sub_eq_add_neg, ← mul_neg] using hB)
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hr : 2 / ((n : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      exact pow_le_one₀ (sub_nonneg.mpr hr) (sub_le_self 1 (by positivity))
  have h := hfront.mul hpow
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ), hN] with n hn hnN
  exact (rootOne_exact (by have := (hK n hn).2; omega) hnN (hK n hn).1).symm

private theorem shifted_row_mul_le (p : ℝ≥0) (j : ℕ) :
    ((p : ℝ) * Real.exp (-(p : ℝ))) * ((degreeShift (row p) j : ℝ≥0) : ℝ) ≤ (row p j : ℝ) := by
  cases j with
  | zero => simp [degreeShift_zero]
  | succ k =>
    rw [degreeShift_succ, coe_row, coe_row]
    let t := (p : ℝ) * Real.exp (-(p : ℝ))
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hpow : ((k : ℝ) + 1) ^ k ≤ ((k : ℝ) + 2) ^ k :=
      pow_le_pow_left₀ hk.le (by linarith) _
    simp only [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul]
    rw [show ((k : ℝ) + 1 + 1) ^ (k + 1) /
      (((k : ℝ) + 1 + 1) * (((k : ℝ) + 1) * (k.factorial : ℝ))) =
      ((k : ℝ) + 2) ^ k / ((k : ℝ) + 1) / k.factorial by
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, pow_succ]
      field_simp]
    rw [show ((k : ℝ) + 1) ^ k / (((k : ℝ) + 1) * (k.factorial : ℝ)) =
      ((k : ℝ) + 1) ^ k / ((k : ℝ) + 1) / k.factorial by rw [div_div]]
    rw [pow_succ]
    calc
      _ = Real.exp (-(p : ℝ)) * (t ^ k * t) *
          (((k : ℝ) + 1) ^ k / ((k : ℝ) + 1) / k.factorial) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hpow hk.le) (by positivity))
        (by positivity)

private theorem shifted_row_mul_eq_one (p : ℝ≥0) :
    ((p : ℝ) * Real.exp (-(p : ℝ))) * ((degreeShift (row p) 1 : ℝ≥0) : ℝ) = (row p 1 : ℝ) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, degreeShift_succ, coe_row, coe_row]
  norm_num
  ring

private theorem root_event_domination {n k : ℕ} (hk : k < n) (S : Set PlaneTree) :
    paperTreeProbability (paperTreeLaw n k) {t | t.rootDegree = 1} *
      paperTreeProbability (paperShiftedTreeLaw n k) S ≤
      paperTreeProbability (paperTreeLaw n k) S := by
  classical
  let N := n - k
  let A := k + 1
  let w := paperOffspringWeights n k
  let p := parameter N A .even
  let w' := Function.update w .even (degreeShift (w .even))
  let θ := (p : ℝ) * Real.exp (-(p : ℝ))
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hc : 0 < countNormalizer w .even N A := borelCountNormalizer_pos hk
  have hc' : 0 < rootCountNormalizer w' w .even N A := LongCycleFactorization.rootCountNormalizer_pos hk
  let Z := (countNormalizer w .even N A : ℝ)
  let Z' := (rootCountNormalizer w' w .even N A : ℝ)
  have hZ : 0 < Z := by dsimp [Z]; exact_mod_cast hc
  have hZ' : 0 < Z' := by dsimp [Z']; exact_mod_cast hc'
  let W (t : CountCell .even N A) := (twoTypeWeight w t.1 : ℝ)
  let W' (t : CountCell .even N A) := (rootTwoTypeWeight w' w t.1 : ℝ)
  have hweight (t : CountCell .even N A) :
      θ * W' t ≤ W t ∧ (t.1.tree.rootDegree = 1 → θ * W' t = W t) := by
    have ht : t.1 = ⟨t.1.tree, .even⟩ := TwoTypeTree.ext rfl t.2.1
    let j := t.1.tree.rootDegree
    let q := ((parityDegrees t.1.tree).1.tail.map (w .even)).prod *
      ((parityDegrees t.1.tree).2.map (w .odd)).prod
    have hw : W t = (w .even j : ℝ) * q := by
      dsimp [W]
      rw [ht, ← rootTwoTypeWeight_eq_twoTypeWeight w, rootTwoTypeWeight_mk_even]
      simp only [NNReal.coe_mul]
      rfl
    have hw' : W' t = ((degreeShift (w .even) j : ℝ≥0) : ℝ) * q := by
      dsimp [W']
      rw [ht, rootTwoTypeWeight_mk_even, show w' .even = degreeShift (w .even) from Function.update_self ..]
      simp only [NNReal.coe_mul]
      rfl
    rw [hw', hw, ← mul_assoc]
    constructor
    · exact mul_le_mul_of_nonneg_right (shifted_row_mul_le p j) (by positivity)
    · intro hj
      change j = 1 at hj
      rw [hj]
      exact congrArg (fun x : ℝ => x * (q : ℝ)) (shifted_row_mul_eq_one p)
  let P := paperTreeProbability (paperTreeLaw n k) {t | t.rootDegree = 1}
  have hP : P * Z ≤ θ * Z' := by
    dsimp [P]
    rw [paperTreeLaw, dite_eq_left hk, treeProbability_map_finite, Finset.sum_mul]
    dsimp [Z']
    rw [rootCountNormalizer, NNReal.coe_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    by_cases hj : t.1.tree.rootDegree = 1
    · simp only [hj, ite_true]
      have h := countPMF_apply w .even N A hc t
      rw [h, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal]
      change W t / Z * Z ≤ θ * W' t
      rw [div_mul_cancel₀ _ hZ.ne', (hweight t).2 hj]
    · simp only [hj, ite_false, zero_mul]
      positivity
  have hpq (t : CountCell .even N A) :
      P * (W' t / Z') ≤ W t / Z := by
    apply (le_div_iff₀ hZ).mpr
    rw [show P * (W' t / Z') * Z = (P * Z) * (W' t / Z') by ring]
    calc
      _ ≤ (θ * Z') * (W' t / Z') :=
        mul_le_mul_of_nonneg_right hP (by dsimp [W']; positivity)
      _ = θ * W' t := by field_simp
      _ ≤ W t := (hweight t).1
  change P * _ ≤ _
  rw [paperShiftedTreeLaw, dite_eq_left hk, paperTreeLaw, dite_eq_left hk,
    treeProbability_map_finite, treeProbability_map_finite, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : t.1.tree ∈ S
  · simp only [ht, ite_true]
    have h := countPMF_apply w .even N A hc t
    have h' := rootCountPMF_apply w' w .even N A hc' t
    change P * (rootCountPMF w' w .even N A hc' t).toReal ≤
      (countPMF w .even N A hc t).toReal
    rw [h, h', ENNReal.toReal_div, ENNReal.toReal_div]
    exact hpq t
  · simp [ht]

private theorem treeProbability_le_one (P : PMF PlaneTree) (S : Set PlaneTree) :
    paperTreeProbability P S ≤ 1 := by
  let : MeasurableSpace PlaneTree := ⊤
  rw [paperTreeProbability, ← PMF.toMeasure_apply_eq_toOuterMeasure]
  exact measureReal_le_one (μ := P.toMeasure) (s := S)

private theorem treeProbability_compl (P : PMF PlaneTree) (S : Set PlaneTree) :
    paperTreeProbability P Sᶜ = 1 - paperTreeProbability P S := by
  let : MeasurableSpace PlaneTree := ⊤
  rw [paperTreeProbability, paperTreeProbability, ← PMF.toMeasure_apply_eq_toOuterMeasure,
    ← PMF.toMeasure_apply_eq_toOuterMeasure]
  simpa only [probReal_univ, measureReal_def, measure_univ, ENNReal.toReal_one] using measureReal_compl (μ := P.toMeasure) (s := S)
    MeasurableSet.of_discrete

private theorem root_totalVariation_bound {n k : ℕ} (hk : k < n) (S : Set PlaneTree) :
    |paperTreeProbability (paperTreeLaw n k) S -
      paperTreeProbability (paperShiftedTreeLaw n k) S| ≤
      1 - paperTreeProbability (paperTreeLaw n k) {t | t.rootDegree = 1} := by
  have h := root_event_domination hk S
  have h' := root_event_domination hk Sᶜ
  rw [treeProbability_compl, treeProbability_compl] at h'
  have hp := sub_nonneg.mpr (treeProbability_le_one (paperTreeLaw n k) {t | t.rootDegree = 1})
  have hq := sub_nonneg.mpr (treeProbability_le_one (paperShiftedTreeLaw n k) S)
  have hq0 : 0 ≤ paperTreeProbability (paperShiftedTreeLaw n k) S := ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by nlinarith only [h, mul_nonneg hp hq],
    by nlinarith only [h', mul_nonneg hp hq0]⟩

/-- Lemma 3.12(ii) (`lem:root`). The domination on the count cell transfers the
one-child estimate to the shifted root. -/
theorem lemma3_12_ii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperTreeProbability (paperShiftedTreeLaw n (K n))
      {t | t.rootDegree = 1}) atTop (𝓝 1) := by
  have h := lemma3_12_i K hK hc hscale
  have hlow := h.add h |>.sub (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n => treeProbability_le_one _ _)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have ht := root_totalVariation_bound (show K n < n by have := (hK n hn).2; omega)
    {t | t.rootDegree = 1}
  have ht' := (abs_le.mp ht).2
  linarith

/-- Lemma 3.12(iii) (`lem:root`). The count-cell domination controls the
difference of the two tree laws on every event. -/
theorem lemma3_12_iii (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => ⨆ s : Set BGW.PlaneTree,
      |paperTreeProbability (paperTreeLaw n (K n)) s -
        paperTreeProbability (paperShiftedTreeLaw n (K n)) s|) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (lemma3_12_i K hK hc hscale)
  rw [sub_self] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hk : K n < n := by have := (hK n hn).2; omega
    let f (s : Set PlaneTree) := |paperTreeProbability (paperTreeLaw n (K n)) s -
      paperTreeProbability (paperShiftedTreeLaw n (K n)) s|
    have hf : BddAbove (range f) := by
      refine ⟨1 - paperTreeProbability (paperTreeLaw n (K n)) {t | t.rootDegree = 1}, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact root_totalVariation_bound hk s
    exact (show 0 ≤ f ∅ from abs_nonneg _).trans (le_ciSup hf ∅)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hk : K n < n := by have := (hK n hn).2; omega
    exact ciSup_le (root_totalVariation_bound hk)

private theorem sumMeasureZ_eq_map_sum (ν : PMF ℕ) (m : ℕ) :
    sumMeasureZ ν m = Measure.map (fun x : Fin m → ℕ => ∑ i, (x i : ℤ))
      (Measure.pi fun _ : Fin m => ν.toMeasure) := by
  have hpi : Measure.map (fun (x : Fin m → ℕ) (i : Fin m) => (x i : ℤ))
      (Measure.pi fun _ : Fin m => ν.toMeasure) =
      Measure.pi (fun _ : Fin m => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure) :=
    (measurePreserving_pi (fun _ : Fin m => ν.toMeasure)
      (fun _ : Fin m => Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure)
      (fun _ => ⟨measurable_of_countable _, rfl⟩)).map_eq
  rw [sumMeasureZ, ← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk, ← hpi,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private theorem frac_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have hex : (1 + x) * Real.exp (-x) ≤ 1 := by
    calc
      _ ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hex]

private theorem lowerTail_bound (ν : PMF ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hν : (ν 0).toReal = Real.exp (-p)) (m : ℕ) (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (sumMeasureZ ν m {z | (z : ℝ) ≤ s}).toReal ≤
      Real.exp (a * s - (m : ℝ) * (a / (1 + a)) * (p / (1 + p))) := by
  let f (k : ℕ) := Real.exp (-a * (k : ℝ))
  have hf1 (k : ℕ) : f k ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (by positivity))
  have hf : Integrable f ν.toMeasure :=
    (integrable_const (1 : ℝ)).mono (measurable_of_countable f).aestronglyMeasurable
      (ae_of_all _ fun k => by
        rw [norm_one, Real.norm_of_nonneg (show 0 ≤ f k from (Real.exp_pos _).le)]
        exact hf1 k)
  let d := a / (1 + a) * (p / (1 + p))
  let g (k : ℕ) := ({0} : Set ℕ).indicator (fun _ => 1 - Real.exp (-a)) k
  have hg : Integrable g ν.toMeasure :=
    (integrable_const _).indicator (measurableSet_singleton 0)
  have hfg (k : ℕ) : f k ≤ Real.exp (-a) + g k := by
    by_cases hk : k = 0
    · subst k
      simp [f, g]
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      simp only [g, Set.indicator_of_notMem (show k ∉ ({0} : Set ℕ) from hk), add_zero]
      exact Real.exp_le_exp.mpr (by nlinarith only [ha, hk', mul_nonneg ha (sub_nonneg.mpr hk')])
  have hgInt : ∫ k, g k ∂ν.toMeasure = (ν 0).toReal * (1 - Real.exp (-a)) := by
    rw [show g = ({0} : Set ℕ).indicator (fun _ => 1 - Real.exp (-a)) from rfl,
      integral_indicator (measurableSet_singleton _), integral_const,
      measureReal_restrict_apply_univ, measureReal_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  have hrate : d ≤ (1 - Real.exp (-a)) * (1 - Real.exp (-p)) :=
    mul_le_mul (frac_le_one_sub_exp_neg ha) (frac_le_one_sub_exp_neg hp)
      (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))
  have hint : ∫ k, f k ∂ν.toMeasure ≤ Real.exp (-d) := by
    calc
      _ ≤ ∫ k, Real.exp (-a) + g k ∂ν.toMeasure :=
        integral_mono hf ((integrable_const _).add hg) hfg
      _ = Real.exp (-a) + Real.exp (-p) * (1 - Real.exp (-a)) := by
        rw [integral_add (integrable_const _) hg, integral_const, hgInt, hν]
        simp
      _ ≤ 1 - d := by linarith only [hrate]
      _ ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
  let P := Measure.pi fun _ : Fin m => ν.toMeasure
  let X (x : Fin m → ℕ) : ℝ := ∑ i, (x i : ℝ)
  have hX : Measurable X := measurable_of_countable _
  have hx (x : Fin m → ℕ) : 0 ≤ X x := Finset.sum_nonneg fun _ _ => by positivity
  have hmg : Integrable (fun x => Real.exp (-a * X x)) P :=
    (integrable_const (1 : ℝ)).mono (hX.const_mul (-a) |>.exp.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hx x)))
  have hevent : (sumMeasureZ ν m {z | (z : ℝ) ≤ s}).toReal = P.real {x | X x ≤ s} := by
    rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
      MeasurableSet.of_discrete, measureReal_def]
    congr 2
    ext x
    simp [X]
  have hmgf : mgf X P (-a) = (∫ k, f k ∂ν.toMeasure) ^ m := by
    unfold mgf
    simp_rw [X, Finset.mul_sum, Real.exp_sum]
    rw [integral_fintype_prod_eq_pow f, Fintype.card_fin]
  rw [hevent]
  calc
    _ ≤ Real.exp (a * s) * mgf X P (-a) := by
      simpa only [neg_neg] using measure_le_le_exp_mul_mgf s (neg_nonpos.mpr ha) hmg
    _ ≤ Real.exp (a * s) * Real.exp (-d) ^ m := by
      rw [hmgf]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (integral_nonneg fun _ => (Real.exp_pos _).le) hint _) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp [d]
      ring

/-- Lemma 3.14 (`lem:Concentration`). The zero atom gives a lower-tail bound by
exponential tilting, with a tilt fixed from `u`, `δ` and `c`. -/
theorem lemma3_14 {c u δ : ℝ} (hc : 0 < c)
    (hu : 0 < u) (hu1 : u < 1) (hδ : 0 < δ) (hδc : δ < u * c) :
    ∃ A > (0 : ℝ), ∀ (K : ℕ → ℕ), (∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) →
      Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c) →
      ∀ᶠ n : ℕ in atTop,
        (paperWalkSumLaw n (K n) .even ⌊u * (n : ℝ)⌋₊
          {k | (k : ℝ) ≤ δ * Real.sqrt n}).toReal ≤ Real.exp (-A * Real.sqrt n) := by
  have huI : u ∈ Ioo (0 : ℝ) 1 := ⟨hu, hu1⟩
  have huc : 0 < u * c := mul_pos huI.1 hc
  have hδu : δ ∈ Ioo (0 : ℝ) (u * c) := ⟨hδ, hδc⟩
  let a := (u * c - δ) / (2 * (u * c))
  have ha : 0 < a := div_pos (sub_pos.mpr hδu.2) (mul_pos (by norm_num) huc)
  have hmargin : a * δ < a / (1 + a) * (u * c) := by
    rw [show a / (1 + a) * (u * c) = (a * (u * c)) / (1 + a) by ring,
      lt_div_iff₀ (by positivity)]
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ ha
    have hab : a * (u * c) = (u * c - δ) / 2 := by
      dsimp [a]
      field_simp
    nlinarith only [hab, hδc, mul_nonneg ha.le (sub_nonneg.mpr hδc.le)]
  let A := (a / (1 + a) * (u * c) - a * δ) / 2
  refine ⟨A, half_pos (sub_pos.mpr hmargin), ?_⟩
  intro K hK hscale
  let p n := ((K n : ℝ) + 1) / ((n : ℝ) + 1)
  let m (n : ℕ) := ⌊u * (n : ℝ)⌋₊
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt := Real.tendsto_sqrt_atTop.comp hnR
  have hs : Tendsto (fun n => ((K n : ℝ) + 1) / Real.sqrt n) atTop (𝓝 c) := by
    simpa only [add_div, add_zero, Function.comp_apply] using hscale.add (tendsto_const_nhds.div_atTop hsqrt)
  have hpScaled : Tendsto (fun n => p n * Real.sqrt n) atTop (𝓝 c) := by
    have h := hs.div ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR)) (by norm_num)
    simp only [add_zero, div_one] at h
    apply h.congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    dsimp [p]
    field_simp [hn.ne', (Real.sqrt_pos.mpr hn).ne']
    exact (Real.sq_sqrt hn.le).symm
  have hp0 : Tendsto p atTop (𝓝 0) := by
    apply (hpScaled.div_atTop hsqrt).congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hn).ne'
  have hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop huI.1.le).comp hnR
  have hrate : Tendsto (fun n =>
      (a / (1 + a)) * ((m n : ℝ) / n * (p n * Real.sqrt n / (1 + p n))))
      atTop (𝓝 (a / (1 + a) * (u * c))) := by
    have hp1 := (tendsto_const_nhds (x := (1 : ℝ))).add hp0
    simp only [add_zero] at hp1
    simpa only [div_one, Pi.add_apply, Pi.div_apply] using
      (hm.mul (hpScaled.div hp1 one_ne_zero)).const_mul (a / (1 + a))
  have hcut : a * δ + A < a / (1 + a) * (u * c) := by dsimp [A]; linarith
  filter_upwards [eventually_ge_atTop (2 : ℕ), hrate.eventually (lt_mem_nhds hcut)]
    with n hn hrateN
  have hkn : K n < n := by have := (hK n hn).2; omega
  have hnR' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 ≤ p n := by dsimp [p]; positivity
  have hpAtom : (paperOffspring n (K n) .even 0).toReal = Real.exp (-p n) := by
    rw [black_atom hkn, coe_row, blackParameter_eq hkn.le]
    norm_num [p]
  refine (lowerTail_bound _ hp hpAtom (m n) _ ha.le).trans (Real.exp_le_exp.mpr ?_)
  have heq : a / (1 + a) * ((m n : ℝ) / n * (p n * Real.sqrt n / (1 + p n))) *
      Real.sqrt n = (m n : ℝ) * (a / (1 + a)) * (p n / (1 + p n)) := by
    field_simp [hnR'.ne', (show 0 < 1 + a by positivity).ne',
      (show 0 < 1 + p n by positivity).ne']
    rw [Real.sq_sqrt hnR'.le]
    ring
  have hb := mul_le_mul_of_nonneg_right hrateN.le (Real.sqrt_nonneg (n : ℝ))
  rw [heq] at hb
  linarith only [hb]

private theorem pmf_zero_one_add_le_one (ν : PMF ℕ) :
    (ν 0).toReal + (ν 1).toReal ≤ 1 := by
  have hdis : Disjoint ({0} : Set ℕ) {1} := by simp
  have h : ν 0 + ν 1 ≤ 1 := by
    calc
      ν 0 + ν 1 = ν.toMeasure ({0} ∪ {1}) := by
        rw [measure_union hdis (measurableSet_singleton 1),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
    _ ≤ ν.toMeasure Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ
  have hr := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) h
  simpa [ENNReal.toReal_add (PMF.apply_ne_top ν 0) (PMF.apply_ne_top ν 1)] using hr

private theorem norm_stepCharFun_sq_le_two_atom_defect (ν : PMF ℕ) (u : ℝ) :
    ‖stepCharFun ν u‖ ^ 2 ≤ 1 - 2 * (ν 0).toReal * (ν 1).toReal * (1 - Real.cos u) := by
  let f : ℕ → ℂ := fun j => (ν j).toReal * Complex.exp (u * (j : ℝ) * Complex.I)
  let f0 : ℕ → ℂ := fun j => if j = 0 then 0 else f j
  let R : ℕ → ℂ := fun j => if j = 1 then 0 else f0 j
  have hf : Summable f := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      (summable_pmf_toReal ν)
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    simp [Complex.norm_exp, Complex.mul_re]
  have hf0 : Summable f0 := by
    apply (hf.update 0 0).congr
    intro j
    by_cases hj : j = 0 <;> simp [f0, Function.update, hj]
  have hR : Summable R := by
    apply (hf0.update 1 0).congr
    intro j
    by_cases hj : j = 1 <;> simp [R, Function.update, hj]
  have hsplit : stepCharFun ν u = (ν 0).toReal +
      (ν 1).toReal * Complex.exp (u * Complex.I) + ∑' j, R j := by
    rw [stepCharFun_apply_tsum, hf.tsum_eq_add_tsum_ite 0, hf0.tsum_eq_add_tsum_ite 1]
    simp [f, f0, R, add_assoc]
  let g : ℕ → ℝ := fun j => if j = 0 then 0 else (ν j).toReal
  let gr : ℕ → ℝ := fun j => if j = 1 then 0 else g j
  have hg : Summable g := by
    apply ((summable_pmf_toReal ν).update 0 0).congr
    intro j
    by_cases hj : j = 0 <;> simp [g, Function.update, hj]
  have hgr : Summable gr := by
    apply (hg.update 1 0).congr
    intro j
    by_cases hj : j = 1 <;> simp [gr, Function.update, hj]
  have hmass : (∑' j, gr j) = 1 - (ν 0).toReal - (ν 1).toReal := by
    have h0 := (summable_pmf_toReal ν).tsum_eq_add_tsum_ite 0
    have h1 := hg.tsum_eq_add_tsum_ite 1
    rw [tsum_pmf_toReal] at h0
    change 1 = (ν 0).toReal + ∑' j, g j at h0
    change (∑' j, g j) = g 1 + ∑' j, gr j at h1
    simp [g] at h1
    linarith
  have hRle : ‖∑' j, R j‖ ≤ 1 - (ν 0).toReal - (ν 1).toReal := by
    calc
      ‖∑' j, R j‖ ≤ ∑' j, ‖R j‖ := norm_tsum_le_tsum_norm hR.norm
      _ = ∑' j, gr j := by
        apply tsum_congr
        intro j
        by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;>
          simp [R, f0, f, gr, g, h0, h1, Complex.norm_exp, Complex.mul_re]
      _ = _ := hmass
  let a := (ν 0).toReal
  let b := (ν 1).toReal
  let q := 1 - a - b
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.exp (u * Complex.I)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := by dsimp [q, a, b]; linarith [pmf_zero_one_add_le_one ν]
  have hcos : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
  have hzsq : ‖z‖ ^ 2 = (a + b) ^ 2 - 2 * a * b * (1 - Real.cos u) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re,
      Complex.exp_im, Complex.I_re, Complex.I_im, Real.exp_zero, mul_zero, mul_one, one_mul,
      zero_add, add_zero]
    calc
      _ = a ^ 2 + b ^ 2 * (Real.cos u ^ 2 + Real.sin u ^ 2) +
          2 * a * b * Real.cos u := by ring
      _ = _ := by
        rw [show Real.cos u ^ 2 + Real.sin u ^ 2 = 1 by
          nlinarith [Real.sin_sq_add_cos_sq u]]
        ring
  have hzle : ‖z‖ ≤ a + b := by
    have hnon : 0 ≤ 2 * a * b * (1 - Real.cos u) := by positivity
    nlinarith [norm_nonneg z]
  have hφ : ‖stepCharFun ν u‖ ≤ ‖z‖ + q := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_right hRle _)
  have hsq : ‖stepCharFun ν u‖ ^ 2 ≤ (‖z‖ + q) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hφ 2
  have hprod : 0 ≤ (a + b - ‖z‖) * q := mul_nonneg (sub_nonneg.mpr hzle) hq
  dsimp [q] at hprod hsq ⊢
  nlinarith

private def truncateDegrees (v : ℕ → ℝ≥0) (j : ℕ) : ℝ≥0 :=
  if j ≤ 2 then v j else 0

private theorem blackDegrees_iff_parity (t : PlaneTree) :
    paperBlackDegreesAtMostTwo t ↔ ∀ d ∈ (parityDegrees t).1, d ≤ 2 := by
  have he := BGW.Laminations.LongCycleFactorization.AuxCoding.childDegrees_cast_eq_parityDegrees t
  have h := congrArg (List.map Int.toNat) he
  simp only [List.map_map, Function.comp_def, Int.toNat_natCast] at h
  rw [show (List.map (fun x : ℕ => x) (parityDegrees t).1) = (parityDegrees t).1 from List.map_id _] at h
  rw [← h]
  simp [paperBlackDegreesAtMostTwo]

private theorem truncated_tree_weight (w : VertexType → ℕ → ℝ≥0) {N A : ℕ}
    (t : CountCell .even N A) :
    open Classical in
    twoTypeWeight (Function.update w .even (truncateDegrees (w .even))) t.1 =
      if paperBlackDegreesAtMostTwo t.1.tree then twoTypeWeight w t.1 else 0 := by
  classical
  have ht : t.1 = ⟨t.1.tree, .even⟩ := TwoTypeTree.ext rfl t.2.1
  let s := t.1.tree
  rw [ht]
  change (parityWeights (truncateDegrees (w .even)) (w .odd) s).1 =
    if paperBlackDegreesAtMostTwo s then (parityWeights (w .even) (w .odd) s).1 else 0
  rw [parityWeights_fst_eq_prod_parityDegrees, parityWeights_fst_eq_prod_parityDegrees,
    blackDegrees_iff_parity]
  by_cases h : ∀ d ∈ (parityDegrees s).1, d ≤ 2
  · rw [ite_eq_left h]
    have he : (parityDegrees s).1.map (truncateDegrees (w .even)) =
        (parityDegrees s).1.map (w .even) :=
      List.map_congr_left fun d hd => ite_eq_left (h d hd)
    rw [he]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨d, hd, hbad⟩ := h
    have hz : (0 : ℝ≥0) ∈ (parityDegrees s).1.map (truncateDegrees (w .even)) :=
      List.mem_map.mpr ⟨d, hd, ite_eq_right (not_le.mpr hbad)⟩
    rw [List.prod_eq_zero hz, zero_mul]

private theorem treeProbability_small_eq_ratio {n k : ℕ} (hk : k < n) :
    let N := n - k
    let A := k + 1
    let v := paperOffspringWeights n k .even
    paperTreeProbability (paperTreeLaw n k) {t | paperBlackDegreesAtMostTwo t} =
      (normalizer (truncateDegrees v) N A : ℝ) / normalizer v N A := by
  classical
  dsimp only
  let N := n - k
  let A := k + 1
  let w := rows N A
  let w' := Function.update w .even (truncateDegrees (w .even))
  rw [paperTreeLaw, dite_eq_left hk, treeProbability_map_finite]
  simp only [Set.mem_ofPred_eq, paperOffspringWeights, countPMF_apply, ENNReal.toReal_div,
    ENNReal.coe_toReal]
  have hw (t : CountCell .even N A) :
      (if paperBlackDegreesAtMostTwo t.1.tree then
        (twoTypeWeight w t.1 : ℝ) / countNormalizer w .even N A else 0) =
      (twoTypeWeight w' t.1 : ℝ) / countNormalizer w .even N A := by
    rw [show twoTypeWeight w' t.1 = _ from truncated_tree_weight w t]
    by_cases h : paperBlackDegreesAtMostTwo t.1.tree <;> simp [h, NNReal.coe_zero]
  change (∑ t : CountCell .even N A, if paperBlackDegreesAtMostTwo t.1.tree then
    (twoTypeWeight w t.1 : ℝ) / countNormalizer w .even N A else 0) = _
  simp_rw [hw]
  rw [← Finset.sum_div, ← NNReal.coe_sum]
  change (countNormalizer w' .even N A : ℝ) / countNormalizer w .even N A =
    (normalizer (truncateDegrees (w .even)) N A : ℝ) / normalizer (w .even) N A
  have hN := Nat.sub_pos_of_lt hk
  have hq : (0 : ℝ) < countNormalizer w .even N A := by
    exact_mod_cast borelCountNormalizer_pos hk
  rw [countNormalizer_real w hN] at hq
  have hb : (0 : ℝ) < normalizer (w .even) N A := by
    by_contra! h
    rw [le_antisymm h (by positivity), mul_zero, zero_mul] at hq
    exact (lt_irrefl _ hq)
  have hc : (0 : ℝ) < normalizer (w .odd) A (N - 1) := by
    by_contra! h
    rw [le_antisymm h (by positivity), mul_zero] at hq
    exact (lt_irrefl _ hq)
  rw [countNormalizer_real w' hN, countNormalizer_real w hN]
  rw [show w' .even = truncateDegrees (w .even) from Function.update_self ..,
    show w' .odd = w .odd from Function.update_of_ne (by decide) ..]
  dsimp only [N] at *
  field_simp [hb.ne', hc.ne', show ((n - k : ℕ) : ℝ) ≠ 0 by exact_mod_cast hN.ne']

private theorem sumMeasureZ_atom_product (ν : PMF ℕ) (N A : ℕ) :
    sumMeasureZ ν N {(A : ℤ)} = (Measure.pi fun _ : Fin N => ν.toMeasure) (sumEvent N A) := by
  rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  congr 1
  ext x
  simp [sumEvent, ← Nat.cast_sum]

private theorem truncated_normalizer_event (p : ℝ≥0) (hp : p < 1) (N A : ℕ) :
    let P := Measure.pi fun _ : Fin N => (rowPMF p).toMeasure
    P (sumEvent N A ∩ {x | ∀ i, x i ≤ 2}) = (normalizer (truncateDegrees (row p)) N A : ℝ≥0∞) := by
  classical
  dsimp only
  let P := Measure.pi fun _ : Fin N => (rowPMF p).toMeasure
  let S : Set (Fin N → ℕ) := {x | ∀ i, x i ≤ 2}
  have hmeas : MeasurableSet (sumEvent N A ∩ S) := MeasurableSet.of_discrete
  rw [← Measure.tsum_indicator_apply_singleton _ _ hmeas]
  have he : ∀ x : Fin N → ℕ,
      (sumEvent N A ∩ S).indicator (fun y => P {y}) x =
        (sumEvent N A).indicator
          (fun y => ∏ i, (truncateDegrees (row p) (y i) : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ sumEvent N A
    · by_cases hs : x ∈ S
      · rw [Set.indicator_of_mem (show x ∈ sumEvent N A ∩ S from ⟨hx, hs⟩), Set.indicator_of_mem hx]
        rw [show P {x} = _ from Measure.pi_singleton _ x]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          rowPMF_apply _ hp, truncateDegrees, ite_eq_left (hs i)]
      · rw [Set.indicator_of_notMem (show x ∉ sumEvent N A ∩ S from fun h => hs h.2),
          Set.indicator_of_mem hx]
        have hbad : ∃ i, ¬ x i ≤ 2 := not_forall.mp hs
        obtain ⟨i, hi⟩ := hbad
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (show (truncateDegrees (row p) (x i) : ℝ≥0∞) = 0 by simp [truncateDegrees, hi])).symm
    · rw [Set.indicator_of_notMem (show x ∉ sumEvent N A ∩ S from fun h => hx h.1),
        Set.indicator_of_notMem hx]
  change (∑' x : Fin N → ℕ, (sumEvent N A ∩ S).indicator (fun y => P {y}) x) = _
  simp_rw [he]
  rw [← tsum_subtype (sumEvent N A)]
  change (∑' b : Bridge N A, ∏ i, (truncateDegrees (row p) (b.val i) : ℝ≥0∞)) = _
  rw [tsum_fintype, normalizer, ENNReal.ofNNReal_finsetSum]
  simp only [weight, ENNReal.ofNNReal_finsetProd]

private theorem row_endpoint_event (p : ℝ≥0) (hp : p < 1) (N A : ℕ) :
    (Measure.pi fun _ : Fin N => (rowPMF p).toMeasure) (sumEvent N A) =
      (normalizer (row p) N A : ℝ≥0∞) := by
  have htotal : stepTotalMass (row p) = 1 := row_prob p hp
  have hν : normalizedStepLaw (row p) (by simp [htotal]) (by simp [htotal]) = rowPMF p := by
    ext j
    rw [normalizedStepLaw_apply, htotal, div_one, rowPMF_apply _ hp]
  simpa only [iidStepMeasure, hν, htotal, one_pow, div_one] using
    iidStepMeasure_sumEvent (row p) (by simp [htotal]) (by simp [htotal]) N A

private theorem row_kernel_bound (p : ℝ≥0) (j : ℕ) :
    (row p j : ℝ) ≤ Real.exp 1 * ((p : ℝ) * Real.exp 1) ^ j := by
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hF : (0 : ℝ) < j.factorial := by positivity
  have hker : ((j : ℝ) + 1) ^ j / (j + 1).factorial ≤ Real.exp ((j : ℝ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hd : (j.factorial : ℝ) ≤ ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hj hF.le
    exact (div_le_div_of_nonneg_left (by positivity) hF hd).trans
      (Real.pow_div_factorial_le_exp (x := (j : ℝ) + 1) (by positivity) _)
  have hE : Real.exp (-(p : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)
  have hpE : (p : ℝ) * Real.exp (-(p : ℝ)) ≤ p := mul_le_of_le_one_right p.coe_nonneg hE
  rw [coe_row]
  calc
    _ ≤ 1 * (p : ℝ) ^ j * Real.exp ((j : ℝ) + 1) :=
      mul_le_mul (mul_le_mul hE (pow_le_pow_left₀ (by positivity) hpE _) (by positivity)
        zero_le_one) hker (by positivity) (by positivity)
    _ = _ := by
      rw [Real.exp_add, ← mul_one (j : ℝ), Real.exp_nat_mul, mul_pow]
      ring

private theorem row_upper_tail (p : ℝ≥0) (hp : p < 1)
    (hsmall : (p : ℝ) * Real.exp 1 ≤ 1 / 2) :
    (rowPMF p).toMeasure.real {j | 2 < j} ≤ 2 * Real.exp 1 ^ 4 * (p : ℝ) ^ 3 := by
  let a := (p : ℝ) * Real.exp 1
  let f (j : ℕ) := ((rowPMF p) j).toReal
  have hf : Summable f := summable_pmf_toReal _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a < 1 := by linarith
  have he : (rowPMF p).toMeasure.real {j | 2 < j} = ∑' j, f (j + 3) := by
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply,
      ENNReal.tsum_toReal_eq]
    · have h (j : ℕ) : (({j | 2 < j} : Set ℕ).indicator (rowPMF p) j).toReal =
          ({j | 2 < j} : Set ℕ).indicator f j := by
        by_cases hj : 2 < j <;> simp [hj, f]
      simp_rw [h]
      rw [← tsum_subtype {j : ℕ | 2 < j}]
      let e : ℕ ≃ {j : ℕ // 2 < j} :=
        ⟨fun j => ⟨j + 3, by omega⟩, fun j => j.1 - 3, by intro j; simp,
          by intro j; apply Subtype.ext; have := j.2; dsimp; omega⟩
      exact (e.tsum_eq (fun j => f j.1)).symm
    · intro j
      by_cases hj : 2 < j <;> simp [hj, PMF.apply_ne_top]
  rw [he]
  have hgeo : Summable (fun j : ℕ => Real.exp 1 * a ^ (j + 3)) := by
    simp_rw [pow_add, ← mul_assoc, mul_comm (Real.exp 1), mul_assoc]
    exact (summable_geometric_of_lt_one ha ha1).mul_right (Real.exp 1 * a ^ 3)
  calc
    _ ≤ ∑' j : ℕ, Real.exp 1 * a ^ (j + 3) :=
      ((summable_nat_add_iff 3).mpr hf).tsum_le_tsum (fun j => by
        dsimp [f]
        rw [rowPMF_apply _ hp, ENNReal.coe_toReal]
        exact row_kernel_bound p _) hgeo
    _ = Real.exp 1 * a ^ 3 * (1 - a)⁻¹ := by
      simp only [pow_add, tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one ha ha1]
      ring
    _ ≤ _ := by
      have hi : (1 - a)⁻¹ ≤ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr ha1)]
        change a ≤ 1 / 2 at hsmall
        linarith
      calc
        _ ≤ Real.exp 1 * a ^ 3 * 2 := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = _ := by dsimp [a]; ring

private theorem iid_any_large_degree (ν : PMF ℕ) (N : ℕ) :
    (Measure.pi fun _ : Fin N => ν.toMeasure).real ({x | ∀ i, x i ≤ 2}ᶜ) ≤
      (N : ℝ) * ν.toMeasure.real {j | 2 < j} := by
  let P := Measure.pi fun _ : Fin N => ν.toMeasure
  have hset : ({x : Fin N → ℕ | ∀ i, x i ≤ 2}ᶜ) =
      ⋃ i : Fin N, (fun x : Fin N → ℕ => x i) ⁻¹' {j | 2 < j} := by
    ext x
    simp [not_forall, not_le]
  have hi (i : Fin N) : P ((fun x : Fin N → ℕ => x i) ⁻¹' {j | 2 < j}) =
      ν.toMeasure {j | 2 < j} :=
    (measurePreserving_eval (μ := fun _ : Fin N => ν.toMeasure) i).measure_preimage
      (show MeasurableSet {j : ℕ | 2 < j} from MeasurableSet.of_discrete).nullMeasurableSet
  rw [hset, measureReal_def]
  have h := measure_iUnion_fintype_le P fun i : Fin N =>
    (fun x : Fin N → ℕ => x i) ⁻¹' {j | 2 < j}
  simp only [hi, Finset.sum_const, nsmul_eq_mul] at h
  exact (ENNReal.toReal_mono (by finiteness) h).trans_eq (by simp [measureReal_def])

private theorem degree_error_mul_normalizer {n k : ℕ} (hk : k < n)
    (hsmall : (parameter (n-k) (k+1) .even : ℝ) * Real.exp 1 ≤ 1 / 2) :
    let N := n - k
    let A := k + 1
    let p := parameter N A .even
    let G := {t | paperBlackDegreesAtMostTwo t}
    (1 - paperTreeProbability (paperTreeLaw n k) G) *
        (paperWalkSumLaw n k .even N {(A : ℤ)}).toReal ≤
      (N : ℝ) * (2 * Real.exp 1 ^ 4 * (p : ℝ) ^ 3) := by
  dsimp only
  let N := n - k
  let A := k + 1
  let p := parameter N A .even
  let ν := rowPMF p
  let P := Measure.pi fun _ : Fin N => ν.toMeasure
  let S : Set (Fin N → ℕ) := {x | ∀ i, x i ≤ 2}
  let E := sumEvent N A
  have hp := parameter_lt_one (Nat.sub_pos_of_lt hk) (show 0 < A by omega) VertexType.even
  have hE : P.real E = (normalizer (row p) N A : ℝ) := by
    rw [measureReal_def, row_endpoint_event p hp, ENNReal.coe_toReal]
  have hSmall : P.real (E ∩ S) = (normalizer (truncateDegrees (row p)) N A : ℝ) := by
    rw [measureReal_def, truncated_normalizer_event p hp, ENNReal.coe_toReal]
  have hZ : (0 : ℝ) < normalizer (row p) N A := by
    have hc : (0 : ℝ) < countNormalizer (rows N A) .even N A := by
      exact_mod_cast borelCountNormalizer_pos hk
    rw [countNormalizer_real _ (Nat.sub_pos_of_lt hk)] at hc
    by_contra! h
    change (normalizer (rows N A .even) N A : ℝ) ≤ 0 at h
    rw [le_antisymm h (by positivity), mul_zero, zero_mul] at hc
    exact (lt_irrefl _ hc)
  rw [treeProbability_small_eq_ratio hk]
  change ((1 - (normalizer (truncateDegrees (row p)) N A : ℝ) / normalizer (row p) N A) *
    (sumMeasureZ ν N {(A : ℤ)}).toReal) ≤ _
  rw [sumMeasureZ_atom_product]
  change (1 - _ / _) * P.real E ≤ _
  rw [hE, sub_mul, one_mul, div_mul_cancel₀ _ hZ.ne', ← hE, ← hSmall]
  rw [← measureReal_sdiff (Set.inter_subset_left (s := E) (t := S)) MeasurableSet.of_discrete]
  have hsub : E \ (E ∩ S) ⊆ Sᶜ := by
    intro x hx hs
    exact hx.2 ⟨hx.1, hs⟩
  exact (measureReal_mono hsub).trans ((iid_any_large_degree ν N).trans
    (mul_le_mul_of_nonneg_left (row_upper_tail p hp hsmall) (by positivity)))

/-- Lemma 3.13 (`lem:AtMost2`). Truncating the black weights at two preserves the
white normalizer. The discarded part of the black count cell is bounded by the
unconditioned iid union bound. -/
theorem lemma3_13 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperTreeProbability (paperTreeLaw n (K n))
      {t | paperBlackDegreesAtMostTwo t}) atTop (𝓝 1) := by
  let N n := n - K n
  let A n := K n + 1
  let p n := ((K n : ℝ) + 1) / ((n : ℝ) + 1)
  let D n := paperBlackScale n (K n) (N n)
  let a n := (paperWalkSumLaw n (K n) .even (N n) {(A n : ℤ)}).toReal
  let G := {t | paperBlackDegreesAtMostTwo t}
  let e n := 1 - paperTreeProbability (paperTreeLaw n (K n)) G
  let g := normalDensity 1 0 / 2
  have hg : 0 < g := half_pos (normalDensity_pos one_pos 0)
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hnR
  have hKt : Tendsto K atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    apply (hsqrt.atTop_mul_pos hc hscale).congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn).ne'
  have hzero := finiteScale_ratio_zero hscale
  have hNlarge : ∀ᶠ n in atTop, (1 / 2 : ℝ) * n ≤ N n := by
    filter_upwards [hzero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      eventually_ge_atTop (2 : ℕ)] with n hn hn2
    have hh := hK n hn2
    have hn' : 0 < (n : ℝ) := by positivity
    have hkn := (div_lt_iff₀ hn').mp hn
    dsimp [N]
    rw [Nat.cast_sub (show K n ≤ n by omega)]
    linarith
  have hmass : ∀ᶠ n in atTop, g ≤ D n * a n := by
    filter_upwards [hNlarge, lemma3_9 K hK hKt hzero (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) g hg, eventually_ge_atTop (2 : ℕ)] with n hN hLLT hn
    have hk : K n < n := by have := (hK n hn).2; omega
    specialize hLLT (N n) hN (Nat.sub_le _ _) (A n)
    have hmean : ((A n : ℤ) : ℝ) = (N n : ℝ) * paperOffspringMean n (K n) .even := by
      simp only [A, N, paperOffspringMean, Nat.cast_add, Nat.cast_one]
      field_simp [show ((n - K n : ℕ) : ℝ) ≠ 0 by exact_mod_cast (Nat.sub_pos_of_lt hk).ne']
      push_cast
      rfl
    rw [← hmean, sub_self, zero_div] at hLLT
    have hl := (abs_lt.mp hLLT).1
    dsimp [g, D, a] at hl ⊢
    linarith
  have hshort : Tendsto (fun n => ((K n : ℝ) + 1) / Real.sqrt n) atTop (𝓝 c) := by
    simpa only [add_div, add_zero, Function.comp_apply] using hscale.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt)
  have hshort0 : Tendsto (fun n => ((K n : ℝ) + 1) / n) atTop (𝓝 0) := by
    apply (hshort.div_atTop hsqrt).congr fun n => ?_
    rw [div_div, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hp0 : Tendsto p atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by dsimp [p]; positivity) ?_ hshort0
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_left (by positivity) hn (by linarith)
  have hD : Tendsto (fun n => D n / Real.sqrt n) atTop (𝓝 0) := by
    have htarget := (hp0.const_mul (8 : ℝ)).sqrt
    simp only [mul_zero, Real.sqrt_zero] at htarget
    refine squeeze_zero' (Eventually.of_forall fun n => by dsimp [D, paperBlackScale]; positivity) ?_ htarget
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hp0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with n hn hpHalf
    have hk : K n < n := by have := (hK n hn).2; omega
    have hn' : 0 < (n : ℝ) := by positivity
    change Real.sqrt (paperOffspringVariance n (K n) .even * (N n : ℝ)) / Real.sqrt n ≤ _
    rw [← Real.sqrt_div (by
      unfold paperOffspringVariance
      rw [variance_eq (parameter_lt_one (Nat.sub_pos_of_lt hk) (by omega) _)]
      rw [blackParameter_eq hk.le]
      have hp := show (0 : ℝ) ≤ p n by dsimp [p]; positivity
      have h := show p n ≤ 1 / 2 from hpHalf.le
      exact mul_nonneg (div_nonneg hp (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _))]
    apply Real.sqrt_le_sqrt
    unfold paperOffspringVariance
    rw [variance_eq (parameter_lt_one (Nat.sub_pos_of_lt hk) (by omega) _), blackParameter_eq hk.le]
    change p n / (1 - p n)^3 * (N n : ℝ) / n ≤ 8 * p n
    have hN : (N n : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (K n)
    have hden : 0 < 1 - p n := by linarith
    have hvar : p n / (1 - p n)^3 ≤ 8 * p n := by
      apply (div_le_iff₀ (pow_pos hden _)).mpr
      have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show 1 / 2 ≤ 1 - p n by linarith) 3
      nlinarith only [mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ 8 * p n by dsimp [p]; positivity)]
    calc
      _ ≤ p n / (1 - p n)^3 * n / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN
          (by dsimp [p] at *; positivity)) hn'.le
      _ = p n / (1 - p n)^3 := mul_div_cancel_right₀ _ hn'.ne'
      _ ≤ _ := hvar
  let C := 2 * Real.exp 1 ^ 4 * (c + 1) ^ 3 / g
  have hbound := hD.const_mul C
  rw [mul_zero] at hbound
  have he : Tendsto e atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr (treeProbability_le_one _ _))
      ?_ hbound
    have hpExp := hp0.const_mul (Real.exp 1)
    rw [mul_zero] at hpExp
    filter_upwards [eventually_ge_atTop (2 : ℕ), hmass,
      hpExp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hshort.eventually (gt_mem_nhds (show c < c + 1 by linarith))] with n hn hm hpn hkn
    have hk : K n < n := by have := (hK n hn).2; omega
    have hDnon : 0 ≤ D n := Real.sqrt_nonneg _
    have hn' : 0 < (n : ℝ) := by positivity
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
    have hps : p n * Real.sqrt n ≤ c + 1 := by
      calc
        _ ≤ (((K n : ℝ) + 1) / n) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) hn' (by linarith)) hs.le
        _ = ((K n : ℝ) + 1) / Real.sqrt n := by
          field_simp [hs.ne', hn'.ne']
          rw [Real.sq_sqrt hn'.le]
        _ ≤ _ := hkn.le
    have htail := degree_error_mul_normalizer hk (by
      rw [blackParameter_eq hk.le]
      simpa only [mul_comm (Real.exp 1), p] using hpn.le)
    change e n * a n ≤ (N n : ℝ) * (2 * Real.exp 1 ^ 4 * (parameter (N n) (A n) .even : ℝ) ^ 3) at htail
    rw [show (parameter (N n) (A n) .even : ℝ) = p n from blackParameter_eq hk.le] at htail
    have hNle : (N n : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (K n)
    have hpnon : 0 ≤ p n := by dsimp [p]; positivity
    have hps3 := pow_le_pow_left₀ (mul_nonneg hpnon hs.le) hps 3
    have hp3 : (n : ℝ) * (p n)^3 ≤ (c + 1)^3 / Real.sqrt n := by
      apply (le_div_iff₀ hs).mpr
      rw [mul_pow, pow_succ (Real.sqrt (n : ℝ)) 2, Real.sq_sqrt hn'.le] at hps3
      linarith only [hps3]
    have hn3 : (N n : ℝ) * (p n)^3 ≤ (c + 1)^3 / Real.sqrt n :=
      (mul_le_mul_of_nonneg_right hNle (pow_nonneg hpnon _)).trans hp3
    have he0 : 0 ≤ e n := sub_nonneg.mpr (treeProbability_le_one _ _)
    have hL : e n * g ≤ D n * ((N n : ℝ) * (2 * Real.exp 1 ^ 4 * (p n) ^ 3)) := by
      calc
        _ ≤ e n * (D n * a n) := mul_le_mul_of_nonneg_left hm he0
        _ = D n * (e n * a n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left htail hDnon
    have hb : e n * g ≤ (C * (D n / Real.sqrt n)) * g := calc
      _ ≤ _ := hL
      _ ≤ D n * (2 * Real.exp 1 ^ 4 * ((c + 1)^3 / Real.sqrt n)) := by
        rw [show (N n : ℝ) * (2 * Real.exp 1 ^ 4 * (p n)^3) =
          (2 * Real.exp 1 ^ 4) * ((N n : ℝ) * (p n)^3) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn3 (by positivity)) hDnon
      _ = C * (D n / Real.sqrt n) * g := by
        dsimp [C]
        field_simp
    exact le_of_mul_le_mul_right hb hg
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub he
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  dsimp [e, G]
  ring

/-- Lemma 3.16 (`lem:phib`). The black-row log modulus bound follows from the
defect in the characteristic function contributed by the atoms at zero and one. -/
theorem lemma3_16 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) (hKinf : Tendsto K atTop atTop)
    (hzero : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ Real.pi →
      let φ := ‖stepCharFun (paperOffspring n (K n) .even) t‖
      φ = 0 ∨ Real.log φ ≤ -(K n : ℝ) * t ^ 2 / (8 * n) := by
  let p n := ((K n : ℝ) + 1) / ((n : ℝ) + 1)
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnInv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR
  have hnp : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hnInv
  have hp : Tendsto p atTop (𝓝 0) := by
    have h := (hzero.add hnInv).div hnp one_ne_zero
    simp only [add_zero, div_one] at h
    apply h.congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    dsimp [p]
    field_simp
  have hkInv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp hKinf : Tendsto (fun n => (K n : ℝ)) atTop atTop)
  have hkp : Tendsto (fun n => 1 + 1 / (K n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).add hkInv
  have hr : Tendsto (fun n => (1 + 1 / (K n : ℝ)) / (1 + 1 / (n : ℝ)) *
      Real.exp (-3 * p n)) atTop (𝓝 1) := by
    simpa only [mul_zero, Real.exp_zero, div_one, mul_one, Pi.div_apply] using
      (hkp.div hnp one_ne_zero).mul ((hp.const_mul (-3 : ℝ)).rexp)
  filter_upwards [hr.eventually (lt_mem_nhds (show (3 : ℝ) / 4 < 1 by norm_num)),
    eventually_ge_atTop (2 : ℕ)] with n hrn hn
  have hk := hK n hn
  have hkn : K n < n := by omega
  have hnR' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkR : 0 < (K n : ℝ) := by exact_mod_cast hk.1
  let ν := paperOffspring n (K n) .even
  have ha : (ν 0).toReal = Real.exp (-p n) := by
    rw [black_atom hkn, coe_row, blackParameter_eq hkn.le]
    norm_num [p]
  have hb : (ν 1).toReal = p n * Real.exp (-(2 * p n)) := by
    rw [black_atom hkn, coe_row, blackParameter_eq hkn.le]
    simp only [Nat.cast_one, pow_one]
    rw [show (1 + (1 : ℝ)) / ((1 + 1 : ℕ).factorial : ℝ) = 1 by norm_num,
      mul_one, show -(2 * p n) = -p n + -p n by ring, Real.exp_add]
    ring
  have hprod : (3 / 4 : ℝ) * ((K n : ℝ) / n) ≤ (ν 0).toReal * (ν 1).toReal := by
    rw [ha, hb, show Real.exp (-p n) * (p n * Real.exp (-(2 * p n))) =
      p n * Real.exp (-3 * p n) by
        rw [← mul_left_comm, ← Real.exp_add,
          show -p n + -(2 * p n) = -3 * p n by ring]]
    have heq : ((K n : ℝ) / n) * ((1 + 1 / (K n : ℝ)) / (1 + 1 / (n : ℝ)) *
        Real.exp (-3 * p n)) = p n * Real.exp (-3 * p n) := by
      dsimp [p]
      field_simp
    rw [← heq, mul_comm (3 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hrn.le (by positivity)
  intro t ht
  dsimp only
  by_cases hφ : ‖stepCharFun ν t‖ = 0
  · exact Or.inl hφ
  right
  have hcos : t ^ 2 / 6 ≤ 1 - Real.cos t := by
    have hpi : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hcoef : (1 / 6 : ℝ) ≤ 2 / Real.pi ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [Real.cos_le_one_sub_mul_cos_sq ht,
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)]
  have hdef := norm_stepCharFun_sq_le_two_atom_defect ν t
  have hmul := mul_le_mul hprod hcos (by positivity)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < ‖stepCharFun ν t‖ ^ 2 by positivity)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  change Real.log ‖stepCharFun ν t‖ ≤ _
  rw [show -(K n : ℝ) * t ^ 2 / (8 * n) = -(((K n : ℝ) / n) * (t ^ 2 / 8)) by ring]
  linarith only [hlog, hdef, hmul]

namespace N7

private def groupRows (x : (ℕ → ℕ) × (ℕ → ℕ)) (i : ℕ) : ℕ × ℕ :=
  (x.1 i, ∑ j ∈ Finset.range (x.1 i), x.2 ((∑ k ∈ Finset.range i, x.1 k) + j))

private theorem measurable_groupRows : Measurable groupRows :=
  JointBridgeLimitAux.measurable_grouped groupRows (fun _ _ => rfl)

private theorem pairSequence_eq_groupRows (n k : ℕ) :
    paperPairSequenceLaw n k =
      ((natIidLaw (paperOffspring n k .even)).prod (natIidLaw (paperOffspring n k .odd))).map
        groupRows := by
  let μ := paperOffspring n k .even
  let ν := paperOffspring n k .odd
  obtain ⟨P, hP, hrow⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi (fun _ => μ)
    (fun _ => ν) n
  obtain ⟨Q, hQ, hmap⟩ := JointBridgeLimitAux.grouped_iid_law μ ν groupRows
    measurable_groupRows (fun _ _ => rfl)
  have he : (P : Measure (ℕ × ℕ)) = Q :=
    Measure.ext_of_singleton fun q => (hP q).trans (hQ q).symm
  apply ProbabilityMeasure.toMeasure_injective
  change (twoCoordinateWalkSequenceLaw (fun _ => μ) (fun _ => ν) n).toMeasure = _
  rw [hrow, hmap, he]

private theorem walkAtom_eq_prefix (ν : PMF ℕ) (m : ℕ) (z : ℤ) :
    sumMeasureZ ν m {z} =
      (natIidLaw ν : Measure (ℕ → ℕ)) {x | ((∑ i ∈ Finset.range m, x i : ℕ) : ℤ) = z} := by
  let h (x : Fin m → ℕ) : ℤ := ∑ i, (x i : ℤ)
  have hpi : Measure.map (fun x : ℕ → ℕ => fun i : Fin m => x i.val)
      (natIidLaw ν : Measure (ℕ → ℕ)) = Measure.pi (fun _ : Fin m => ν.toMeasure) := by
    change Measure.map (fun x : ℕ → ℕ => fun i : Fin m => x i.val)
      (Measure.infinitePi (fun _ : ℕ => ν.toMeasure)) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin m => (i : ℕ))
      Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [sumMeasureZ_eq_map_sum, ← hpi, Measure.map_map (measurable_of_countable h)
    (Measurable.of_eval fun _ => measurable_pi_apply _),
    Measure.map_apply ((measurable_of_countable h).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _)) (measurableSet_singleton _)]
  congr 1
  ext x
  simp [h, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]

/-- Joint endpoint probabilities for the grouped row, valid at every block
length and for signed residual sites. -/
theorem grouped_endpoint_mass (n k m h : ℕ) (b : ℤ) :
    (paperPairSequenceLaw n k : Measure (ℕ → ℕ × ℕ))
      {x | paperWalkCode m x = ((h : ℤ), b)} =
      paperWalkSumLaw n k .even m {(h : ℤ)} *
        paperWalkSumLaw n k .odd h {b + m} := by
  let μ := paperOffspring n k .even
  let ν := paperOffspring n k .odd
  let B := {x : ℕ → ℕ | ((∑ i ∈ Finset.range m, x i : ℕ) : ℤ) = h}
  let W := {x : ℕ → ℕ | ((∑ i ∈ Finset.range h, x i : ℕ) : ℤ) = b + m}
  have hset : groupRows ⁻¹' {x | paperWalkCode m x = ((h : ℤ), b)} = B ×ˢ W := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, paperWalkCode, rawEndpoint, groupRows,
      Prod.mk.injEq, Finset.sum_sub_distrib, ← Nat.cast_sum,
      JointBridgeLimitAux.sum_consecutive_blocks, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, mem_prod, B, W]
    constructor <;> rintro ⟨hb, hw⟩ <;> refine ⟨hb, ?_⟩
    all_goals
      have hh : ∑ i ∈ Finset.range m, x.1 i = h := by exact_mod_cast hb
      simp only [hh] at *
      omega
  have hm : Measurable (paperWalkCode m) := by
    unfold paperWalkCode rawEndpoint
    fun_prop
  have hmeas : MeasurableSet {x | paperWalkCode m x = ((h : ℤ), b)} := by
    change MeasurableSet (paperWalkCode m ⁻¹' {((h : ℤ), b)})
    exact hm (measurableSet_singleton _)
  rw [pairSequence_eq_groupRows, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_groupRows hmeas,
    ProbabilityMeasure.toMeasure_prod, hset, Measure.prod_prod]
  simp only [paperWalkSumLaw, walkAtom_eq_prefix]
  rfl

/-- For joint `J₁` convergence the reparametrizations of the second coordinate
suffice when the limiting first coordinate is continuous. -/
theorem tendsto_pairedPath_of_continuous_fst {T : ℝ} (hT : 0 ≤ T)
    {f g : D T ℝ} {F G : ℕ → D T ℝ} (hf : Continuous f)
    (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun n => pairedPath (F n) (G n)) atTop (𝓝 (pairedPath f g)) := by
  obtain ⟨σ, hdisp, hpath⟩ := tendsto_iff_exists_timeChange.mp hG
  refine tendsto_iff_exists_timeChange.mpr ⟨σ, hdisp, ?_⟩
  have hFu := tendsto_iSup_dist_of_tendsto_ofContinuous (f := ⟨f, hf⟩) hF
  have hUC := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, huc⟩ := hUC (ε / 4) (by positivity)
  have he (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) :
      ∀ᶠ n in atTop, v n < a := hv.eventually (gt_mem_nhds ha)
  filter_upwards [he _ hdisp hδ, he _ hpath (half_pos hε), he _ hFu (show 0 < ε / 4 by positivity)]
    with n hnσ hnG hnF
  let z : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let : Nonempty (Set.Icc (0 : ℝ) T) := ⟨z⟩
  have hbd := bddAbove_comp_dist hT (pairedPath (F n) (G n)) (pairedPath f g) (σ n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le hbd z dist_nonneg)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ciSup_le
  intro t
  rw [pairedPath_apply, pairedPath_apply, Prod.dist_eq]
  have ht : dist (σ n t) t < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact (le_ciSup (bddAbove_displacement hT (σ n)) t).trans_lt hnσ
  refine max_le ?_ ((le_ciSup (bddAbove_comp_dist hT (G n) g (σ n)) t).trans hnG.le)
  calc
    dist (F n (σ n t)) (f t) ≤ dist (F n (σ n t)) (f (σ n t)) +
        dist (f (σ n t)) (f t) := dist_triangle _ _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add
      ((le_ciSup (bddAbove_comp_dist hT (F n) f (OrderIso.refl _)) (σ n t)).trans hnF.le)
      (huc ht).le
    _ = ε / 2 := by ring

/-- The limit bridge has arbitrarily small terminal window exceedance probabilities. -/
theorem igBridge_terminal_window {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, (ν : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  let δ (n : ℕ) := 1 / ((n : ℝ) + 2)
  let S n := windowExceed (T := 1) (1 - δ n) ε
  have hdpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hdlt (n : ℕ) : δ n < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hanti : Antitone S := by
    intro n m hnm f hf
    obtain ⟨t, ht, he⟩ := hf
    have hm : δ m ≤ δ n :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 2)
    exact ⟨t, (sub_le_sub_left hm 1).trans ht, he⟩
  have hlim := tendsto_measure_iInter_atTop (μ := (ν : Measure (D 1 ℝ))) (s := S)
    (fun n => (measurableSet_windowExceed (sub_nonneg.mpr (hdlt n).le)
      (sub_le_self 1 (hdpos n).le)).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hz : (ν : Measure (D 1 ℝ)) (⋂ n, S n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hν.2.1)
    intro f hall hf
    have hend := (isCadlag f).tendsto_nhdsLT_leftLim (1 : Set.Icc (0 : ℝ) 1)
    rw [hf.2.1] at hend
    have he := Metric.tendsto_nhdsWithin_nhds.mp hend ε hε
    obtain ⟨ρ, hρ, hρf⟩ := he
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
    have hn' : δ n < ρ :=
      (one_div_le_one_div_of_le (by positivity) (by linarith) : δ n ≤ 1 / ((n : ℝ) + 1)).trans_lt hn
    obtain ⟨t, ht, he⟩ := mem_iInter.mp hall n
    by_cases h : t = 1
    · rw [h, hf.2.2, abs_zero] at he
      exact hε.not_gt he
    · have hlt : t < (1 : Set.Icc (0 : ℝ) 1) := lt_of_le_of_ne t.2.2 h
      have hdist : dist t 1 < ρ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        change |(t : ℝ) - 1| < ρ
        rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)]
        change 1 - δ n ≤ (t : ℝ) at ht
        linarith
      have hs := hρf (show t ∈ Iio (1 : Set.Icc (0 : ℝ) 1) from hlt) hdist
      rw [Real.dist_eq, sub_zero] at hs
      exact he.not_gt hs
  rw [hz] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  exact ⟨δ n, ⟨hdpos n, hdlt n⟩, hn⟩

/-- On deterministic lattice sequences in the white window, the grouped endpoint
mass scaled by the two mesh widths tends to the product density. -/
theorem tendsto_grouped_endpoint_mass
    (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c u v : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hv1 : v ≤ 1)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (m h : ℕ → ℕ) (b j : ℕ → ℤ)
    (hm : ∀ᶠ n : ℕ in atTop, v * (n : ℝ) ≤ (m n : ℝ) ∧ m n ≤ n)
    (hj : ∀ᶠ n in atTop, |(j n : ℝ)| ≤ (n : ℝ) ^ (3 / 8 : ℝ) ∧
      h n = paperWhiteWindowLength (K n) u (j n))
    {x y : ℝ}
    (hx : Tendsto (fun n => ((h n : ℝ) - (m n : ℝ) * paperOffspringMean n (K n) .even) /
      paperBlackScale n (K n) (m n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => ((b n : ℝ) + m n) / paperWhiteScale n (K n) - c * u)
      atTop (𝓝 y)) :
    Tendsto (fun n => paperBlackScale n (K n) (m n) * paperWhiteScale n (K n) *
      ((paperPairSequenceLaw n (K n) : Measure (ℕ → ℕ × ℕ))
        {z | paperWalkCode (m n) z = ((h n : ℤ), b n)}).toReal)
      atTop (𝓝 (normalDensity 1 x * igDensity c u y)) := by
  let d n := paperBlackScale n (K n) (m n)
  let D n := paperWhiteScale n (K n)
  let X n := ((h n : ℝ) - (m n : ℝ) * paperOffspringMean n (K n) .even) / d n
  let Y n := ((b n : ℝ) + m n) / D n - c * u
  let B n := d n * (paperWalkSumLaw n (K n) .even (m n) {(h n : ℤ)}).toReal
  let W n := D n * (paperWalkSumLaw n (K n) .odd (h n) {b n + m n}).toReal
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hnR
  have hKtop : Tendsto K atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact (hsqrt.atTop_mul_pos hc hscale).congr' (by
      filter_upwards [hnR.eventually_gt_atTop 0] with n hn
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn).ne')
  have hK0 := finiteScale_ratio_zero hscale
  have hBerr : Tendsto (fun n => B n - normalDensity 1 (X n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [lemma3_9 K hK hKtop hK0 hv hv1 ε hε, hm] with n hn hm
    simpa only [Real.dist_eq, sub_zero, B, X, d, Int.cast_natCast] using
      hn (m n) hm.1 hm.2 (h n)
  have hWerr : Tendsto (fun n => W n - igDensity c u (Y n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(lemma3_10 K hK hc hu hscale).2 ε hε, hj] with n hn hj
    simpa only [Real.dist_eq, sub_zero, W, Y, D, paperIGDensity, Int.cast_add, Int.cast_natCast,
      ← hj.2] using hn (j n) hj.1 (b n + m n)
  have hnD : Continuous (normalDensity 1) := by unfold normalDensity; fun_prop
  have hB := hBerr.add (hnD.continuousAt.tendsto.comp hx)
  have hW := hWerr.add ((LevyLaw.continuous_density hc hu).continuousAt.tendsto.comp hy)
  simp only [zero_add, Function.comp_apply] at hB hW
  apply (hB.mul hW).congr fun n => ?_
  rw [grouped_endpoint_mass, ENNReal.toReal_mul]
  dsimp [B, W, d, D]
  ring

private theorem eventually_valid (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) :
    ∀ᶠ n in atTop, 0 < K n ∧ K n < n := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have := hK n hn
  omega

private theorem finiteScale_sub_ratio (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ}
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => ((n - K n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (finiteScale_ratio_zero hscale)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_valid K hK] with n hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.2)
  rw [Nat.cast_sub hn.2.le, sub_div, div_self hnR.ne']

private theorem blackScale_quarter (K m : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c u : ℝ}
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 u)) :
    Tendsto (fun n => paperBlackScale n (K n) (m n) / (n : ℝ) ^ (1 / 4 : ℝ))
      atTop (𝓝 (Real.sqrt (c * u))) := by
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hns := Real.tendsto_sqrt_atTop.comp hnR
  have hA : Tendsto (fun n => ((K n : ℝ) + 1) / Real.sqrt n) atTop (𝓝 c) := by
    simpa only [add_div, add_zero, Function.comp_apply] using hscale.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hns)
  have hn1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    rw [add_div, div_self hn.ne']
  let p n := (parameter (n - K n) (K n + 1) .even : ℝ)
  have hp : Tendsto p atTop (𝓝 0) := by
    have ha := (finiteScale_ratio_zero hscale).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR)
    have h := ha.div hn1 one_ne_zero
    simp only [add_zero, div_one] at h
    apply h.congr'
    filter_upwards [eventually_valid K hK] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.2)
    change ((K n : ℝ) / n + 1 / n) / (((n : ℝ) + 1) / n) = p n
    dsimp only [p]
    rw [blackParameter_eq hn.2.le, ← add_div, div_div_div_cancel_right₀ hp.ne']
  have hden : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n * (1 - p n) ^ 3) atTop (𝓝 1) := by
    simpa using hn1.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).pow 3)
  have h := ((hA.mul hm).div hden one_ne_zero).sqrt
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_valid K hK] with n hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.2)
  have hv := parameter_lt_one (Nat.sub_pos_of_lt hn.2) (Nat.succ_pos (K n)) .even
  change Real.sqrt _ = Real.sqrt
    (LongCycleFactorization.variance (parameter (n - K n) (K n + 1) .even) * m n) / _
  rw [show (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt n) by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hnR.le]
    norm_num,
    ← Real.sqrt_div' _ (Real.sqrt_nonneg _), variance_eq hv]
  congr 1
  change (((K n : ℝ) + 1) / Real.sqrt n * ((m n : ℝ) / n)) /
    (((n : ℝ) + 1) / n * (1 - p n) ^ 3) = p n / (1 - p n) ^ 3 * m n / Real.sqrt n
  have hp : (p n : ℝ) < 1 := by exact_mod_cast hv
  have hp' : 1 - p n ≠ 0 := (sub_pos.mpr hp).ne'
  rw [show p n = _ from blackParameter_eq hn.2.le] at hp' ⊢
  field_simp [hnR.ne', (Real.sqrt_pos.mpr hnR).ne', hp']

private theorem runningLength_ratio (K m : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c u : ℝ}
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (hm : ∀ᶠ n in atTop, |(m n : ℝ) - u * ((n - K n : ℕ) : ℝ)| ≤ 2) :
    Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 u) := by
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => ((m n : ℝ) - u * ((n - K n : ℕ) : ℝ)) / n)
      atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hnR)
    filter_upwards [hm, hnR.eventually_gt_atTop 0] with n hn hpos
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right hn hpos.le
  have h := he.add ((finiteScale_sub_ratio K hK hscale).const_mul u)
  simp only [mul_one, zero_add] at h
  apply h.congr fun n => ?_
  ring

private theorem whiteScale_top (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperWhiteScale n (K n)) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hc
  apply (hn.atTop_mul_pos one_pos (lemma3_10 K hK hc one_pos hs).1).congr'
  filter_upwards [hn.eventually_gt_atTop 0] with n hn
  exact mul_div_cancel₀ _ hn.ne'

private theorem tendsto_length_div_whiteScale (K m : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c u : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 u)) :
    Tendsto (fun n => (m n : ℝ) / paperWhiteScale n (K n)) atTop (𝓝 (c * u)) := by
  have h := (hm.div (lemma3_10 K hK hc one_pos hs).1 one_ne_zero).const_mul c
  rw [div_one] at h
  apply h.congr'
  filter_upwards [(whiteScale_top K hK hc hs).eventually_gt_atTop 0,
    eventually_valid K hK] with n hd hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.2)
  change c * ((m n : ℝ) / n / (paperWhiteScale n (K n) / (n / c))) = _
  field_simp [hd.ne', hnR.ne', hc.ne']

private theorem blackMean_small (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ}
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperOffspringMean n (K n) .even) atTop (𝓝 0) := by
  have hr := (finiteScale_ratio_zero hs).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have h := hr.div (finiteScale_sub_ratio K hK hs) one_ne_zero
  simp only [add_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_valid K hK] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.2)
  change ((K n : ℝ) / n + 1 / n) / ((n - K n : ℕ) / (n : ℝ)) =
    ((K n : ℝ) + 1) / ((n - K n : ℕ) : ℝ)
  rw [← add_div, div_div_div_cancel_right₀ hnR.ne']

private theorem center_difference (K m : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c u : ℝ}
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (hm : ∀ᶠ n in atTop, |(m n : ℝ) - u * ((n - K n : ℕ) : ℝ)| ≤ 2) :
    Tendsto (fun n => (m n : ℝ) * paperOffspringMean n (K n) .even - u * (K n : ℝ))
      atTop (𝓝 u) := by
  have ht := blackMean_small K hK hs
  have h : Tendsto (fun n => ((m n : ℝ) - u * ((n - K n : ℕ) : ℝ)) *
      paperOffspringMean n (K n) .even) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hu := ht.abs.const_mul 2
    simp only [abs_zero, mul_zero] at hu
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
    filter_upwards [hm] with n hn
    rw [Real.dist_eq, sub_zero, abs_mul]
    exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)
  have hu := h.add (tendsto_const_nhds (x := u))
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [eventually_valid K hK] with n hn
  have hN : (((n - K n : ℕ) : ℝ)) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn.2) : (0 : ℝ) < _).ne'
  change ((m n : ℝ) - u * ((n - K n : ℕ) : ℝ)) *
    (((K n : ℝ) + 1) / ((n - K n : ℕ) : ℝ)) + u =
      (m n : ℝ) * (((K n : ℝ) + 1) / ((n - K n : ℕ) : ℝ)) - u * (K n : ℝ)
  field_simp
  ring

private theorem floor_offset_bound (x a : ℝ) :
    |((⌊x + a⌋ - ⌊a⌋ : ℤ) : ℝ)| ≤ |x| + 1 := by
  rw [Int.cast_sub, abs_le]
  have h1 := Int.floor_le (x + a)
  have h2 := Int.lt_floor_add_one (x + a)
  have h3 := Int.floor_le a
  have h4 := Int.lt_floor_add_one a
  constructor <;> linarith [le_abs_self x, neg_le_abs x]

/-- The normalized pair endpoint has an independent Gaussian and inverse-Gaussian
limit for any bounded rounding of a fixed fraction of the walk. -/
theorem tendsto_grouped_block_law
    (K m : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c) {u : ℝ≥0} (hu : 0 < u) (hu1 : u ≤ 1)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (hm : ∀ᶠ n in atTop, |(m n : ℝ) - (u : ℝ) * ((n - K n : ℕ) : ℝ)| ≤ 2 ∧ m n ≤ n) :
    Tendsto (fun n => (paperPairSequenceLaw n (K n)).map (fun x =>
      (((paperWalkCode (m n) x).1 - (u : ℝ) * (K n : ℝ)) /
        paperBlackScale n (K n) (m n),
        (paperWalkCode (m n) x).2 / paperWhiteScale n (K n))))
      atTop (𝓝 (ProbabilityMeasure.prod ⟨gaussianReal 0 1, inferInstance⟩
        (LevyLaw.marginal c hc u))) := by
  let db n := paperBlackScale n (K n) (m n)
  let dw n := paperWhiteScale n (K n)
  let a n := (u : ℝ) * (K n : ℝ)
  let d n := max 1 (db n)
  let e n := max 1 (dw n)
  let P n := (paperPairSequenceLaw n (K n)).map (paperWalkCode (m n))
  let Q := ProbabilityMeasure.prod ⟨gaussianReal 0 1, inferInstance⟩
    (LevyLaw.marginal c hc u)
  have hUr : 0 < (u : ℝ) := NNReal.coe_pos.mpr hu
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hml := runningLength_ratio K m hK hs (hm.mono fun _ h => h.1)
  have hdq := blackScale_quarter K m hK hs hml
  have hquarter : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hnR
  have hdb : Tendsto db atTop atTop := by
    apply (hquarter.atTop_mul_pos (Real.sqrt_pos.mpr (mul_pos hc hUr)) hdq).congr'
    filter_upwards [hquarter.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  have hdw := whiteScale_top K hK hc hs
  have hde : ∀ᶠ n in atTop, d n = db n ∧ e n = dw n := by
    filter_upwards [hdb.eventually_ge_atTop 1, hdw.eventually_ge_atTop 1] with n hd he
    exact ⟨max_eq_right hd, max_eq_right he⟩
  have hdt : Tendsto d atTop atTop := hdb.congr' (hde.mono fun _ h => h.1.symm)
  have het : Tendsto e atTop atTop := hdw.congr' (hde.mono fun _ h => h.2.symm)
  have hd n : 0 < d n := zero_lt_one.trans_le (le_max_left _ _)
  have he n : 0 < e n := zero_lt_one.trans_le (le_max_left _ _)
  have hdensity : (Q : Measure (ℝ × ℝ)) =
      volume.withDensity (fun x => ENNReal.ofReal (normalDensity 1 x.1 * igDensity c u x.2)) := by
    change (gaussianReal 0 1).prod (LevyLaw.marginal c hc u : Measure ℝ) = _
    rw [LevyLaw.marginal_density hc hu]
    have hm : Measurable (fun x => ENNReal.ofReal (igDensity c u x)) :=
      ENNReal.measurable_ofReal.comp (LevyLaw.measurable_density c u)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      prod_withDensity (measurable_gaussianPDF 0 1) hm]
    congr 1
    ext x
    rw [gaussianPDF, gaussianPDFReal_def,
      ENNReal.ofReal_mul (show 0 ≤ normalDensity 1 x.1 by unfold normalDensity; positivity)]
    simp [normalDensity, div_eq_mul_inv, mul_comm]
  have h := tendsto_latticeLaw P d e a (fun _ => 0) hd he hdt het Q _ hdensity ?_
  · apply h.congr'
    filter_upwards [hde] with n hn
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (latticePoint (d n) (e n) (a n) 0)
      (Measure.map (paperWalkCode (m n))
        (paperPairSequenceLaw n (K n) : Measure (ℕ → ℕ × ℕ))) =
        Measure.map _ (paperPairSequenceLaw n (K n) : Measure (ℕ → ℕ × ℕ))
    rw [Measure.map_map (measurable_of_countable _) (by unfold paperWalkCode rawEndpoint; fun_prop)]
    simp only [Function.comp_def, latticePoint, hn.1, hn.2, sub_zero, a, db, dw]
  intro x
  let H n : ℤ := ⌊x.1 * d n + a n⌋
  let j n : ℤ := H n - ⌊a n⌋
  let B n : ℤ := ⌊x.2 * e n⌋
  have hmesht := tendsto_latticePoint_latticeIndex d e a (fun _ => 0) hd he hdt het x
  let r (n : ℕ) := (n : ℝ) ^ (3 / 8 : ℝ)
  have hrt : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hnR
  have hqr : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) / r n) atTop (𝓝 0) := by
    apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hnR).congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    change (n : ℝ) ^ (-(1 / 8) : ℝ) = _
    rw [show (-(1 / 8) : ℝ) = 1 / 4 - 3 / 8 by norm_num, Real.rpow_sub hn]
  have hdr : Tendsto (fun n => d n / r n) atTop (𝓝 0) := by
    have hh := hdq.mul hqr
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hde, hquarter.eventually_gt_atTop 0] with n hn hp
    change db n / (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) / r n) = _
    rw [hn.1]
    field_simp [hp.ne']
  have hj : ∀ᶠ n in atTop, |(j n : ℝ)| ≤ r n := by
    have ht := (hdr.const_mul |x.1|).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hrt)
    simp only [mul_zero, add_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), hrt.eventually_gt_atTop 0]
      with n hn hr
    apply (floor_offset_bound (x.1 * d n) (a n)).trans
    rw [abs_mul, abs_of_pos (hd n)]
    have h := (add_div (|x.1| * d n) 1 (r n)).trans
      (congrArg (· + 1 / r n) (mul_div_assoc |x.1| (d n) (r n)))
    have hb : (|x.1| * d n + 1) / r n < (1 : ℝ) := h.symm ▸ hn
    have hb' := (div_lt_iff₀ hr).mp hb
    rw [one_mul] at hb'
    exact hb'.le
  have hH : ∀ᶠ n in atTop, 0 ≤ H n := by
    have hrs : Tendsto (fun n => r n / Real.sqrt n) atTop (𝓝 0) := by
      apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hnR).congr'
      filter_upwards [hnR.eventually_gt_atTop 0] with n hn
      change (n : ℝ) ^ (-(1 / 8) : ℝ) = _
      rw [show (-(1 / 8) : ℝ) = 3 / 8 - 1 / 2 by norm_num, Real.rpow_sub hn, Real.sqrt_eq_rpow]
    have hst : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp hnR
    have ht := (hs.const_mul (u : ℝ)).sub
      (hrs.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hst))
    simp only [add_zero, sub_zero] at ht
    filter_upwards [hj, ht.eventually (lt_mem_nhds (mul_pos hUr hc)),
      hst.eventually_gt_atTop 0] with n hj hn hp
    have hh := (abs_le.mp hj).1
    rw [show (j n : ℝ) = (H n : ℝ) - (⌊a n⌋ : ℤ) by exact Int.cast_sub ..] at hh
    have hf := Int.lt_floor_add_one (a n)
    have hpos : 0 < (a n - (r n + 1)) / Real.sqrt n := by
      rw [sub_div, add_div, mul_div_assoc]
      exact hn
    have := (div_pos_iff_of_pos_right hp).mp hpos
    exact_mod_cast (show 0 ≤ (H n : ℝ) by linarith)
  have hcast : ∀ᶠ n in atTop, ((H n).toNat : ℤ) = H n :=
    hH.mono fun _ h => Int.toNat_of_nonneg h
  have hx : Tendsto (fun n => (((H n).toNat : ℝ) -
      (m n : ℝ) * paperOffspringMean n (K n) .even) / db n) atTop (𝓝 x.1) := by
    have ht := (center_difference K m hK hs (hm.mono fun _ h => h.1)).div_atTop hdb
    have h := (continuous_fst.tendsto x |>.comp hmesht).sub ht
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hde, hcast] with n hn hcst
    change ((H n : ℝ) - a n) / d n -
        ((m n : ℝ) * paperOffspringMean n (K n) .even - a n) / db n = _
    have hcst' : ((H n).toNat : ℝ) = (H n : ℝ) := by exact_mod_cast hcst
    rw [hn.1, hcst', ← sub_div]
    ring_nf
  have hy : Tendsto (fun n => ((B n : ℝ) + m n) / dw n - c * u) atTop (𝓝 x.2) := by
    have h := ((continuous_snd.tendsto x |>.comp hmesht).add
      (tendsto_length_div_whiteScale K m hK hc hs hml)).sub (tendsto_const_nhds (x := c * u))
    rw [add_sub_cancel_right] at h
    apply h.congr'
    filter_upwards [hde] with n hn
    simp only [Function.comp_apply, latticePoint, latticeIndex, add_zero]
    change ((B n : ℝ) - 0) / e n + (m n : ℝ) / dw n - c * u = _
    rw [hn.2, sub_zero, ← add_div]
  have hv : 0 < (u : ℝ) / 2 := by positivity
  have hlen : ∀ᶠ n : ℕ in atTop, ((u : ℝ) / 2) * (n : ℝ) ≤ (m n : ℝ) ∧ m n ≤ n := by
    filter_upwards [hm, hml.eventually (lt_mem_nhds (half_lt_self hUr)),
      hnR.eventually_gt_atTop 0] with n hn hl hp
    exact ⟨((lt_div_iff₀ hp).mp hl).le, hn.2⟩
  have hmass := tendsto_grouped_endpoint_mass K hK hc hUr hv
    ((half_lt_self hUr).le.trans (by exact_mod_cast hu1)) hs m
    (fun n => (H n).toNat) B j hlen ?_ hx hy
  · apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmass).congr'
    filter_upwards [hcast, hde] with n hH hh
    have hmeas : Measurable (paperWalkCode (m n)) := by unfold paperWalkCode rawEndpoint; fun_prop
    change ENNReal.ofReal (db n * dw n * _) = _
    rw [ENNReal.ofReal_mul (by rw [← hh.1, ← hh.2]; positivity),
      ENNReal.ofReal_toReal (measure_ne_top _ _), hh.1, hh.2]
    -- Express the atom of the pushforward as the walk's endpoint event.
    rw [show (P n : Measure (ℤ × ℤ)) = Measure.map (paperWalkCode (m n))
        (paperPairSequenceLaw n (K n) : Measure (ℕ → ℕ × ℕ)) from rfl,
      Measure.map_apply hmeas (measurableSet_singleton _), hH]
    simp only [latticeIndex, H, B, add_zero, preimage, mem_singleton_iff, hh.1, hh.2]
  · filter_upwards [hj] with n hn
    exact ⟨hn, by simp only [paperWhiteWindowLength, j, a, add_sub_cancel]⟩

private theorem tendsto_blackScale_block_ratio
    (K m : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c u : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 u)) :
    Tendsto (fun n => paperBlackScale n (K n) (m n) / paperBlackScale n (K n) n)
      atTop (𝓝 (Real.sqrt u)) := by
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnn : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    exact (div_self hn.ne').symm
  have h := (blackScale_quarter K m hK hs hm).div
    (blackScale_quarter K id hK hs hnn) (Real.sqrt_pos.mpr (mul_pos hc one_pos)).ne'
  rw [mul_one, Real.sqrt_mul hc.le, mul_comm, mul_div_cancel_right₀ _
    (Real.sqrt_pos.mpr hc).ne'] at h
  apply h.congr'
  filter_upwards [hnR.eventually_gt_atTop 0] with n hn
  change (paperBlackScale n (K n) (m n) / (n : ℝ) ^ (1 / 4 : ℝ)) /
    (paperBlackScale n (K n) n / (n : ℝ) ^ (1 / 4 : ℝ)) = _
  rw [div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hn _).ne']

private theorem tendsto_grouped_block_law_common_scale
    (K m : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c) {u : ℝ≥0} (hu : 0 < u) (hu1 : u ≤ 1)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (hm : ∀ᶠ n in atTop, |(m n : ℝ) - (u : ℝ) * ((n - K n : ℕ) : ℝ)| ≤ 2 ∧ m n ≤ n) :
    Tendsto (fun n => (paperPairSequenceLaw n (K n)).map (fun x =>
      (((paperWalkCode (m n) x).1 - (u : ℝ) * (K n : ℝ)) /
        paperBlackScale n (K n) n,
        (paperWalkCode (m n) x).2 / paperWhiteScale n (K n))))
      atTop (𝓝 (ProbabilityMeasure.prod ⟨gaussianReal 0 u, inferInstance⟩
        (LevyLaw.marginal c hc u))) := by
  let F (z : (ℝ × ℝ) × ℝ) := (z.2 * z.1.1, z.1.2)
  have hF : Continuous F := by unfold F; fun_prop
  have hl := runningLength_ratio K m hK hs (hm.mono fun _ h => h.1)
  have hratio := tendsto_blackScale_block_ratio K m hK hc hs hl
  have h := JointBridgeLimitAux.tendsto_map_with_parameter
    (tendsto_grouped_block_law K m hK hc hu hu1 hs hm) hratio hF
  have hlim :
      (ProbabilityMeasure.prod ⟨gaussianReal 0 1, inferInstance⟩ (LevyLaw.marginal c hc u)).map
        (fun z => F (z, Real.sqrt u)) =
        ProbabilityMeasure.prod ⟨gaussianReal 0 u, inferInstance⟩ (LevyLaw.marginal c hc u) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((gaussianReal 0 1).prod (LevyLaw.marginal c hc u : Measure ℝ)).map
      (Prod.map (fun x => Real.sqrt u * x) id) =
      (gaussianReal 0 u).prod (LevyLaw.marginal c hc u : Measure ℝ)
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
      gaussianReal_map_const_mul]
    simp [Real.sq_sqrt u.coe_nonneg]
  rw [hlim] at h
  have hpos : ∀ᶠ n in atTop, 0 < paperBlackScale n (K n) (m n) := by
    have hh := blackScale_quarter K m hK hs hl
    have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hh.eventually (lt_mem_nhds (Real.sqrt_pos.mpr (mul_pos hc
      (NNReal.coe_pos.mpr hu)))), hq.eventually_gt_atTop 0] with n hn hq
    exact (div_pos_iff_of_pos_right hq).mp hn
  apply h.congr'
  filter_upwards [hpos] with n hd
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (by unfold F; fun_prop)
    (by unfold paperWalkCode rawEndpoint; fun_prop)]
  congr 1
  funext x
  dsimp only [Function.comp_apply, F]
  congr 1
  rw [div_mul_div_comm, mul_comm (paperBlackScale n (K n) (m n)), mul_div_mul_right _ _ hd.ne']

private theorem partial_code_add (m k : ℕ) (x : ℕ → ℕ × ℕ) :
    paperWalkCode (m + k) x = paperWalkCode m x + paperWalkCode k (fun j => x (m + j)) := by
  simp only [paperWalkCode, rawEndpoint, Prod.mk_add_mk, Prod.mk.injEq]
  exact ⟨by rw [Finset.sum_range_add, Nat.cast_add], Finset.sum_range_add _ _ _⟩

/-- On a strictly increasing time grid with gaps below one, the increment
vector of the rescaled unconditioned walk converges to the product increment law. -/
theorem tendsto_walk_grid_increments
    (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    {T : ℝ≥0} {l : ℕ} (t : Fin (l + 1) → Icc (0 : ℝ) (T : ℝ))
    (ht : StrictMono t) (hgap : ∀ i : Fin l, (t i.succ : ℝ) - t i.castSucc < 1) :
    let u (i : Fin l) := Real.toNNReal ((t i.succ : ℝ) - t i.castSucc)
    Tendsto (fun n => (paperFiniteHorizonWalkLaw n (K n) T).map (fun p (i : Fin l) =>
      p (t i.succ) - p (t i.castSucc))) atTop
      (𝓝 (ProbabilityMeasure.pi fun i => ProbabilityMeasure.prod
        ⟨gaussianReal 0 (u i), inferInstance⟩ (LevyLaw.marginal c hc (u i)))) := by
  let u (i : Fin l) := Real.toNNReal ((t i.succ : ℝ) - t i.castSucc)
  let N (n : ℕ) := n - K n
  let A (n : ℕ) (i : Fin (l + 1)) := ⌊(N n : ℝ) * (t i : ℝ)⌋₊
  let a (n : ℕ) (i : Fin l) := A n i.castSucc
  let m n (i : Fin l) := A n i.succ - a n i
  have hmA n : Monotone (A n) := fun i j hij =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left (ht.monotone hij) (Nat.cast_nonneg _))
  have hmplus n i : a n i + m n i = A n i.succ :=
    Nat.add_sub_of_le (hmA n (Fin.castSucc_le_succ (i := i)))
  have hdisj n (i j : Fin l) (hij : i < j) : a n i + m n i ≤ a n j := by
    rw [hmplus]
    exact hmA n (Fin.succ_le_castSucc_iff.mpr hij)
  have hu i : 0 < ((u i : ℝ≥0) : ℝ) := Real.toNNReal_pos.mpr (sub_pos.mpr (ht i.castSucc_lt_succ))
  have huEq i : (u i : ℝ) = (t i.succ : ℝ) - t i.castSucc :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (ht.monotone i.castSucc_le_succ))
  have hround n (i : Fin l) : |(m n i : ℝ) - (u i : ℝ) * (N n : ℝ)| ≤ 2 := by
    rw [huEq, show (m n i : ℝ) = (A n i.succ : ℝ) - A n i.castSucc from
      Nat.cast_sub (hmA n i.castSucc_le_succ), abs_le]
    have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (N n)) (t i.succ).2.1)
    have h2 := Nat.sub_one_lt_floor ((N n : ℝ) * (t i.succ : ℝ))
    have h3 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (N n)) (t i.castSucc).2.1)
    have h4 := Nat.sub_one_lt_floor ((N n : ℝ) * (t i.castSucc : ℝ))
    dsimp only [A]
    constructor <;> linarith
  have hml i := runningLength_ratio K (fun n => m n i) hK hs (Eventually.of_forall fun n => hround n i)
  have hm i : ∀ᶠ n : ℕ in atTop, |(m n i : ℝ) - (u i : ℝ) * (N n : ℝ)| ≤ 2 ∧ m n i ≤ n := by
    filter_upwards [(hml i).eventually (gt_mem_nhds (by rw [huEq]; exact hgap i)),
      eventually_valid K hK] with n h hn
    have hr : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.2)
    exact ⟨hround n i, by exact_mod_cast (div_lt_one hr).mp h |>.le⟩
  let R n (i : Fin l) := (paperPairSequenceLaw n (K n)).map (fun x =>
    (((paperWalkCode (m n i) x).1 - (u i : ℝ) * (K n : ℝ)) /
      paperBlackScale n (K n) n,
      (paperWalkCode (m n i) x).2 / paperWhiteScale n (K n)))
  have hR (i : Fin l) := tendsto_grouped_block_law_common_scale K (fun n => m n i) hK hc
    (NNReal.coe_pos.mp (hu i)) (by exact_mod_cast (show (u i : ℝ) ≤ 1 by rw [huEq]; exact (hgap i).le))
    hs (hm i)
  have h := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hR)
  apply h.congr fun n => ?_
  let f (i : Fin l) (z : ℤ × ℤ) := (((z.1 : ℝ) - (u i : ℝ) * (K n : ℝ)) /
    paperBlackScale n (K n) n, (z.2 : ℝ) / paperWhiteScale n (K n))
  have hf (i : Fin l) : Measurable (f i) := measurable_of_countable _
  let Y := fun (x : ℕ → ℕ × ℕ) (i : Fin l) => paperWalkCode (m n i) (fun j => x (a n i + j))
  have hY : Measurable Y := by unfold Y paperWalkCode rawEndpoint; fun_prop
  have hPre := congrArg ProbabilityMeasure.toMeasure (map_grouped_blocks n (K n)
    (a n) (m n) (hdisj n))
  have hP : Measure.map Y (paperPairSequenceLaw n (K n) : Measure (ℕ → ℕ × ℕ)) =
      Measure.pi (fun i => ((paperPairSequenceLaw n (K n)).map (paperWalkCode (m n i)) :
        Measure (ℤ × ℤ))) := hPre
  have hmap : Measurable (fun (z : Fin l → ℤ × ℤ) i => f i (z i)) :=
    Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.pi (fun i => (R n i : Measure (ℝ × ℝ))) = _
  have hRmap (i : Fin l) : (R n i : Measure (ℝ × ℝ)) =
      Measure.map (f i) ((paperPairSequenceLaw n (K n)).map (paperWalkCode (m n i)) : Measure _) := by
    exact (Measure.map_map (hf i) (by unfold paperWalkCode rawEndpoint; fun_prop)).symm
  simp_rw [hRmap]
  rw [← Measure.pi_map_pi (fun i => (hf i).aemeasurable), ← hP,
    Measure.map_map hmap hY]
  have hinc : Measurable (fun (p : D (T : ℝ) (ℝ × ℝ)) (i : Fin l) =>
      p (t i.succ) - p (t i.castSucc)) :=
    Measurable.of_eval fun i => (measurable_eval (t i.succ)).sub (measurable_eval (t i.castSucc))
  rw [ProbabilityMeasure.toMeasure_map, paperFiniteHorizonWalkLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hinc ?_]
  · congr 1
    funext x i
    have hcode := partial_code_add (a n i) (m n i) x
    rw [hmplus] at hcode
    simp only [paperWalkCode, rawEndpoint, Prod.mk_add_mk, Prod.mk.injEq] at hcode
    simp only [Y, f, Function.comp_apply, pairedPath_apply, Prod.mk_sub_mk,
      realStepPath_apply, ofContinuous, coe_mk, ContinuousMap.coe_mk,
      BGW.Probability.RealWalk.partialSum, paperWalkCode, rawEndpoint, Int.cast_natCast,
      Int.cast_sum, Int.cast_sub, Int.cast_one, huEq]
    obtain ⟨hleft, hright⟩ := hcode
    change _ = (_ - _ - (_ - _), _ - _)
    have hleft' := congrArg (fun x : ℤ => (x : ℝ)) hleft
    have hright' := congrArg (fun x : ℤ => (x : ℝ)) hright
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_sum, Int.cast_sub, Int.cast_one,
      Nat.cast_sum] at hleft' hright'
    change _ = (∑ j ∈ Finset.range (a n i), ((x j).1 : ℝ)) + _ at hleft'
    dsimp only [A, a] at hleft' hright'
    simp only [Nat.cast_sum]
    rw [hleft', hright']
    congr 1 <;> ring
  · apply JointBridgeLimitPrefixAux.measurable_D_of_eval T.coe_nonneg
    intro s
    simp only [pairedPath_apply, realStepPath_apply, coe_mk,
      BGW.Probability.RealWalk.partialSum]
    fun_prop

private theorem sum_grid_increments {E : Type*} [AddCommGroup E] {l : ℕ}
    (x : Fin (l + 1) → E) (i : Fin (l + 1)) :
    (∑ j : Fin i.val, (x (Fin.castLE (show i.val ≤ l by omega) j).succ -
      x (Fin.castLE (show i.val ≤ l by omega) j).castSucc)) = x i - x 0 := by
  have h := Finset.sum_range_sub (fun n : ℕ => if hn : n < l + 1 then x ⟨n, hn⟩ else 0) i.val
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [dite_eq_left i.isLt, dite_eq_left (Nat.zero_lt_succ _)] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  rw [dite_eq_left (show j.val + 1 < l + 1 by have := j.isLt; omega),
    dite_eq_left (show j.val < l + 1 by have := j.isLt; omega)]
  rfl

/-- All finite-dimensional marginals of the unconditioned walk converge
to those of the independent Brownian and inverse-Gaussian processes. -/
theorem tendsto_walk_finite_eval
    (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    {μ : ProbabilityMeasure DLoc} (hμ : IsIGLevyLaw c μ) (T : ℝ≥0)
    (s : Finset (Icc (0 : ℝ) (T : ℝ))) :
    let Q := (((wienerD 1 T).prod (μ.map (DLoc.restrict T))).map
      (fun p => pairedPath p.1 p.2))
    Tendsto (fun n => (paperFiniteHorizonWalkLaw n (K n) T).map (fun p (r : s) => p r))
      atTop (𝓝 (Q.map (fun p (r : s) => p r))) := by
  classical
  intro Q
  obtain ⟨l, t, ht, hz, hgap, hsub⟩ := exists_refining_grid s
  have hh (r : s) : ∃ i : Fin (l + 1), t i = r := hsub r.property
  choose i hi using hh
  let F (z : Fin l → ℝ × ℝ) (r : s) :=
    ∑ j : Fin (i r).val, z (Fin.castLE (show (i r).val ≤ l by omega) j)
  let V (p : D (T : ℝ) (ℝ × ℝ)) (j : Fin l) := p (t j.succ) - p (t j.castSucc)
  have hF : Continuous F := by unfold F; fun_prop
  have hV : Measurable V := Measurable.of_eval fun j =>
    (measurable_eval (t j.succ)).sub (measurable_eval (t j.castSucc))
  have heq (P : ProbabilityMeasure (D (T : ℝ) (ℝ × ℝ)))
      (h0 : ∀ᵐ p : D (T : ℝ) (ℝ × ℝ) ∂(P : Measure (D (T : ℝ) (ℝ × ℝ))),
        p ⟨0, le_rfl, T.coe_nonneg⟩ = 0) :
      (P.map V).map F = P.map (fun p (r : s) => p r) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map F (Measure.map V (P : Measure _)) = _
    rw [Measure.map_map hF.measurable hV]
    apply Measure.map_congr
    filter_upwards [h0] with p hp
    funext r
    change ∑ j : Fin (i r).val, (p (t (Fin.castLE _ j).succ) -
      p (t (Fin.castLE _ j).castSucc)) = p r
    rw [sum_grid_increments (fun j => p (t j)), hi, hz, hp, sub_zero]
  have h := tendsto_walk_grid_increments K hK hc hs t ht hgap
  dsimp only at h
  have hl := map_paired_limit_increments hμ t ht.monotone
  dsimp only at hl
  change Q.map V = _ at hl
  rw [← hl] at h
  have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hF
  rw [heq Q (paired_limit_start hμ T)] at hr
  exact hr.congr (fun n => heq _ (paperWalk_start n (K n) T))

private theorem offspring_lintegral {n k : ℕ} (hk : k < n) (r : VertexType) :
    ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂(paperOffspring n k r).toMeasure =
      ENNReal.ofReal (paperOffspringMean n k r) := by
  let p := parameter (n - k) (k + 1) r
  have hp := parameter_lt_one (Nat.sub_pos_of_lt hk) (Nat.succ_pos k) r
  have him : Integrable (fun j : ℕ => (j : ℝ)) (rowPMF p).toMeasure := by
    simpa only [pow_one] using row_pow_integrable p hp 1
  have hmean := rows_mean (Nat.sub_pos_of_lt hk) (Nat.succ_pos k)
  have heq : ∫ j : ℕ, (j : ℝ) ∂(rowPMF p).toMeasure = paperOffspringMean n k r := by
    rw [PMF.integral_eq_tsum _ _ him]
    simp only [smul_eq_mul]
    have he (j : ℕ) : (rowPMF p j).toReal = (row p j : ℝ) := by
      rw [rowPMF_apply _ hp, ENNReal.coe_toReal]
    simp_rw [he]
    simp_rw [mul_comm]
    cases r
    · simpa only [rows, p, paperOffspringMean, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using hmean.1
    · simpa only [rows, p, paperOffspringMean, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using hmean.2
  change _ = ENNReal.ofReal (paperOffspringMean n k r)
  rw [← heq, ofReal_integral_eq_lintegral_ofReal him (Eventually.of_forall fun _ => by positivity)]
  simp only [ENNReal.ofReal_natCast]
  rfl

private theorem lintegral_natIid_coord (ν : PMF ℕ) (i : ℕ) :
    (∫⁻ x : ℕ → ℕ, (x i : ℝ≥0∞) ∂(natIidLaw ν : Measure (ℕ → ℕ))) =
      ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂ν.toMeasure := by
  rw [← lintegral_map (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞)))
    (measurable_pi_apply i)]
  change ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂(Measure.infinitePi (fun _ : ℕ => ν.toMeasure)).map
    (fun x => x i) = _
  rw [Measure.infinitePi_map_eval]

private theorem pairRow_lintegral_snd {n k : ℕ} (hk : k < n) :
    (∫⁻ x, ((x 0).2 : ℝ≥0∞) ∂(paperPairSequenceLaw n k : Measure (ℕ → ℕ × ℕ))) = 1 := by
  let U := natIidLaw (paperOffspring n k .even)
  let V := natIidLaw (paperOffspring n k .odd)
  rw [pairSequence_eq_groupRows]
  change ∫⁻ x, ((x 0).2 : ℝ≥0∞) ∂Measure.map groupRows ((U : Measure (ℕ → ℕ)).prod V) = _
  have hev : Measurable (fun x : ℕ → ℕ × ℕ => ((x 0).2 : ℝ≥0∞)) :=
    (measurable_of_countable (fun p : ℕ × ℕ => (p.2 : ℝ≥0∞))).comp (measurable_pi_apply _)
  rw [lintegral_map hev measurable_groupRows]
  have hevg : Measurable (fun a : (ℕ → ℕ) × (ℕ → ℕ) =>
    ((groupRows a 0).2 : ℝ≥0∞)) := hev.comp measurable_groupRows
  rw [lintegral_prod _ hevg.aemeasurable]
  have hinner (x : ℕ → ℕ) :
      (∫⁻ y, ((groupRows (x, y) 0).2 : ℝ≥0∞) ∂(V : Measure (ℕ → ℕ))) =
        (x 0 : ℝ≥0∞) * ENNReal.ofReal (paperOffspringMean n k .odd) := by
    simp only [groupRows, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_sum]
    have hm (j : ℕ) : Measurable (fun y : ℕ → ℕ => (y j : ℝ≥0∞)) :=
      (measurable_of_countable (fun z : ℕ => (z : ℝ≥0∞))).comp (measurable_pi_apply j)
    rw [lintegral_finsetSum _ (fun j _ => hm j)]
    simp_rw [V, lintegral_natIid_coord, offspring_lintegral hk .odd]
    simp [nsmul_eq_mul]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_natIid_coord, offspring_lintegral hk .even,
    ← ENNReal.ofReal_mul (by unfold paperOffspringMean; positivity)]
  have hn : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  change ENNReal.ofReal (((k : ℝ) + 1) / ((n - k : ℕ) : ℝ) *
    (((n - k : ℕ) : ℝ) / ((k : ℝ) + 1))) = 1
  rw [show ((k : ℝ) + 1) / ((n - k : ℕ) : ℝ) *
    (((n - k : ℕ) : ℝ) / ((k : ℝ) + 1)) = 1 by field_simp, ENNReal.ofReal_one]

private theorem pairRow_residualMoment {n k : ℕ} (hk : k < n) {D : ℝ} (hD : 0 < D) :
    let ν := (paperPairSequenceLaw n k).map (fun x => ((x 0).2 - (1 : ℝ)) / D)
    Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) ∧
      (∫ x, |x| ∂(ν : Measure ℝ)) ≤ 2 / D := by
  let g (x : ℕ → ℕ × ℕ) := ((x 0).2 - (1 : ℝ)) / D
  let P := paperPairSequenceLaw n k
  let ν := P.map g
  have hg : Measurable g := (measurable_of_countable
    (fun p : ℕ × ℕ => ((p.2 : ℝ) - 1) / D)).comp (measurable_pi_apply _)
  have hpos : ∀ x : ℕ → ℕ × ℕ, 0 ≤ ((x 0).2 : ℝ) := fun _ => Nat.cast_nonneg _
  have hfi : Integrable (fun x : ℕ → ℕ × ℕ => ((x 0).2 : ℝ)) (P : Measure _) := by
    refine ⟨((measurable_of_countable (fun p : ℕ × ℕ => (p.2 : ℝ))).comp
      (measurable_pi_apply _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hpos)]
    simp only [ENNReal.ofReal_natCast, P, pairRow_lintegral_snd hk, ENNReal.one_lt_top]
  have hmean : ∫ x : ℕ → ℕ × ℕ, ((x 0).2 : ℝ) ∂(P : Measure _) = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hpos)
    simp only [ENNReal.ofReal_natCast, P, pairRow_lintegral_snd hk] at h
    exact (ENNReal.ofReal_eq_one.mp h)
  have hi := ((hfi.sub (integrable_const (1 : ℝ))).div_const D).abs
  have hI : Integrable (fun x : ℝ => |x|) (ν : Measure ℝ) :=
    (integrable_map_measure (by fun_prop) hg.aemeasurable).mpr hi
  refine ⟨hI, ?_⟩
  change (∫ x, |x| ∂Measure.map g (P : Measure _)) ≤ _
  rw [integral_map hg.aemeasurable (by fun_prop)]
  have hb (x : ℕ → ℕ × ℕ) : |g x| ≤ (((x 0).2 : ℝ) + 1) / D := by
    dsimp only [g]
    rw [abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right (by rw [abs_le]; constructor <;> linarith [hpos x]) hD.le
  refine (integral_mono hi ((hfi.add (integrable_const (1 : ℝ))).div_const D) hb).trans_eq ?_
  rw [integral_div]
  change (∫ x : ℕ → ℕ × ℕ, ((x 0).2 : ℝ) + 1 ∂(P : Measure _)) / D = _
  rw [integral_add hfi (integrable_const _), hmean]
  simp
  norm_num

private theorem residual_is_stepPathLaw (n k : ℕ) (T : ℝ≥0) :
    let ν := (paperPairSequenceLaw n k).map
      (fun x => ((x 0).2 - (1 : ℝ)) / paperWhiteScale n k)
    (paperFiniteHorizonWalkLaw n k T).map pairSnd =
      BGW.StableTrees.stepPathLaw ν T (fun _ => 1) (n - k) := by
  let P := paperPairSequenceLaw n k
  let g (p : ℕ × ℕ) : ℝ := ((p.2 : ℝ) - 1) / paperWhiteScale n k
  let G (x : ℕ → ℕ × ℕ) (i : ℕ) := g (x i)
  let ν := P.map (fun x => G x 0)
  have hg := measurable_of_countable g
  have hG : Measurable G := Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)
  obtain ⟨Q, _, hQ⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi
    (fun _ => paperOffspring n k .even) (fun _ => paperOffspring n k .odd) n
  have hP : (P : Measure (ℕ → ℕ × ℕ)) = Measure.infinitePi fun _ : ℕ => (Q : Measure _) := hQ
  have hν : (ν : Measure ℝ) = (Q : Measure (ℕ × ℕ)).map g := by
    change (P : Measure (ℕ → ℕ × ℕ)).map (g ∘ fun x => x 0) = _
    rw [← Measure.map_map hg (measurable_pi_apply _), hP, Measure.infinitePi_map_eval]
  have hmap : (P : Measure (ℕ → ℕ × ℕ)).map G =
      (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) := by
    rw [hP, BGW.Probability.RealWalk.coe_iidLaw, hν]
    exact Measure.infinitePi_map_pi _ (fun _ => hg)
  apply ProbabilityMeasure.toMeasure_injective
  change ((paperFiniteHorizonWalkLaw n k T : Measure _).map pairSnd) =
    (BGW.StableTrees.stepPathLaw ν T (fun _ => 1) (n - k) : Measure (D (T : ℝ) ℝ))
  rw [BGW.StableTrees.coe_stepPathLaw, ← hmap, Measure.map_map (measurable_realStepPath ..) hG]
  have hm : Measurable (pairSnd (T := (T : ℝ))) := D.measurable_postcomp _
  rw [paperFiniteHorizonWalkLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map hm ?_]
  · congr 1
    funext x
    apply BGW.Skorokhod.ext
    intro t
    simp only [Function.comp_apply, pairSnd_pairedPath, realStepPath_apply,
      BGW.Probability.RealWalk.partialSum, G, g, div_one, Finset.sum_div]
  · apply JointBridgeLimitPrefixAux.measurable_D_of_eval T.coe_nonneg
    intro t
    simp only [pairedPath_apply, realStepPath_apply, coe_mk,
      BGW.Probability.RealWalk.partialSum]
    fun_prop

/-- On every finite positive horizon the residual path laws form a tight family.
The first moment of a grouped white count is one, so the absolute increment
of the signed walk has mean at most two before spatial normalization. -/
theorem isTight_residualWalk (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    {T : ℝ≥0} (hT : 0 < T) :
    IsTightMeasureSet (range fun n =>
      ((paperFiniteHorizonWalkLaw n (K n) T).map pairSnd : Measure (D (T : ℝ) ℝ))) := by
  let N (n : ℕ) := n - K n
  let Dn n := paperWhiteScale n (K n)
  let ρ n := (paperPairSequenceLaw n (K n)).map
    (fun x => ((x 0).2 - (1 : ℝ)) / Dn n)
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hNR : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
    apply (tendsto_natCast_atTop_atTop.atTop_mul_pos one_pos
      (finiteScale_sub_ratio K hK hs)).congr'
    filter_upwards [eventually_valid K hK] with n hn
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn.2) : (0 : ℝ) < n).ne'
  have hN := (tendsto_natCast_atTop_iff (R := ℝ)).mp hNR
  have hDn := whiteScale_top K hK hc hs
  have hratio := tendsto_length_div_whiteScale K N hK hc hs (finiteScale_sub_ratio K hK hs)
  rw [mul_one] at hratio
  have htail : ∀ᶠ n in atTop, ∀ k : ℕ, ∀ r > 0,
      BGW.Probability.RealWalk.maxTail (ρ n) k r ≤ (k : ℝ) * (2 / Dn n) / r := by
    filter_upwards [eventually_valid K hK, hDn.eventually_gt_atTop 0] with n hn hd
    intro k r hr
    obtain ⟨hi, hbound⟩ := pairRow_residualMoment hn.2 hd
    exact (maxTail_le_firstMoment (ρ n) hi k hr).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)) hr.le)
  simp_rw [residual_is_stepPathLaw]
  apply isTight_stepRows hT' ρ N hN
  · intro r hr q hq
    let a := q * r / (4 * c)
    have ha : 0 < a := by dsimp [a]; positivity
    refine ⟨a, ha, ?_⟩
    have hb := ((hratio.const_mul a).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hDn)).const_mul (2 / r)
    have he : 2 / r * (a * c + 0) = q / 2 := by dsimp [a]; field_simp; ring
    rw [he] at hb
    filter_upwards [htail, hDn.eventually_gt_atTop 0,
      hb.eventually (gt_mem_nhds (half_lt_self hq))] with n hn hd hb
    intro k hk
    refine (hn k r hr).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (by positivity)) hr.le).trans ?_)
    have he : (a * (N n : ℝ) + 2) * (2 / Dn n) / r =
      2 / r * (a * ((N n : ℝ) / Dn n) + 2 / Dn n) := by ring
    rw [he]
    exact hb.le
  · intro η hη
    let R := 4 * (T : ℝ) * c / η
    have hR : 0 < R := by dsimp [R]; positivity
    refine ⟨R, ?_⟩
    have hb := hratio.const_mul (2 * (T : ℝ) / R)
    have he : 2 * (T : ℝ) / R * c = η / 2 := by dsimp [R]; field_simp; norm_num
    rw [he] at hb
    filter_upwards [htail, hDn.eventually_gt_atTop 0,
      hb.eventually (gt_mem_nhds (half_lt_self hη))] with n hn hd hb
    refine (hn _ R hR).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)) hR.le).trans ?_)
    have he : ((N n : ℝ) * T) * (2 / Dn n) / R =
      2 * (T : ℝ) / R * ((N n : ℝ) / Dn n) := by ring
    rw [he]
    exact hb.le

private noncomputable def blackCenteredIncr (n k : ℕ) (j : ℕ) : ℝ :=
  ((j : ℝ) - stepMean (paperOffspring n k .even)) / paperBlackScale n k n

private noncomputable def blackCenteredRow (n k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(paperOffspring n k .even).toMeasure.map (blackCenteredIncr n k), inferInstance⟩

private theorem blackCenteredRow_moments {n k : ℕ} (hk : k < n) :
    TriangularSecondMomentBound (fun _ => blackCenteredRow n k) (1 / (n : ℝ)) := by
  let p := parameter (n - k) (k + 1) .even
  let ν := rowPMF p
  have : IsProbabilityMeasure (stepRealMeasure ν) := by
    unfold stepRealMeasure
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      inferInstance
  let Dn := paperBlackScale n k n
  let d := stepMean ν
  let f (x : ℝ) := (x - d) / Dn
  have hp0 : 0 < p := parameter_pos (Nat.sub_pos_of_lt hk) (Nat.succ_pos k) .even
  have hp1 : p < 1 := parameter_lt_one (Nat.sub_pos_of_lt hk) (Nat.succ_pos k) .even
  have hv := variance_pos hp0 hp1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hD : 0 < Dn := Real.sqrt_pos.mpr (mul_pos hv hn)
  have hs : Dn ^ 2 = variance p * n := Real.sq_sqrt (mul_nonneg hv.le hn.le)
  have hmap : (blackCenteredRow n k : Measure ℝ) = (stepRealMeasure ν).map f := by
    change ν.toMeasure.map (blackCenteredIncr n k) = _
    rw [stepRealMeasure, Measure.map_map (by unfold f; fun_prop) (measurable_of_countable _)]
    rfl
  have hi := row_pow_integrable p hp1 1
  have hi2 := row_pow_integrable p hp1 2
  have hiX : Integrable (fun x : ℝ => x) (stepRealMeasure ν) := by
    simpa only [pow_one] using integrable_stepReal_pow ν 1 hi
  have hiX₂ := integrable_stepReal_pow ν 2 hi2
  have hmean : ∫ x : ℝ, x ∂stepRealMeasure ν = d := by
    simpa only [pow_one, stepRawMoment_one] using integral_stepReal_pow ν 1 hi
  have hcent : stepCentralVariance ν = variance p := by
    rw [stepCentralVariance_eq _ hi hi2, stepRawMoment_two, LongCycleFactorization.variance, stepVariance]
  have hiSq : Integrable (fun x : ℝ => (x - d) ^ 2) (stepRealMeasure ν) := by
    convert (hiX₂.sub (hiX.const_mul (2 * d))).add (integrable_const (d ^ 2)) using 1
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hf : Measurable f := by unfold f; fun_prop
  intro _
  rw [hmap]
  refine ⟨(memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_, ?_, ?_⟩
  · rw [integrable_map_measure (by fun_prop) hf.aemeasurable]
    change Integrable (fun x => ((x - d) / Dn) ^ 2) (stepRealMeasure ν)
    simpa only [div_pow] using hiSq.div_const (Dn ^ 2)
  · rw [integral_map hf.aemeasurable (by fun_prop)]
    change (∫ x, (x - d) / Dn ∂stepRealMeasure ν) = 0
    rw [integral_div, integral_sub hiX (integrable_const _), hmean]
    simp
  · rw [integral_map hf.aemeasurable (by fun_prop)]
    simp only [f, div_pow, integral_div]
    change stepCentralVariance ν / Dn ^ 2 ≤ _
    rw [hcent, hs]
    field_simp [hv.ne', hn.ne']
    exact le_rfl

private noncomputable def blackPath (n k : ℕ) (T : ℝ≥0) (x : ℕ → ℕ) : D (T : ℝ) ℝ :=
  let d := paperBlackScale n k n
  let p := realStepPath T (n - k) d (fun i => (x i : ℝ))
  let g := ofContinuous (T := (T : ℝ))
    (⟨fun u => (u : ℝ) * k / d, by fun_prop⟩ : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
  ⟨fun t => p t - g t, (isCadlag p).sub (isCadlag g)⟩

private noncomputable def blackCenteredPath (n k : ℕ) (T : ℝ≥0) (x : ℕ → ℕ) : D (T : ℝ) ℝ :=
  realStepPath T (n - k) 1 (fun i => blackCenteredIncr n k (x i))

private theorem measurable_blackPath (n k : ℕ) (T : ℝ≥0) : Measurable (blackPath n k T) := by
  apply JointBridgeLimitPrefixAux.measurable_D_of_eval T.coe_nonneg
  intro t
  change Measurable (fun x : ℕ → ℕ =>
    realStepPath T (n - k) (paperBlackScale n k n) (fun i => (x i : ℝ)) t - _)
  have hm : Measurable (fun (x : ℕ → ℕ) (i : ℕ) => (x i : ℝ)) := by fun_prop
  exact ((measurable_eval t).comp ((measurable_realStepPath ..).comp hm)).sub measurable_const

private theorem measurable_blackCenteredPath (n k : ℕ) (T : ℝ≥0) :
    Measurable (blackCenteredPath n k T) :=
  (measurable_realStepPath ..).comp (Measurable.of_eval fun i =>
    (measurable_of_countable (blackCenteredIncr n k)).comp (measurable_pi_apply i))

private theorem blackPath_law (n k : ℕ) (T : ℝ≥0) :
    (paperFiniteHorizonWalkLaw n k T).map pairFst =
      (natIidLaw (paperOffspring n k .even)).map (blackPath n k T) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map pairFst (paperFiniteHorizonWalkLaw n k T : Measure (D (T : ℝ) (ℝ × ℝ))) = _
  have hm : Measurable (pairFst (T := (T : ℝ))) := D.measurable_postcomp _
  rw [paperFiniteHorizonWalkLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map hm ?_]
  · rw [pairSequence_eq_groupRows, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (hm.comp (by
        apply JointBridgeLimitPrefixAux.measurable_D_of_eval T.coe_nonneg
        intro t
        simp only [pairedPath_apply, realStepPath_apply, coe_mk,
          BGW.Probability.RealWalk.partialSum]
        fun_prop)) measurable_groupRows, ProbabilityMeasure.toMeasure_prod]
    change Measure.map (blackPath n k T ∘ Prod.fst) _ = _
    rw [← Measure.map_map (measurable_blackPath ..) measurable_fst, Measure.map_fst_prod]
    simp
  · apply JointBridgeLimitPrefixAux.measurable_D_of_eval T.coe_nonneg
    intro t
    simp only [pairedPath_apply, realStepPath_apply, coe_mk,
      BGW.Probability.RealWalk.partialSum]
    fun_prop

private theorem blackCentered_law (n k : ℕ) (T : ℝ≥0) :
    (natIidLaw (paperOffspring n k .even)).map (blackCenteredPath n k T) =
      BGW.StableTrees.stepPathLaw (blackCenteredRow n k) T (fun _ => 1) (n - k) := by
  let G (x : ℕ → ℕ) (i : ℕ) := blackCenteredIncr n k (x i)
  have hG : Measurable G := Measurable.of_eval fun i =>
    (measurable_of_countable (blackCenteredIncr n k)).comp (measurable_pi_apply i)
  have hmap : Measure.map G (natIidLaw (paperOffspring n k .even) : Measure (ℕ → ℕ)) =
      (BGW.Probability.RealWalk.iidLaw (blackCenteredRow n k) : Measure (ℕ → ℝ)) :=
    Measure.infinitePi_map_pi _ (fun _ => measurable_of_countable _)
  apply ProbabilityMeasure.toMeasure_injective
  rw [BGW.StableTrees.coe_stepPathLaw, ← hmap, Measure.map_map (measurable_realStepPath ..) hG]
  rfl

private theorem blackPath_dist_le {n k : ℕ} (hk : k < n) {T : ℝ≥0}
    {x : ℕ → ℕ} (hd : 0 < paperBlackScale n k n) :
    dist (blackPath n k T x) (blackCenteredPath n k T x) ≤
      (stepMean (paperOffspring n k .even) + (T : ℝ)) / paperBlackScale n k n := by
  let d := paperBlackScale n k n
  let m := stepMean (paperOffspring n k .even)
  let N := n - k
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  have hmean : m = ((k : ℝ) + 1) / N := by
    have hp := parameter_lt_one (Nat.sub_pos_of_lt hk) (Nat.succ_pos k) .even
    change stepMean (rowPMF (parameter N (k + 1) .even)) = _
    rw [rowPMF_mean _ hp, blackParameter_eq hk.le]
    dsimp only [N]
    rw [Nat.cast_sub hk.le]
    field_simp
    ring
  have hm : 0 ≤ m := stepMean_nonneg _
  let z : Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  let : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨z⟩
  refine (dist_le_iSup_dist ..).trans (ciSup_le fun t => ?_)
  let j := ⌊(N : ℝ) * (t : ℝ)⌋₊
  have hj : |(j : ℝ) - (N : ℝ) * t| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [Nat.sub_one_lt_floor ((N : ℝ) * t)]
    · linarith [Nat.floor_le (mul_nonneg hN.le t.2.1)]
  have he : blackPath n k T x t - blackCenteredPath n k T x t =
      (((j : ℝ) - (N : ℝ) * t) * m + (t : ℝ)) / d := by
    simp only [blackPath, blackCenteredPath, blackCenteredIncr, coe_mk, ofContinuous,
      ContinuousMap.coe_mk, realStepPath_apply, BGW.Probability.RealWalk.partialSum,
      ← Finset.sum_div, div_one, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hNm : (N : ℝ) * m = (k : ℝ) + 1 := by rw [hmean, mul_div_cancel₀ _ hN.ne']
    rw [sub_mul, mul_right_comm (N : ℝ), hNm]
    ring
  rw [Real.dist_eq, he, abs_div, abs_of_pos hd]
  refine div_le_div_of_nonneg_right ((abs_add_le ..).trans ?_) hd.le
  rw [abs_mul, abs_of_nonneg hm, abs_of_nonneg t.2.1]
  exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hj hm) t.2.2

private theorem tight_blackCenteredPath (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ}
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    {T : ℝ≥0} (hT : 0 < T) :
    IsTightMeasureSet (range fun n => ((natIidLaw (paperOffspring n (K n) .even)).map
      (blackCenteredPath n (K n) T) : Measure (D (T : ℝ) ℝ))) := by
  let N (n : ℕ) := n - K n
  let ρ n := blackCenteredRow n (K n)
  have hT' : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hNR : Tendsto (fun n => (N n : ℝ)) atTop atTop := by
    apply (hnR.atTop_mul_pos one_pos (finiteScale_sub_ratio K hK hs)).congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  have hN := (tendsto_natCast_atTop_iff (R := ℝ)).mp hNR
  have htail : ∀ᶠ n in atTop, ∀ k : ℕ, ∀ r > 0,
      BGW.Probability.RealWalk.maxTail (ρ n) k r ≤ 4 * ((k : ℝ) + 1) * (1 / n) / r ^ 2 := by
    filter_upwards [eventually_valid K hK] with n hn
    exact fun k r hr => maxTail_le_of_secondMoment (blackCenteredRow_moments hn.2) 0 k hr
  simp_rw [blackCentered_law]
  apply isTight_stepRows hT' ρ N hN
  · intro r hr q hq
    let a := q * r ^ 2 / 8
    have ha : 0 < a := by dsimp [a]; positivity
    refine ⟨a, ha, ?_⟩
    filter_upwards [htail, hnR.eventually_gt_atTop (3 / a)] with n hn hlarge
    have hn' : 0 < (n : ℝ) := (show (0 : ℝ) < 3 / a by positivity).trans hlarge
    have hsmall : (3 : ℝ) < a * n := by
      simpa only [mul_comm] using (div_lt_iff₀ ha).mp hlarge
    intro k hk
    have hkn : (k : ℝ) + 1 ≤ 2 * a * n := by
      have hNn : (N n : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (K n)
      linarith [mul_le_mul_of_nonneg_left hNn ha.le]
    refine (hn k r hr).trans ?_
    have hb : (4 : ℝ) * (2 * a * n) * (1 / n) / r ^ 2 = q := by
      dsimp [a]
      field_simp
      ring
    rw [← hb]
    gcongr
  · intro η hη
    obtain ⟨R, hR⟩ := exists_gt (1 + 4 * ((T : ℝ) + 1) / η)
    have hRp : 0 < R := (show (0 : ℝ) < 1 + 4 * ((T : ℝ) + 1) / η by positivity).trans hR
    refine ⟨R, ?_⟩
    filter_upwards [htail, hnR.eventually_ge_atTop 1] with n hn hnR
    have hkn : (⌊(N n : ℝ) * (T : ℝ)⌋₊ : ℝ) + 1 ≤ (n : ℝ) * ((T : ℝ) + 1) := by
      have hNn : (N n : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (K n)
      have hFloor := Nat.floor_le (show 0 ≤ (N n : ℝ) * (T : ℝ) by positivity)
      linarith [mul_le_mul_of_nonneg_right hNn T.coe_nonneg]
    refine (hn _ R hRp).trans ?_
    calc
      _ ≤ 4 * ((n : ℝ) * ((T : ℝ) + 1)) * (1 / n) / R ^ 2 := by gcongr
      _ = 4 * ((T : ℝ) + 1) / R ^ 2 := by field_simp
      _ ≤ η := by
        apply (div_le_iff₀ (sq_pos_of_pos hRp)).mpr
        have hR1 : 1 < R := by linarith [show 0 ≤ 4 * ((T : ℝ) + 1) / η by positivity]
        have h1 : 4 * ((T : ℝ) + 1) < η * R := by
          have := (div_lt_iff₀ hη).mp (show 4 * ((T : ℝ) + 1) / η < R by linarith)
          simpa only [mul_comm] using this
        exact h1.le.trans (mul_le_mul_of_nonneg_left (by nlinarith) hη.le)

private theorem eq_limit_of_finite_eval {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] {T : ℝ} (hT : 0 ≤ T)
    (P : ℕ → ProbabilityMeasure (D T E)) (Q L : ProbabilityMeasure (D T E))
    (hQ : Tendsto P atTop (𝓝 Q))
    (hfd : ∀ s : Finset (Icc (0 : ℝ) T), Tendsto (fun n => (P n).map (fun p (r : s) => p r))
      atTop (𝓝 (L.map (fun p (r : s) => p r)))) :
    Q = L := by
  obtain ⟨times, hdense, hterminal, hcontinuity⟩ :=
    BGW.Probability.Feller.exists_dense_terminal_times_without_fixed_jumps hT Q
  exact BGW.Probability.Feller.eq_pathLaw_of_tendsto_finiteDimensional_on_dense hT P Q L hQ
    times hdense hterminal hcontinuity (fun s _ => hfd s)

private theorem paired_limit_fst
    (μ : ProbabilityMeasure DLoc) (T : ℝ≥0) :
    ((((wienerD 1 T).prod (μ.map (DLoc.restrict T))).map
      (fun p => pairedPath p.1 p.2)).map pairFst) = wienerD 1 T := by
  apply ProbabilityMeasure.toMeasure_injective
  have hm : Measurable (pairFst (T := (T : ℝ))) := D.measurable_postcomp _
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map hm measurable_pairedPath]
  change Measure.map Prod.fst _ = _
  rw [Measure.map_fst_prod]
  simp

private theorem black_walk_tendsto (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    {μ : ProbabilityMeasure DLoc} (hμ : IsIGLevyLaw c μ) {T : ℝ≥0} (hT : 0 < T) :
    Tendsto (fun n => (paperFiniteHorizonWalkLaw n (K n) T).map pairFst)
      atTop (𝓝 (wienerD 1 T)) := by
  let P n := (paperFiniteHorizonWalkLaw n (K n) T).map pairFst
  have hfd (s : Finset (Icc (0 : ℝ) (T : ℝ))) :
      Tendsto (fun n => (P n).map (fun p (r : s) => p r))
        atTop (𝓝 ((wienerD 1 T).map (fun p (r : s) => p r))) := by
    let V (z : s → ℝ × ℝ) (r : s) := (z r).1
    have hV : Continuous V := by unfold V; fun_prop
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (tendsto_walk_finite_eval K hK hc hs hμ T s) hV
    have he (Q : ProbabilityMeasure (D (T : ℝ) (ℝ × ℝ))) :
        (Q.map (fun p (r : s) => p r)).map V =
          (Q.map pairFst).map (fun p (r : s) => p r) := by
      apply ProbabilityMeasure.toMeasure_injective
      have hm : Measurable (pairFst (T := (T : ℝ))) := D.measurable_postcomp _
      simp only [ProbabilityMeasure.toMeasure_map]
      have he₁ : Measurable (fun (p : D (T : ℝ) (ℝ × ℝ)) (r : s) => p r) :=
        Measurable.of_eval fun r => measurable_eval r.val
      have he₂ : Measurable (fun (p : D (T : ℝ) ℝ) (r : s) => p r) :=
        Measurable.of_eval fun r => measurable_eval r.val
      rw [Measure.map_map hV.measurable he₁, Measure.map_map he₂ hm]
      rfl
    simp only [he, paired_limit_fst] at h
    exact h
  let U n := natIidLaw (paperOffspring n (K n) .even)
  let A n := (U n).map (blackCenteredPath n (K n) T)
  have hcA : IsCompact (closure (range A)) := by
    apply (isTightMeasureSet_iff_isCompact_closure_D _).mp
    convert tight_blackCenteredPath K hK hs hT using 1
    ext x
    simp [A, U, eq_comm]
  have hDb : Tendsto (fun n => paperBlackScale n (K n) n) atTop atTop := by
    have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hnn : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnR.eventually_gt_atTop 0] with n hn
      exact (div_self hn.ne').symm
    have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp hnR
    have h := blackScale_quarter K id hK hs hnn
    rw [mul_one] at h
    apply (hq.atTop_mul_pos (Real.sqrt_pos.mpr hc) h).congr'
    filter_upwards [hq.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  have hmean : ∀ᶠ n in atTop, stepMean (paperOffspring n (K n) .even) ≤ 1 := by
    filter_upwards [(blackMean_small K hK hs).eventually (gt_mem_nhds zero_lt_one),
      eventually_valid K hK] with n hn hk
    have hp := parameter_lt_one (Nat.sub_pos_of_lt hk.2) (Nat.succ_pos (K n)) .even
    change stepMean (rowPMF (parameter (n - K n) (K n + 1) .even)) ≤ 1
    rw [rowPMF_mean _ hp, blackParameter_eq hk.2.le]
    have he : 1 - ((K n : ℝ) + 1) / ((n : ℝ) + 1) =
        ((n - K n : ℕ) : ℝ) / ((n : ℝ) + 1) := by
      rw [Nat.cast_sub hk.2.le]
      field_simp
      ring
    rw [he, div_div_div_cancel_right₀ (by positivity)]
    exact hn.le
  have herr {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x : ℕ → ℕ,
      dist (blackPath n (K n) T x) (blackCenteredPath n (K n) T x) ≤ ε := by
    filter_upwards [eventually_valid K hK, hDb.eventually_gt_atTop 0, hmean,
      ((tendsto_const_nhds (x := 1 + (T : ℝ))).div_atTop hDb).eventually (gt_mem_nhds hε)]
      with n hk hd hm hε' x
    exact (blackPath_dist_le hk.2 hd).trans
      ((div_le_div_of_nonneg_right (add_le_add hm (le_refl (T : ℝ))) hd.le).trans hε'.le)
  apply Filter.tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨Q, _, v, hv, hlim⟩ := hcA.tendsto_subseq
    (x := fun n => A (u n)) (fun n => subset_closure (mem_range_self (u n)))
  have huv := hu.comp hv.tendsto_atTop
  have hlimP : Tendsto (fun n => P (u (v n))) atTop (𝓝 Q) := by
    simp only [P, blackPath_law]
    apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
      (fun n => U (u (v n))) (fun _ => measurable_blackPath ..)
      (fun _ => measurable_blackCenteredPath ..) ?_ hlim
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [huv.eventually (herr hε)] with n hn
    rw [show {x | ε < dist (blackPath (u (v n)) (K (u (v n))) T x)
      (blackCenteredPath (u (v n)) (K (u (v n))) T x)} = ∅ by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false]
      exact iff_false_intro (not_lt_of_ge (hn x)), measureReal_empty]
  have hQ := eq_limit_of_finite_eval T.coe_nonneg (fun n => P (u (v n))) Q (wienerD 1 T)
    hlimP (fun s => (hfd s).comp huv)
  exact ⟨v, hQ ▸ hlimP⟩

private theorem continuousAt_paired_of_continuous_fst {T : ℝ} (hT : 0 ≤ T)
    {f g : D T ℝ} (hf : Continuous f) :
    ContinuousAt (fun p : D T ℝ × D T ℝ => pairedPath p.1 p.2) (f, g) := by
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro x hx
  exact tendsto_pairedPath_of_continuous_fst hT hf
    (continuous_fst.continuousAt.tendsto.comp hx) (continuous_snd.continuousAt.tendsto.comp hx)

private theorem tight_unconditioned_pair (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    {μ : ProbabilityMeasure DLoc} (hμ : IsIGLevyLaw c μ) {T : ℝ≥0} (hT : 0 < T) :
    IsCompact (closure (range fun n => paperFiniteHorizonWalkLaw n (K n) T)) := by
  let P n := paperFiniteHorizonWalkLaw n (K n) T
  let M n := (P n).map (fun p => (pairFst p, pairSnd p))
  let J (p : D (T : ℝ) ℝ × D (T : ℝ) ℝ) := pairedPath p.1 p.2
  have hf : Measurable (pairFst (T := (T : ℝ))) := D.measurable_postcomp _
  have hg : Measurable (pairSnd (T := (T : ℝ))) := D.measurable_postcomp _
  have hMh (n : ℕ) : (M n).map Prod.fst = (P n).map pairFst :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_fst (hf.prodMk hg))
  have hMr (n : ℕ) : (M n).map Prod.snd = (P n).map pairSnd :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map measurable_snd (hf.prodMk hg))
  have hMJ (n : ℕ) : (M n).map J = P n := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map J (Measure.map _ (P n : Measure (D (T : ℝ) (ℝ × ℝ)))) = _
    rw [Measure.map_map measurable_pairedPath (hf.prodMk hg)]
    have he : J ∘ (fun p => (pairFst p, pairSnd p)) = id := by
      funext p
      exact BGW.Skorokhod.ext fun t => Prod.eta _
    rw [he, Measure.map_id]
  have hlim := black_walk_tendsto K hK hc hs hμ hT
  have hH : IsTightMeasureSet (range fun n => ((P n).map pairFst : Measure (D (T : ℝ) ℝ))) := by
    have hcl := hlim.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) hlim.isCompact_insert_range.isClosed)
    convert (isTightMeasureSet_iff_isCompact_closure_D _).mpr hcl using 1
    ext x
    simp [P, eq_comm]
  have hR := isTight_residualWalk K hK hc hs hT
  have hM : IsCompact (closure (range M)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk
    · convert hH using 1
      ext x
      simp [Measure.fst, ← ProbabilityMeasure.toMeasure_map, hMh, eq_comm]
    · convert hR using 1
      ext x
      simp [Measure.snd, ← ProbabilityMeasure.toMeasure_map, hMr, P, eq_comm]
  let : PolishSpace (D (T : ℝ) ℝ) := polishSpace_D
  let : PolishSpace (D (T : ℝ) (ℝ × ℝ)) := polishSpace_D
  have ht := JointBridgeLimitAux.tight_map_of_ae_continuous_at_limits M J
    measurable_pairedPath hM ?_
  · simp only [hMJ] at ht
    apply (isTightMeasureSet_iff_isCompact_closure_D (range P)).mp
    convert ht using 1
    ext x
    simp [P, eq_comm]
  · intro u Q hu hQ
    have hfst : Q.map Prod.fst = wienerD 1 T := tendsto_nhds_unique
      ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hQ)
      (by
        change Tendsto (fun n => (M (u n)).map Prod.fst) atTop _
        simp only [hMh]
        exact hlim.comp hu)
    have hp : QuasiMeasurePreserving Prod.fst (Q : Measure (D (T : ℝ) ℝ × D (T : ℝ) ℝ))
        (wienerD 1 T : Measure (D (T : ℝ) ℝ)) := by
      refine ⟨measurable_fst, ?_⟩
      rw [← ProbabilityMeasure.toMeasure_map, hfst]
    filter_upwards [hp.ae (ae_mem_range_ofContinuous_wienerD 1 T)] with p hp
    obtain ⟨f, hf⟩ := hp
    exact continuousAt_paired_of_continuous_fst T.coe_nonneg (hf ▸ f.continuous)

end N7

/-- Lemma 3.11. The grouped walk converges locally in the joint J₁ topology
to the independent Brownian and Lévy paths. -/
theorem lemma3_11 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (μ : ProbabilityMeasure DLoc) (hμ : IsIGLevyLaw c μ) :
    ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => paperFiniteHorizonWalkLaw n (K n) T) atTop
        (𝓝 (((wienerD 1 T).prod (μ.map (DLoc.restrict T))).map
          (fun p => pairedPath p.1 p.2))) := by
  intro T hT
  let P n := paperFiniteHorizonWalkLaw n (K n) T
  let L := (((wienerD 1 T).prod (μ.map (DLoc.restrict T))).map
    (fun p => pairedPath p.1 p.2))
  have hC := N7.tight_unconditioned_pair K hK hc hscale hμ hT
  apply Filter.tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨Q, _, v, hv, hQ⟩ := hC.tendsto_subseq
    (x := fun n => P (u n)) (fun n => subset_closure (mem_range_self (u n)))
  have he := N7.eq_limit_of_finite_eval T.coe_nonneg (fun n => P (u (v n))) Q L hQ
    (fun s => (N7.tendsto_walk_finite_eval K hK hc hscale hμ T s).comp (hu.comp hv.tendsto_atTop))
  refine ⟨v, ?_⟩
  change Tendsto (fun n => P (u (v n))) atTop (𝓝 L)
  rw [← he]
  exact hQ

namespace N7

/-- Cutting at the marked black vertex of a two-large-child event gives a
marked leaf and a binary fringe when all black degrees are at most two. -/
theorem split_binary_fringe {a : ℝ} {t : PlaneTree}
    (hdeg : paperBlackDegreesAtMostTwo t) (hlarge : paperTwoLargeChildren a t) :
    ∃ (u : List ℕ) (s : PlaneTree), u ∈ evenDepthAddresses t ∧
      t.fringe? u = some s ∧ s.rootDegree = 2 ∧
      (t.cut u).IsLeaf u ∧ (t.cut u).graft u s = t ∧
      ∃ i j : Fin s.children.length, i ≠ j ∧
        a ≤ ((s.children.get i).size - 1 : ℕ) ∧
        a ≤ ((s.children.get j).size - 1 : ℕ) := by
  obtain ⟨u, hu, s, hs, i, j, hij, hi, hj⟩ := hlarge
  have hb := hdeg u hu
  have hh := BGW.Laminations.LongCycleFactorization.AuxCoding.childDegrees_cast_eq_parityDegrees t
  rw [← (BGW.Laminations.LongCycleFactorization.AuxCoding.fringeRoots_eq_parityDegrees t).1,
    List.map_map] at hh
  have he := List.map_inj_left.mp hh u hu
  have hd : childDegreeAt t u = s.rootDegree := by
    exact_mod_cast (show (childDegreeAt t u : ℤ) = (s.rootDegree : ℤ) by
      simpa only [Function.comp_apply,
        BGW.Laminations.LongCycleFactorization.AuxCoding.fringeRootDegree, hs,
        Option.elim_some] using he)
  rw [hd] at hb
  have hlen : s.rootDegree = s.children.length := by cases s; rfl
  rw [hlen] at hb
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hlength : s.children.length = 2 := by
    have := i.isLt
    have := j.isLt
    omega
  have hroot : s.rootDegree = 2 := by
    cases s with
    | node ts => simpa only [PlaneTree.rootDegree_node, PlaneTree.children_node] using hlength
  exact ⟨u, s, hu, hs, hroot, PlaneTree.isLeaf_cut ⟨s, hs⟩, PlaneTree.graft_cut hs,
    i, j, hij, hi, hj⟩

private theorem split_ordered_binary {a : ℝ} {t : PlaneTree}
    (hdeg : paperBlackDegreesAtMostTwo t) (hlarge : paperTwoLargeChildren a t) :
    ∃ (u : List ℕ) (s₁ s₂ : PlaneTree),
      (t.cut u).IsLeaf u ∧ u.length % 2 = 0 ∧
      (t.cut u).graft u (.node [s₁, s₂]) = t ∧
      a ≤ (s₁.size : ℝ) ∧ a ≤ (s₂.size : ℝ) := by
  obtain ⟨u, s, hu, _, hroot, hleaf, hgraft, i, j, hij, hi, hj⟩ :=
    split_binary_fringe hdeg hlarge
  have heven : u.length % 2 = 0 := by
    simpa only [evenDepthAddresses, List.mem_filter, decide_eq_true_eq] using
      (List.mem_filter.mp hu).2
  cases s with
  | node L =>
    rw [PlaneTree.rootDegree_node, List.length_eq_two] at hroot
    obtain ⟨s₁, s₂, rfl⟩ := hroot
    refine ⟨u, s₁, s₂, hleaf, heven, hgraft, ?_⟩
    have hnat : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hcases : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by
      have h₁ : i.val < 2 := i.isLt
      have h₂ : j.val < 2 := j.isLt
      omega
    rcases hcases with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
    · have hie : i = ⟨0, by simp⟩ := Fin.ext hi'
      have hje : j = ⟨1, by simp⟩ := Fin.ext hj'
      subst i j
      exact ⟨hi.trans (by exact_mod_cast Nat.sub_le _ _),
        hj.trans (by exact_mod_cast Nat.sub_le _ _)⟩
    · have hie : i = ⟨1, by simp⟩ := Fin.ext hi'
      have hje : j = ⟨0, by simp⟩ := Fin.ext hj'
      subst i j
      exact ⟨hj.trans (by exact_mod_cast Nat.sub_le _ _),
        hi.trans (by exact_mod_cast Nat.sub_le _ _)⟩

private abbrev FringePieces {N A : ℕ} (a : FringeCounts N A) :=
  CountCell .odd a.1.val a.2.1.val × CountCell .odd a.2.2.1.val a.2.2.2.val ×
    CountCell .even (N - a.1.val - a.2.2.1.val) (A - a.2.1.val - a.2.2.2.val) ×
    Fin (N - a.1.val - a.2.2.1.val)

private def graftPieces {N A : ℕ} (p : Sigma (FringePieces (N := N) (A := A))) : PlaneTree :=
  let t := p.2.2.2.1
  let L := evenDepthAddresses t.val.tree
  t.val.tree.graft (L.get ⟨p.2.2.2.2, by rw [length_evenDepthAddresses]; exact p.2.2.2.2.isLt⟩)
    (.node [p.2.1.val.tree, p.2.2.1.val.tree])

private theorem exists_graftPieces {N A : ℕ} {a : ℝ} (t : CountCell .even N A)
    (hdeg : paperBlackDegreesAtMostTwo t.val.tree)
    (hlarge : paperTwoLargeChildren a t.val.tree) :
    ∃ p : Sigma (FringePieces (N := N) (A := A)),
      graftPieces p = t.val.tree ∧ largeCounts a p.1 ∧
      ∀ w : VertexType → ℕ → ℝ≥0,
        w .even 0 * twoTypeWeight w t.val =
          w .even 2 * twoTypeWeight w p.2.1.val * twoTypeWeight w p.2.2.1.val *
            twoTypeWeight w p.2.2.2.1.val := by
  obtain ⟨u, s₁, s₂, hleaf, hu, hg, h₁, h₂⟩ := split_ordered_binary hdeg hlarge
  let r : TwoTypeTree := ⟨t.val.tree.cut u, .even⟩
  let x : TwoTypeTree := ⟨s₁, .odd⟩
  let y : TwoTypeTree := ⟨s₂, .odd⟩
  have ht : t.val = ⟨t.val.tree, .even⟩ := TwoTypeTree.ext rfl t.property.1
  have hc := binary_graft_counts hleaf hu s₁ s₂
  rw [hg] at hc
  have hN := hc .even
  have hA := hc .odd
  change _ = count r .even + count x .even + count y .even at hN
  change _ = count r .odd + count x .odd + count y .odd at hA
  rw [← ht, t.property.2.1] at hN
  rw [← ht, t.property.2.2] at hA
  let ab : FringeCounts N A :=
    (⟨count x .even, by omega⟩, ⟨count x .odd, by omega⟩,
      ⟨count y .even, by omega⟩, ⟨count y .odd, by omega⟩)
  let r' : CountCell .even (N - ab.1.val - ab.2.2.1.val) (A - ab.2.1.val - ab.2.2.2.val) :=
    ⟨r, rfl, by dsimp [ab]; omega, by dsimp [ab]; omega⟩
  let L := evenDepthAddresses r.tree
  have huL : u ∈ L := by
    change u ∈ evenDepthAddresses (t.val.tree.cut u)
    exact List.mem_filter.mpr ⟨(PlaneTree.mem_vertices_iff ..).mpr hleaf.isVertex,
      decide_eq_true hu⟩
  let j : Fin (N - ab.1.val - ab.2.2.1.val) :=
    ⟨L.idxOf u, by rw [← length_evenDepthAddresses r']; exact List.idxOf_lt_length_of_mem huL⟩
  let p : Sigma (FringePieces (N := N) (A := A)) := ⟨ab, ⟨x, rfl, rfl, rfl⟩,
    ⟨y, rfl, rfl, rfl⟩, r', j⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · have hget : L.get ⟨L.idxOf u, List.idxOf_lt_length_of_mem huL⟩ = u :=
      List.getElem_idxOf _
    change (t.val.tree.cut u).graft
      (L.get ⟨L.idxOf u, List.idxOf_lt_length_of_mem huL⟩) (.node [s₁, s₂]) = _
    rw [hget, hg]
  · refine ⟨by dsimp [p, ab]; omega, by dsimp [p, ab]; omega, ?_, ?_⟩
    · have hsize := size_eq_count_add_count x
      change s₁.size = _ at hsize
      rw [hsize, Nat.cast_add] at h₁
      exact h₁
    · have hsize := size_eq_count_add_count y
      change s₂.size = _ at hsize
      rw [hsize, Nat.cast_add] at h₂
      exact h₂
  · intro w
    have hh := binary_graft_weight w hleaf hu s₁ s₂
    rw [hg, ← ht] at hh
    exact hh.trans (by dsimp only [p, x, y, r', r]; ac_rfl)

open Classical in
/-- The weighted mass of the bad event under the black degree bound is bounded
by the count-cell sum obtained by cutting at one marked black leaf. -/
private theorem binary_fringe_weight_sum_le (w : VertexType → ℕ → ℝ≥0)
    (N A : ℕ) (a : ℝ) :
    w .even 0 * (∑ t : CountCell .even N A,
      if paperBlackDegreesAtMostTwo t.val.tree ∧ paperTwoLargeChildren a t.val.tree
      then twoTypeWeight w t.val else 0) ≤
    w .even 2 * (∑ p : FringeCounts N A, if largeCounts a p then
      countNormalizer w .odd p.1.val p.2.1.val * countNormalizer w .odd p.2.2.1.val p.2.2.2.val *
        countNormalizer w .even (N - p.1.val - p.2.2.1.val) (A - p.2.1.val - p.2.2.2.val) *
        (N - p.1.val - p.2.2.1.val : ℕ) else 0) := by
  classical
  let S := Finset.univ.filter (fun t : CountCell .even N A =>
    paperBlackDegreesAtMostTwo t.val.tree ∧ paperTwoLargeChildren a t.val.tree)
  let F (t : (↑S : Set (CountCell .even N A))) :=
    (exists_graftPieces t.val (Finset.mem_filter.mp t.property).2.1
      (Finset.mem_filter.mp t.property).2.2).choose
  have hF (t : (↑S : Set (CountCell .even N A))) := (exists_graftPieces t.val
    (Finset.mem_filter.mp t.property).2.1 (Finset.mem_filter.mp t.property).2.2).choose_spec
  have hFinj : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    apply TwoTypeTree.ext
    · exact (hF x).1.symm.trans ((congrArg graftPieces he).trans (hF y).1)
    · exact x.val.property.1.trans y.val.property.1.symm
  let W (p : Sigma (FringePieces (N := N) (A := A))) : ℝ≥0 :=
    if largeCounts a p.1 then w .even 2 * twoTypeWeight w p.2.1.val *
      twoTypeWeight w p.2.2.1.val * twoTypeWeight w p.2.2.2.1.val else 0
  rw [← Finset.sum_filter]
  change w .even 0 * (∑ t ∈ S, twoTypeWeight w t.val) ≤ _
  rw [Finset.sum_subtype S (fun _ => Iff.rfl) (fun t => twoTypeWeight w t.val), Finset.mul_sum]
  have hsum : ∑ t : (↑S : Set (CountCell .even N A)), w .even 0 * twoTypeWeight w t.val.val
      ≤ ∑ p, W p := by
    apply Finset.sum_le_sum_of_injOn F hFinj.injOn (Finset.subset_univ _)
    · intro t _
      have ht : largeCounts a (F t).1 := (hF t).2.1
      rw [show W (F t) = _ from ite_eq_left ht]
      exact ((hF t).2.2 w).le
    · exact fun _ _ _ => zero_le
  refine hsum.trans_eq ?_
  rw [Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : largeCounts a p
  · simp only [W, ite_eq_left hp, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, countNormalizer]
    have hprod :
        (∑ x : CountCell .odd p.1.val p.2.1.val,
          ∑ y : CountCell .odd p.2.2.1.val p.2.2.2.val,
          ∑ z : CountCell .even (N - p.1.val - p.2.2.1.val) (A - p.2.1.val - p.2.2.2.val),
            ((N - p.1.val - p.2.2.1.val : ℕ) : ℝ≥0) *
              (w .even 2 * twoTypeWeight w x.val * twoTypeWeight w y.val * twoTypeWeight w z.val)) =
        ∑ x : CountCell .odd p.1.val p.2.1.val,
          ∑ y : CountCell .odd p.2.2.1.val p.2.2.2.val,
          ∑ z : CountCell .even (N - p.1.val - p.2.2.1.val) (A - p.2.1.val - p.2.2.2.val),
            w .even 2 * (twoTypeWeight w x.val * (twoTypeWeight w y.val * (twoTypeWeight w z.val *
              ((N - p.1.val - p.2.2.1.val : ℕ) : ℝ≥0)))) := by
      apply Finset.sum_congr rfl
      intro _ _
      apply Finset.sum_congr rfl
      intro _ _
      apply Finset.sum_congr rfl
      intro _ _
      ac_rfl
    rw [hprod]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  · simp [W, hp]


/-- The probability of the two conditioning constraints has the product-density
asymptotic at the pinned endpoint. -/
theorem tendsto_bridge_cell_mass
    (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => paperBlackScale n (K n) (n - K n) * paperWhiteScale n (K n) *
      ((paperPairSequenceLaw n (K n) : Measure (ℕ → ℕ × ℕ))
        {z | paperWalkCode (n - K n) z = (((K n + 1 : ℕ) : ℤ), -1)}).toReal)
      atTop (𝓝 (normalDensity 1 0 * igDensity c 1 0)) := by
  let N n := n - K n
  let H n := K n + 1
  let D n := paperWhiteScale n (K n)
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hK0 := finiteScale_ratio_zero hscale
  have hm : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * n ≤ (N n : ℝ) ∧ N n ≤ n := by
    filter_upwards [hK0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      eventually_ge_atTop (2 : ℕ), hnR.eventually_gt_atTop 0] with n hn hn2 hnR
    refine ⟨?_, Nat.sub_le _ _⟩
    have hk := (hK n hn2).2
    have hh := (div_lt_iff₀ hnR).mp hn
    simp only [N, Nat.cast_sub (show K n ≤ n by omega)]
    linarith
  have hD := (lemma3_10 K hK hc one_pos hscale).1
  have hx : Tendsto (fun n => ((H n : ℝ) - (N n : ℝ) * paperOffspringMean n (K n) .even) /
      paperBlackScale n (K n) (N n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hk : K n < n := by have := (hK n hn).2; omega
    have hN : (N n : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hk).ne'
    change 0 = ((H n : ℝ) - (N n : ℝ) * (((K n : ℝ) + 1) / (N n : ℝ))) / _
    rw [mul_div_cancel₀ _ hN]
    simp [H]
  have hy : Tendsto (fun n => ((-1 : ℝ) + N n) / D n - c * 1) atTop (𝓝 0) := by
    have hfront : Tendsto (fun n => ((-1 : ℝ) + N n) / n) atTop (𝓝 1) := by
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hK0).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR)
      simp only [sub_zero] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (2 : ℕ), hnR.eventually_gt_atTop 0] with n hn hnR
      rw [show (N n : ℝ) = n - (K n : ℝ) from Nat.cast_sub (by have := (hK n hn).2; omega)]
      field_simp
      ring
    have ht := ((hfront.div hD one_ne_zero).const_mul c).sub
      (tendsto_const_nhds (x := c * 1))
    simp only [div_one, sub_self] at ht
    apply ht.congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    change c * (((-1 : ℝ) + N n) / n / (D n / (n / c))) - c * 1 = _
    rw [div_div_eq_mul_div, show c * (((-1 : ℝ) + N n) / n * (n / c) / D n) =
      (c * (((-1 : ℝ) + N n) / n * (n / c))) / D n by ring]
    congr 2
    field_simp
  have hy' : Tendsto (fun n => (((-1 : ℤ) : ℝ) + N n) / D n - c * 1) atTop (𝓝 0) := by
    simpa only [Int.cast_neg, Int.cast_one] using hy
  refine tendsto_grouped_endpoint_mass K hK (u := 1) (v := 1 / 2) hc one_pos (by norm_num)
    (by norm_num) hscale N H (fun _ => -1) (fun _ => 1) hm ?_ hx hy'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  constructor
  · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.one_le_rpow hn' (by norm_num : (0 : ℝ) ≤ 3 / 8)
  · simp [paperWhiteWindowLength, H]

private noncomputable def prefixObservation (n k : ℕ) (a : ℝ≥0)
    (x : ℕ → ℕ × ℕ) : D (a : ℝ) (ℝ × ℝ) :=
  pairedPath (blackPath n k a (fun i => (x i).1))
    (realStepPath a (n - k) (paperWhiteScale n k) (fun i => ((x i).2 : ℝ) - 1))

private theorem measurable_prefixObservation (n k : ℕ) (a : ℝ≥0) :
    Measurable (prefixObservation n k a) := by
  apply JointBridgeLimitPrefixAux.measurable_D_of_eval a.coe_nonneg
  intro t
  simp only [prefixObservation, blackPath, pairedPath_apply, realStepPath_apply, coe_mk,
    BGW.Probability.RealWalk.partialSum]
  fun_prop

private noncomputable def bridgePrefixObservation (n k : ℕ) (a : ℝ≥0) :
    ProbabilityMeasure (D (a : ℝ) (ℝ × ℝ)) :=
  if hk : k < n then
    let N := n - k
    let A := k + 1
    let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
    let hpos := twoCoordinateNormalizer_pos_of_countNormalizer_pos _
      (borelCountNormalizer_pos hk)
    ⟨(twoCoordinateLaw (paperOffspringWeights n k) N A (N - 1) hpos).toMeasure.map
      (fun p => prefixObservation n k a (JointBridgeLimitPrefixAux.extendPair p.val)), inferInstance⟩
  else paperFiniteHorizonWalkLaw n k a

private noncomputable def prefixSuffixMass (n k : ℕ) (a : ℝ≥0)
    (p : D (a : ℝ) (ℝ × ℝ)) : ℝ≥0∞ :=
  let q := p ⟨a, a.coe_nonneg, le_rfl⟩
  let m := (n - k) - ⌊((n - k : ℕ) : ℝ) * (a : ℝ)⌋₊
  let h := ((k + 1 : ℕ) : ℤ) - round ((a : ℝ) * k + paperBlackScale n k n * q.1)
  let b := -1 - round (paperWhiteScale n k * q.2)
  if 0 ≤ h then (paperPairSequenceLaw n k : Measure (ℕ → ℕ × ℕ))
    {x | paperWalkCode m x = ((h.toNat : ℤ), b)} else 0

private theorem measurable_prefixSuffixMass (n k : ℕ) (a : ℝ≥0) :
    Measurable (prefixSuffixMass n k a) := by
  let e : Icc (0 : ℝ) (a : ℝ) := ⟨a, a.coe_nonneg, le_rfl⟩
  let m := (n - k) - ⌊((n - k : ℕ) : ℝ) * (a : ℝ)⌋₊
  let f (z : ℤ × ℤ) := if 0 ≤ z.1 then (paperPairSequenceLaw n k : Measure (ℕ → ℕ × ℕ))
    {x | paperWalkCode m x = ((z.1.toNat : ℤ), z.2)} else 0
  have hm₁ : Measurable (fun p : D (a : ℝ) (ℝ × ℝ) =>
      ((k + 1 : ℕ) : ℤ) - round ((a : ℝ) * k + paperBlackScale n k n * (p e).1)) :=
    measurable_const.sub (BGW.Probability.measurable_round.comp
      (measurable_const.add ((measurable_eval e).fst.const_mul _)))
  have hm₂ : Measurable (fun p : D (a : ℝ) (ℝ × ℝ) =>
      -1 - round (paperWhiteScale n k * (p e).2)) :=
    measurable_const.sub (BGW.Probability.measurable_round.comp
      ((measurable_eval e).snd.const_mul _))
  exact (measurable_of_countable f).comp (hm₁.prodMk hm₂)

private theorem prefixObservation_sums (n k : ℕ) (a : ℝ≥0)
    (x : ℕ → ℕ × ℕ) (t : Icc (0 : ℝ) (a : ℝ)) :
    let m := ⌊((n - k : ℕ) : ℝ) * (t : ℝ)⌋₊
    prefixObservation n k a x t =
      (((∑ i ∈ Finset.range m, ((x i).1 : ℝ)) - (t : ℝ) * k) / paperBlackScale n k n,
        (∑ i ∈ Finset.range m, (((x i).2 : ℝ) - 1)) / paperWhiteScale n k) := by
  simp only [prefixObservation, blackPath, coe_mk, pairedPath_apply, ofContinuous,
    ContinuousMap.coe_mk, realStepPath_apply, BGW.Probability.RealWalk.partialSum]
  rw [sub_div]

private theorem prefixObservation_dep (n k : ℕ) (a : ℝ≥0)
    (x y : ℕ → ℕ × ℕ)
    (h : ∀ i < ⌊((n - k : ℕ) : ℝ) * (a : ℝ)⌋₊, x i = y i) :
    prefixObservation n k a x = prefixObservation n k a y := by
  apply BGW.Skorokhod.ext
  intro t
  rw [prefixObservation_sums, prefixObservation_sums]
  have hm := Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2
    (Nat.cast_nonneg (α := ℝ) (n - k)))
  have he (f : ℕ × ℕ → ℝ) : (∑ j ∈ Finset.range ⌊((n - k : ℕ) : ℝ) * (t : ℝ)⌋₊, f (x j)) =
      ∑ j ∈ Finset.range ⌊((n - k : ℕ) : ℝ) * (t : ℝ)⌋₊, f (y j) :=
    Finset.sum_congr rfl fun i hi => congrArg f (h i ((Finset.mem_range.mp hi).trans_le hm))
  rw [he (fun p => p.1), he (fun p => (p.2 : ℝ) - 1)]

private theorem paperOffspring_atom {n k : ℕ} (hk : k < n) (r : VertexType) (j : ℕ) :
    paperOffspring n k r j = (paperOffspringWeights n k r j : ℝ≥0∞) := by
  exact rowPMF_apply _ (parameter_lt_one (Nat.sub_pos_of_lt hk) (Nat.succ_pos k) r) j

private theorem paperWalk_atom_eq {n k : ℕ} (hk : k < n) (r : VertexType) (m j : ℕ) :
    paperWalkSumLaw n k r m {(j : ℤ)} =
      (normalizer (paperOffspringWeights n k r) m j : ℝ≥0∞) := by
  have hw : stepWeights (paperOffspring n k r) = paperOffspringWeights n k r := by
    funext j
    apply ENNReal.coe_injective
    rw [stepWeights, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), paperOffspring_atom hk]
  rw [← hw]
  exact (sumMeasureZ_atom_product (paperOffspring n k r) m j).trans
    (JointBridgeLimitAux.iid_sumEvent _ _ _)

private theorem paperWalk_atom_real_eq {n k : ℕ} (hk : k < n) (r : VertexType) (m j : ℕ) :
    (paperWalkSumLaw n k r m {(j : ℤ)}).toReal =
      (normalizer (paperOffspringWeights n k r) m j : ℝ) := by
  rw [paperWalk_atom_eq hk, ENNReal.coe_toReal]

private theorem treeProbability_binary_le {n k : ℕ} (hk : k < n) (a B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i j : ℕ, i ≤ n - k → j ≤ k + 1 → a ≤ (i : ℝ) + j →
      (normalizer (paperOffspringWeights n k .even) i (j - 1) : ℝ) ≤ B) :
    let N := n - k
    let A := k + 1
    let w := paperOffspringWeights n k
    paperTreeProbability (paperTreeLaw n k)
        {t | paperBlackDegreesAtMostTwo t ∧ paperTwoLargeChildren a t} ≤
      ((w .even 2 : ℝ) / w .even 0 * N) *
        (∑ j : Fin (A + 1), B / (j.val : ℝ)) ^ 2 / normalizer (w .even) N A := by
  classical
  dsimp only
  let N := n - k
  let A := k + 1
  let w := paperOffspringWeights n k
  let Z := (countNormalizer w .even N A : ℝ)
  let W := (normalizer (w .odd) A (N - 1) : ℝ)
  let G := (normalizer (w .even) N A : ℝ)
  let S := (∑ t : CountCell .even N A,
    if paperBlackDegreesAtMostTwo t.val.tree ∧ paperTwoLargeChildren a t.val.tree
    then (twoTypeWeight w t.val : ℝ) else 0)
  have hc : 0 < countNormalizer w .even N A := borelCountNormalizer_pos hk
  have hN : 0 < N := Nat.sub_pos_of_lt hk
  have hA : 0 < A := Nat.succ_pos _
  have hZ : 0 < Z := by exact_mod_cast hc
  have hz : Z = (1 / (N : ℝ)) * G * W := countNormalizer_real w hN
  have hG : 0 < G := by
    have hg : G ≠ 0 := by
      intro he
      simp only [he, mul_zero, zero_mul] at hz
      exact hZ.ne' hz
    exact lt_of_le_of_ne (by dsimp [G]; positivity) hg.symm
  have h0 : 0 < (w .even 0 : ℝ) := by
    exact_mod_cast row_pos (parameter_pos hN hA .even) 0
  have hp : paperTreeProbability (paperTreeLaw n k)
      {t | paperBlackDegreesAtMostTwo t ∧ paperTwoLargeChildren a t} = S / Z := by
    rw [paperTreeLaw, dite_eq_left hk, treeProbability_map_finite]
    dsimp only [S]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : paperBlackDegreesAtMostTwo t.val.tree ∧ paperTwoLargeChildren a t.val.tree
    · rw [countPMF_apply w .even N A hc t, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal]
      simp [ht, Z]
    · simp [ht]
  have hb1 (i j : ℕ) : (normalizer (w .even) i j : ℝ) ≤ 1 := by
    rw [← paperWalk_atom_real_eq hk .even]
    change (sumMeasureZ (paperOffspring n k .even) i {(j : ℤ)}).toReal ≤ 1
    rw [sumMeasureZ_atom_product]
    exact measureReal_le_one (s := sumEvent i j)
  have hfinite := binary_fringe_sum_bound w N A a B hB hb hb1
  have hraw := NNReal.coe_le_coe.mpr (binary_fringe_weight_sum_le w N A a)
  simp only [NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_natCast, apply_ite, NNReal.coe_zero] at hraw
  have hs : (w .even 0 : ℝ) * S ≤
      w .even 2 * ((∑ j : Fin (A + 1), B / (j.val : ℝ)) ^ 2 * W) :=
    hraw.trans (mul_le_mul_of_nonneg_left hfinite (by positivity))
  have hs' := (le_div_iff₀ h0).mpr (show S * (w .even 0 : ℝ) ≤ _ from
    (mul_comm S _).le.trans hs)
  rw [hp]
  change S / Z ≤ (((w .even 2 : ℝ) / w .even 0) * (N : ℝ)) *
    (∑ j : Fin (A + 1), B / (j.val : ℝ)) ^ 2 / G
  apply (div_le_iff₀ hZ).mpr
  convert hs' using 1
  rw [hz]
  field_simp [hG.ne', (Nat.cast_pos.mpr hN : (0 : ℝ) < N).ne', h0.ne']

private theorem black_normalizer_bounds
    (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c) (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ L > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (∀ i j : ℕ, i ≤ n - K n → j ≤ K n + 1 → ε * n ≤ (i : ℝ) + j →
        (normalizer (paperOffspringWeights n (K n) .even) i (j - 1) : ℝ) ≤
          C / (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      L / (n : ℝ) ^ (1 / 4 : ℝ) ≤
        (normalizer (paperOffspringWeights n (K n) .even) (n - K n) (K n + 1) : ℝ) := by
  let u := min (ε / 2) (1 / 2)
  have hu : 0 < u := lt_min (half_pos hε) (by norm_num)
  have hu1 : u ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let m (n : ℕ) := ⌊u * (n : ℝ)⌋₊
  let N n := n - K n
  let A n := K n + 1
  let r (n : ℕ) := (n : ℝ) ^ (1 / 4 : ℝ)
  let d := Real.sqrt (c * u) / 2
  let D := Real.sqrt c + 1
  let g := normalDensity 1 0 / 2
  have hd : 0 < d := half_pos (Real.sqrt_pos.mpr (mul_pos hc hu))
  have hD : 0 < D := by dsimp [D]; positivity
  have hg : 0 < g := half_pos (normalDensity_pos one_pos 0)
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hKt : Tendsto K atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    apply ((Real.tendsto_sqrt_atTop.comp hnR).atTop_mul_pos hc hscale).congr'
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn).ne'
  have hzero := finiteScale_ratio_zero hscale
  have hA0 : Tendsto (fun n => (A n : ℝ) / n) atTop (𝓝 0) := by
    simpa only [A, Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      hzero.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnR)
  have hNr := finiteScale_sub_ratio K hK hscale
  have hmr : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu.le).comp hnR
  have hDL := blackScale_quarter K m hK hscale hmr
  have hDU := blackScale_quarter K N hK hscale hNr
  rw [mul_one] at hDU
  refine ⟨(normalDensity 1 0 + g) / d, div_pos (add_pos (normalDensity_pos one_pos _) hg) hd,
    g / D, div_pos hg hD, ?_⟩
  filter_upwards [eventually_valid K hK, hnR.eventually_gt_atTop 0,
    hA0.eventually (gt_mem_nhds hu), hNr.eventually (lt_mem_nhds (show u < 1 from
      (min_le_right _ _).trans_lt (by norm_num))), hDL.eventually (lt_mem_nhds (show d < _ by
      dsimp [d]; linarith [Real.sqrt_pos.mpr (mul_pos hc hu)])),
    hDU.eventually (gt_mem_nhds (show Real.sqrt c < D by dsimp [D]; linarith)),
    lemma3_9 K hK hKt hzero hu hu1 g hg] with n hk hn ha hN hdlo hDhi hLLT
  have hr : 0 < r n := Real.rpow_pos_of_pos hn _
  have ha' : (A n : ℝ) ≤ u * n := by
    exact le_of_lt ((div_lt_iff₀ hn).mp ha)
  have hN' : u * (n : ℝ) ≤ N n := by
    exact le_of_lt ((lt_div_iff₀ hn).mp hN)
  have hdlo' : d * r n ≤ paperBlackScale n (K n) (m n) :=
    ((lt_div_iff₀ hr).mp hdlo).le
  have hDhi' : paperBlackScale n (K n) (N n) ≤ D * r n :=
    ((div_lt_iff₀ hr).mp hDhi).le
  constructor
  · intro i j hi hj hlarge
    have huε : u + u ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
    have hi' : u * (n : ℝ) ≤ i := by
      have hj' : (j : ℝ) ≤ (A n : ℝ) := by exact_mod_cast hj
      nlinarith only [ha', hlarge, hj', mul_nonneg (sub_nonneg.mpr huε) hn.le]
    have hm : m n ≤ i := Nat.floor_le_of_le hi'
    have hmono : paperBlackScale n (K n) (m n) ≤ paperBlackScale n (K n) i := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm)
      change 0 ≤ LongCycleFactorization.variance (parameter (n - K n) (K n + 1) .even)
      have hpar := parameter_lt_one (Nat.sub_pos_of_lt hk.2) (Nat.succ_pos (K n)) .even
      rw [variance_eq hpar]
      have hpar' : (parameter (n - K n) (K n + 1) .even : ℝ) < 1 := by exact_mod_cast hpar
      positivity
    have hLL := (abs_lt.mp (hLLT i hi' (hi.trans (Nat.sub_le ..)) ((j - 1 : ℕ) : ℤ))).2
    rw [paperWalk_atom_real_eq hk.2] at hLL
    have hcent (x : ℝ) : normalDensity 1 x ≤ normalDensity 1 0 := by
      simpa [normalDensity] using (normalDensity_le (v := (1 : ℝ)) (by norm_num) x)
    have hbound : paperBlackScale n (K n) i *
        (normalizer (paperOffspringWeights n (K n) .even) i (j - 1) : ℝ) ≤ normalDensity 1 0 + g :=
      le_of_lt (by
        have hcenter := hcent (((((j - 1 : ℕ) : ℤ) : ℝ) -
          (i : ℝ) * paperOffspringMean n (K n) .even) / paperBlackScale n (K n) i)
        linarith only [hLL, hcenter])
    apply (le_div_iff₀ hr).mpr
    apply (le_div_iff₀ hd).mpr
    calc
      _ = (d * r n) * (normalizer (paperOffspringWeights n (K n) .even) i (j - 1) : ℝ) := by
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hdlo'.trans hmono) (by positivity)).trans hbound
  · have hLL := (abs_lt.mp (hLLT (N n) hN' (Nat.sub_le ..) (A n))).1
    rw [paperWalk_atom_real_eq hk.2] at hLL
    have hmean : ((A n : ℤ) : ℝ) = (N n : ℝ) * paperOffspringMean n (K n) .even := by
      simp only [A, N, paperOffspringMean, Nat.cast_add, Nat.cast_one]
      field_simp [show ((n - K n : ℕ) : ℝ) ≠ 0 by exact_mod_cast (Nat.sub_pos_of_lt hk.2).ne']
      push_cast
      rfl
    rw [← hmean, sub_self, zero_div] at hLL
    have hbound : g ≤ paperBlackScale n (K n) (N n) *
        (normalizer (paperOffspringWeights n (K n) .even) (N n) (A n) : ℝ) := by
      dsimp only [g] at hLL ⊢
      linarith
    apply (div_le_iff₀ hr).mpr
    apply (div_le_iff₀ hD).mpr
    calc
      _ ≤ (D * r n) *
          (normalizer (paperOffspringWeights n (K n) .even) (N n) (A n) : ℝ) :=
        hbound.trans (mul_le_mul_of_nonneg_right hDhi' (by positivity))
      _ = _ := by dsimp only [N, A]; ring

private theorem reciprocal_fin_bound {A n : ℕ} (hA : 0 < A) (hn : A ≤ n) :
    (∑ j : Fin (A + 1), ((j.val : ℝ)⁻¹)) ≤ 1 + Real.log n := by
  have he : (∑ j : Fin (A + 1), ((j.val : ℝ)⁻¹)) = (harmonic A : ℝ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, inv_zero, zero_add, Fin.val_succ]
    rw [harmonic, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rfl
  rw [he]
  exact (harmonic_le_one_add_log A).trans
    (add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hA) (Nat.cast_le.mpr hn)))

private theorem eventually_binary_weight_ratio
    (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop,
      ((paperOffspringWeights n (K n) .even 2 : ℝ) / paperOffspringWeights n (K n) .even 0) *
        (n - K n : ℕ) ≤ (3 / 2) * (c + 1) ^ 2 := by
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt := Real.tendsto_sqrt_atTop.comp hnR
  have hA : Tendsto (fun n => ((K n : ℝ) + 1) / Real.sqrt n) atTop (𝓝 c) := by
    simpa only [add_div, add_zero, Function.comp_apply] using hscale.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt)
  filter_upwards [eventually_valid K hK, hnR.eventually_gt_atTop 0,
    hA.eventually (gt_mem_nhds (show c < c + 1 by linarith))] with n hk hn ha
  let p := parameter (n - K n) (K n + 1) .even
  have hp : (0 : ℝ) ≤ p := NNReal.coe_nonneg _
  have he : (p : ℝ) * Real.sqrt n ≤ ((K n : ℝ) + 1) / Real.sqrt n := by
    calc
      _ ≤ (((K n : ℝ) + 1) / n) * Real.sqrt n := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        rw [show (p : ℝ) = _ from blackParameter_eq hk.2.le]
        exact div_le_div_of_nonneg_left (by positivity) hn (by linarith)
      _ = _ := by
        field_simp [hn.ne', (Real.sqrt_pos.mpr hn).ne']
        exact Real.sq_sqrt hn.le
  change ((row p 2 : ℝ) / row p 0) * (n - K n : ℕ) ≤ _
  rw [coe_row, coe_row]
  have hw : (Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ 2 * (3 / 2)) /
      Real.exp (-(p : ℝ)) = (3 / 2) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ 2 := by
    field_simp [Real.exp_ne_zero]
  norm_num only [Nat.cast_ofNat, pow_zero, mul_one, Nat.factorial_succ, Nat.factorial_zero,
    Nat.reduceMul, Nat.cast_one, Nat.cast_zero, zero_add, div_one, one_pow, zero_add]
  rw [hw]
  calc
    _ ≤ (3 / 2) * ((p : ℝ) * Real.sqrt n) ^ 2 := by
      rw [mul_pow (p : ℝ) (Real.sqrt n), Real.sq_sqrt hn.le, mul_assoc]
      have h_exp : (p : ℝ) * Real.exp (-(p : ℝ)) ≤ p :=
        mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) h_exp 2) (Nat.cast_le.mpr (Nat.sub_le n (K n)))
          (Nat.cast_nonneg _) (sq_nonneg _)) (by norm_num)
    _ ≤ _ := by
      gcongr
      exact he.trans ha.le

private theorem tendsto_log_factor :
    Tendsto (fun n : ℕ => (1 + Real.log n) ^ 2 / (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hnR
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hp).add
    (((isLittleO_log_rpow_atTop (r := 1 / 8) (by norm_num)).comp_tendsto hnR).tendsto_div_nhds_zero)).pow 2
  simp only [add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  apply h.congr
  intro n
  change (1 / (n : ℝ) ^ (1 / 8 : ℝ) + Real.log n / (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = _
  rw [← add_div, div_pow, pow_two ((n : ℝ) ^ (1 / 8 : ℝ)),
    ← Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num)]
  norm_num

end N7

/-- Lemma 3.15. The marked-fringe count sum bounds the probability of two
macroscopic children at a black vertex. -/
theorem lemma3_15 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => paperTreeProbability (paperTreeLaw n (K n))
      {t | ¬ paperTwoLargeChildren (ε * n) t}) atTop (𝓝 1) := by
  let P n := paperTreeLaw n (K n)
  let A (n : ℕ) := {t | paperTwoLargeChildren (ε * n) t}
  let G := {t | paperBlackDegreesAtMostTwo t}
  let r (n : ℕ) := (n : ℝ) ^ (1 / 4 : ℝ)
  obtain ⟨C, hC, L, hL, hCL⟩ := N7.black_normalizer_bounds K hK hc hscale hε
  let M := (3 / 2) * (c + 1) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  have ht := N7.tendsto_log_factor.const_mul (M * C ^ 2 / L)
  rw [mul_zero] at ht
  have hsmall : Tendsto (fun n => paperTreeProbability (P n) (G ∩ A n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ ht
    filter_upwards [N7.eventually_valid K hK, hCL, N7.eventually_binary_weight_ratio K hK hscale]
      with n hk hb hw
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk.2)
    have hr : 0 < r n := Real.rpow_pos_of_pos hn _
    have hb' := N7.treeProbability_binary_le hk.2 (ε * n) (C / r n) (div_nonneg hC.le hr.le) hb.1
    let B := (normalizer (paperOffspringWeights n (K n) .even) (n - K n) (K n + 1) : ℝ)
    have hB : 0 < B := (div_pos hL hr).trans_le hb.2
    have hs : (∑ j : Fin (K n + 1 + 1), (C / r n) / (j.val : ℝ)) ≤
        (C / r n) * (1 + Real.log n) := by
      simp only [div_eq_mul_inv (a := C / r n), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (N7.reciprocal_fin_bound (Nat.succ_pos _) (by omega))
        (div_nonneg hC.le hr.le)
    have hs0 : 0 ≤ ∑ j : Fin (K n + 1 + 1), (C / r n) / (j.val : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ _ := hb'
      _ ≤ M * ((C / r n) * (1 + Real.log n)) ^ 2 / (L / r n) := by
        have hprod := mul_le_mul hw (pow_le_pow_left₀ hs0 hs 2) (sq_nonneg _) hM.le
        exact div_le_div₀ (mul_nonneg hM.le (sq_nonneg _)) hprod (div_pos hL hr) hb.2
      _ = _ := by
        change _ = (M * C ^ 2 / L) * ((1 + Real.log n) ^ 2 / r n)
        field_simp [hr.ne', hL.ne']
  have hdeg := lemma3_13 K hK hc hscale
  have hcompl : Tendsto (fun n => paperTreeProbability (P n) Gᶜ) atTop (𝓝 0) := by
    simpa only [treeProbability_compl, sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hdeg
  have hbad : Tendsto (fun n => paperTreeProbability (P n) (A n)) atTop (𝓝 0) := by
    have h := hsmall.add hcompl
    rw [add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (Eventually.of_forall fun n => ?_) h
    let : MeasurableSpace PlaneTree := ⊤
    simp only [paperTreeProbability, ← PMF.toMeasure_apply_eq_toOuterMeasure]
    apply (measureReal_mono (s₂ := (G ∩ A n) ∪ Gᶜ) ?_).trans (measureReal_union_le _ _)
    intro t ht
    by_cases h : t ∈ G
    · exact Or.inl ⟨h, ht⟩
    · exact Or.inr h
  change Tendsto (fun n => paperTreeProbability (P n) (A n)ᶜ) atTop (𝓝 1)
  simpa only [treeProbability_compl, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hbad

namespace N7

private theorem paperWalk_atom_neg (n k : ℕ) (r : VertexType) (m : ℕ) {j : ℤ} (hj : j < 0) :
    paperWalkSumLaw n k r m {j} = 0 := by
  change sumMeasureZ _ _ _ = _
  rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rw [show (fun x : Fin m → ℕ => ∑ i, (x i : ℤ)) ⁻¹' {j} = ∅ by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false]
    exact iff_false_intro fun h => hj.not_ge (h ▸ Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _),
    measure_empty]

private theorem bridgePrefixObservation_density {n k : ℕ} (hk : k < n)
    (a : ℝ≥0) (ha : a ≤ 1) (hd : paperBlackScale n k n ≠ 0) (hD : paperWhiteScale n k ≠ 0) :
    (bridgePrefixObservation n k a : Measure (D (a : ℝ) (ℝ × ℝ))) =
      (paperFiniteHorizonWalkLaw n k a : Measure (D (a : ℝ) (ℝ × ℝ))).withDensity
        (fun p => prefixSuffixMass n k a p /
          (twoCoordinateNormalizer (paperOffspringWeights n k) (n - k) (k + 1) (n - k - 1) : ℝ≥0∞)) := by
  let N := n - k
  let m := ⌊(N : ℝ) * (a : ℝ)⌋₊
  let A := k + 1
  let B := N - 1
  let w := paperOffspringWeights n k
  let _ : MeasurableSpace (TwoCoordinateBridge N A B) := ⊤
  have hm : m ≤ N := by
    have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
    simpa [m] using Nat.floor_mono (mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg N))
  have hpos := twoCoordinateNormalizer_pos_of_countNormalizer_pos _ (borelCountNormalizer_pos hk)
  have heq : bridgePrefixObservation n k a =
      ⟨(twoCoordinateLaw w N A B hpos).toMeasure.map (fun p =>
        prefixObservation n k a (JointBridgeLimitPrefixAux.extendPair p.val)), inferInstance⟩ := by
    unfold bridgePrefixObservation
    exact dite_eq_left hk
  rw [heq]
  obtain ⟨Q, hQ, hQl⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi
    (fun _ => paperOffspring n k .even) (fun _ => paperOffspring n k .odd) n
  have hw : (fun r : VertexType => if r = .even then stepWeights (paperOffspring n k .even)
      else stepWeights (paperOffspring n k .odd)) = w := by
    have he (r : VertexType) : stepWeights (paperOffspring n k r) = w r := by
      funext j
      apply ENNReal.coe_injective
      rw [stepWeights, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), paperOffspring_atom hk]
    funext r
    cases r
    · exact (ite_eq_left rfl).trans (he .even)
    · exact (ite_eq_right (by decide : VertexType.odd ≠ .even)).trans (he .odd)
  have hrow : (paperPairSequenceLaw n k : Measure (ℕ → ℕ × ℕ)) = _ := hQl
  change _ = (Measure.map (prefixObservation n k a)
    (paperPairSequenceLaw n k : Measure (ℕ → ℕ × ℕ))).withDensity _
  rw [hrow]
  apply JointBridgeLimitPrefixAux.density_of_finite_prefix Q w (hw ▸ hQ) hm hpos
    (prefixObservation n k a) (prefixObservation_dep n k a)
    _ ((measurable_prefixSuffixMass n k a).div_const _)
  intro x
  let h := ∑ i ∈ Finset.range m, (x i).1
  let j := ∑ i ∈ Finset.range m, (x i).2
  have hs := prefixObservation_sums n k a x ⟨a, a.coe_nonneg, le_rfl⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← Nat.cast_sum] at hs
  change prefixObservation n k a x _ =
    (((h : ℝ) - (a : ℝ) * k) / paperBlackScale n k n,
      ((j : ℝ) - m) / paperWhiteScale n k) at hs
  unfold prefixSuffixMass
  dsimp only
  rw [hs]
  have hh : round ((a : ℝ) * k + paperBlackScale n k n *
      (((h : ℝ) - a * k) / paperBlackScale n k n)) = (h : ℤ) := by
    rw [mul_div_cancel₀ _ hd, add_sub_cancel]
    simp
  have hj : round (paperWhiteScale n k * (((j : ℝ) - m) / paperWhiteScale n k)) =
      (j : ℤ) - m := by
    rw [mul_div_cancel₀ _ hD, ← Int.cast_natCast, ← Int.cast_natCast (R := ℝ) m,
      ← Int.cast_sub, round_intCast]
  rw [hh, hj]
  change _ = if h ≤ A ∧ j ≤ B then
    (twoCoordinateNormalizer w (N - m) (A - h) (B - j) : ℝ≥0∞) /
      (twoCoordinateNormalizer w N A B : ℝ≥0∞) else 0
  by_cases hx : h ≤ A
  · rw [ite_eq_left (show 0 ≤ (A : ℤ) - h by omega),
      show ((A : ℤ) - h).toNat = A - h from by omega,
      grouped_endpoint_mass, paperWalk_atom_eq hk .even]
    rw [show -1 - ((j : ℤ) - m) + (N - m : ℕ) = ((N : ℤ) - 1) - j by
      rw [Nat.cast_sub hm]; ring]
    by_cases hz : j ≤ B
    · have hB : 0 < N := Nat.sub_pos_of_lt hk
      have hcast : ((N : ℤ) - 1) - j = ((B - j : ℕ) : ℤ) := by
        dsimp only [B] at hz ⊢
        rw [Nat.cast_sub hz, Nat.cast_sub hB]
        norm_num
      rw [hcast, paperWalk_atom_eq hk .odd]
      simp only [ite_eq_left (show h ≤ A ∧ j ≤ B from ⟨hx, hz⟩)]
      rw [twoCoordinateNormalizer_eq_mul w (N - m), twoCoordinateNormalizer_eq_mul w N]
      dsimp only [w, N, m, A, B]
      simp only [ENNReal.coe_mul]
    · have hneg : ((N : ℤ) - 1) - j < 0 := by dsimp [B] at hz; omega
      rw [paperWalk_atom_neg n k .odd _ hneg]
      rw [mul_zero, ENNReal.zero_div, ite_eq_right (show ¬ (h ≤ A ∧ j ≤ B) from fun h => hz h.2)]
  · rw [ite_eq_right (show ¬ 0 ≤ (A : ℤ) - h by omega), ENNReal.zero_div,
      ite_eq_right (show ¬ (h ≤ A ∧ j ≤ B) from fun h => hx h.1)]

private theorem round_error (x : ℝ) : |(round x : ℝ) - x| ≤ 1 / 2 := by
  rw [abs_sub_comm]
  exact abs_sub_round x

private theorem round_error_div_tendsto_zero (x d : ℕ → ℝ)
    (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => ((round (x n) : ℝ) - x n) / d n) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop hd)
  filter_upwards [hd.eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (round_error _) hn.le

private noncomputable def paperPrefixDensity (c : ℝ) (a : ℝ≥0)
    (p : D (a : ℝ) (ℝ × ℝ)) : ℝ≥0∞ :=
  let q := p ⟨a, a.coe_nonneg, le_rfl⟩
  ENNReal.ofReal (BGW.ContinuumTrees.BrownianD.prefixDensity 1 a q.1 *
    (igDensity c (1 - a) (-q.2) / igDensity c 1 0))

private theorem measurable_paperPrefixDensity (c : ℝ) (a : ℝ≥0) :
    Measurable (paperPrefixDensity c a) := by
  have hb : Measurable (BGW.ContinuumTrees.BrownianD.prefixDensity 1 a) := by
    unfold BGW.ContinuumTrees.BrownianD.prefixDensity
    fun_prop
  have hw : Measurable (fun x : ℝ => igDensity c (1 - a) (-x) / igDensity c 1 0) :=
    ((LevyLaw.measurable_density c (1 - a)).comp measurable_neg).div_const _
  exact ENNReal.measurable_ofReal.comp
    ((hb.comp (measurable_eval _).fst).mul (hw.comp (measurable_eval _).snd))

private theorem black_prefix_density_formula {a : ℝ} (ha : a < 1) (x : ℝ) :
    BGW.ContinuumTrees.BrownianD.prefixDensity 1 a x =
      (Real.sqrt (1 - a))⁻¹ * normalDensity 1 (-x / Real.sqrt (1 - a)) / normalDensity 1 0 := by
  have hu : 0 < 1 - a := sub_pos.mpr ha
  rw [BGW.ContinuumTrees.BrownianD.prefixDensity_eq one_ne_zero ha]
  simp only [NNReal.coe_one, one_pow, mul_one, normalDensity, zero_pow (by decide : (2 : ℕ) ≠ 0),
    neg_zero, zero_div, Real.exp_zero]
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  have hs : ((1 - a) ^ (1 / 2 : ℝ)) ^ 2 = 1 - a := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hu.le]
  rw [div_pow, hs]
  have hp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hp]

private theorem tendsto_prefixSuffixDensity
    (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hs : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    {a : ℝ≥0} (ha1 : a < 1)
    (p : ℕ → D (a : ℝ) (ℝ × ℝ)) (f : D (a : ℝ) (ℝ × ℝ))
    (hf : Tendsto p atTop (𝓝 f)) :
    Tendsto (fun n => prefixSuffixMass n (K n) a (p n) /
      (twoCoordinateNormalizer (paperOffspringWeights n (K n)) (n - K n) (K n + 1)
        (n - K n - 1) : ℝ≥0∞)) atTop (𝓝 (paperPrefixDensity c a f)) := by
  let e : Icc (0 : ℝ) (a : ℝ) := ⟨a, a.coe_nonneg, le_rfl⟩
  let u := 1 - (a : ℝ)
  let N (n : ℕ) := n - K n
  let m n := N n - ⌊(N n : ℝ) * (a : ℝ)⌋₊
  let Dn n := paperWhiteScale n (K n)
  let d n := paperBlackScale n (K n) n
  let dM n := paperBlackScale n (K n) (m n)
  let dN n := paperBlackScale n (K n) (N n)
  let X n := (p n e).1
  let Y n := (p n e).2
  let H n : ℤ := ((K n + 1 : ℕ) : ℤ) - round ((a : ℝ) * K n + d n * X n)
  let b n : ℤ := -1 - round (Dn n * Y n)
  let j n : ℤ := H n - ⌊u * (K n : ℝ)⌋
  have ha : (a : ℝ) < 1 := ha1
  have hu : 0 < u := sub_pos.mpr ha
  have hX : Tendsto X atTop (𝓝 (f e).1) := continuous_fst.continuousAt.tendsto.comp
    (((lipschitzWith_one_eval_right a.coe_nonneg).continuous).continuousAt.tendsto.comp hf)
  have hY : Tendsto Y atTop (𝓝 (f e).2) := continuous_snd.continuousAt.tendsto.comp
    (((lipschitzWith_one_eval_right a.coe_nonneg).continuous).continuousAt.tendsto.comp hf)
  have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hnR
  have hquarter : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hnR
  have hnn : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hnR.eventually_gt_atTop 0] with n hn
    exact (div_self hn.ne').symm
  have hda := blackScale_quarter K id hK hs hnn
  rw [mul_one] at hda
  have hdt : Tendsto d atTop atTop := by
    apply (hquarter.atTop_mul_pos (Real.sqrt_pos.mpr hc) hda).congr'
    filter_upwards [hquarter.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  have hDt := whiteScale_top K hK hc hs
  have hm n : |(m n : ℝ) - u * (N n : ℝ)| ≤ 2 := by
    have hmN : ⌊(N n : ℝ) * (a : ℝ)⌋₊ ≤ N n := by
      apply Nat.floor_le_of_le
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) ha.le
    have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (N n)) a.coe_nonneg)
    have hfu := Nat.sub_one_lt_floor ((N n : ℝ) * a)
    dsimp only [m, u]
    rw [Nat.cast_sub hmN, abs_le]
    constructor <;> linarith
  have hml := runningLength_ratio K m hK hs (Eventually.of_forall hm)
  have hdm := blackScale_quarter K m hK hs hml
  have hdN := blackScale_quarter K N hK hs (finiteScale_sub_ratio K hK hs)
  rw [mul_one] at hdN
  have hMd : Tendsto (fun n => d n / dM n) atTop (𝓝 ((Real.sqrt u)⁻¹)) := by
    have h := hda.div hdm (Real.sqrt_pos.mpr (mul_pos hc hu)).ne'
    have he : Real.sqrt c / Real.sqrt (c * u) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_mul hc.le]
      field_simp [(Real.sqrt_pos.mpr hc).ne', (Real.sqrt_pos.mpr hu).ne']
    rw [he] at h
    apply h.congr'
    filter_upwards [hquarter.eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ hn.ne' _ _
  have hNd : Tendsto (fun n => dN n / d n) atTop (𝓝 1) := by
    have h := hdN.div hda (Real.sqrt_pos.mpr hc).ne'
    rw [div_self (Real.sqrt_pos.mpr hc).ne'] at h
    apply h.congr'
    filter_upwards [hquarter.eventually_gt_atTop 0] with n hn
    exact div_div_div_cancel_right₀ hn.ne' _ _
  have hdiv : Tendsto (fun n => (d n) / (n : ℝ) ^ (3 / 8 : ℝ)) atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (3 / 8 : ℝ))
        atTop (𝓝 0) := by
      apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hnR).congr'
      filter_upwards [hnR.eventually_gt_atTop 0] with n hn
      change (n : ℝ) ^ (-(1 / 8) : ℝ) = _
      rw [show (-(1 / 8) : ℝ) = 1 / 4 - 3 / 8 by norm_num, Real.rpow_sub hn]
    have h := hda.mul hq
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hquarter.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
    rfl
  have hH : Tendsto (fun n => ((H n : ℝ) - u * K n) / d n) atTop (𝓝 (-(f e).1)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hdt).sub
      (hX.add (round_error_div_tendsto_zero (fun n => (a : ℝ) * K n + d n * X n) d hdt))
    simp only [add_zero, zero_sub] at h
    apply h.congr'
    filter_upwards [hdt.eventually_gt_atTop 0] with n hn
    simp only [H, Int.cast_sub, u]
    push_cast
    change 1 / d n - (X n + ((round _ : ℝ) - _) / d n) = _
    field_simp
    ring
  have hHt : ∀ᶠ n in atTop, 0 ≤ H n := by
    have ht : Tendsto (fun n => d n / Real.sqrt n) atTop (𝓝 0) := by
      have hh : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt n)
          atTop (𝓝 0) := by
        apply ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hnR).congr'
        filter_upwards [hnR.eventually_gt_atTop 0] with n hn
        change (n : ℝ) ^ (-(1 / 4) : ℝ) = _
        rw [show (-(1 / 4) : ℝ) = 1 / 4 - 1 / 2 by norm_num, Real.rpow_sub hn, Real.sqrt_eq_rpow]
      have h := hda.mul hh
      rw [mul_zero] at h
      apply h.congr'
      filter_upwards [hquarter.eventually_gt_atTop 0] with n hn
      field_simp [hn.ne']
      rfl
    have hh := ((hH.mul ht).add (hs.const_mul u))
    simp only [mul_zero, zero_add] at hh
    have hH' : Tendsto (fun n => (H n : ℝ) / Real.sqrt n) atTop (𝓝 (u * c)) := by
      apply hh.congr'
      filter_upwards [hdt.eventually_gt_atTop 0] with n hn
      field_simp
      ring
    filter_upwards [hH'.eventually (lt_mem_nhds (mul_pos hu hc)), hsqrt.eventually_gt_atTop 0]
      with n hh hn
    exact_mod_cast ((div_pos_iff_of_pos_right hn).mp hh).le
  have hj : ∀ᶠ n in atTop, |(j n : ℝ)| ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
    let r (n : ℕ) := (n : ℝ) ^ (3 / 8 : ℝ)
    have hrt : Tendsto r atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp hnR
    have h := (hH.mul hdiv).abs.add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hrt)
    simp only [mul_zero, abs_zero, zero_add] at h
    filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),
      hrt.eventually_gt_atTop 0, hdt.eventually_gt_atTop 0] with n hn hr hd
    have hf' : |u * (K n : ℝ) - (⌊u * (K n : ℝ)⌋ : ℤ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (u * (K n : ℝ))]
    have hh : |((H n : ℝ) - u * K n) / d n * (d n / r n)| =
        |(H n : ℝ) - u * K n| / r n := by
      rw [show ((H n : ℝ) - u * K n) / d n * (d n / r n) =
        ((H n : ℝ) - u * K n) / r n by field_simp [hd.ne'], abs_div, abs_of_pos hr]
    change _ + 1 / r n < 1 at hn
    rw [hh, ← add_div, div_lt_iff₀ hr, one_mul] at hn
    dsimp only [j]
    rw [Int.cast_sub]
    exact (abs_sub_le (H n : ℝ) (u * K n) (⌊u * (K n : ℝ)⌋ : ℤ)).trans
      ((add_le_add (le_refl _) hf').trans hn.le)
  have hx : Tendsto (fun n => (((H n).toNat : ℝ) -
      (m n : ℝ) * paperOffspringMean n (K n) .even) / dM n)
      atTop (𝓝 (-(f e).1 / Real.sqrt u)) := by
    have ht := ((center_difference K m hK hs (Eventually.of_forall hm)).div_atTop hdt)
    have hh := (hH.sub ht).mul hMd
    simp only [sub_zero, div_eq_mul_inv] at hh ⊢
    apply hh.congr'
    filter_upwards [hHt, hdt.eventually_gt_atTop 0] with n hn hd
    have hcast : ((H n).toNat : ℝ) = (H n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hcast]
    change _ = _
    simp only [← div_eq_mul_inv]
    field_simp
    ring
  have hb : Tendsto (fun n => (b n : ℝ) / Dn n) atTop (𝓝 (-(f e).2)) := by
    have h := ((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop hDt).sub
      (hY.add (round_error_div_tendsto_zero (fun n => Dn n * Y n) Dn hDt))
    simp only [add_zero, zero_sub] at h
    apply h.congr'
    filter_upwards [hDt.eventually_gt_atTop 0] with n hn
    simp only [b, Int.cast_sub, Int.cast_neg, Int.cast_one]
    change -1 / Dn n - (Y n + ((round _ : ℝ) - _) / Dn n) = _
    have hn' : 0 < Dn n := hn
    field_simp [hn'.ne']
    ring
  have hy : Tendsto (fun n => ((b n : ℝ) + m n) / Dn n - c * u) atTop (𝓝 (-(f e).2)) := by
    have h := (hb.add (tendsto_length_div_whiteScale K m hK hc hs hml)).sub (tendsto_const_nhds (x := c * u))
    rw [add_sub_cancel_right] at h
    simpa only [add_div] using h
  have hlen : ∀ᶠ n : ℕ in atTop, (u / 2) * (n : ℝ) ≤ (m n : ℝ) ∧ m n ≤ n := by
    filter_upwards [hml.eventually (lt_mem_nhds (half_lt_self hu)), hnR.eventually_gt_atTop 0]
      with n hn hpos
    exact ⟨((lt_div_iff₀ hpos).mp hn).le, (Nat.sub_le ..).trans (Nat.sub_le ..)⟩
  have hwindow : ∀ᶠ n in atTop, |(j n : ℝ)| ≤ (n : ℝ) ^ (3 / 8 : ℝ) ∧
      (H n).toNat = paperWhiteWindowLength (K n) u (j n) := by
    filter_upwards [hj] with n hn
    exact ⟨hn, by simp only [paperWhiteWindowLength, j, add_sub_cancel]⟩
  have hnum := tendsto_grouped_endpoint_mass K hK hc hu (half_pos hu)
    ((half_lt_self hu).le.trans (sub_le_self 1 a.coe_nonneg)) hs m
    (fun n => (H n).toNat) b j hlen hwindow hx hy
  have hden := tendsto_bridge_cell_mass K hK hc hs
  have hratio := hNd.mul hMd
  rw [one_mul] at hratio
  have ht := (hratio.mul hnum).div hden
    (mul_pos (normalDensity_pos one_pos 0) (LevyLaw.density_one_zero_pos hc)).ne'
  have hlimit : ((Real.sqrt u)⁻¹ * (normalDensity 1 (-(f e).1 / Real.sqrt u) *
    igDensity c u (-(f e).2))) / (normalDensity 1 0 * igDensity c 1 0) =
      BGW.ContinuumTrees.BrownianD.prefixDensity 1 a (f e).1 *
        (igDensity c (1 - a) (-(f e).2) / igDensity c 1 0) := by
    rw [black_prefix_density_formula ha]
    dsimp only [u]
    ring
  rw [hlimit] at ht
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
  filter_upwards [eventually_valid K hK, hHt, hdt.eventually_gt_atTop 0,
    hDt.eventually_gt_atTop 0, hlen] with n hk hHn hd hD hlen
  have hdmp : 0 < dM n := Real.sqrt_pos.mpr (mul_pos
    (variance_pos (parameter_pos (Nat.sub_pos_of_lt hk.2) (Nat.succ_pos _) .even)
      (parameter_lt_one (Nat.sub_pos_of_lt hk.2) (Nat.succ_pos _) .even))
    ((mul_pos (half_pos hu) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk.2))).trans_le hlen.1))
  have hdnp : 0 < dN n := Real.sqrt_pos.mpr (mul_pos
    (variance_pos (parameter_pos (Nat.sub_pos_of_lt hk.2) (Nat.succ_pos _) .even)
      (parameter_lt_one (Nat.sub_pos_of_lt hk.2) (Nat.succ_pos _) .even))
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk.2)))
  have hmass : (paperPairSequenceLaw n (K n) : Measure (ℕ → ℕ × ℕ))
      {z | paperWalkCode (N n) z = (((K n + 1 : ℕ) : ℤ), -1)} =
    (twoCoordinateNormalizer (paperOffspringWeights n (K n)) (N n) (K n + 1)
      (N n - 1) : ℝ≥0∞) := by
    rw [grouped_endpoint_mass, paperWalk_atom_eq hk.2 .even,
      show (-1 : ℤ) + (N n : ℕ) = ((N n - 1 : ℕ) : ℤ) from by
        rw [Nat.cast_sub (Nat.sub_pos_of_lt hk.2)]; norm_num; ring,
      paperWalk_atom_eq hk.2 .odd, twoCoordinateNormalizer_eq_mul, ENNReal.coe_mul]
  have hw := twoCoordinateNormalizer_pos_of_countNormalizer_pos _
    (borelCountNormalizer_pos hk.2)
  let M := (paperPairSequenceLaw n (K n) : Measure (ℕ → ℕ × ℕ))
    {z | paperWalkCode (m n) z = (((H n).toNat : ℤ), b n)}
  let Z : ℝ≥0 := twoCoordinateNormalizer (paperOffspringWeights n (K n)) (N n) (K n + 1) (N n - 1)
  have he : prefixSuffixMass n (K n) a (p n) = M := ite_eq_left hHn
  change ENNReal.ofReal ((dN n / d n * (d n / dM n)) *
    (dM n * Dn n * M.toReal) / (dN n * Dn n *
      ((paperPairSequenceLaw n (K n) : Measure (ℕ → ℕ × ℕ))
        {z | paperWalkCode (N n) z = (((K n + 1 : ℕ) : ℤ), -1)}).toReal)) =
    prefixSuffixMass n (K n) a (p n) / (Z : ℝ≥0∞)
  rw [hmass, he]
  change ENNReal.ofReal ((dN n / d n * (d n / dM n)) *
    (dM n * Dn n * M.toReal) / (dN n * Dn n * (Z : ℝ≥0∞).toReal)) = M / (Z : ℝ≥0∞)
  have hcancel : (dN n / d n * (d n / dM n)) *
      (dM n * Dn n * M.toReal) / (dN n * Dn n * (Z : ℝ≥0∞).toReal) =
      M.toReal / (Z : ℝ≥0∞).toReal := by
    field_simp [hd.ne', hdmp.ne', hdnp.ne', hD.ne']
    exact mul_div_mul_left _ _ hD.ne'
  rw [hcancel, ← ENNReal.toReal_div, ENNReal.ofReal_toReal
    (ENNReal.div_ne_top (measure_ne_top _ _) (by exact_mod_cast hw.ne'))]

private theorem ig_prefix_density {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) {μ : ProbabilityMeasure DLoc} (hμ : IsIGLevyLaw c μ)
    {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) :
    let e : Icc (0 : ℝ) (a : ℝ) := ⟨a, a.coe_nonneg, le_rfl⟩
    (prefixLaw ν a ha1.le : Measure (D (a : ℝ) ℝ)) =
      (μ.map (DLoc.restrict a) : Measure (D (a : ℝ) ℝ)).withDensity
        (fun p => ENNReal.ofReal (igDensity c (1 - a) (-p e) / igDensity c 1 0)) := by
  let e : Icc (0 : ℝ) (a : ℝ) := ⟨a, a.coe_nonneg, le_rfl⟩
  let g (p : D (a : ℝ) ℝ) := igDensity c (1 - a) (-p e) / igDensity c 1 0
  let P := μ.map (DLoc.restrict a)
  have hg (p : D (a : ℝ) ℝ) : 0 ≤ g p :=
    div_nonneg (LevyLaw.density_nonneg ..) (LevyLaw.density_one_zero_pos hν.1).le
  have hm : Measurable g := (((LevyLaw.measurable_density c (1 - a)).comp
    (measurable_eval e).neg).div_const _)
  have h1 : (a : ℝ) < 1 := ha1
  obtain ⟨C, _, hC⟩ := LevyLaw.exists_uniform_density_bound (b := 1 - (a : ℝ)) hν.1 (sub_pos.mpr h1)
  have hbound p : g p ≤ C / igDensity c 1 0 :=
    div_le_div_of_nonneg_right (hC (1 - a) ⟨le_rfl, le_rfl⟩ _) (LevyLaw.density_one_zero_pos hν.1).le
  have : IsFiniteMeasure ((P : Measure (D (a : ℝ) ℝ)).withDensity (fun p => ENNReal.ofReal (g p))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ ≤ ∫⁻ _ : D (a : ℝ) ℝ, ENNReal.ofReal (C / igDensity c 1 0) ∂(P : Measure _) :=
        lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hbound p)
      _ < ∞ := by simp
  change _ = (P : Measure (D (a : ℝ) ℝ)).withDensity (fun p => ENNReal.ofReal (g p))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hF : ∃ C : ℝ, ∀ p, |F p| ≤ C :=
    ⟨‖F‖, fun p => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm p⟩
  have hm' : Measurable (fun p => ENNReal.ofReal (g p)) := ENNReal.measurable_ofReal.comp hm
  rw [integral_withDensity_eq_integral_toReal_smul hm'
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hg _), smul_eq_mul]
  change (∫ p, F p ∂Measure.map (BGW.Skorokhod.restrict h1.le) ν.toMeasure) =
    ∫ p, g p * F p ∂Measure.map (DLoc.restrict a) μ.toMeasure
  have hGF : Measurable (fun p => g p * F p) := hm.mul F.continuous.measurable
  rw [integral_map (BGW.Skorokhod.measurable_restrict _).aemeasurable
      F.continuous.measurable.aestronglyMeasurable,
    integral_map (DLoc.measurable_restrict a).aemeasurable hGF.aestronglyMeasurable,
    hν.2.2 μ hμ a (NNReal.coe_pos.mpr ha0) h1 F F.continuous hF]
  congr 1
  funext p
  change F (DLoc.restrict a p) * igDensity c (1 - a) (-DLoc.eval a p) / _ =
    (igDensity c (1 - a) (-DLoc.eval a p) / igDensity c 1 0) * F (DLoc.restrict a p)
  ring

private theorem pair_bridge_prefix_density {c : ℝ}
    {ν : ProbabilityMeasure (D 1 ℝ)} (hν : IsIGBridgeLaw c ν)
    {μ : ProbabilityMeasure DLoc} (hμ : IsIGLevyLaw c μ) {a : ℝ≥0}
    (ha0 : 0 < a) (ha1 : a < 1) :
    let Q := (((wienerD 1 a).prod (μ.map (DLoc.restrict a))).map (fun p => pairedPath p.1 p.2))
    let L := (((prefixLaw (BGW.ContinuumTrees.BrownianD.bridgeD 1) a ha1.le).prod
      (prefixLaw ν a ha1.le)).map (fun p => pairedPath p.1 p.2))
    (L : Measure (D (a : ℝ) (ℝ × ℝ))) =
      (Q : Measure (D (a : ℝ) (ℝ × ℝ))).withDensity (paperPrefixDensity c a) := by
  let e : Icc (0 : ℝ) (a : ℝ) := ⟨a, a.coe_nonneg, le_rfl⟩
  let B (p : D (a : ℝ) ℝ) := ENNReal.ofReal
    (BGW.ContinuumTrees.BrownianD.prefixDensity 1 a (p e))
  let C (p : D (a : ℝ) ℝ) := ENNReal.ofReal (igDensity c (1 - a) (-p e) / igDensity c 1 0)
  have ha : (a : ℝ) < 1 := ha1
  have hb₀ : Measurable (BGW.ContinuumTrees.BrownianD.prefixDensity 1 a) := by
    unfold BGW.ContinuumTrees.BrownianD.prefixDensity
    fun_prop
  have hB : Measurable B := ENNReal.measurable_ofReal.comp (hb₀.comp (measurable_eval e))
  have hC : Measurable C := ENNReal.measurable_ofReal.comp
    ((((LevyLaw.measurable_density c (1 - a)).comp measurable_neg).comp (measurable_eval e)).div_const _)
  have hb : (prefixLaw (BGW.ContinuumTrees.BrownianD.bridgeD 1) a ha1.le : Measure _) =
      (wienerD 1 a : Measure (D (a : ℝ) ℝ)).withDensity B :=
    BGW.ContinuumTrees.BrownianD.map_restrict_bridgeD_eq_withDensity one_ne_zero a.coe_nonneg ha
  have hw : (prefixLaw ν a ha1.le : Measure (D (a : ℝ) ℝ)) =
      (μ.map (DLoc.restrict a) : Measure (D (a : ℝ) ℝ)).withDensity C :=
    ig_prefix_density hν hμ ha0 ha1
  dsimp only
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  rw [hb, hw, prod_withDensity hB hC]
  have he : (fun p : D (a : ℝ) ℝ × D (a : ℝ) ℝ => B p.1 * C p.2) =
      paperPrefixDensity c a ∘ (fun p => pairedPath p.1 p.2) := by
    funext p
    have hn : 0 ≤ BGW.ContinuumTrees.BrownianD.prefixDensity 1 a (p.1 e) := by
      rw [black_prefix_density_formula ha]
      positivity [normalDensity_pos one_pos (-(p.1 e) / Real.sqrt (1 - a)),
        normalDensity_pos one_pos 0]
    simp only [B, C, ← ENNReal.ofReal_mul hn, Function.comp_apply,
      paperPrefixDensity, pairedPath_apply, e]
  rw [he, JointBridgeLimitPrefixAux.map_density_comp _ measurable_pairedPath
    (measurable_paperPrefixDensity c a)]
  rfl

private theorem bridge_prefix_second_map_eq {n k : ℕ} (hk : k < n)
    (a : ℝ≥0) (ha : a ≤ 1) :
    ((bridgePrefixObservation n k a).map pairSnd) =
      prefixLaw (paperBridgePathLaw n k (paperWhiteScale n k)) a ha := by
  let N := n - k
  let A := k + 1
  let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
  let w := paperOffspringWeights n k
  have hpos := twoCoordinateNormalizer_pos_of_countNormalizer_pos _ (borelCountNormalizer_pos hk)
  have hb : paperBridgePathLaw n k (paperWhiteScale n k) =
      ordinaryResidualLaw (fun _ => w) (fun _ => N) (fun _ => A) (fun _ => paperWhiteScale n k)
        n (Nat.sub_pos_of_lt hk) hpos := by
    unfold paperBridgePathLaw
    exact dite_eq_left hk
  have hM : bridgePrefixObservation n k a = ⟨(twoCoordinateLaw w N A (N - 1) hpos).toMeasure.map
      (fun p => prefixObservation n k a (JointBridgeLimitPrefixAux.extendPair p.val)), inferInstance⟩ := by
    unfold bridgePrefixObservation
    exact dite_eq_left hk
  apply ProbabilityMeasure.toMeasure_injective
  rw [hM, hb, prefixLaw]
  simp only [ProbabilityMeasure.toMeasure_map]
  have hmap :
      (ordinaryResidualLaw (fun _ => w) (fun _ => N) (fun _ => A) (fun _ => paperWhiteScale n k)
        n (Nat.sub_pos_of_lt hk) hpos : Measure (D 1 ℝ)) =
      (twoCoordinateLaw w N A (N - 1) hpos).toMeasure.map
        (fun p => ordinaryResidualPath N (paperWhiteScale n k) (JointBridgeLimitPrefixAux.extendPair p.val)) :=
    ordinaryResidualLaw_eq_map _ _ _ _ _ _ _
  rw [hmap]
  change Measure.map pairSnd (Measure.map _ (twoCoordinateLaw w N A (N - 1) hpos).toMeasure) = _
  have hm : Measurable (pairSnd (T := (a : ℝ))) := D.measurable_postcomp _
  rw [Measure.map_map hm (measurable_of_countable _),
    Measure.map_map (BGW.Skorokhod.measurable_restrict _) (measurable_of_countable _)]
  congr 1
  funext p
  exact BGW.Skorokhod.ext fun t => by
    simp only [Function.comp_apply, prefixObservation, pairSnd_pairedPath, ordinaryResidualPath,
      realStepPath_apply, BGW.Probability.RealWalk.partialSum, Int.cast_sub, Int.cast_one,
      Int.cast_natCast, JointBridgeLimitPrefixAux.extendPair, BGW.Skorokhod.restrict, coe_mk]
    rfl

private theorem prefix_paperBridge_rescale {n k : ℕ} (hk : k < n)
    (a : ℝ≥0) (ha : a ≤ 1) (d Dn : ℝ) (hd : d ≠ 0) :
    let F (p : D (a : ℝ) ℝ) :=
      D.postcomp (⟨fun x => (d / Dn) * x, by fun_prop⟩ : C(ℝ, ℝ)) p
    (prefixLaw (paperBridgePathLaw n k d) a ha).map F =
      prefixLaw (paperBridgePathLaw n k Dn) a ha := by
  let N := n - k
  let A := k + 1
  let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
  let w := paperOffspringWeights n k
  have hpos := twoCoordinateNormalizer_pos_of_countNormalizer_pos _ (borelCountNormalizer_pos hk)
  have he (scale : ℝ) : paperBridgePathLaw n k scale =
      ordinaryResidualLaw (fun _ => w) (fun _ => N) (fun _ => A) (fun _ => scale)
        n (Nat.sub_pos_of_lt hk) hpos := by
    unfold paperBridgePathLaw
    exact dite_eq_left hk
  apply ProbabilityMeasure.toMeasure_injective
  have hmap (scale : ℝ) :
      (ordinaryResidualLaw (fun _ => w) (fun _ => N) (fun _ => A) (fun _ => scale)
        n (Nat.sub_pos_of_lt hk) hpos : Measure (D 1 ℝ)) =
      (twoCoordinateLaw w N A (N - 1) hpos).toMeasure.map
        (fun p => ordinaryResidualPath N scale (JointBridgeLimitPrefixAux.extendPair p.val)) :=
    ordinaryResidualLaw_eq_map _ _ _ _ _ _ _
  simp only [he, prefixLaw, ProbabilityMeasure.toMeasure_map, hmap]
  let F (p : D (a : ℝ) ℝ) :=
    D.postcomp (⟨fun x => (d / Dn) * x, by fun_prop⟩ : C(ℝ, ℝ)) p
  have hF : Measurable F := D.measurable_postcomp _
  rw [Measure.map_map hF (BGW.Skorokhod.measurable_restrict _),
    Measure.map_map (hF.comp (BGW.Skorokhod.measurable_restrict _)) (measurable_of_countable _),
    Measure.map_map (BGW.Skorokhod.measurable_restrict _) (measurable_of_countable _)]
  congr 1
  funext p
  apply BGW.Skorokhod.ext
  intro t
  dsimp only [F, Function.comp_apply]
  let E (i : ℕ) : ℝ := ((p.val |> JointBridgeLimitPrefixAux.extendPair) i).2 - 1
  let S := BGW.Probability.RealWalk.partialSum E ⌊(N : ℝ) * (t : ℝ)⌋₊
  simp only [D.postcomp_apply, BGW.Skorokhod.restrict, coe_mk, ContinuousMap.coe_mk,
    ordinaryResidualPath, realStepPath_apply, Int.cast_sub, Int.cast_one, Int.cast_natCast]
  change d / Dn * (S / d) = S / Dn
  field_simp [hd]

end N7

/-- Proposition 3.7. The residual walk under the two endpoint constraints
converges to the pinned inverse-Gaussian bridge. -/
theorem proposition3_7 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν) :
    Tendsto (fun n => paperBridgePathLaw n (K n) (n / c)) atTop (𝓝 ν) := by
  refine tendsto_of_prefixLaw_tendsto _ _ ?_ (N7.paperBridge_terminal_window K hK hc)
    (N7.igBridge_terminal_window hν)
  intro a ha
  let μ := LevyLaw.law c hc
  have hμ : IsIGLevyLaw c μ := LevyLaw.isLaw hc
  let P n := paperFiniteHorizonWalkLaw n (K n) a
  let R n := N7.bridgePrefixObservation n (K n) a
  let Q := (((wienerD 1 a).prod (μ.map (DLoc.restrict a))).map (fun p => pairedPath p.1 p.2))
  let L := (((prefixLaw (BGW.ContinuumTrees.BrownianD.bridgeD 1) a ha.2.le).prod
      (prefixLaw ν a ha.2.le)).map (fun p => pairedPath p.1 p.2))
  let w n p := N7.prefixSuffixMass n (K n) a p /
    (twoCoordinateNormalizer (paperOffspringWeights n (K n)) (n - K n) (K n + 1)
      (n - K n - 1) : ℝ≥0∞)
  have hP : Tendsto P atTop (𝓝 Q) := lemma3_11 K hK hc hscale μ hμ a ha.1
  have hD := N7.whiteScale_top K hK hc hscale
  have hd : Tendsto (fun n => paperBlackScale n (K n) n) atTop atTop := by
    have hnR : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hnn : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnR.eventually_gt_atTop 0] with n hn
      exact (div_self hn.ne').symm
    have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp hnR
    have h := N7.blackScale_quarter K id hK hscale hnn
    rw [mul_one] at h
    apply (hq.atTop_mul_pos (Real.sqrt_pos.mpr hc) h).congr'
    filter_upwards [hq.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel₀ _ hn.ne'
  let : PolishSpace (D (a : ℝ) (ℝ × ℝ)) := polishSpace_D
  have hR : Tendsto R atTop (𝓝 L) := by
    apply JointBridgeLimitPrefixAux.tendsto_density_on hP w (N7.paperPrefixDensity c a)
      (fun n => (N7.measurable_prefixSuffixMass ..).div_const _)
      (N7.measurable_paperPrefixDensity c a) ?_
      (N7.pair_bridge_prefix_density hν hμ ha.1 ha.2) (fun _ => univ)
      (fun _ => MeasurableSet.univ) (fun _ => Eventually.of_forall fun _ => mem_univ _) ?_
    · filter_upwards [N7.eventually_valid K hK, hd.eventually_gt_atTop 0,
        hD.eventually_gt_atTop 0] with n hk hb hw
      exact N7.bridgePrefixObservation_density hk.2 a ha.2.le hb.ne' hw.ne'
    · intro p f hp _
      exact N7.tendsto_prefixSuffixDensity K hK hc hscale ha.2 p f hp
  have hS : Tendsto (fun n => (R n).map pairSnd) atTop (𝓝 (prefixLaw ν a ha.2.le)) := by
    have hcS : Continuous (pairSnd (T := (a : ℝ))) := D.continuous_postcomp _
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hR hcS
    have he : L.map pairSnd = prefixLaw ν a ha.2.le := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [L, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
      rw [Measure.map_map hcS.measurable measurable_pairedPath]
      change Measure.map Prod.snd _ = _
      rw [Measure.map_snd_prod]
      simp
    rw [he] at h
    exact h
  have hS' : Tendsto (fun n => prefixLaw (paperBridgePathLaw n (K n) (paperWhiteScale n (K n)))
      a ha.2.le) atTop (𝓝 (prefixLaw ν a ha.2.le)) := by
    apply hS.congr'
    filter_upwards [N7.eventually_valid K hK] with n hn
    exact N7.bridge_prefix_second_map_eq hn.2 a ha.2.le
  let F (z : D (a : ℝ) ℝ × ℝ) := D.postcomp
    (⟨fun x => z.2 * x, by fun_prop⟩ : C(ℝ, ℝ)) z.1
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
    intro p hp
    apply tendsto_iff_exists_timeChange.mpr
    obtain ⟨σ, hσ, hp₁⟩ := tendsto_iff_exists_timeChange.mp
      (continuous_fst.continuousAt.tendsto.comp hp)
    refine ⟨σ, hσ, ?_⟩
    have hp₂ := continuous_snd.continuousAt.tendsto.comp hp
    let zero : D (a : ℝ) ℝ := ⟨fun _ => 0, IsCadlag.const⟩
    have hbd : BddAbove (range fun t : Icc (0 : ℝ) (a : ℝ) => |z.1 t|) := by
      simpa only [OrderIso.refl_apply, zero, coe_mk, Real.dist_eq, sub_zero] using
        bddAbove_range_dist z.1 zero (OrderIso.refl _)
    obtain ⟨M, hM⟩ := hbd
    have hu : ∀ t : Icc (0 : ℝ) (a : ℝ), |z.1 t| ≤ M := fun t => hM (mem_range_self t)
    let e : Icc (0 : ℝ) (a : ℝ) := ⟨0, le_rfl, a.coe_nonneg⟩
    let : Nonempty (Icc (0 : ℝ) (a : ℝ)) := ⟨e⟩
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hu e)
    have hR := (hp₂.abs.mul hp₁).add ((hp₂.sub (tendsto_const_nhds (x := z.2))).abs.mul
      (tendsto_const_nhds (x := M)))
    simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hR
    refine squeeze_zero (fun n => le_ciSup_of_le
      (bddAbove_comp_dist a.coe_nonneg (F (p n)) (F z) (σ n)) e dist_nonneg) (fun n => ?_) hR
    apply ciSup_le
    intro t
    change dist ((p n).2 * (p n).1 (σ n t)) (z.2 * z.1 t) ≤ _
    rw [Real.dist_eq]
    have hle := le_ciSup (bddAbove_comp_dist a.coe_nonneg (p n).1 z.1 (σ n)) t
    rw [Real.dist_eq] at hle
    calc
      _ = |(p n).2 * ((p n).1 (σ n t) - z.1 t) + ((p n).2 - z.2) * z.1 t| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le ..).trans (by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hu t) (abs_nonneg _)))
  have ht := JointBridgeLimitAux.tendsto_map_with_parameter hS'
    (lemma3_10 K hK hc one_pos hscale).1 hF
  have hId : (prefixLaw ν a ha.2.le).map (fun p => F (p, 1)) = prefixLaw ν a ha.2.le := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    have he : (fun p => F (p, 1)) = id := by
      funext p
      apply BGW.Skorokhod.ext
      intro t
      change 1 * p t = p t
      exact one_mul _
    rw [he, Measure.map_id]
  rw [hId] at ht
  apply ht.congr'
  filter_upwards [N7.eventually_valid K hK, hD.eventually_gt_atTop 0] with n hk hn
  exact N7.prefix_paperBridge_rescale hk.2 a ha.2.le _ _ hn.ne'



end MinimalFactorizationsLongCycle.Proofs
