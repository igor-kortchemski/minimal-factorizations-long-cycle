/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductions
import BGW.Laminations.FactorizationBrownianRegimeComparison
import BGW.Laminations.FactorizationBrownianReductionsAuxCoding
import BGW.Laminations.FactorizationBrownianReductionsAuxSpanning
import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxContour
import BGW.Multitype.TwoType.ExceptionalRootTransferShiftedAux
import BGW.Multitype.TwoType.BorelZeroDensity
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Large blocks in short prefixes

The dual-tree law gives a bound for the probability of a block of size at
least three. Truncating the black row at one changes the black bridge
normalizer, and the same root factor cancels from the two tree normalizers.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators Topology
open BGW.Combinatorics BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization
open BGW.Probability.WeightedBridge BGW.Multitype.TwoType
open BGW.Probability.BridgeConvergence BGW.Multitype.TwoType.LongCycleFactorization

namespace MinimalFactorizationsLongCycle.Proofs.N11

private noncomputable def splitBridge (n k : ℕ) :
    Bridge (n + 1) k ≃ (Σ d : Fin (k + 1), Bridge n (k - d.val)) := by
  refine ⟨fun x => ?_, fun y => ?_, ?_, ?_⟩
  · refine ⟨⟨x.val 0, Nat.lt_succ_of_le (step_le x 0)⟩, ⟨fun i => x.val i.succ, ?_⟩⟩
    have h := Fin.sum_univ_succ x.val
    rw [x.property] at h
    change (∑ i : Fin n, x.val i.succ) = k - x.val 0
    omega
  · refine ⟨Fin.cons y.1.val y.2.val, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, y.2.property]
    have := y.1.isLt
    omega
  · intro x
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  · rintro ⟨d,x⟩
    apply Sigma.ext
    · apply Fin.ext
      change Fin.cons (α := fun _ => ℕ) d.val x.val 0 = d.val
      simp
    · apply heq_of_eq
      apply Subtype.ext
      funext i
      change Fin.cons (α := fun _ => ℕ) d.val x.val i.succ = x.val i
      simp

private noncomputable def permuteBridge {n k : ℕ} (e : Equiv.Perm (Fin n)) :
    Bridge n k ≃ Bridge n k := by
  refine ⟨fun x => ⟨x.val ∘ e, ?_⟩, fun x => ⟨x.val ∘ e.symm, ?_⟩, ?_, ?_⟩
  · exact (Equiv.sum_comp e x.val).trans x.property
  · exact (Equiv.sum_comp e.symm x.val).trans x.property
  · intro x
    apply Subtype.ext
    funext i
    simp
  · intro x
    apply Subtype.ext
    funext i
    simp

-- A symmetric bridge has the same weighted average of each increment.
private theorem weighted_first (w : ℕ → ℝ≥0) (n k : ℕ) :
    (∑ x : Bridge (n + 1) k, ((x.val 0 : ℝ) + 1) * (weight w x : ℝ)) =
      (((n + 1 + k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * normalizer w (n + 1) k := by
  have he (i : Fin (n + 1)) :
      (∑ x : Bridge (n + 1) k, ((x.val i : ℝ) + 1) * (weight w x : ℝ)) =
        ∑ x : Bridge (n + 1) k, ((x.val 0 : ℝ) + 1) * (weight w x : ℝ) := by
    let e := Equiv.swap 0 i
    calc (∑ x : Bridge (n + 1) k, ((x.val i : ℝ) + 1) * (weight w x : ℝ)) =
        ∑ x : Bridge (n + 1) k, (((permuteBridge e x).val 0 : ℝ) + 1) *
          (weight w (permuteBridge e x) : ℝ) := by
            apply Finset.sum_congr rfl
            intro x _
            have hw : weight w (permuteBridge e x) = weight w x := by
              change ∏ j, w (x.val (e j)) = _
              exact Equiv.prod_comp e (fun j => w (x.val j))
            rw [hw]
            change ((x.val i : ℝ) + 1) * (weight w x : ℝ) =
              ((x.val (e 0) : ℝ) + 1) * (weight w x : ℝ)
            rw [show e 0 = i by simp [e]]
      _ = _ := (permuteBridge e).sum_comp (fun x => ((x.val 0 : ℝ) + 1) * (weight w x : ℝ))
  symm
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  calc ((n + 1 + k : ℕ) : ℝ) * (normalizer w (n + 1) k : ℝ) =
      ∑ x : Bridge (n + 1) k, ∑ i : Fin (n + 1), ((x.val i : ℝ) + 1) * (weight w x : ℝ) := by
        simp only [normalizer, NNReal.coe_sum, Finset.mul_sum, ← Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        rw [Finset.sum_add_distrib, ← Nat.cast_sum, x.property]
        simp only [Nat.cast_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,
          mul_one]
        ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem split_weighted_first (w : ℕ → ℝ≥0) (n k : ℕ) :
    (∑ d : Fin (k + 1), (((d.val : ℝ) + 1) * (w d.val : ℝ)) *
      normalizer w n (k - d.val)) =
      ∑ x : Bridge (n + 1) k, ((x.val 0 : ℝ) + 1) * (weight w x : ℝ) := by
  have he := (splitBridge n k).symm.sum_comp
    (fun x => ((x.val 0 : ℝ) + 1) * (weight w x : ℝ))
  rw [← he, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  rw [normalizer, NNReal.coe_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (((d.val : ℝ) + 1) * (w d.val : ℝ)) * (weight w x : ℝ) =
    ((Fin.cons (α := fun _ => ℕ) d.val x.val 0 : ℕ) + (1 : ℝ)) *
      ((∏ i : Fin (n + 1), w ((Fin.cons (α := fun _ => ℕ) d.val x.val i : ℕ)) : ℝ≥0) : ℝ)
  rw [Fin.prod_univ_succ, Fin.cons_zero, NNReal.coe_mul]
  simp only [Fin.cons_succ, weight]
  ring

private def binaryWeights (v : ℕ → ℝ≥0) (j : ℕ) : ℝ≥0 := if j ≤ 1 then v j else 0

private theorem normalizer_binary (v : ℕ → ℝ≥0) (n k : ℕ) :
    normalizer (binaryWeights v) n k = (n.choose k : ℝ≥0) * v 0 ^ (n - k) * v 1 ^ k := by
  classical
  let G := {x : Bridge n k // ∀ i, x.val i ≤ 1}
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  let e : G ≃ S := by
    refine ⟨fun x => ?_, fun s => ?_, ?_, ?_⟩
    · refine ⟨Finset.univ.filter (fun i => x.1.val i = 1), ?_⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_filter]
      refine Eq.trans ?_ x.1.property
      apply Finset.sum_congr rfl
      intro i _
      have h := x.2 i
      split_ifs with h' <;> omega
    · refine ⟨⟨fun i => if i ∈ s.1 then 1 else 0, ?_⟩, ?_⟩
      · rw [← Finset.card_filter]
        simpa using (Finset.mem_powersetCard.mp s.2).2
      · intro i
        change (if i ∈ s.1 then 1 else 0 : ℕ) ≤ 1
        split_ifs <;> omega
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      funext i
      change (if i ∈ Finset.univ.filter (fun j => x.1.val j = 1) then 1 else 0 : ℕ) = x.1.val i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := x.2 i
      split_ifs with h' <;> omega
    · intro s
      apply Subtype.ext
      ext i
      change i ∈ Finset.univ.filter (fun j => (if j ∈ s.1 then 1 else 0 : ℕ) = 1) ↔ i ∈ s.1
      by_cases h : i ∈ s.1 <;> simp [h]
  have hw (x : G) : weight (binaryWeights v) x.1 = v 0 ^ (n - k) * v 1 ^ k := by
    have hc : (Finset.univ.filter fun i => x.1.val i = 1).card = k :=
      show ((e x).1 : Finset (Fin n)).card = k from (Finset.mem_powersetCard.mp (e x).2).2
    have hcz : (Finset.univ.filter fun i => ¬ x.1.val i = 1).card = n - k := by
      have hh := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun i => x.1.val i = 1)
      rw [hc, Finset.card_univ, Fintype.card_fin] at hh
      omega
    unfold weight
    rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => x.1.val i = 1), mul_comm]
    congr 1
    · rw [← hcz]
      apply Finset.prod_eq_pow_card
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have hi0 : x.1.val i = 0 := by have := x.2 i; omega
      simp [binaryWeights, hi0]
    · refine (Finset.prod_eq_pow_card (fun i hi => ?_)).trans (congrArg (v 1 ^ ·) hc)
      simp [binaryWeights, (Finset.mem_filter.mp hi).2]
  have hb (x : Bridge n k) : weight (binaryWeights v) x =
      if ∀ i, x.val i ≤ 1 then v 0 ^ (n - k) * v 1 ^ k else 0 := by
    by_cases h : ∀ i, x.val i ≤ 1
    · exact (hw ⟨x,h⟩).trans (ite_eq_left h).symm
    · rw [ite_eq_right h]
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hc : Fintype.card G = n.choose k := by
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  unfold normalizer
  simp_rw [hb, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  change (Fintype.card G : ℝ≥0) * (v 0 ^ (n - k) * v 1 ^ k) = _
  rw [hc]
  ring

-- The root shift changes the weight of the first black coordinate by its degree.
-- Averaging that coordinate gives a factor shared by the truncated and full laws.
private theorem shiftedRoot_black_normalizer (w : VertexType → ℕ → ℝ≥0) (n k : ℕ) :
    (rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even (n + 1) (k + 1) : ℝ) =
      (normalizer (w .odd) (k + 1) n : ℝ) / (k + 1) *
        (((n + 1 + k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * normalizer (w .even) (n + 1) k := by
  rw [shiftedRootCountNormalizer_eq w _ _ (by omega), Nat.add_sub_cancel]
  let F (a : ℕ) := ((degreeShift (w .even) a : ℝ≥0) : ℝ) * ((a : ℝ) / ((k + 1 : ℕ) : ℝ)) *
    (normalizer (w .odd) (k + 1) n : ℝ) * normalizer (w .even) n (k + 1 - a)
  change ∑ a ∈ Finset.Icc 1 (k + 1), F a = _
  have hsum : ∑ a ∈ Finset.Icc 1 (k + 1), F a = ∑ d : Fin (k + 1), F (d.val + 1) := by
    change ∑ a ∈ Finset.Icc 1 (k + 1), F a = ∑ d : Fin (k + 1), (fun i : ℕ => F (i + 1)) d.val
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => F (i + 1))]
    symm
    apply Finset.sum_bij (fun i _ => i + 1)
    · intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h
      omega
    · intro a ha
      have hh := Finset.mem_Icc.mp ha
      exact ⟨a - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intros
      rfl
  rw [hsum, mul_assoc, ← weighted_first, ← split_weighted_first, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [F, degreeShift_succ, Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right]
  ring

private theorem normalizer_row_eq (p : ℝ≥0) (hp : p < 1) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (normalizer (row p) n k : ℝ) =
      (n : ℝ) / ((n + k : ℕ) : ℝ) *
      (Real.exp (-(p : ℝ) * ((n + k : ℕ) : ℝ)) *
        ((p : ℝ) * ((n + k : ℕ) : ℝ)) ^ k / (k.factorial : ℝ)) := by
  have he : stepWeights (rowPMF p) = row p := by
    funext j
    rw [stepWeights, rowPMF_apply _ hp, ENNReal.toNNReal_coe]
  rw [← he, rowNormalizer_eq_borelTannerAtom _ hp hn, borelTannerAtom]
  simp only [neg_mul]
  apply Real.coe_toNNReal
  positivity

private theorem normalizer_binary_row_ratio {p : ℝ≥0} (hp : 0 < p) (hp' : p < 1)
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (normalizer (binaryWeights (row p)) n k : ℝ) / normalizer (row p) n k =
      (((n + k : ℕ) : ℝ) / (n : ℝ)) *
        ((n.choose k : ℝ) * (k.factorial : ℝ) / ((n + k : ℕ) : ℝ)^k) := by
  have hp0 : (0 : ℝ) < p := hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
  have h0 : (row p 0 : ℝ) = Real.exp (-(p : ℝ)) := by rw [coe_row]; norm_num
  have h1 : (row p 1 : ℝ) = Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) := by
    rw [coe_row]
    norm_num
  rw [normalizer_binary, normalizer_row_eq p hp' hn, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_pow, h0, h1, mul_pow, mul_pow]
  by_cases hk : k ≤ n
  · have hexp : Real.exp (-(p : ℝ)) ^ (n - k) * Real.exp (-(p : ℝ)) ^ k *
        Real.exp (-(p : ℝ)) ^ k = Real.exp (-(p : ℝ) * ((n + k : ℕ) : ℝ)) := by
      rw [← pow_add, ← pow_add, show n - k + k + k = n + k by omega,
        ← Real.exp_nat_mul, mul_comm]
    have hm : (n.choose k : ℝ) * Real.exp (-(p : ℝ)) ^ (n-k) *
        (Real.exp (-(p : ℝ)) ^ k * ((p : ℝ)^k * Real.exp (-(p : ℝ))^k)) =
        (n.choose k : ℝ) * (p : ℝ)^k * Real.exp (-(p : ℝ) * ((n + k : ℕ) : ℝ)) := by
      rw [← hexp]
      ring
    rw [hm, mul_pow]
    field_simp [hp0.ne', hn0.ne', hnk.ne']
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

-- The truncated weight is a falling-factorial fraction of the full Borel–Tanner atom.
private theorem binary_row_error {p : ℝ≥0} (hp : 0 < p) (hp' : p < 1)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    1 - (normalizer (binaryWeights (row p)) n k : ℝ) / normalizer (row p) n k ≤
      2 * (k : ℝ)^2 / ((n + k : ℕ) : ℝ) := by
  rw [normalizer_binary_row_ratio hp hp' hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  let R : ℝ := ((n + k : ℕ) : ℝ)
  let u := 2 * (k : ℝ) / R
  have hR : R = (n : ℝ) + k := by simp [R]
  have hu : u ≤ 1 := (div_le_one hnk).2 (by change 2 * (k : ℝ) ≤ R; rw [hR]; linarith)
  have hc : (n.choose k : ℝ) * (k.factorial : ℝ) = (n.descFactorial k : ℝ) := by
    exact_mod_cast (mul_comm (n.choose k) k.factorial).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hprod : (1 - u)^k ≤ (n.descFactorial k : ℝ) / R^k := by
    have hpw (x : ℝ) : ∏ _i ∈ Finset.range k, x = x^k := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← hpw (1 - u), ← hpw R,
      ← Finset.prod_div_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hu)
    intro i hi
    have hik := Finset.mem_range.mp hi
    have hii : (i : ℝ) ≤ k := by exact_mod_cast hik.le
    rw [Nat.cast_sub (show i ≤ n by omega), le_div_iff₀ hnk]
    dsimp [u]
    calc (1 - 2 * (k : ℝ) / R) * R = R - 2 * k := by field_simp [show R ≠ 0 from hnk.ne']
      _ ≤ (n : ℝ) - i := by rw [hR]; linarith
  have hBern : 1 - (k : ℝ) * u ≤ (1 - u)^k := by
    simpa only [← sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) k
  have hfac : 1 ≤ R / n := (one_le_div hn0).2 (by rw [hR]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hprod' := hprod.trans (le_mul_of_one_le_left (show 0 ≤ (n.descFactorial k : ℝ) / R^k by positivity) hfac)
  rw [hc]
  have hh := hBern.trans hprod'
  change 1 - R / n * ((n.descFactorial k : ℝ) / R^k) ≤ 2 * (k : ℝ)^2 / R
  have he : (k : ℝ) * u = 2 * (k : ℝ)^2 / R := by dsimp [u]; ring
  linarith

private def binaryBlack (t : BGW.PlaneTree) : Prop :=
  t.rootDegree ≤ 2 ∧ ∀ d ∈ (parityDegrees t).1.tail, d ≤ 1

private def shifted (w : VertexType → ℕ → ℝ≥0) : VertexType → ℕ → ℝ≥0 :=
  Function.update w .even (degreeShift (w .even))

private def truncated (w : VertexType → ℕ → ℝ≥0) : VertexType → ℕ → ℝ≥0 :=
  Function.update w .even (binaryWeights (w .even))

private theorem truncated_shifted_weight (w : VertexType → ℕ → ℝ≥0)
    {n k : ℕ} (x : CountCell .even (n+1) (k+1)) :
    open Classical in
    rootTwoTypeWeight (shifted (truncated w)) (truncated w) x.1 =
      if binaryBlack x.1.tree then rootTwoTypeWeight (shifted w) w x.1 else 0 := by
  classical
  have hx : x.1 = ⟨x.1.tree, .even⟩ := TwoTypeTree.ext rfl x.2.1
  let t := x.1.tree
  change rootTwoTypeWeight (shifted (truncated w)) (truncated w) x.1 =
      if binaryBlack t then rootTwoTypeWeight (shifted w) w x.1 else 0
  rw [hx, rootTwoTypeWeight_mk_even, rootTwoTypeWeight_mk_even]
  simp only [shifted, truncated, Function.update_self, Function.update_of_ne (by decide : .odd ≠ VertexType.even)]
  have he (r : ℕ) : degreeShift (binaryWeights (w .even)) r =
      if r ≤ 2 then degreeShift (w .even) r else 0 := by
    cases r with
    | zero => simp [degreeShift_zero]
    | succ r =>
      simp only [degreeShift_succ, binaryWeights]
      by_cases hr : r ≤ 1
      · rw [ite_eq_left hr, ite_eq_left (show r + 1 ≤ 2 by omega)]
      · rw [ite_eq_right hr, ite_eq_right (show ¬r + 1 ≤ 2 by omega)]
  rw [he]
  by_cases hr : t.rootDegree ≤ 2
  · rw [ite_eq_left hr]
    by_cases h : ∀ d ∈ (parityDegrees t).1.tail, d ≤ 1
    · rw [ite_eq_left (show binaryBlack t from ⟨hr,h⟩)]
      have hm : (parityDegrees t).1.tail.map (binaryWeights (w .even)) =
          (parityDegrees t).1.tail.map (w .even) :=
        List.map_congr_left fun d hd => ite_eq_left (h d hd)
      exact congrArg (fun q : List ℝ≥0 => degreeShift (w .even) t.rootDegree *
        (q.prod * ((parityDegrees t).2.map (w .odd)).prod)) hm
    · rw [ite_eq_right (show ¬ binaryBlack t from fun hs => h hs.2)]
      push Not at h
      obtain ⟨d,hd,hd'⟩ := h
      have hz : (0 : ℝ≥0) ∈ (parityDegrees t).1.tail.map (binaryWeights (w .even)) :=
        List.mem_map.mpr ⟨d, hd, by simp only [binaryWeights, ite_eq_right (not_le.mpr hd')]⟩
      rw [List.prod_eq_zero hz, zero_mul, mul_zero]
  · rw [ite_eq_right hr, zero_mul, ite_eq_right (show ¬ binaryBlack t from fun h => hr h.1)]

private theorem shiftedRoot_binary_prob (w : VertexType → ℕ → ℝ≥0)
    (n k : ℕ) (hw : 0 < rootCountNormalizer (shifted w) w .even (n+1) (k+1)) :
    let S := {x : CountCell .even (n+1) (k+1) | binaryBlack x.1.tree}
    ((rootCountPMF (shifted w) w .even (n+1) (k+1) hw).toOuterMeasure S).toReal =
      (normalizer (binaryWeights (w .even)) (n+1) k : ℝ) / normalizer (w .even) (n+1) k := by
  classical
  dsimp only
  rw [PMF.toOuterMeasure_apply_fintype]
  rw [ENNReal.toReal_sum]
  · have hs (x : CountCell .even (n+1) (k+1)) :
        ({x : CountCell .even (n+1) (k+1) | binaryBlack x.1.tree}.indicator
          (rootCountPMF (shifted w) w .even (n+1) (k+1) hw) x).toReal =
        (rootTwoTypeWeight (shifted (truncated w)) (truncated w) x.1 : ℝ) /
          rootCountNormalizer (shifted w) w .even (n+1) (k+1) := by
      rw [truncated_shifted_weight w x]
      by_cases h : binaryBlack x.1.tree
      · simp [Set.indicator_of_mem, h, rootCountPMF_apply, ENNReal.toReal_div]
      · simp [Set.indicator_of_notMem, h]
    simp_rw [hs]
    rw [← Finset.sum_div, ← NNReal.coe_sum]
    change (rootCountNormalizer (shifted (truncated w)) (truncated w) .even (n+1) (k+1) : ℝ) /
      rootCountNormalizer (shifted w) w .even (n+1) (k+1) = _
    have hpos : (0 : ℝ) < rootCountNormalizer (shifted w) w .even (n+1) (k+1) :=
      NNReal.coe_pos.mpr hw
    unfold shifted at hpos ⊢
    rw [shiftedRoot_black_normalizer, shiftedRoot_black_normalizer]
    rw [shiftedRoot_black_normalizer] at hpos
    simp only [truncated, Function.update_self, Function.update_of_ne
      (by decide : .odd ≠ VertexType.even)]
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul (ne_of_gt hpos))
  · intro x _
    exact (lt_of_le_of_lt (Set.indicator_le_self _ _ _) (PMF.apply_lt_top _ _)).ne

private theorem binaryBlack_part {n : ℕ} (hn : 1 ≤ n) (P : NonCrossingPartition n)
    (h : binaryBlack (blackCornerDualTreeEquiv n P).1) (i : Fin n) : (P.1.part i).card ≤ 2 := by
  let T := blackCornerDualTreeEquiv n P
  let v := contourBlackCorner T i
  have corner_iff (a b : Fin n) : b ∈ P.1.part a ↔
      contourBlackCorner T a = contourBlackCorner T b := by
    simpa only [T, blackCornerPartitionOfTree_blackCornerDualTreeEquiv] using
      mem_blackCornerPartitionOfTree_part_iff T a b
  by_cases hv0 : v = []
  · let z : Fin n := ⟨n - 1, by omega⟩
    have hz : contourBlackCorner T z = [] := by
      have hh := BGW.PlaneTree.getLast?_vertexContour T.1
      rw [List.getLast?_eq_getElem?] at hh
      have hlen : T.1.vertexContour.length - 1 = 2 * (n - 1 + 1) := by
        rw [BGW.PlaneTree.length_vertexContour, T.2]
        omega
      rw [hlen, ← LongCycleFactorizationAuxContour.getElem?_blackCorners] at hh
      change (contourBlackCorners T.1)[n - 1]? = some [] at hh
      rw [List.getElem?_eq_getElem (by rw [length_contourBlackCorners]; omega)] at hh
      exact Option.some.inj hh
    have hpart := AuxSpanning.part_eq_of_mem_part ((corner_iff i z).mpr (hv0.trans hz.symm))
    rw [← hpart, ← blackCornerDualTreeEquiv_rootDegree hn P]
    exact h.1
  · have hm : v ∈ contourBlackCorners T.1 := List.get_mem _ _
    obtain ⟨hm, he⟩ := List.mem_filter.mp hm
    have hv : v ∈ evenDepthAddresses T.1 := List.mem_filter.mpr
      ⟨(BGW.PlaneTree.mem_vertices_iff _ _).mpr
        ((BGW.PlaneTree.mem_vertexContour_iff _ _).mp (List.mem_of_mem_tail hm)), he⟩
    have hvt : v ∈ (evenDepthAddresses T.1).tail := by
      generalize hT : T.1 = t at hv ⊢
      cases t with
      | node cs =>
        simp only [evenDepthAddresses, BGW.PlaneTree.vertices_node, List.filter_cons,
          List.length_nil, Nat.zero_mod, decide_true, ite_true, List.tail_cons] at hv ⊢
        exact (List.mem_cons.mp hv).resolve_left hv0
    obtain ⟨s, hs, hcard⟩ := (blackCornerDualTreeEquiv_degrees P).1 i hv0
    have hlist := congrArg List.tail (AuxCoding.fringeRoots_eq_parityDegrees T.1).1
    simp only [← List.map_tail] at hlist
    have hmem : s.rootDegree ∈ (parityDegrees T.1).1.tail := by
      rw [← hlist]
      exact List.mem_map.mpr ⟨v,hvt,by
        have hfr : T.1.fringe? v = some s := hs
        simp [AuxCoding.fringeRootDegree,hfr]⟩
    have hr : s.rootDegree ≤ 1 := h.2 _ hmem
    rw [hcard]
    omega

/-- A prefix with `k` factors has a block of size at least three with probability
at most `2k^2/n`, provided the prefix has at least as many blocks as factors. -/
theorem matching_fail_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hsmall : k ≤ n - k) :
    ((uniformFactorizationPMF n).toOuterMeasure {f |
      ∃ i, 3 ≤ ((prefixPartition n k f).1.part i).card}).toReal ≤
        2 * (k : ℝ)^2 / (n : ℝ) := by
  classical
  let p := uniformFactorizationPMF n
  let P := prefixPartition n k
  let φ (x : NonCrossingPartition n) : TwoTypeTree :=
    ⟨(blackCornerDualTreeEquiv n x).1, .even⟩
  let S : Set TwoTypeTree := {t | ¬ binaryBlack t.tree}
  let f₀ : Nonempty (MinimalFactorization (finRotate n)) := ⟨p.support_nonempty.some⟩
  let w := rows (n - k) (k + 1)
  let a := n - k - 1
  have ha : a + 1 = n - k := by dsimp [a]; omega
  have hw : 0 < rootCountNormalizer (shifted w) w .even (a + 1) (k + 1) := by
    rw [ha]
    exact rootCountNormalizer_pos hkn
  let Q := rootCountPMF (shifted w) w .even (a+1) (k+1) hw
  have hQ : (p.map P).map φ = Q.map Subtype.val := by
    have h := prefixPartitionLaw_map_dualTree_eq_shiftedRootCountLaw hk hkn f₀
    rw [prefixPartitionLaw_eq_map] at h
    change (p.map P).map φ = _ at h
    have heq (N M : ℕ) (e : N = M)
        (hN : 0 < rootCountNormalizer (shifted w) w .even N (k+1))
        (hM : 0 < rootCountNormalizer (shifted w) w .even M (k+1)) :
        (rootCountPMF (shifted w) w .even N (k+1) hN).map Subtype.val =
          (rootCountPMF (shifted w) w .even M (k+1) hM).map Subtype.val := by
      subst M
      rfl
    exact h.trans (heq (n - k) (a + 1) ha.symm (rootCountNormalizer_pos hkn) hw)
  have hsub : {f | ∃ i, 3 ≤ ((P f).1.part i).card} ⊆ P ⁻¹' (φ ⁻¹' S) := by
    rintro f ⟨i, hi⟩ hb
    have hle := binaryBlack_part (show 1 ≤ n by omega) (P f) hb i
    omega
  have hQp :
      ((Q.toOuterMeasure {t | binaryBlack t.1.tree}).toReal) =
        (normalizer (binaryWeights (w .even)) (a+1) k : ℝ) / normalizer (w .even) (a+1) k :=
    shiftedRoot_binary_prob w a k hw
  let : MeasurableSpace (CountCell .even (a+1) (k+1)) := ⊤
  have hcompl :
      (Q.toOuterMeasure (Subtype.val ⁻¹' S)).toReal =
        1 - (Q.toOuterMeasure {t | binaryBlack t.1.tree}).toReal := by
    let B : Set (CountCell .even (a+1) (k+1)) := {t | binaryBlack t.1.tree}
    have hm : MeasurableSet B := MeasurableSpace.measurableSet_top
    change (Q.toOuterMeasure Bᶜ).toReal = 1 - (Q.toOuterMeasure B).toReal
    rw [← Q.toMeasure_apply_eq_toOuterMeasure_apply hm.compl, ← Q.toMeasure_apply_eq_toOuterMeasure_apply hm]
    change Q.toMeasure.real Bᶜ = 1 - Q.toMeasure.real B
    rw [measureReal_compl hm]
    simp [measureReal_def]
  have he : (w .even) = row (parameter (n-k) (k+1) .even) := rfl
  calc (p.toOuterMeasure {f | ∃ i, 3 ≤ ((P f).1.part i).card}).toReal ≤
      (p.toOuterMeasure (P ⁻¹' (φ ⁻¹' S))).toReal :=
        ENNReal.toReal_mono (by
          have ht : p.toOuterMeasure (P ⁻¹' (φ ⁻¹' S)) ≤ 1 := by
            rw [← (p.toOuterMeasure_apply_eq_one_iff _).mpr (subset_univ p.support)]
            exact measure_mono (subset_univ _)
          exact (ht.trans_lt ENNReal.one_lt_top).ne) (measure_mono hsub)
    _ = (Q.toOuterMeasure (Subtype.val ⁻¹' S)).toReal := by
      rw [← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply,
        hQ, PMF.toOuterMeasure_map_apply]
    _ ≤ _ := by
      rw [hcompl, hQp, he]
      have hp := parameter_pos (Nat.sub_pos_of_lt hkn) (Nat.succ_pos k) VertexType.even
      have hp' := parameter_lt_one (Nat.sub_pos_of_lt hkn) (Nat.succ_pos k) VertexType.even
      have h := binary_row_error hp hp' (show 0 < a+1 by omega) (show k ≤ a+1 by omega)
      rwa [show a+1+k=n by omega] at h

end MinimalFactorizationsLongCycle.Proofs.N11
