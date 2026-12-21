/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
import MinimalFactorizationsLongCycle.Proofs.Combinatorics
import MinimalFactorizationsLongCycle.Proofs.MainTheoremAuxSparseMatching
import BGW.Laminations.FactorizationBrownianReductionsAuxComplement
import BGW.Laminations.FactorizationBrownianReductionsAuxSpanning
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# The zero limit in Theorem 1.3(i)

A short prefix has no macroscopic transposition with high probability. Its
endpoints nevertheless meet every fixed arc with high probability as the prefix
length grows. When all blocks have size at most two, the dotted and forest chord
families agree.
-/

@[expose] public section

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped NNReal ENNReal BigOperators Topology
open BGW.Combinatorics BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization

namespace MinimalFactorizationsLongCycle.Proofs.N11

local instance {n : ℕ} : MeasurableSpace (MinimalFactorization (finRotate n)) := ⊤

private abbrev Word (n : ℕ) := List (Equiv.Perm (Fin n))

private def rotateWord {n : ℕ} (p : Word n) : Word n :=
  match p with
  | [] => []
  | s :: w => w ++ [(s :: w).reverse.prod * s * (s :: w).reverse.prod⁻¹]

private theorem length_rotateWord {n : ℕ} (w : Word n) :
    (rotateWord w).length = w.length := by cases w <;> simp [rotateWord]

private theorem prod_rotateWord {n : ℕ} (w : Word n) :
    (rotateWord w).reverse.prod = w.reverse.prod := by
  cases w with
  | nil => rfl
  | cons s w =>
    simp only [rotateWord, List.reverse_append, List.reverse_nil,
      List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil, mul_one]
    group

private theorem swaps_rotateWord {n : ℕ} (w : Word n)
    (hw : ∀ s ∈ w, Equiv.Perm.IsSwap s) : ∀ s ∈ rotateWord w, Equiv.Perm.IsSwap s := by
  cases w with
  | nil => simp [rotateWord]
  | cons t w =>
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hw _ (List.mem_cons_of_mem _ hs)
    · have h : s = (t :: w).reverse.prod * t * (t :: w).reverse.prod⁻¹ := by simpa using hs
      rw [h]
      have ht := hw t (List.mem_cons_self ..)
      obtain ⟨a,b,hab,rfl⟩ := ht
      let p := (Equiv.swap a b :: w).reverse.prod
      change (p * Equiv.swap a b * p⁻¹).IsSwap
      refine ⟨p a, p b, p.injective.ne hab, ?_⟩
      rw [Equiv.mul_swap_eq_swap_mul]
      group

private theorem rotateWord_injective (n : ℕ) : Function.Injective (rotateWord (n := n)) := by
  intro l r e
  have ep := congrArg (fun w : Word n => w.reverse.prod) e
  rw [prod_rotateWord, prod_rotateWord] at ep
  have el := congrArg List.length e
  rw [length_rotateWord, length_rotateWord] at el
  rcases l with _ | ⟨s,v⟩ <;> rcases r with _ | ⟨t,w⟩
  · rfl
  · simp at el
  · simp at el
  · change v ++ _ = w ++ _ at e
    rw [ep] at e
    have hl : v.length = w.length := by simpa using el
    obtain ⟨he, ht⟩ := List.append_inj e hl
    have hst : s = t := by
      simpa only [List.cons.injEq, and_true, mul_left_cancel_iff, mul_right_cancel_iff] using ht
    rw [he,hst]

-- Rotating the remaining word conjugates the factor moved to its end.
-- The prefix and the product of the remaining factors are fixed.
private def rotateTail {n : ℕ} (k : ℕ) (g : MinimalFactorization (finRotate n)) :
    MinimalFactorization (finRotate n) := by
  let p := g.1.1.take k
  let t := g.1.1.drop k
  refine ⟨⟨p ++ rotateWord t, ?_⟩, ?_, ?_⟩
  · rw [List.length_append, length_rotateWord, ← List.length_append]
    exact (congrArg List.length (List.take_append_drop k g.1.1)).trans g.1.2
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact g.2.1 s (List.mem_of_mem_take hs)
    · exact swaps_rotateWord t (fun w hw => g.2.1 w (List.mem_of_mem_drop hw)) s hs
  · change (p ++ rotateWord t).reverse.prod = finRotate n
    rw [List.reverse_append, List.prod_append, prod_rotateWord, ← List.prod_append,
      ← List.reverse_append, List.take_append_drop]
    exact g.2.2

private theorem take_rotateTail {n k : ℕ} (g : MinimalFactorization (finRotate n)) :
    (rotateTail k g).1.1.take k = g.1.1.take k := by
  change (g.1.1.take k ++ rotateWord (g.1.1.drop k)).take k = _
  by_cases hk : k ≤ g.1.1.length
  · have hl : (g.1.1.take k).length = k := List.length_take_of_le hk
    simpa only [hl] using (List.take_append_length
      (l₁ := g.1.1.take k) (l₂ := rotateWord (g.1.1.drop k)))
  · simp [List.drop_of_length_le (by omega : g.1.1.length ≤ k), rotateWord]

private theorem rotateTail_injective (n k : ℕ) : Function.Injective (rotateTail (n := n) k) := by
  intro g h e
  have ep : g.1.1.take k = h.1.1.take k := by
    rw [← take_rotateTail g, ← take_rotateTail h, e]
  have hl := congrArg (fun f : MinimalFactorization (finRotate n) => f.1.1) e
  change g.1.1.take k ++ rotateWord (g.1.1.drop k) =
    h.1.1.take k ++ rotateWord (h.1.1.drop k) at hl
  rw [ep] at hl
  have ed := rotateWord_injective n (List.append_cancel_left hl)
  apply Subtype.ext
  apply Subtype.ext
  rw [← List.take_append_drop k g.1.1, ← List.take_append_drop k h.1.1, ep, ed]

private theorem rotateTail_next {n k j : ℕ} (g : MinimalFactorization (finRotate n))
    (h : j + 1 < (g.1.1.drop k).length) :
    ((rotateTail k g).1.1.drop k)[j]? = (g.1.1.drop k)[j+1]? := by
  have hk : k ≤ g.1.1.length := by rw [List.length_drop] at h; omega
  change ((g.1.1.take k ++ rotateWord (g.1.1.drop k)).drop k)[j]? = _
  have hd : (g.1.1.take k ++ rotateWord (g.1.1.drop k)).drop k =
      rotateWord (g.1.1.drop k) := by
    simpa only [List.length_take_of_le hk] using (List.drop_append_length
      (l₁ := g.1.1.take k) (l₂ := rotateWord (g.1.1.drop k)))
  rw [hd]
  generalize he : g.1.1.drop k = t at *
  cases t with
  | nil => simp at h
  | cons s l =>
    simp only [rotateWord, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp at h; omega)]

private theorem wordLength {n : ℕ} (hn : 2 ≤ n) (g : MinimalFactorization (finRotate n)) :
    g.1.1.length = n - 1 := by
  have hc : ∀ a b : Fin n, (finRotate n).SameCycle a b := by
    intro a b
    exact (isCycle_finRotate_of_le hn).sameCycle
      (Equiv.Perm.mem_support.mp (by rw [support_finRotate_of_le hn]; exact Finset.mem_univ _))
      (Equiv.Perm.mem_support.mp (by rw [support_finRotate_of_le hn]; exact Finset.mem_univ _))
  have hpart (a : Fin n) : (cyclePartition (finRotate n)).part a = Finset.univ := by
    ext b
    simp [mem_cyclePartition_part_iff, hc a b]
  have hparts : (cyclePartition (finRotate n)).parts = {Finset.univ} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    constructor
    · let a : Fin n := ⟨0, by omega⟩
      simpa only [hpart a] using (cyclePartition (finRotate n)).part_mem.mpr (Finset.mem_univ a)
    · intro B hB
      obtain ⟨a, ha⟩ := (cyclePartition (finRotate n)).nonempty_of_mem_parts hB
      exact ((cyclePartition (finRotate n)).part_eq_of_mem hB ha).symm.trans (hpart a)
  rw [g.1.2, hparts, Finset.card_singleton]

private def avoids {n : ℕ} (A : Finset (Fin n)) (l : Word n) : Prop :=
  ∀ s ∈ l, Disjoint A s.support

private noncomputable def avoidCount {n : ℕ} (A : Finset (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun g : MinimalFactorization (finRotate n) =>
    avoids A (g.1.1.take k)).card

private noncomputable def hitCount {n : ℕ} (A : Finset (Fin n)) (k j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun g : MinimalFactorization (finRotate n) =>
    avoids A (g.1.1.take k) ∧ ¬ Disjoint A (((g.1.1.drop k)[j]?).getD 1).support).card

private theorem hitCount_succ {n k j : ℕ} (hn : 2 ≤ n) (hj : j + 1 < n - 1 - k)
    (A : Finset (Fin n)) : hitCount A k (j+1) = hitCount A k j := by
  classical
  unfold hitCount
  let e := Equiv.ofBijective (rotateTail (n := n) k)
    ⟨rotateTail_injective n k, Finite.injective_iff_surjective.mp (rotateTail_injective n k)⟩
  apply Finset.card_bij (fun g _ => e g)
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    change avoids A ((rotateTail k g).1.1.take k) ∧
      ¬ Disjoint A ((((rotateTail k g).1.1.drop k)[j]?).getD 1).support
    rw [take_rotateTail, rotateTail_next g (by rw [List.length_drop, wordLength hn]; exact hj)]
    exact hg
  · intro g hg f hf h
    exact e.injective h
  · intro f hf
    obtain ⟨g, rfl⟩ := e.surjective f
    refine ⟨g, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    change avoids A ((rotateTail k g).1.1.take k) ∧
      ¬ Disjoint A ((((rotateTail k g).1.1.drop k)[j]?).getD 1).support at hf
    rwa [take_rotateTail, rotateTail_next g (by rw [List.length_drop, wordLength hn]; exact hj)] at hf

private theorem hitCount_eq {n k j : ℕ} (hn : 2 ≤ n) (hj : j < n - 1 - k)
    (A : Finset (Fin n)) : hitCount A k j = hitCount A k 0 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (hitCount_succ hn hj A).trans (ih (Nat.lt_of_succ_lt hj))

private theorem totalHits_ge {n k : ℕ} (hn : 2 ≤ n) (A : Finset (Fin n))
    (g : MinimalFactorization (finRotate n)) (hg : avoids A (g.1.1.take k)) :
    A.card ≤ 2 * ∑ j : Fin (n - 1 - k),
      if Disjoint A (((g.1.1.drop k)[j.val]?).getD 1).support then 0 else 1 := by
  classical
  have hl : (g.1.1.drop k).length = n - 1 - k := by rw [List.length_drop, wordLength hn]
  let S (j : Fin (n - 1 - k)) := A ∩ (((g.1.1.drop k)[j.val]?).getD 1).support
  have hsub : A ⊆ Finset.univ.biUnion S := by
    intro a ha
    have hab : a ∈ (g.1.1.reverse.prod).support := by
      rw [g.2.2, support_finRotate_of_le hn]
      exact Finset.mem_univ _
    obtain ⟨s, hs, hsa⟩ := Equiv.Perm.exists_mem_support_of_mem_support_prod hab
    rw [List.mem_reverse, ← List.take_append_drop k g.1.1, List.mem_append] at hs
    rcases hs with hs | hs
    · exact (Finset.disjoint_left.mp (hg s hs) ha hsa).elim
    · obtain ⟨j,hj,hget⟩ := List.getElem_of_mem hs
      refine Finset.mem_biUnion.mpr ⟨⟨j, hl ▸ hj⟩, Finset.mem_univ _, ?_⟩
      change a ∈ A ∩ (((g.1.1.drop k)[j]?).getD 1).support
      rw [List.getElem?_eq_getElem hj, Option.getD_some, hget]
      exact Finset.mem_inter.mpr ⟨ha,hsa⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  change (S j).card ≤ 2 * (if Disjoint A _ then 0 else 1)
  split_ifs with h
  · have he : S j = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h
    simp [he]
  · have hj' : j.val < (g.1.1.drop k).length := by rw [hl]; exact j.isLt
    have hswap := g.2.1 (g.1.1.drop k)[j.val]
      (List.mem_of_mem_drop (List.getElem_mem hj'))
    obtain ⟨a,b,hab,he⟩ := hswap
    unfold S
    rw [List.getElem?_eq_getElem hj', Option.getD_some, he, Equiv.Perm.support_swap hab, mul_one]
    exact (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair hab])

-- If the prefix avoids a set of labels, the remaining factors must move
-- every one of those labels. Each factor can account for at most two labels.
private theorem avoiding_rate {n k : ℕ} (hn : 2 ≤ n) (A : Finset (Fin n)) :
    A.card * avoidCount A k ≤ 2 * (n - 1 - k) * hitCount A k 0 := by
  classical
  have hsum : ∑ j : Fin (n - 1 - k), hitCount A k j = (n - 1 - k) * hitCount A k 0 := by
    calc ∑ j : Fin (n - 1 - k), hitCount A k j = ∑ _j : Fin (n - 1 - k), hitCount A k 0 :=
          Finset.sum_congr rfl fun j _ => hitCount_eq hn j.isLt A
      _ = _ := by simp
  rw [mul_assoc, ← hsum]
  calc A.card * avoidCount A k =
      ∑ g : MinimalFactorization (finRotate n), if avoids A (g.1.1.take k) then A.card else 0 := by
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, avoidCount, mul_comm]
        rfl
    _ ≤ ∑ g : MinimalFactorization (finRotate n), ∑ j : Fin (n - 1 - k),
        2 * (if avoids A (g.1.1.take k) ∧
          ¬ Disjoint A (((g.1.1.drop k)[j.val]?).getD 1).support then 1 else 0) := by
      apply Finset.sum_le_sum
      intro g _
      by_cases hg : avoids A (g.1.1.take k)
      · rw [ite_eq_left hg, ← Finset.mul_sum]
        simpa only [hg, true_and, ite_not] using totalHits_ge hn A g hg
      · rw [ite_eq_right hg]
        exact Nat.zero_le _
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, hitCount, Finset.card_filter]

private theorem avoidCount_succ {n k : ℕ} (hn : 2 ≤ n) (hk : k < n - 1)
    (A : Finset (Fin n)) :
    avoidCount A (k + 1) + hitCount A k 0 = avoidCount A k := by
  classical
  unfold avoidCount hitCount
  let S := (Finset.univ.filter fun g : MinimalFactorization (finRotate n) =>
    avoids A (g.1.1.take k))
  let p (g : MinimalFactorization (finRotate n)) :=
    Disjoint A (((g.1.1.drop k)[0]?).getD 1).support
  convert Finset.card_filter_add_card_filter_not (s := S) p using 2
  · congr 1
    ext g
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, p]
    have hg : k < g.1.1.length := by rwa [wordLength hn]
    have hd : (g.1.1.drop k)[0]? = some g.1.1[k] := by
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hg]
    rw [hd, Option.getD_some, List.take_succ_eq_append_getElem hg]
    unfold avoids
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro h
      exact ⟨fun s hs => h s (Or.inl hs), h _ (Or.inr rfl)⟩
    · rintro ⟨h,hh⟩ s (hs | rfl)
      · exact h s hs
      · exact hh
  · congr 1
    ext g
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, p]

private theorem avoidCount_bound {n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin n))
    {ρ : ℝ} (_hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hA : 2 * (n : ℝ) * ρ ≤ A.card)
    (k : ℕ) (hk : k ≤ n - 1) :
    (avoidCount A k : ℝ) ≤
      (Fintype.card (MinimalFactorization (finRotate n)) : ℝ) * (1 - ρ)^k := by
  induction k with
  | zero =>
    simp [avoidCount, avoids]
  | succ k ih =>
    have hkn : k < n - 1 := by omega
    have hc : (avoidCount A (k + 1) : ℝ) + (hitCount A k 0 : ℝ) = avoidCount A k := by
      exact_mod_cast avoidCount_succ hn hkn A
    have hr : (A.card : ℝ) * (avoidCount A k : ℝ) ≤
        (2 : ℝ) * ((n - 1 - k : ℕ) : ℝ) * (hitCount A k 0 : ℝ) := by
      exact_mod_cast avoiding_rate (k := k) hn A
    have hmul := (mul_le_mul_of_nonneg_right hA
      (show 0 ≤ (avoidCount A k : ℝ) by positivity)).trans hr
    have hle : ((n - 1 - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - 1 - k ≤ n by omega)
    have hmul' := hmul.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2))
      (show 0 ≤ (hitCount A k 0 : ℝ) by positivity))
    have hn0 : 0 < 2 * (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    have hh : ρ * (avoidCount A k : ℝ) ≤ hitCount A k 0 := by
      apply le_of_mul_le_mul_left _ hn0
      simpa only [mul_assoc] using hmul'
    rw [pow_succ, ← mul_assoc]
    exact (show (avoidCount A (k + 1) : ℝ) ≤ (avoidCount A k : ℝ) * (1 - ρ) by linarith).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.mpr hρ'))

private theorem avoiding_probability {n : ℕ} (hn : 2 ≤ n) (A : Finset (Fin n))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hA : 2 * (n : ℝ) * ρ ≤ A.card)
    (k : ℕ) (hk : k ≤ n - 1) :
    ((uniformFactorizationPMF n).toMeasure {g | avoids A (g.1.1.take k)}).toReal ≤
      (1 - ρ)^k := by
  classical
  let T := Finset.univ.filter fun g : MinimalFactorization (finRotate n) =>
    avoids A (g.1.1.take k)
  have he : {g : MinimalFactorization (finRotate n) | avoids A (g.1.1.take k)} =
      (T : Set _) := by ext g; simp [T]
  rw [he, PMF.toMeasure_apply_finset]
  simp only [uniformFactorizationPMF_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow]
  change (avoidCount A k : ℝ) * ((n : ℝ) ^ (n - 2))⁻¹ ≤ _
  rw [← div_eq_mul_inv, div_le_iff₀ (by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity), mul_comm]
  have hc : (Fintype.card (MinimalFactorization (finRotate n)) : ℝ) = (n : ℝ)^(n - 2) := by
    exact_mod_cast (card_longCycleFactorization (n := n))
  rw [← hc]
  exact avoidCount_bound hn A hρ hρ' hA k hk



local instance {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private theorem factorizationWeight_stirling {m : ℕ} (hm : 1 ≤ m) :
    (factorizationWeight m : ℝ) * Real.exp (-(m : ℝ)) =
      1 / (Stirling.stirlingSeq m * (m : ℝ) * Real.sqrt (2 * m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
    exact_mod_cast (show (m - 1 + 1) * (m - 1).factorial = m * (m - 1).factorial by congr 1; omega)
  have hpow : (m : ℝ) ^ (m - 2) * (m : ℝ) ^ 2 = (m : ℝ) ^ m := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · norm_num
    · rw [← pow_add, show m - 2 + 2 = m by omega]
  simp only [factorizationWeight, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
  rw [Stirling.stirlingSeq, div_pow, hfac]
  have h1 : Real.exp (-(m : ℝ)) * Real.exp (m : ℝ) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : (Real.exp (1 : ℝ)) ^ m = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  rw [h2]
  field_simp [hm0.ne', (Real.sqrt_pos.2 (by positivity : 0 < 2 * (m : ℝ))).ne']
  linear_combination hpow * Real.exp (m : ℝ) * Real.exp (-(m : ℝ)) +
    (m : ℝ) ^ m * h1

private theorem bounded_scaled_weight :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ m : ℕ, 1 ≤ m →
      a / ((m : ℝ) * Real.sqrt (2 * m)) ≤
        (factorizationWeight m : ℝ) * Real.exp (-(m : ℝ)) ∧
      (factorizationWeight m : ℝ) * Real.exp (-(m : ℝ)) ≤
        b / ((m : ℝ) * Real.sqrt (2 * m)) := by
  let U := Stirling.stirlingSeq 1
  have hU : 0 < U := Stirling.stirlingSeq'_pos 0
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  refine ⟨U⁻¹, (Real.sqrt Real.pi)⁻¹, inv_pos.2 hU, inv_pos.2 hpi, ?_⟩
  intro m hm
  have hupper : Stirling.stirlingSeq m ≤ U := by
    have h := Stirling.stirlingSeq'_antitone (show 0 ≤ m - 1 by omega)
    change Stirling.stirlingSeq (m - 1 + 1) ≤ Stirling.stirlingSeq (0 + 1) at h
    rw [show m - 1 + 1 = m by omega] at h
    exact h
  have hlower := Stirling.sqrt_pi_le_stirlingSeq (show m ≠ 0 by omega)
  let d : ℝ := (m : ℝ) * Real.sqrt (2 * m)
  have heq : (factorizationWeight m : ℝ) * Real.exp (-(m : ℝ)) =
      (Stirling.stirlingSeq m)⁻¹ / d := by
    rw [factorizationWeight_stirling hm, mul_assoc, ← div_div, one_div]
  rw [heq]
  have hd : 0 ≤ d := by dsimp [d]; positivity
  exact ⟨div_le_div_of_nonneg_right (inv_anti₀ (hpi.trans_le hlower) hupper) hd,
    div_le_div_of_nonneg_right (inv_anti₀ hpi hlower) hd⟩

private theorem first_mass {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a < b) :
    (((uniformFactorizationPMF n).map firstTransposition) (Equiv.swap a b)).toReal =
      (factorizationWeight (b.val - a.val) : ℝ) * (factorizationWeight (n - (b.val - a.val)) : ℝ) /
        (((n - 1 : ℕ) : ℝ) * (factorizationWeight n : ℝ)) := by
  have hi : 1 ≤ b.val - a.val := by omega
  have ha := a.isLt
  have hb := b.isLt
  have h := corollary1_2_ii_law hn (show 1 ≤ a.val + 1 by omega) hi
    (show a.val + 1 + (b.val - a.val) ≤ n by omega)
  have ha' : (⟨a.val + 1 - 1, by omega⟩ : Fin n) = a := Fin.ext (by change a.val + 1 - 1 = a.val; omega)
  have hb' : (⟨a.val + 1 + (b.val - a.val) - 1, by omega⟩ : Fin n) = b := Fin.ext (by change a.val + 1 + (b.val - a.val) - 1 = b.val; omega)
  rw [ha',hb'] at h
  rw [h]
  simp only [ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_natCast, factorizationWeight]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hf : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
    exact_mod_cast (show (n - 2 + 1) * (n - 2).factorial = (n - 1) * (n - 2).factorial by congr 1; omega)
  rw [hf]
  field_simp [hn0.ne', hnm.ne']

private theorem first_macroscopic_atom {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a b : Fin n), 3 ≤ n → a < b →
      ε * (n : ℝ) ≤ ((b.val - a.val : ℕ) : ℝ) →
      ε * (n : ℝ) ≤ ((n - (b.val - a.val) : ℕ) : ℝ) →
      (((uniformFactorizationPMF n).map firstTransposition) (Equiv.swap a b)).toReal ≤
        C / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
  obtain ⟨A,B,hA,hB,h⟩ := bounded_scaled_weight
  let c := ε * Real.sqrt ε
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨2 * B ^ 2 / (A * c ^ 2), by positivity, ?_⟩
  intro n a b hn hab hi hj
  let i := b.val - a.val
  let j := n - i
  have hnn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hi1 : 1 ≤ i := by dsimp [i]; omega
  have hj1 : 1 ≤ j := by dsimp [j,i]; omega
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi1
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj1
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hij : (i : ℝ) + (j : ℝ) = n := by
    exact_mod_cast (show i + j = n by dsimp [j,i]; omega)
  let W (m : ℕ) := (factorizationWeight m : ℝ) * Real.exp (-(m : ℝ))
  have hW (m : ℕ) : 0 ≤ W m := mul_nonneg (NNReal.coe_nonneg _) (Real.exp_pos _).le
  let s := (n : ℝ) * Real.sqrt (2 * n)
  have hs : 0 < s := by dsimp [s]; positivity
  have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hmac (m : ℕ) (hm : ε * (n : ℝ) ≤ m) :
      c * s ≤ (m : ℝ) * Real.sqrt (2 * m) := by
    have hsqrt : Real.sqrt ε * Real.sqrt (2 * n) ≤ Real.sqrt (2 * m) := by
      rw [← Real.sqrt_mul hε.le]
      exact Real.sqrt_le_sqrt (by linarith)
    calc c * s = (ε * n) * (Real.sqrt ε * Real.sqrt (2 * n)) := by dsimp [c,s]; ring
      _ ≤ (m : ℝ) * Real.sqrt (2 * m) :=
        mul_le_mul hm hsqrt (by positivity) (le_trans (by positivity) hm)
  have hwi : W i ≤ B / (c * s) :=
    (h i hi1).2.trans (div_le_div_of_nonneg_left hB.le (by positivity) (hmac i hi))
  have hwj : W j ≤ B / (c * s) :=
    (h j hj1).2.trans (div_le_div_of_nonneg_left hB.le (by positivity) (hmac j hj))
  have hwn : A / s ≤ W n := (h n (by omega)).1
  have hden : ((n : ℝ) / 2) * (A / s) ≤ ((n - 1 : ℕ) : ℝ) * W n :=
    mul_le_mul hhalf hwn (by positivity) hn1.le
  have hexp : Real.exp (-(i : ℝ)) * Real.exp (-(j : ℝ)) = Real.exp (-(n : ℝ)) := by
    rw [← Real.exp_add, ← neg_add, hij]
  rw [first_mass hn hab]
  change ((factorizationWeight i : ℝ) * (factorizationWeight j : ℝ)) /
    (((n - 1 : ℕ) : ℝ) * (factorizationWeight n : ℝ)) ≤ _
  rw [← mul_div_mul_right _ _ (Real.exp_pos (-(n : ℝ))).ne']
  have heq : (factorizationWeight i : ℝ) * (factorizationWeight j : ℝ) *
      Real.exp (-(n : ℝ)) = W i * W j := by
    rw [← hexp]
    dsimp [W]
    ring
  rw [heq, mul_assoc ((n - 1 : ℕ) : ℝ) (factorizationWeight n : ℝ)]
  calc W i * W j / (((n - 1 : ℕ) : ℝ) * W n) ≤
      (B / (c * s)) * (B / (c * s)) / (((n : ℝ) / 2) * (A / s)) :=
      div_le_div₀ (by positivity) (mul_le_mul hwi hwj (hW _) (by positivity))
        (by positivity) hden
    _ = (2 * B ^ 2 / (A * c ^ 2)) / ((n : ℝ) * s) := by
      field_simp [hnn.ne', hA.ne', hc.ne', hs.ne']
    _ ≤ (2 * B ^ 2 / (A * c ^ 2)) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      dsimp [s]
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
        hnn.le) hnn.le

private theorem uniform_rotateTail (n k : ℕ) :
    (uniformFactorizationPMF n).map (rotateTail k) = uniformFactorizationPMF n := by
  classical
  ext f
  have hinj := rotateTail_injective n k
  obtain ⟨g, rfl⟩ := Finite.injective_iff_surjective.mp hinj f
  rw [PMF.map_apply, tsum_eq_single g]
  · simp [uniformFactorizationPMF_apply]
  · intro a ha
    exact ite_eq_right (fun h => ha (hinj h.symm))

private def swapAt {n : ℕ} (j : ℕ) (g : MinimalFactorization (finRotate n)) :
    Equiv.Perm (Fin n) := g.1.1[j]?.getD 1

private theorem swapAt_zero {n : ℕ} : swapAt (n := n) 0 = firstTransposition := by
  funext g
  simp [swapAt, firstTransposition, List.head?_eq_getElem?]

private theorem uniform_swapAt {n j : ℕ} (hn : 2 ≤ n) (hj : j < n - 1) :
    (uniformFactorizationPMF n).map (swapAt j) =
      (uniformFactorizationPMF n).map firstTransposition := by
  induction j with
  | zero => rw [swapAt_zero]
  | succ j ih =>
    rw [← ih (Nat.lt_of_succ_lt hj)]
    have he : swapAt (n := n) (j + 1) = swapAt j ∘ rotateTail 0 := by
      funext g
      have h := rotateTail_next (k := 0) g (by rw [List.drop_zero, wordLength hn]; exact hj)
      simpa only [swapAt, Function.comp_apply, List.drop_zero] using
        (congrArg (fun x : Option (Equiv.Perm (Fin n)) => x.getD 1) h).symm
    rw [he, ← PMF.map_comp, uniform_rotateTail]

private noncomputable def macroPairs (n : ℕ) (ε : ℝ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p => p.1 < p.2 ∧
    ε * (n : ℝ) ≤ ((p.2.val - p.1.val : ℕ) : ℝ) ∧
    ε * (n : ℝ) ≤ ((n - (p.2.val - p.1.val) : ℕ) : ℝ)

private def hasMacroSwap (n k : ℕ) (ε : ℝ)
    (g : MinimalFactorization (finRotate n)) : Prop :=
  ∃ p ∈ macroPairs n ε, Equiv.swap p.1 p.2 ∈ g.1.1.take k

-- Count the pairs of labels in the macroscopic gap range, then use the
-- first-factor bound in each position of the prefix.
private theorem macroSwaps_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 3 ≤ n → k ≤ n - 1 →
      ((uniformFactorizationPMF n).toMeasure {g | hasMacroSwap n k ε g}).toReal ≤
        C * ((k : ℝ) / Real.sqrt (n : ℝ)) := by
  obtain ⟨C,hC,h⟩ := first_macroscopic_atom hε
  refine ⟨C, hC, ?_⟩
  classical
  intro n k hn hkn
  let M := (uniformFactorizationPMF n).toMeasure
  let E (j : Fin k × {p // p ∈ macroPairs n ε}) :=
    {g : MinimalFactorization (finRotate n) | swapAt j.1 g = Equiv.swap j.2.val.1 j.2.val.2}
  have he : {g | hasMacroSwap n k ε g} = ⋃ j, E j := by
    ext g
    simp only [hasMacroSwap, Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨p,hp,hs⟩
      obtain ⟨j,hj,h⟩ := List.getElem_of_mem hs
      have hboth : j < k ∧ j < g.1.1.length := by simpa [List.length_take, lt_min_iff] using hj
      have h' := hboth.2
      refine ⟨(⟨j, hboth.1⟩, ⟨p,hp⟩), ?_⟩
      simpa only [swapAt, List.getElem?_eq_getElem h', Option.getD_some, List.getElem_take] using h
    · rintro ⟨⟨j,p⟩,hj⟩
      have h' : j.val < g.1.1.length := by rw [wordLength (by omega)]; exact j.isLt.trans_le hkn
      refine ⟨p.val,p.2, List.mem_take_iff_getElem.mpr ⟨j.val, lt_min j.isLt h', ?_⟩⟩
      simpa only [swapAt, List.getElem?_eq_getElem h', Option.getD_some] using hj
  have hatom (j : Fin k × {p // p ∈ macroPairs n ε}) :
      (M (E j)).toReal ≤ C / ((n : ℝ)^2 * Real.sqrt (n : ℝ)) := by
    obtain ⟨hab,ha,hb⟩ := (Finset.mem_filter.mp j.2.property).2
    have hj : j.1.val < n - 1 := j.1.isLt.trans_le hkn
    have he' : E j = swapAt j.1 ⁻¹' {Equiv.swap j.2.val.1 j.2.val.2} := rfl
    change ((uniformFactorizationPMF n).toMeasure (E j)).toReal ≤ _
    have hm : MeasurableSet ({Equiv.swap j.2.val.1 j.2.val.2} : Set (Equiv.Perm (Fin n))) :=
      MeasurableSet.singleton _
    rw [he', ← PMF.toMeasure_map_apply _ _ _ measurable_from_top hm,
      uniform_swapAt (by omega) hj, PMF.toMeasure_apply_singleton _ _ hm]
    exact h n _ _ hn hab ha hb
  have hnn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [he]
  have hsum : ∑ j, M (E j) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  calc (M (⋃ j, E j)).toReal ≤ (∑ j, M (E j)).toReal :=
        ENNReal.toReal_mono hsum (measure_iUnion_fintype_le M E)
    _ = ∑ j, (M (E j)).toReal :=
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)
    _ ≤ ∑ _j : Fin k × {p // p ∈ macroPairs n ε}, C / ((n : ℝ)^2 * Real.sqrt (n : ℝ)) :=
      Finset.sum_le_sum (fun j _ => hatom j)
    _ ≤ C * ((k : ℝ) / Real.sqrt (n : ℝ)) := by
      have hc : ((macroPairs n ε).card : ℝ) ≤ (n : ℝ)^2 := by
        have hNat : (macroPairs n ε).card ≤ n * n := by
          simpa using Finset.card_le_univ (macroPairs n ε)
        simpa only [pow_two, Nat.cast_mul] using (show ((macroPairs n ε).card : ℝ) ≤ ((n * n : ℕ) : ℝ) by
          exact_mod_cast hNat)
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
      calc (k : ℝ) * ((macroPairs n ε).card : ℝ) *
          (C / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) ≤
          (k : ℝ) * (n : ℝ)^2 * (C / ((n : ℝ)^2 * Real.sqrt (n : ℝ))) := by gcongr
        _ = _ := by field_simp [hnn.ne', (Real.sqrt_pos.mpr hnn).ne']

private theorem macroSwaps_tendsto_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, K n ≤ n - 1)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ((uniformFactorizationPMF n).toMeasure
      {g | hasMacroSwap n (K n) ε g}).toReal) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := macroSwaps_bound hε
  have ht := hscale.const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
        exact hC n (K n) hn (hK n (by omega))) ht


private theorem circle_param {z : ClosedDisk} (hz : z ∈ unitCircleCompact) :
    ∃ t : unitInterval, z = boundaryPoint t := by
  change ‖(z : ℂ)‖ = 1 at hz
  let a := Complex.arg (z : ℂ)
  have hlo : -Real.pi < a := Complex.neg_pi_lt_arg _
  have hhi : a ≤ Real.pi := Complex.arg_le_pi _
  have hp := Real.pi_pos
  have hex : Complex.exp ((a : ℂ) * Complex.I) = (z : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    simpa [hz,a] using h
  by_cases ha : a ≤ 0
  · let r := -a / (2 * Real.pi)
    have h0 : 0 ≤ r := div_nonneg (neg_nonneg.mpr ha) (by positivity)
    have h1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    refine ⟨⟨r,h0,h1⟩, Subtype.ext ?_⟩
    change (z : ℂ) = Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ))
    rw [← hex]
    congr 1
    dsimp [r]
    push_cast
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  · let r := 1 - a / (2 * Real.pi)
    have h0 : 0 ≤ r := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have h1 : r ≤ 1 := sub_le_self _ (div_nonneg (le_of_not_ge ha) (by positivity))
    refine ⟨⟨r,h0,h1⟩, Subtype.ext ?_⟩
    change (z : ℂ) = Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ))
    have heq : -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
        (a : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) := by
      dsimp [r]
      push_cast
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
      ring
    rw [heq, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one, hex]

private noncomputable def labelsNear (n : ℕ) (t : unitInterval) (e : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => |(labelTime i : ℝ) - (t : ℝ)| < e

private theorem labelsNear_card (t : unitInterval) {e : ℝ} (he : 0 < e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      2 * (n : ℝ) * ρ ≤ (labelsNear n t e).card := by
  let r := min e 1
  have hr : 0 < r := lt_min he (by norm_num)
  have hrle : r ≤ 1 := min_le_right _ _
  have hre : r ≤ e := min_le_left _ _
  let a := (1-r) * (t : ℝ) + r / 4
  let b := (1-r) * (t : ℝ) + r * 3 / 4
  have ht0 := t.property.1
  have ht1 := t.property.2
  have h0 : 0 ≤ a := by dsimp [a]; positivity
  have h1 : b ≤ 1 := by dsimp [b]; nlinarith
  have hab : b - a = r / 2 := by dsimp [a,b]; ring
  have hclose (x : ℝ) (hx : x ∈ Icc a b) : |x - (t : ℝ)| < e := by
    rcases hx with ⟨hx1,hx2⟩
    apply abs_lt.mpr
    dsimp [a,b] at hx1 hx2
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨r/8, by positivity, by linarith, ?_⟩
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (8 / r)
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  let c := ⌈a * (n : ℝ)⌉₊
  let d := ⌊b * (n : ℝ)⌋₊
  have hc : (c : ℝ) ≤ a * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hb : 0 ≤ b := by linarith
  have hd : b * (n : ℝ) - 1 ≤ d := by
    have h := Nat.lt_floor_add_one (b * (n : ℝ))
    linarith
  have hdn : d ≤ n := Nat.floor_le_of_le (by exact mul_le_of_le_one_left hn0.le h1)
  have hbound : 8 ≤ r * (n : ℝ) := by
    have := (div_le_iff₀ hr).mp hn
    linarith
  have hcd : c ≤ d := by
    exact_mod_cast (show (c : ℝ) ≤ d by nlinarith [congrArg (fun x : ℝ => x * n) hab])
  let f (i : Fin (d-c)) : Fin n := ⟨c + i.val, by have := i.isLt; omega⟩
  have hmem (i : Fin (d-c)) : f i ∈ labelsNear n t e := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hclose _ ?_⟩
    change a ≤ ((c + i.val + 1 : ℕ) : ℝ) / n ∧ ((c + i.val + 1 : ℕ) : ℝ) / n ≤ b
    constructor
    · rw [le_div_iff₀ hn0]
      exact (Nat.le_ceil _).trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.val])
    · rw [div_le_iff₀ hn0]
      have hle : c + i.val + 1 ≤ d := by have := i.isLt; omega
      exact (by exact_mod_cast hle : ((c + i.val + 1 : ℕ) : ℝ) ≤ d).trans (Nat.floor_le (by positivity))
  let E (i : Fin (d-c)) : labelsNear n t e := ⟨f i, hmem i⟩
  have hinj : Function.Injective E := by
    intro i j h
    apply Fin.ext
    have hh := congrArg (fun x : labelsNear n t e => x.val.val) h
    change c + i.val = c + j.val at hh
    omega
  have hcard : d-c ≤ (labelsNear n t e).card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective E hinj
  have hcard' : ((d-c : ℕ) : ℝ) ≤ ((labelsNear n t e).card : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_sub hcd] at hcard'
  nlinarith [congrArg (fun x : ℝ => x * n) hab]


private theorem next_ne_self {n : ℕ} (P : NonCrossingPartition n) (i : Fin n)
    (hi : 2 ≤ (P.1.part i).card) : cyclicSuccessor (P.1.part i) i ≠ i := by
  obtain ⟨a, ha⟩ := AuxSpanning.dotted_cases P i hi
  rcases ha with ⟨h, -⟩ | ⟨h, -⟩
  · exact h.ne'
  · exact h.ne

private theorem matching_rel_eq {n k : ℕ} (g : MinimalFactorization (finRotate n))
    (hk : 1 ≤ k) (hkn : k ≤ n - 1)
    (hmatch : ∀ i, ((prefixPartition n k g).1.part i).card ≤ 2) :
    factorizationChordRelation n k g = dottedChordRelation (prefixPartition n k g) := by
  classical
  let P := prefixPartition n k g
  have hpart {a b : Fin n} (hab : a ≠ b) (hs : Equiv.swap a b ∈ g.1.1.take k) :
      b ∈ P.1.part a := by
    change b ∈ (prefixPartition n k g).1.part a
    rw [prefixPartition_eq_cyclePartition, mem_cyclePartition_part_iff]
    exact ((lemma2_2 hk hkn g).1 a b).mp (SimpleGraph.Adj.reachable ⟨hab, hs⟩)
  have succ (a b : Fin n) (hab : a ≠ b) (hs : Equiv.swap a b ∈ g.1.1.take k) :
      2 ≤ (P.1.part a).card ∧ cyclicSuccessor (P.1.part a) a = b := by
    have ha := P.1.mem_part (Finset.mem_univ a)
    have hb := hpart hab hs
    have hc : 2 ≤ (P.1.part a).card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
    refine ⟨hc, ?_⟩
    have hset : P.1.part a = {a,b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      · rw [Finset.card_pair hab]
        exact hmatch a
    have hmem : cyclicSuccessor (P.1.part a) a ∈ ({a,b} : Finset (Fin n)) :=
      hset ▸ cyclicSuccessor_mem ⟨a,ha⟩ a
    exact (Finset.mem_insert.mp hmem).resolve_left (next_ne_self P a hc) |> Finset.mem_singleton.mp
  ext p
  constructor
  · rintro ⟨a,b,hab,hs,rfl⟩
    exact ⟨a, (succ a b hab hs).1, by rw [(succ a b hab hs).2]⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hab,hs⟩ := AuxSpanning.exists_swap_of_two_le g ha
    rw [(succ a b hab hs).2]
    exact ⟨a,b,hab,hs,rfl⟩

private theorem matching_compacts_eq {n k : ℕ} (g : MinimalFactorization (finRotate n))
    (hk : 1 ≤ k) (hkn : k ≤ n - 1)
    (hmatch : ∀ i, ((prefixPartition n k g).1.part i).card ≤ 2) :
    forestCompact n k g = partitionCompact (prefixPartition n k g) := by
  unfold forestCompact partitionCompact
  congr 1
  exact matching_rel_eq g hk hkn hmatch

private theorem dist_times_le (s t : unitInterval) :
    dist (boundaryPoint s) (boundaryPoint t) ≤ 2 * Real.pi * (1 - ((t : ℝ) - s)) := by
  have hs := AuxComplement.dist_boundaryPoint_le s 0
  have ht := AuxComplement.dist_boundaryPoint_le 1 t
  change dist (boundaryPoint s) (boundaryPoint 0) ≤ 2 * Real.pi * |(s : ℝ) - 0| at hs
  change dist (boundaryPoint 1) (boundaryPoint t) ≤ 2 * Real.pi * |1 - (t : ℝ)| at ht
  rw [sub_zero, abs_of_nonneg s.2.1, boundaryPoint_zero_eq_one] at hs
  rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)] at ht
  exact (dist_triangle _ (boundaryPoint 1) _).trans (by linarith)

private theorem timeChord_short {n k : ℕ} (g : MinimalFactorization (finRotate n))
    {ε : ℝ} (hgood : ¬hasMacroSwap n k ε g) {a b : Fin n} (hab : a ≠ b)
    (hs : Equiv.swap a b ∈ g.1.1.take k) :
    dist (boundaryPoint (labelTime a)) (boundaryPoint (labelTime b)) ≤ 2 * Real.pi * ε := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have main (a b : Fin n) (hab : a < b) (hs : Equiv.swap a b ∈ g.1.1.take k) :
      dist (boundaryPoint (labelTime a)) (boundaryPoint (labelTime b)) ≤ 2 * Real.pi * ε := by
    have hbad : ¬ (a,b) ∈ macroPairs n ε := fun hp => hgood ⟨(a,b),hp,hs⟩
    simp only [macroPairs, Finset.mem_filter, Finset.mem_univ, true_and, hab] at hbad
    have hgap : ((labelTime b : unitInterval) : ℝ) - (labelTime a : ℝ) =
        ((b.val - a.val : ℕ) : ℝ) / n := by
      change ((b.val + 1 : ℕ) : ℝ) / n - ((a.val + 1 : ℕ) : ℝ) / n = _
      rw [← sub_div, Nat.cast_sub hab.le]
      push_cast
      ring
    have hgap0 : 0 ≤ ((labelTime b : unitInterval) : ℝ) - (labelTime a : ℝ) := by
      rw [hgap]
      positivity
    rcases not_and_or.mp hbad with h | h
    · have h' := AuxComplement.dist_boundaryPoint_le (labelTime a) (labelTime b)
      have hd : ((labelTime b : unitInterval) : ℝ) - (labelTime a : ℝ) ≤ ε := by
        rw [hgap, div_le_iff₀ hn]
        exact le_of_not_ge h
      rw [abs_sub_comm, abs_of_nonneg hgap0] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    · have hd : 1 - (((labelTime b : unitInterval) : ℝ) - (labelTime a : ℝ)) ≤ ε := by
        rw [hgap, ← div_self hn.ne', ← sub_div, ← Nat.cast_sub (show b.val-a.val ≤ n by omega),
          div_le_iff₀ hn]
        exact le_of_not_ge h
      exact (dist_times_le (labelTime a) (labelTime b)).trans
        (mul_le_mul_of_nonneg_left hd (by positivity))
  rcases lt_or_gt_of_ne hab with hab | hab
  · exact main a b hab hs
  · rw [dist_comm]
    exact main b a hab (by rwa [Equiv.swap_comm])

private theorem forest_endpoint {n k : ℕ} {a b : Fin n}
    (g : MinimalFactorization (finRotate n)) (hab : a ≠ b)
    (hs : Equiv.swap a b ∈ g.1.1.take k) :
    boundaryPoint (labelTime a) ∈ forestCompact n k g := by
  have hp : (labelTime a, labelTime b) ∈ factorizationChordRelation n k g := ⟨a,b,hab,hs,rfl⟩
  unfold forestCompact finiteChordCompact
  split_ifs with h
  · exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hp, left_mem_segment ℝ _ _⟩⟩
  · exact (h ⟨_, hp⟩).elim

private theorem forest_hits {n k : ℕ} (g : MinimalFactorization (finRotate n))
    {A : Finset (Fin n)} (h : ¬avoids A (g.1.1.take k)) :
    ∃ a ∈ A, boundaryPoint (labelTime a) ∈ forestCompact n k g := by
  classical
  unfold avoids at h
  push Not at h
  obtain ⟨s,hs,hdis⟩ := h
  obtain ⟨x,hx,hxs⟩ := Finset.not_disjoint_iff.mp hdis
  obtain ⟨a,b,hab,rfl⟩ := g.2.1 s (List.mem_of_mem_take hs)
  rw [Equiv.Perm.support_swap hab, Finset.mem_insert, Finset.mem_singleton] at hxs
  rcases hxs with rfl | rfl
  · exact ⟨x,hx,forest_endpoint g hab hs⟩
  · exact ⟨x,hx,forest_endpoint g hab.symm (by rwa [Equiv.swap_comm])⟩

private theorem forest_within_circle {n k : ℕ} (g : MinimalFactorization (finRotate n))
    {ε : ℝ} (_hε : 0 < ε) (hgood : ¬hasMacroSwap n k ε g) {z : ClosedDisk}
    (hz : z ∈ forestCompact n k g) :
    ∃ y ∈ unitCircleCompact, dist z y ≤ 2 * Real.pi * ε := by
  unfold forestCompact finiteChordCompact at hz
  split_ifs at hz with _h
  · obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    obtain ⟨hp,hz⟩ := mem_iUnion.mp hp
    obtain ⟨a,b,hab,hs,rfl⟩ := hp
    refine ⟨boundaryPoint (labelTime a), BrownianAux.norm_boundaryPoint _, ?_⟩
    change (z : ℂ) ∈ segment ℝ _ _ at hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨u,hu,hu'⟩ := hz
    rw [Subtype.dist_eq, ← hu', dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left dist_nonneg hu.2).trans (timeChord_short g hgood hab hs)
  · have heq : z = boundaryPoint 0 := hz
    exact ⟨boundaryPoint 0, BrownianAux.norm_boundaryPoint _, by rw [heq, dist_self]; positivity⟩

private theorem avoids_labels_tendsto_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, K n ≤ n - 1) (hKinf : Tendsto K atTop atTop)
    (t : unitInterval) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n => ((uniformFactorizationPMF n).toMeasure
      {g | avoids (labelsNear n t e) (g.1.1.take (K n))}).toReal) atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hρ',hA⟩ := labelsNear_card t he
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hρ') (by linarith)).comp hKinf)
  filter_upwards [hA, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  exact avoiding_probability hn2 _ hρ.le hρ' hn _ (hK n hn2)

private theorem nonmatching_tendsto_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ((uniformFactorizationPMF n).toMeasure
      {g | ∃ i, 3 ≤ ((prefixPartition n (K n) g).1.part i).card}).toReal) atTop (𝓝 0) := by
  have ht := (hscale.pow 2).const_mul 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at ht
  have ht' : Tendsto (fun n : ℕ => 2 * (K n : ℝ)^2 / (n : ℝ)) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 ≤ (n : ℝ) := by positivity
    rw [div_pow, Real.sq_sqrt hn', mul_div_assoc]
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ ht'
  filter_upwards [hscale.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (4 : ℕ)] with n hn hn4
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hklt := (div_lt_one hs).mp hn
  have hs' : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    nlinarith
  have hkle : K n + K n ≤ n := by exact_mod_cast (show (K n : ℝ) + (K n : ℝ) ≤ n by linarith)
  have hkn := hK n (by omega)
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top]
  exact matching_fail_bound hkn.1 (by omega) (by omega)

private theorem sparse_pair_close {n k : ℕ} (g : MinimalFactorization (finRotate n))
    (hk : 1 ≤ k) (hkn : k ≤ n - 1) {η : ℝ} (hη : 0 < η)
    (T : Finset unitInterval)
    (hT : ∀ t : unitInterval, ∃ s ∈ T, dist t s < η / (8 * Real.pi))
    (hlong : ¬hasMacroSwap n k (η / (8 * Real.pi)) g)
    (hmatch : ∀ i, ((prefixPartition n k g).1.part i).card ≤ 2)
    (havoid : ∀ s ∈ T, ¬avoids (labelsNear n s (η / (8 * Real.pi))) (g.1.1.take k)) :
    dist (forestCompact n k g, partitionCompact (prefixPartition n k g))
      (unitCircleCompact, unitCircleCompact) ≤ η / 2 := by
  rw [← matching_compacts_eq g hk hkn hmatch, Prod.dist_eq, max_self]
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro z hz
    obtain ⟨y,hy,hd⟩ := forest_within_circle g (by positivity) hlong hz
    refine ⟨y,hy, hd.trans ?_⟩
    have hπ := Real.pi_pos
    field_simp [hπ.ne']
    linarith
  · intro z hz
    obtain ⟨t,rfl⟩ := circle_param hz
    obtain ⟨s,hs,hts⟩ := hT t
    obtain ⟨i,hi,hmem⟩ := forest_hits g (havoid s hs)
    have hsi : |(labelTime i : ℝ) - (s : ℝ)| < η / (8 * Real.pi) :=
      (Finset.mem_filter.mp hi).2
    have hts' : |(t : ℝ) - (s : ℝ)| < η / (8 * Real.pi) := hts
    have hz : dist (boundaryPoint t) (boundaryPoint (labelTime i)) ≤
        2 * Real.pi * (η / (8 * Real.pi)) + 2 * Real.pi * (η / (8 * Real.pi)) := by
      refine (dist_triangle _ (boundaryPoint s) _).trans (add_le_add ?_ ?_)
      · exact (AuxComplement.dist_boundaryPoint_le t s).trans
          (mul_le_mul_of_nonneg_left hts'.le (by positivity))
      · rw [dist_comm]
        exact (AuxComplement.dist_boundaryPoint_le (labelTime i) s).trans
          (mul_le_mul_of_nonneg_left hsi.le (by positivity))
    refine ⟨_,hmem,hz.trans ?_⟩
    field_simp [Real.pi_pos.ne']
    norm_num

private theorem L0_diagonal_toMeasure :
    (L0Law.map fun L => (L, L)).toMeasure = Measure.dirac (unitCircleCompact, unitCircleCompact) := by
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map (fun L => (L,L)) (Measure.dirac unitCircleCompact) = _
  exact Measure.map_dirac _

/-- Joint convergence to the diagonal circle law in the small-prefix regime of
Theorem 1.3(i) (thm:cvlam). -/
theorem tendsto_forestPartitionLaw_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hKinf : Tendsto K atTop atTop)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (L0Law.map fun L => (L, L))) := by
  classical
  apply MeasureTheory.tendsto_of_forall_isClosed_limsup_real_le'
  intro F hF
  rw [L0_diagonal_toMeasure]
  let z := (unitCircleCompact, unitCircleCompact)
  by_cases hz : z ∈ F
  · have hm : (Measure.dirac z).real F = 1 := by simp [measureReal_def, hz, hF.measurableSet]
    rw [show (unitCircleCompact, unitCircleCompact) = z from rfl, hm]
    exact Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le atTop fun n : ℕ =>
        measureReal_nonneg (μ := (forestPartitionLaw n (K n)).toMeasure) (s := F))
      (Eventually.of_forall fun n => measureReal_le_one (μ := (forestPartitionLaw n (K n)).toMeasure) (s := F))
  · obtain ⟨η,hη,hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl z hz
    let e := η / (8 * Real.pi)
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨Ts,_,hfin,hcov⟩ := finite_cover_balls_of_compact
      (isCompact_univ (X := unitInterval)) he
    let T := hfin.toFinset
    have hT (t : unitInterval) : ∃ s ∈ T, dist t s < e := by
      have hh := hcov (mem_univ t)
      simp only [mem_iUnion, Metric.mem_ball] at hh
      obtain ⟨s,hs,ht⟩ := hh
      exact ⟨s, hfin.mem_toFinset.mpr hs, ht⟩
    let M (n : ℕ) := (uniformFactorizationPMF n).toMeasure
    let A (n : ℕ) := {g | hasMacroSwap n (K n) e g}
    let B (n : ℕ) := {g : MinimalFactorization (finRotate n) |
      ∃ i, 3 ≤ ((prefixPartition n (K n) g).1.part i).card}
    let D (n : ℕ) (s : unitInterval) := {g : MinimalFactorization (finRotate n) | avoids (labelsNear n s e) (g.1.1.take (K n))}
    have hl : Tendsto (fun n => (M n).real (A n)) atTop (𝓝 0) :=
      macroSwaps_tendsto_zero K (fun n hn => (hK n hn).2) hscale he
    have hm : Tendsto (fun n => (M n).real (B n)) atTop (𝓝 0) :=
      nonmatching_tendsto_zero K hK hscale
    have hd : Tendsto (fun n => ∑ s ∈ T, (M n).real (D n s)) atTop (𝓝 0) := by
      simpa only [M, D, measureReal_def, Finset.sum_const_zero] using tendsto_finsetSum T
        (fun s _ => avoids_labels_tendsto_zero K (fun n hn => (hK n hn).2) hKinf s he)
    have htot := (hl.add hm).add hd
    rw [add_zero, add_zero] at htot
    have hbound : ∀ᶠ n in atTop, (forestPartitionLaw n (K n)).toMeasure.real F ≤
        (M n).real (A n) + (M n).real (B n) + ∑ s ∈ T, (M n).real (D n s) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      let gmap (g : MinimalFactorization (finRotate n)) :=
        (forestCompact n (K n) g, partitionCompact (prefixPartition n (K n) g))
      have hsub : gmap ⁻¹' F ⊆ A n ∪ B n ∪ ⋃ s ∈ T, D n s := by
        intro g hg
        by_contra hb
        have hA : g ∉ A n := fun h => hb (Or.inl (Or.inl h))
        have hB : g ∉ B n := fun h => hb (Or.inl (Or.inr h))
        have hD (s : unitInterval) (hs : s ∈ T) : g ∉ D n s :=
          fun h => hb (Or.inr (mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hs,h⟩⟩))
        have hmatch : ∀ i, ((prefixPartition n (K n) g).1.part i).card ≤ 2 := by
          intro i
          by_contra! h
          exact hB ⟨i,h⟩
        have hnear := sparse_pair_close g (hK n hn).1 (hK n hn).2 hη T hT hA hmatch hD
        have hgm : gmap g ∈ Metric.ball z η := mem_ball.mpr (hnear.trans_lt (half_lt_self hη))
        exact hball hgm hg
      change ((uniformFactorizationPMF n).map gmap).toMeasure.real F ≤ _
      rw [measureReal_def, PMF.toMeasure_map_apply _ _ _ measurable_from_top hF.measurableSet]
      calc (M n).real (gmap ⁻¹' F) ≤ (M n).real (A n ∪ B n ∪ ⋃ s ∈ T, D n s) := measureReal_mono hsub
        _ ≤ ((M n).real (A n) + (M n).real (B n)) + ∑ s ∈ T, (M n).real (D n s) :=
          (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
            (measureReal_biUnion_finset_le T _))
    have hz0 : (Measure.dirac z).real F = 0 := by simp [measureReal_def, hz, hF.measurableSet]
    change limsup (fun n => (forestPartitionLaw n (K n)).toMeasure.real F) atTop ≤ (Measure.dirac z).real F
    rw [hz0]
    have hconv := squeeze_zero' (Eventually.of_forall fun n =>
      measureReal_nonneg (μ := (forestPartitionLaw n (K n)).toMeasure) (s := F)) hbound htot
    exact hconv.limsup_eq.le

end MinimalFactorizationsLongCycle.Proofs.N11
