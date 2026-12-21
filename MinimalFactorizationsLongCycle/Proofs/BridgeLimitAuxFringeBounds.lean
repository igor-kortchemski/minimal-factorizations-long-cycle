/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees

import BGW.Multitype.TwoType.OrdinaryVervaat

/-!
# Count normalizers in the marked fringe decomposition
-/

public section

open BGW BGW.Multitype.TwoType BGW.Probability.WeightedBridge
open scoped NNReal BigOperators BGW.Multitype.TwoType

namespace MinimalFactorizationsLongCycle.Proofs.N7

private abbrev WhiteSplits (m : ℕ) :=
  {p : Fin (m + 2) × Fin (m + 2) // p.1.val + p.2.val ≤ m}

private abbrev WhiteWords (m a b c : ℕ) (p : WhiteSplits m) :=
  Bridge a p.val.1.val × Bridge b p.val.2.val × Bridge c (m - p.val.1.val - p.val.2.val)

private def joinWhiteWords {m a b c : ℕ} (p : Σ p : WhiteSplits m, WhiteWords m a b c p) :
    Bridge ((a + b) + c) m :=
  ⟨Fin.append (Fin.append p.2.1.val p.2.2.1.val) p.2.2.2.val, by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [p.2.1.property, p.2.2.1.property, p.2.2.2.property]
    have := p.1.property
    omega⟩

private theorem joinWhiteWords_injective {m a b c : ℕ} :
    Function.Injective (joinWhiteWords (m := m) (a := a) (b := b) (c := c)) := by
  rintro ⟨p, x, y, z⟩ ⟨q, u, v, w⟩ h
  have he := congrArg Subtype.val h
  have h₁ : x.val = u.val := by
    funext j
    have := congrFun he (Fin.castAdd c (Fin.castAdd b j))
    simpa only [joinWhiteWords, Fin.append_left] using this
  have h₂ : y.val = v.val := by
    funext j
    have := congrFun he (Fin.castAdd c (Fin.natAdd a j))
    simpa only [joinWhiteWords, Fin.append_left, Fin.append_right] using this
  have h₃ : z.val = w.val := by
    funext j
    have := congrFun he (Fin.natAdd (a + b) j)
    simpa only [joinWhiteWords, Fin.append_right] using this
  have hpq : p = q := by
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (x.property.symm.trans ((congrArg (fun r => ∑ i, r i) h₁).trans u.property))
    · exact Fin.ext (y.property.symm.trans ((congrArg (fun r => ∑ i, r i) h₂).trans v.property))
  subst q
  exact congrArg (Sigma.mk p) (Prod.ext (Subtype.ext h₁) (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃)))

open Classical in
private theorem white_convolution_le (w : ℕ → ℝ≥0) (N a b c : ℕ) :
    (∑ p : Fin (N + 2) × Fin (N + 2), if p.1.val + p.2.val ≤ N then
      normalizer w a p.1.val * normalizer w b p.2.val *
        normalizer w c (N - p.1.val - p.2.val) else 0)
      ≤ normalizer w (a + b + c) N := by
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (Finset.univ.filter (fun p : Fin (N + 2) × Fin (N + 2) =>
    p.1.val + p.2.val ≤ N)) (fun p => Finset.mem_filter_univ p) (fun p =>
      normalizer w a p.1.val * normalizer w b p.2.val *
        normalizer w c (N - p.1.val - p.2.val))]
  change (∑ p : WhiteSplits N, _) ≤ _
  have hsum : (∑ p : WhiteSplits N,
      ∑ x : Bridge a p.val.1.val, ∑ y : Bridge b p.val.2.val,
        ∑ z : Bridge c (N - p.val.1.val - p.val.2.val), weight w x * weight w y * weight w z) =
      ∑ p : Σ p : WhiteSplits N, WhiteWords N a b c p, weight w (joinWhiteWords p) := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    change _ = ∑ q : Bridge a p.val.1.val × Bridge b p.val.2.val ×
      Bridge c (N - p.val.1.val - p.val.2.val), _
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl]
    intro x _
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl]
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    rw [weight, weight, weight, weight]
    change _ = ∏ j, w (Fin.append (Fin.append x.val y.val) z.val j)
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  calc
    _ = ∑ p : Σ p : WhiteSplits N, WhiteWords N a b c p, weight w (joinWhiteWords p) := ?_
    _ ≤ _ := Finset.sum_le_sum_of_injOn joinWhiteWords joinWhiteWords_injective.injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [← Finset.mul_sum, ← Finset.sum_mul, normalizer]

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

/-- The two pairs of type counts for the subtrees at the marked black vertex. -/
abbrev FringeCounts (N A : ℕ) :=
  Fin (N + 1) × Fin (A + 1) × Fin (N + 1) × Fin (A + 1)

/-- The counts fit in the original cell, and each subtree meets the size threshold. -/
abbrev largeCounts {N A : ℕ} (a : ℝ) (p : FringeCounts N A) : Prop :=
  p.1.val + p.2.2.1.val ≤ N ∧ p.2.1.val + p.2.2.2.val ≤ A ∧
    a ≤ (p.1.val : ℝ) + p.2.1.val ∧ a ≤ (p.2.2.1.val : ℝ) + p.2.2.2.val

private def exchangeFringeCell (N A : ℕ) : CountCell .odd N A ≃ CountCell .even A N where
  toFun t := by
    have ht : t.val = ⟨t.val.tree, .odd⟩ := TwoTypeTree.ext rfl t.property.1
    refine ⟨⟨t.val.tree, .even⟩, rfl, ?_, ?_⟩
    · have h := t.property.2.2
      rw [ht, count_mk_odd_odd] at h
      rw [count_mk_even_even]
      exact h
    · have h := t.property.2.1
      rw [ht, count_mk_odd_even] at h
      rw [count_mk_even_odd]
      exact h
  invFun t := by
    have ht : t.val = ⟨t.val.tree, .even⟩ := TwoTypeTree.ext rfl t.property.1
    refine ⟨⟨t.val.tree, .odd⟩, rfl, ?_, ?_⟩
    · have h := t.property.2.2
      rw [ht, count_mk_even_odd] at h
      rw [count_mk_odd_even]
      exact h
    · have h := t.property.2.1
      rw [ht, count_mk_even_even] at h
      rw [count_mk_odd_odd]
      exact h
  left_inv t := Subtype.ext (TwoTypeTree.ext rfl t.property.1.symm)
  right_inv t := Subtype.ext (TwoTypeTree.ext rfl t.property.1.symm)

private theorem oddCountNormalizer_real (w : VertexType → ℕ → ℝ≥0) (N A : ℕ) :
    (countNormalizer w .odd N A : ℝ) =
      (1 / (A : ℝ)) * normalizer (w .even) N (A - 1) * normalizer (w .odd) A N := by
  by_cases hA : 0 < A
  · let w' (r : VertexType) := if r = .even then w .odd else w .even
    have he : countNormalizer w .odd N A = countNormalizer w' .even A N := by
      unfold countNormalizer
      apply Fintype.sum_equiv (exchangeFringeCell N A)
      intro t
      have ht : t.val = ⟨t.val.tree, .odd⟩ := TwoTypeTree.ext rfl t.property.1
      change twoTypeWeight w t.val = twoTypeWeight w' ⟨t.val.tree, .even⟩
      conv_lhs => rw [ht]
      change (parityWeights (w .even) (w .odd) t.val.tree).2 =
        (parityWeights (w .odd) (w .even) t.val.tree).1
      rw [parityWeights_snd_eq_prod_parityDegrees, parityWeights_fst_eq_prod_parityDegrees]
    rw [he, countNormalizer_real w' hA, mul_right_comm]
    rfl
  · have hEmpty : IsEmpty (CountCell .odd N A) := by
      refine ⟨fun t => ?_⟩
      have ht := one_le_count_rootType t.val
      rw [t.property.1, t.property.2.2] at ht
      omega
    rw [show A = 0 by omega] at *
    simp [countNormalizer]

private theorem markedCountNormalizer_real (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hN : 0 < N) : (countNormalizer w .even N A : ℝ) * N =
      normalizer (w .even) N A * normalizer (w .odd) A (N - 1) := by
  have he := congrArg (fun q : ℝ≥0 => (q : ℝ))
    ((natCast_mul_countNormalizer_eq_twoCoordinateNormalizer w A hN).trans
      (twoCoordinateNormalizer_eq_mul w N A (N - 1)))
  push_cast at he
  rwa [mul_comm]

private def reindexFringe (N A : ℕ) : FringeCounts N A ≃
    (Fin (A + 1) × Fin (A + 1)) × (Fin (N + 1) × Fin (N + 1)) where
  toFun p := ((p.2.1, p.2.2.2), (p.1, p.2.2.1))
  invFun p := (p.2.1, p.1.1, p.2.2, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- Convolution of the white counts bounds the marked-fringe sum by the
white endpoint normalizer and the reciprocal counts of the two white roots. -/
theorem binary_fringe_sum_bound (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (a B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i j : ℕ, i ≤ N → j ≤ A → a ≤ (i : ℝ) + j →
      (normalizer (w .even) i (j - 1) : ℝ) ≤ B)
    (hb1 : ∀ i j : ℕ, (normalizer (w .even) i j : ℝ) ≤ 1) :
    (∑ p : FringeCounts N A, if largeCounts a p then
      (countNormalizer w .odd p.1.val p.2.1.val : ℝ) *
        countNormalizer w .odd p.2.2.1.val p.2.2.2.val *
        countNormalizer w .even (N - p.1.val - p.2.2.1.val) (A - p.2.1.val - p.2.2.2.val) *
        (N - p.1.val - p.2.2.1.val : ℕ) else 0) ≤
      (∑ j : Fin (A + 1), B / (j.val : ℝ)) ^ 2 * normalizer (w .odd) A (N - 1) := by
  classical
  cases N with
  | zero =>
    simp only [Nat.zero_sub, Nat.cast_zero, mul_zero, ite_self, Finset.sum_const_zero]
    positivity
  | succ N =>
    let F (i j : Fin (A + 1)) (p q : Fin (N + 2)) : ℝ :=
      if largeCounts a (p, i, q, j) then
        (countNormalizer w .odd p.val i.val : ℝ) * countNormalizer w .odd q.val j.val *
          countNormalizer w .even (N + 1 - p.val - q.val) (A - i.val - j.val) *
          (N + 1 - p.val - q.val : ℕ) else 0
    rw [← Equiv.sum_comp (reindexFringe (N + 1) A).symm, Fintype.sum_prod_type, pow_two,
      Finset.sum_mul, Finset.sum_mul]
    change (∑ p : Fin (A + 1) × Fin (A + 1), ∑ q : Fin (N + 2) × Fin (N + 2),
      F p.1 p.2 q.1 q.2) ≤ _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i.val + j.val ≤ A
    · let W (p : Fin (N + 2) × Fin (N + 2)) : ℝ :=
        if p.1.val + p.2.val ≤ N then (normalizer (w .odd) i.val p.1.val : ℝ) *
          normalizer (w .odd) j.val p.2.val * normalizer (w .odd) (A - i.val - j.val)
            (N - p.1.val - p.2.val) else 0
      calc
        _ ≤ ∑ p, (B / (i.val : ℝ) * (B / (j.val : ℝ))) * W p := by
          apply Finset.sum_le_sum
          intro p _
          by_cases h : largeCounts a (p.1, i, p.2, j)
          · dsimp only [F]
            rw [ite_eq_left h]
            by_cases hp : p.1.val + p.2.val ≤ N
            · have hp' : 0 < N + 1 - p.1.val - p.2.val := by omega
              dsimp only [W]
              rw [ite_eq_left hp, mul_assoc (countNormalizer w .odd p.1.val i.val *
                countNormalizer w .odd p.2.val j.val : ℝ), markedCountNormalizer_real _ _ _ hp',
                show N + 1 - p.1.val - p.2.val - 1 = N - p.1.val - p.2.val by omega,
                oddCountNormalizer_real, oddCountNormalizer_real]
              calc
                _ ≤ (1 / (i.val : ℝ) * B * normalizer (w .odd) i.val p.1.val) *
                    (1 / (j.val : ℝ) * B * normalizer (w .odd) j.val p.2.val) *
                    (1 * normalizer (w .odd) (A - i.val - j.val) (N - p.1.val - p.2.val)) := by
                  gcongr
                  · exact hb _ _ (by omega) (by omega) h.2.2.1
                  · exact hb _ _ (by omega) (by omega) h.2.2.2
                  · apply hb1
                _ = _ := by ring
            · dsimp only [W]
              rw [show N + 1 - p.1.val - p.2.val = 0 by omega, ite_eq_right hp]
              simp
          · dsimp only [F]
            rw [ite_eq_right h]
            apply mul_nonneg (by positivity)
            dsimp [W]
            split <;> positivity
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have he : i.val + j.val + (A - i.val - j.val) = A := by omega
          have hW := white_convolution_le (w .odd) N i.val j.val (A - i.val - j.val)
          rw [he] at hW
          rw [Nat.add_sub_cancel]
          have heW : (∑ p, W p) = (↑(∑ p : Fin (N + 2) × Fin (N + 2),
              if p.1.val + p.2.val ≤ N then normalizer (w .odd) i.val p.1.val *
                normalizer (w .odd) j.val p.2.val *
                normalizer (w .odd) (A - i.val - j.val) (N - p.1.val - p.2.val)
              else 0 : ℝ≥0) : ℝ) := by
            push_cast
            apply Finset.sum_congr rfl
            intro p _
            dsimp only [W]
            split <;> simp_all
          rw [heW]
          exact_mod_cast hW
    · have hF (p : Fin (N + 2) × Fin (N + 2)) : F i j p.1 p.2 = 0 := by
        dsimp only [F]
        rw [ite_eq_right (fun h => hij h.2.1)]
      simp only [hF, Finset.sum_const_zero]
      positivity

end MinimalFactorizationsLongCycle.Proofs.N7
