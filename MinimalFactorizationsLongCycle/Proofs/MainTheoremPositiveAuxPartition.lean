/-
Copyright (c) Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
import MinimalFactorizationsLongCycle.Proofs.MainTheoremCore
import MinimalFactorizationsLongCycle.Proofs.MainTheoremAuxSparseMatching
import BGW.Laminations.FactorizationBrownianReductionsAuxLaw
import BGW.Laminations.FactorizationBrownianReductionsAuxComplement
import BGW.Laminations.FactorizationBrownianReductionsAuxSpanning
import BGW.Laminations.BrownianAux
import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPrefix
import MinimalFactorizationsLongCycle.Proofs.CombinatoricsAuxFactorization
import BGW.MetricMeasure.WeakPerturbation

/-!
# Vertex augmentation and complementary partition laws

Comparison with the boundary grid in the sparse and dense prefix regimes.
-/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Classical
open BGW.Combinatorics BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization

namespace MinimalFactorizationsLongCycle.Proofs.N11

noncomputable section

private abbrev Factorization (n : ℕ) := MinimalFactorization (finRotate n)

local instance n11PartitionFactorizationMeasurableSpace (n : ℕ) : MeasurableSpace (MinimalFactorization (finRotate n)) := ⊤
local instance n11PartitionFactorizationMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (MinimalFactorization (finRotate n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private def factorizationMeasure (n : ℕ) : ProbabilityMeasure (Factorization n) :=
  ⟨(uniformFactorizationPMF n).toMeasure, inferInstance⟩

private theorem factorizationMeasure_map {X : Type*} [MeasurableSpace X] (n : ℕ)
    (f : Factorization n → X) :
    (factorizationMeasure n).map f = AuxLaw.pmfLaw (uniformFactorizationPMF n) f := by
  apply ProbabilityMeasure.toMeasure_injective
  exact PMF.toMeasure_map _ _ measurable_from_top

private theorem augmentedLaw_eq (n k : ℕ) :
    vertexAugmentedPrefixLaw n k = (factorizationMeasure n).map
      (fun f => finiteCompacts (prefixPartition n k f)) := by
  rw [factorizationMeasure_map]
  apply ProbabilityMeasure.toMeasure_injective
  exact congrArg PMF.toMeasure (PMF.map_comp _ _ _)

private theorem partitionLaw_eq (n k : ℕ) :
    partitionLaw n k = (factorizationMeasure n).map
      (fun f => partitionCompact (prefixPartition n k f)) := by
  rw [factorizationMeasure_map]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Prod.snd ((uniformFactorizationPMF n).map
    (fun f => (forestCompact n k f, partitionCompact (prefixPartition n k f)))).toMeasure = _
  rw [PMF.toMeasure_map _ _ measurable_snd, PMF.map_comp]
  rfl

private theorem forestLaw_eq (n k : ℕ) :
    forestLaw n k = (factorizationMeasure n).map (forestCompact n k) := by
  rw [factorizationMeasure_map]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map Prod.fst ((uniformFactorizationPMF n).map
    (fun f => (forestCompact n k f, partitionCompact (prefixPartition n k f)))).toMeasure = _
  rw [PMF.toMeasure_map _ _ measurable_fst, PMF.map_comp]
  rfl

private theorem boundary_mem_circle (t : unitInterval) : boundaryPoint t ∈ unitCircleCompact :=
  BrownianAux.norm_boundaryPoint t

private theorem circle_param {z : ClosedDisk} (hz : z ∈ unitCircleCompact) :
    ∃ t : unitInterval, z = boundaryPoint t := by
  change ‖(z : ℂ)‖ = 1 at hz
  let a := Complex.arg (z : ℂ)
  have hlo : -Real.pi < a := Complex.neg_pi_lt_arg _
  have hhi : a ≤ Real.pi := Complex.arg_le_pi _
  have hp := Real.pi_pos
  have hex : Complex.exp ((a : ℂ) * Complex.I) = (z : ℂ) := by
    simpa [hz, a] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  by_cases ha : a ≤ 0
  · let r := -a / (2 * Real.pi)
    have h0 : 0 ≤ r := div_nonneg (neg_nonneg.mpr ha) (by positivity)
    have h1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    refine ⟨⟨r, h0, h1⟩, Subtype.ext ?_⟩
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
    refine ⟨⟨r, h0, h1⟩, Subtype.ext ?_⟩
    change (z : ℂ) = Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ))
    have heq : -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
        (a : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) := by
      dsimp [r]
      push_cast
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
      ring
    rw [heq, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one, hex]

private theorem labelTime_mesh {n : ℕ} (hn : 0 < n) (t : unitInterval) :
    ∃ i : Fin n, dist (boundaryPoint t) (boundaryPoint (labelTime i)) ≤ 2 * Real.pi / n := by
  let x := (t : ℝ) * n
  let k := ⌊x⌋₊
  let i : Fin n := ⟨min k (n - 1), by omega⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 ≤ x := mul_nonneg t.2.1 (Nat.cast_nonneg _)
  have hxn : x ≤ n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg n)
  have hi : x ≤ (i.val : ℝ) + 1 ∧ (i.val : ℝ) + 1 ≤ x + 1 := by
    by_cases hk : k ≤ n - 1
    · change x ≤ (↑(min k (n - 1)) : ℝ) + 1 ∧ _
      simp only [min_eq_left hk, i]
      exact ⟨(Nat.lt_floor_add_one x).le, add_le_add_left (Nat.floor_le hx) _⟩
    · have hki : n ≤ k := by omega
      have he : x = (n : ℝ) := hxn.antisymm
        ((show (n : ℝ) ≤ k by exact_mod_cast hki).trans (Nat.floor_le hx))
      have hie : i.val + 1 = n := by dsimp [i]; omega
      have hieR : (i.val : ℝ) + 1 = n := by exact_mod_cast hie
      rw [he, hieR]
      constructor <;> linarith
  have hv : (labelTime i : ℝ) = ((i.val : ℝ) + 1) / n := by
    simp [labelTime]
  have h₁ : (t : ℝ) ≤ labelTime i := by
    rw [hv, le_div_iff₀ hnR]
    exact hi.1
  have h₂ : (labelTime i : ℝ) - t ≤ 1 / n := by
    rw [hv, div_sub' hnR.ne', div_le_div_iff_of_pos_right hnR]
    dsimp [x] at hi
    linarith [hi.2]
  refine ⟨i, (AuxComplement.dist_boundaryPoint_le t (labelTime i)).trans ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁), ← mul_one_div]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

private theorem coe_augmented {n : ℕ} (hn : 0 < n) (P : NonCrossingPartition n) :
    (finiteCompacts P : Set ClosedDisk) =
      (partitionCompact P : Set ClosedDisk) ∪
        Set.range (fun i : Fin n => boundaryPoint (labelTime i)) ∪ {boundaryPoint 0} := by
  rw [coe_finiteCompacts_eq_union hn]
  unfold partitionCompact finiteChordCompact
  have hzero : chord (0 : unitInterval) 0 = {boundaryPoint 0} := by
    ext z
    simp [chord, Subtype.ext_iff]
  split_ifs with h
  · change (chord 0 0 ∪ paperChordUnion (dottedChordRelation P)) ∪ _ =
      paperChordUnion (dottedChordRelation P) ∪ _ ∪ _
    rw [hzero]
    ac_rfl
  · have he := not_nonempty_iff_eq_empty.mp h
    change (chord 0 0 ∪ paperChordUnion (dottedChordRelation P)) ∪ _ =
      {boundaryPoint 0} ∪ _ ∪ {boundaryPoint 0}
    rw [he, hzero]
    simp [paperChordUnion]

private theorem boundary_mem_partition {n : ℕ} (P : NonCrossingPartition n) (i : Fin n)
    (hi : 2 ≤ (P.1.part i).card) : boundaryPoint (labelTime i) ∈ partitionCompact P := by
  have hpair : (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i)) ∈
      dottedChordRelation P := ⟨i, hi, rfl⟩
  unfold partitionCompact finiteChordCompact
  rw [dite_eq_left ⟨_, hpair⟩]
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hpair, left_mem_segment ℝ _ _⟩⟩

private theorem dense_label {n : ℕ} (P : NonCrossingPartition n)
    (hP : P.1.parts.card < n) (i : Fin n) :
    ∃ j : Fin n, 2 ≤ (P.1.part j).card ∧
      dist (boundaryPoint (labelTime i)) (boundaryPoint (labelTime j)) ≤
        2 * Real.pi * P.1.parts.card / n := by
  let m := P.1.parts.card
  let a := min i.val (n - (m + 1))
  let j (q : Fin (m + 1)) : Fin n := ⟨a + q.val, by dsimp [a, m] at *; omega⟩
  have hj : Function.Injective j := by
    intro q r h
    have hv := congrArg Fin.val h
    dsimp [j] at hv
    exact Fin.ext (by omega)
  have hex : ∃ q, 2 ≤ (P.1.part (j q)).card := by
    by_contra! h
    have he (q : Fin (m + 1)) : P.1.part (j q) = {j q} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.singleton_subset_iff.mpr (P.1.mem_part (Finset.mem_univ _))
      · simpa only [Finset.card_singleton] using Nat.lt_succ_iff.mp (h q)
    let e (q : Fin (m + 1)) : P.1.parts :=
      ⟨P.1.part (j q), P.1.part_mem.mpr (Finset.mem_univ _)⟩
    have hinj : Function.Injective e := by
      intro q r hqr
      have hv : P.1.part (j q) = P.1.part (j r) := congrArg Subtype.val hqr
      rw [he q, he r] at hv
      exact hj (Finset.singleton_injective hv)
    have hcard := Fintype.card_le_of_injective e hinj
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    omega
  obtain ⟨q, hq⟩ := hex
  have hi₀ : a ≤ i.val := min_le_left _ _
  have hi₁ : i.val ≤ a + m := by dsimp [a, m] at *; omega
  have hj₀ : a ≤ (j q).val := by dsimp [j]; omega
  have hj₁ : (j q).val ≤ a + m := by dsimp [j]; omega
  have hb₁ : i.val ≤ (j q).val + m := by omega
  have hb₂ : (j q).val ≤ i.val + m := by omega
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hab : |(labelTime i : ℝ) - labelTime (j q)| ≤ (m : ℝ) / n := by
    change |(↑(i.val + 1) : ℝ) / n - (↑((j q).val + 1) : ℝ) / n| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn, abs_le]
    push_cast
    constructor
    · linarith [show ((j q).val : ℝ) ≤ (i.val : ℝ) + m by exact_mod_cast hb₂]
    · linarith [show (i.val : ℝ) ≤ ((j q).val : ℝ) + m by exact_mod_cast hb₁]
  exact ⟨j q, hq, (AuxComplement.dist_boundaryPoint_le _ _).trans
    (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hab (by positivity))⟩

private theorem zero_eq_lastLabel {n : ℕ} (hn : 0 < n) :
    boundaryPoint 0 = boundaryPoint (labelTime (⟨n - 1, by omega⟩ : Fin n)) := by
  have he : labelTime (⟨n - 1, by omega⟩ : Fin n) = 1 := by
    apply Subtype.ext
    have hn' : n - 1 + 1 = n := by omega
    change ((↑(n - 1 + 1) : ℝ) / n) = 1
    rw [hn', div_self (by exact_mod_cast hn.ne')]
  rw [he]
  exact boundaryPoint_zero_eq_one

private theorem dist_partition_augmented {n : ℕ} (P : NonCrossingPartition n)
    (hP : P.1.parts.card < n) :
    dist (partitionCompact P) (finiteCompacts P) ≤ 2 * Real.pi * P.1.parts.card / n := by
  have hn : 0 < n := Nat.zero_lt_of_lt hP
  rw [NonemptyCompacts.dist_eq, coe_augmented hn]
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    exact ⟨x, Or.inl (Or.inl hx), by simp; positivity⟩
  · intro x hx
    have hgrid (i : Fin n) := dense_label P hP i
    have hnear (i : Fin n) : ∃ y ∈ (partitionCompact P : Set ClosedDisk),
        dist (boundaryPoint (labelTime i)) y ≤ 2 * Real.pi * P.1.parts.card / n := by
      obtain ⟨j, hj, hd⟩ := hgrid i
      exact ⟨_, boundary_mem_partition P j hj, hd⟩
    rcases hx with (hx | ⟨i, rfl⟩) | hx
    · exact ⟨x, hx, by simp; positivity⟩
    · exact hnear i
    · rw [mem_singleton_iff.mp hx, zero_eq_lastLabel hn]
      exact hnear _

private theorem dist_augmented_addCircle {n : ℕ} (hn : 0 < n) (P : NonCrossingPartition n) :
    dist (finiteCompacts P) (partitionCompact P ⊔ unitCircleCompact) ≤ 2 * Real.pi / n := by
  rw [NonemptyCompacts.dist_eq, coe_augmented hn, NonemptyCompacts.coe_sup]
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    refine ⟨x, ?_, by simp; positivity⟩
    rcases hx with (hx | ⟨i, rfl⟩) | hx
    · exact Or.inl hx
    · exact Or.inr (boundary_mem_circle _)
    · rw [mem_singleton_iff.mp hx]
      exact Or.inr (boundary_mem_circle _)
  · rintro x (hx | hx)
    · exact ⟨x, Or.inl (Or.inl hx), by simp; positivity⟩
    · obtain ⟨t, rfl⟩ := circle_param hx
      obtain ⟨i, hi⟩ := labelTime_mesh hn t
      exact ⟨_, Or.inl (Or.inr ⟨i, rfl⟩), hi⟩

private theorem map_add_circle (L : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hL : ∀ᵐ P ∂L.toMeasure, unitCircleCompact ≤ P) :
    L.map (fun P => P ⊔ unitCircleCompact) = L := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun P => P ⊔ unitCircleCompact) L.toMeasure = L.toMeasure
  have he : (fun P => P ⊔ unitCircleCompact) =ᵐ[L.toMeasure] id :=
    hL.mono fun _ hP => sup_eq_left.mpr hP
  rw [Measure.map_congr he, Measure.map_id]

/-- A dotted law with a limit containing the boundary circle has the same vertex-augmented limit. -/
theorem tendsto_augmented_of_partition (K : ℕ → ℕ)
    (L : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hL : ∀ᵐ P ∂L.toMeasure, unitCircleCompact ≤ P)
    (h : Tendsto (fun n => partitionLaw n (K n)) atTop (𝓝 L)) :
    Tendsto (fun n => vertexAugmentedPrefixLaw n (K n)) atTop (𝓝 L) := by
  let addCircle := fun P : NonemptyCompacts ClosedDisk => P ⊔ unitCircleCompact
  have hc : Continuous addCircle := continuous_id.sup continuous_const
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hc
  rw [show L.map addCircle = L from map_add_circle L hL] at hh
  have heq (n : ℕ) : (partitionLaw n (K n)).map addCircle = (factorizationMeasure n).map
      (fun f => addCircle (partitionCompact (prefixPartition n (K n) f))) := by
    rw [partitionLaw_eq]
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hc.measurable measurable_from_top
  simp only [heq] at hh
  simp only [augmentedLaw_eq]
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability factorizationMeasure
    (fun _ => measurable_from_top) (fun _ => measurable_from_top) ?_ hh
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).eventually (gt_mem_nhds hε)]
    with n hn hsmall
  have he : {f | ε < dist (finiteCompacts (prefixPartition n (K n) f))
      (addCircle (partitionCompact (prefixPartition n (K n) f)))} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact (lt_of_le_of_lt (dist_augmented_addCircle hn _) hsmall).not_gt hf
  simp [he]

/-- When the block count is sublinear, removing the singleton vertices preserves the limit. -/
theorem tendsto_partition_of_augmented (K : ℕ → ℕ)
    (hK : ∀ᶠ n in atTop, 1 ≤ K n ∧ K n < n)
    (hsmall : Tendsto (fun n => ((n - K n : ℕ) : ℝ) / n) atTop (𝓝 0))
    (L : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (h : Tendsto (fun n => vertexAugmentedPrefixLaw n (K n)) atTop (𝓝 L)) :
    Tendsto (fun n => partitionLaw n (K n)) atTop (𝓝 L) := by
  simp only [augmentedLaw_eq] at h
  simp only [partitionLaw_eq]
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability factorizationMeasure
    (fun _ => measurable_from_top) (fun _ => measurable_from_top) ?_ h
  intro ε hε
  have ht := hsmall.const_mul (2 * Real.pi)
  rw [mul_zero] at ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hK, ht.eventually (gt_mem_nhds hε)] with n hn hs
  have he : {f | ε < dist (partitionCompact (prefixPartition n (K n) f))
      (finiteCompacts (prefixPartition n (K n) f))} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    have hb : (prefixPartition n (K n) f).1.parts.card = n - K n :=
      LongCycleFactorizationAuxPrefix.blockCount_prefixPartition_of_lt hn.2 f
    have hd := dist_partition_augmented (prefixPartition n (K n) f) (by rw [hb]; omega)
    rw [hb, mul_div_assoc] at hd
    exact (hd.trans_lt hs).not_gt hf
  simp [he]

/-- The diagonal joint limit yields convergence of the dotted partition marginal. -/
theorem tendsto_partition_of_joint (K : ℕ → ℕ)
    (L : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (h : Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (L.map fun x => (x, x)))) :
    Tendsto (fun n => partitionLaw n (K n)) atTop (𝓝 L) := by
  have he : (L.map fun x => (x, x)).map Prod.snd = L := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.snd (Measure.map (fun x => (x, x)) L.toMeasure) = L.toMeasure
    have hm : Measurable (fun x : NonemptyCompacts ClosedDisk => (x, x)) :=
      measurable_id.prodMk measurable_id
    rw [Measure.map_map measurable_snd hm]
    exact Measure.map_id
  rw [← he]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_snd

private theorem dotted_subset_forest_of_matching {n k j : ℕ} (hkn : k < n) (hkj : k ≤ j)
    (f : Factorization n) (hm : ∀ i, ((prefixPartition n k f).1.part i).card ≤ 2) :
    paperChordUnion (dottedChordRelation (prefixPartition n k f)) ⊆
      (forestCompact n j f : Set ClosedDisk) := by
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  obtain ⟨⟨a, ha, rfl⟩, hx⟩ := mem_iUnion.mp hp
  let P := prefixPartition n k f
  obtain ⟨b, hab, hs⟩ := AuxSpanning.exists_swap_of_two_le f ha
  have hk : 1 ≤ k := by
    by_contra! h
    interval_cases k
    simp at hs
  have hb : b ∈ P.1.part a := by
    change b ∈ (prefixPartition n k f).1.part a
    rw [prefixPartition_eq_cyclePartition, mem_cyclePartition_part_iff]
    exact ((lemma2_2 hk (by omega) f).1 a b).mp (SimpleGraph.Adj.reachable ⟨hab, hs⟩)
  have haa := P.1.mem_part (Finset.mem_univ a)
  have hblock : P.1.part a = {a, b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨haa, Finset.singleton_subset_iff.mpr hb⟩
    · rw [Finset.card_pair hab]
      exact hm a
  obtain ⟨_, hcase⟩ := AuxSpanning.dotted_cases P a ha
  have hne : cyclicSuccessor (P.1.part a) a ≠ a := by
    rcases hcase with ⟨h, -⟩ | ⟨h, -⟩
    · exact h.ne'
    · exact h.ne
  have hmem : cyclicSuccessor (P.1.part a) a ∈ ({a,b} : Finset (Fin n)) :=
    hblock ▸ cyclicSuccessor_mem ⟨a, haa⟩ a
  have hsucc := Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left hne)
  have hrel : (labelTime a, labelTime b) ∈ factorizationChordRelation n j f :=
    ⟨a, b, hab, List.take_subset_take_left _ hkj hs, rfl⟩
  unfold forestCompact finiteChordCompact
  rw [dite_eq_left ⟨_, hrel⟩]
  change x ∈ chord (labelTime a) (labelTime (cyclicSuccessor (P.1.part a) a)) at hx
  rw [hsucc] at hx
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hrel, hx⟩⟩

private theorem matching_augmented_circle_dist {n k j : ℕ} (hkn : k < n) (hkj : k ≤ j)
    (f : Factorization n) (hm : ∀ i, ((prefixPartition n k f).1.part i).card ≤ 2) :
    dist (finiteCompacts (prefixPartition n k f)) unitCircleCompact ≤
      max (dist (forestCompact n j f) unitCircleCompact) (2 * Real.pi / n) := by
  have hn := Nat.zero_lt_of_lt hkn
  let F := forestCompact n j f
  let P := prefixPartition n k f
  have hf : ∀ x ∈ (F : Set ClosedDisk), ∃ y ∈ (unitCircleCompact : Set ClosedDisk),
      dist x y ≤ dist F unitCircleCompact := by
    intro x hx
    obtain ⟨y, hy, he⟩ := unitCircleCompact.isCompact.exists_infDist_eq_dist
      unitCircleCompact.nonempty x
    refine ⟨y, hy, ?_⟩
    rw [← he, NonemptyCompacts.dist_eq]
    exact Metric.infDist_le_hausdorffDist_of_mem hx
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded F.nonempty unitCircleCompact.nonempty
        F.isCompact.isBounded unitCircleCompact.isCompact.isBounded)
  have hc : ∀ x ∈ (partitionCompact P : Set ClosedDisk), x ∈ F ∨ x ∈ unitCircleCompact := by
    intro x hx
    unfold partitionCompact finiteChordCompact at hx
    split_ifs at hx with h
    · exact Or.inl (dotted_subset_forest_of_matching hkn hkj f hm hx)
    · rw [mem_singleton_iff.mp hx]
      exact Or.inr (boundary_mem_circle _)
  rw [NonemptyCompacts.dist_eq, coe_augmented hn]
  apply Metric.hausdorffDist_le_of_mem_dist (le_trans dist_nonneg (le_max_left _ _))
  · intro x hx
    have hh : x ∈ F ∨ x ∈ unitCircleCompact := by
      rcases hx with (hx | ⟨i, rfl⟩) | hx
      · exact hc x hx
      · exact Or.inr (boundary_mem_circle _)
      · rw [mem_singleton_iff.mp hx]
        exact Or.inr (boundary_mem_circle _)
    rcases hh with hh | hh
    · obtain ⟨y, hy, hd⟩ := hf x hh
      exact ⟨y, hy, hd.trans (le_max_left _ _)⟩
    · exact ⟨x, hh, dist_self x ▸ le_trans dist_nonneg (le_max_left _ _)⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := circle_param hx
    obtain ⟨i, hi⟩ := labelTime_mesh hn t
    exact ⟨_, Or.inl (Or.inr ⟨i, rfl⟩), hi.trans (le_max_right _ _)⟩

private theorem tendsto_not_matching (K : ℕ → ℕ)
    (hK : ∀ᶠ n in atTop, K n < n)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (factorizationMeasure n).toMeasure.real
      {f | ∃ i, 3 ≤ ((prefixPartition n (K n) f).1.part i).card}) atTop (𝓝 0) := by
  have ht := (hscale.pow 2).const_mul 2
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at ht
  have ht' : Tendsto (fun n : ℕ => 2 * (K n : ℝ)^2 / (n : ℝ)) atTop (𝓝 0) := by
    refine ht.congr' ?_
    exact Eventually.of_forall fun n => by
      dsimp
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_div_assoc]
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht'
  filter_upwards [hK, hscale.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (4 : ℕ)] with n hkn hn hn4
  by_cases hk : K n = 0
  · have he : {f : Factorization n | ∃ i, 3 ≤ ((prefixPartition n (K n) f).1.part i).card} =
        ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro f ⟨i, hi⟩
      rw [hk] at hi
      obtain ⟨_, _, hs⟩ := AuxSpanning.exists_swap_of_two_le (K := 0) (i := i) f (by omega)
      simp at hs
    rw [he, measureReal_empty, hk]
    positivity
  · have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hklt := (div_lt_one hs).mp hn
    have hs' : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
      nlinarith
    have hkle : K n + K n ≤ n := by
      exact_mod_cast (show (K n : ℝ) + (K n : ℝ) ≤ n by linarith)
    change ((uniformFactorizationPMF n).toMeasure _).toReal ≤ _
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSpace.measurableSet_top]
    exact matching_fail_bound (by omega) hkn (by omega)

private theorem exists_larger_sparse (K : ℕ → ℕ) (hK : ∀ n ≥ 2, K n ≤ n - 1)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    ∃ J : ℕ → ℕ, (∀ n, K n ≤ J n) ∧ (∀ n ≥ 2, 1 ≤ J n ∧ J n ≤ n - 1) ∧
      Tendsto J atTop atTop ∧
      Tendsto (fun n => (J n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  let s (n : ℕ) := Real.sqrt (n : ℝ)
  let r (n : ℕ) := Real.sqrt (s n)
  let M (n : ℕ) := min (n - 1) ⌊r n⌋₊
  let J (n : ℕ) := max (K n) (M n)
  have hs : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp hs
  have hm : Tendsto M atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (a + 1),
      (tendsto_atTop.1 (tendsto_nat_floor_atTop.comp hr)) a] with n hn hf
    exact le_min (by omega) hf
  have hMle (n : ℕ) : (M n : ℝ) ≤ r n :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hrdiv : Tendsto (fun n => r n / s n) atTop (𝓝 0) := by
    simp only [r, Real.sqrt_div_self]
    exact tendsto_inv_atTop_zero.comp hr
  have hMdiv : Tendsto (fun n => (M n : ℝ) / s n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right (hMle n) (Real.sqrt_nonneg _)) hrdiv
  refine ⟨J, fun n => le_max_left _ _, ?_, tendsto_atTop_mono (fun n => le_max_right (K n) (M n)) hm, ?_⟩
  · intro n hn
    have hr1 : 1 ≤ r n := by
      dsimp [r, s]
      have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
    exact ⟨(le_min (by omega) (Nat.le_floor (n := 1) (by exact_mod_cast hr1))).trans (le_max_right _ _),
      max_le (hK n hn) (min_le_left _ _)⟩
  · have hh := hscale.max hMdiv
    rw [max_self] at hh
    refine hh.congr fun n => ?_
    simp only [J, s, Nat.cast_max, max_div_div_right (Real.sqrt_nonneg _)]

private theorem tendsto_forest_tail (J : ℕ → ℕ)
    (h : Tendsto (fun n => forestLaw n (J n)) atTop (𝓝 L0Law)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (factorizationMeasure n).toMeasure.real
      {f | ε < dist (forestCompact n (J n) f) unitCircleCompact}) atTop (𝓝 0) := by
  let A : Set (NonemptyCompacts ClosedDisk) := {P | ε < dist P unitCircleCompact}
  have hA : IsOpen A := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hAc : unitCircleCompact ∉ closure A := by
    intro hmem
    have hc : closure A ⊆ {P | ε ≤ dist P unitCircleCompact} :=
      closure_minimal (fun P hx => show ε ≤ dist P unitCircleCompact from
        le_of_lt (show ε < dist P unitCircleCompact from hx)) (isClosed_le continuous_const (continuous_id.dist continuous_const))
    have he := hc hmem
    exact hε.not_ge (by simpa using he)
  have hzero : (L0Law : Measure _).real A = 0 := by
    change (Measure.dirac unitCircleCompact).real A = 0
    rw [measureReal_def, Measure.dirac_apply' _ hA.measurableSet]
    simp [A, hε.not_gt]
  have hfront : (L0Law : Measure _) (frontier A) = 0 := by
    change Measure.dirac unitCircleCompact (frontier A) = 0
    rw [Measure.dirac_apply' _ isClosed_frontier.measurableSet, indicator_of_notMem
      (fun hm => hAc hm.1)]
  have ht := ENNReal.tendsto_toReal (measure_ne_top (L0Law : Measure _) A)
    |>.comp (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hfront)
  change Tendsto (fun n => (forestLaw n (J n)).toMeasure.real A) atTop
    (𝓝 ((L0Law : Measure _).real A)) at ht
  rw [hzero] at ht
  refine ht.congr fun n => ?_
  rw [forestLaw_eq, ProbabilityMeasure.toMeasure_map, measureReal_def,
    Measure.map_apply measurable_from_top hA.measurableSet]
  rfl

/-- At a sub-square-root prefix scale the vertex-augmented law converges to the circle,
including for bounded prefixes. -/
theorem tendsto_augmented_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, K n ≤ n - 1)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => vertexAugmentedPrefixLaw n (K n)) atTop (𝓝 L0Law) := by
  obtain ⟨J, hKJ, hJ, hJinf, hJscale⟩ := exists_larger_sparse K hK hscale
  have hF : Tendsto (fun n => forestLaw n (J n)) atTop (𝓝 L0Law) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (theorem1_3_i_zero J hJ hJinf hJscale) continuous_fst
    have he : (L0Law.map fun x => (x, x)).map Prod.fst = L0Law := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map Prod.fst (Measure.map (fun x => (x, x)) L0Law.toMeasure) = L0Law.toMeasure
      have hm : Measurable (fun x : NonemptyCompacts ClosedDisk => (x, x)) :=
        measurable_id.prodMk measurable_id
      rw [Measure.map_map measurable_fst hm]
      exact Measure.map_id
    rwa [he] at h
  have hklt : ∀ᶠ n in atTop, K n < n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have := hK n hn
    omega
  have hbad := tendsto_not_matching K hklt hscale
  have hconst : Tendsto (fun n => (factorizationMeasure n).map
      (fun _ => unitCircleCompact)) atTop (𝓝 L0Law) := by
    refine tendsto_const_nhds.congr fun n => ?_
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.dirac unitCircleCompact = Measure.map (fun _ => unitCircleCompact)
      (factorizationMeasure n).toMeasure
    rw [Measure.map_const, measure_univ, one_smul]
  simp only [augmentedLaw_eq]
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability factorizationMeasure
    (fun _ => measurable_from_top) (fun _ => measurable_const) ?_ hconst
  intro ε hε
  have htotal := (tendsto_forest_tail J hF ε hε).add hbad
  rw [add_zero] at htotal
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ htotal
  filter_upwards [hklt, (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).eventually
    (Iic_mem_nhds hε)] with n hn hmesh
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro f hf
  by_contra h
  have hf' : dist (forestCompact n (J n) f) unitCircleCompact ≤ ε :=
    le_of_not_gt fun hh => h (Or.inl hh)
  have hm (i : Fin n) : ((prefixPartition n (K n) f).1.part i).card ≤ 2 := by
    by_contra hi
    exact h (Or.inr ⟨i, by omega⟩)
  exact (not_lt_of_ge ((matching_augmented_circle_dist hn (hKJ n) f hm).trans
    (max_le hf' hmesh))) hf

/-- The diagonal chords in the càdlàg coding contain the circle. -/
theorem unitCircle_le_cadlag (Z : BGW.Skorokhod.D 1 ℝ) :
    unitCircleCompact ≤ paperCadlagCompacts Z := by
  intro z hz
  obtain ⟨t, rfl⟩ := circle_param hz
  apply subset_closure
  exact mem_iUnion.mpr ⟨(t, t), mem_iUnion.mpr ⟨Or.inl rfl, left_mem_segment ℝ _ _⟩⟩

end

end MinimalFactorizationsLongCycle.Proofs.N11
