/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferForestAux

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import MinimalFactorizationsLongCycle.StatementDefs.Trees
public import BGW.Multitype.TwoType.ExceptionalRootTransferCondLawAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferPacketAux

/-!
# Ordered forest conditioning

The white-first remainder of the root grafts is the minimum of the
remainder count pairs of the corresponding ordered forest.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Multitype.TwoType
open scoped ENNReal NNReal Topology BigOperators

namespace MinimalFactorizationsLongCycle.Proofs.N10

private def GraftListValid (M K : ℕ) (L : List TwoTypeTree) : Prop :=
  (∀ t ∈ L, t.rootType = .even) ∧ (L.map fun t => count t .even).sum = M ∧
    (L.map fun t => count t .odd).sum = K

private theorem toList_length {b M K : ℕ} (f : OrderedBlackForest b M K) :
    f.toList.length = b := by
  simp [OrderedBlackForest.toList]

private theorem toList_valid {b M K : ℕ} (f : OrderedBlackForest b M K) :
    GraftListValid M K f.toList := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact (f.1 i).2.2.2.1
  · rw [OrderedBlackForest.toList, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_congr rfl fun i _ => (f.1 i).2.2.2.2.1).trans f.2.1
  · rw [OrderedBlackForest.toList, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_congr rfl fun i _ => (f.1 i).2.2.2.2.2).trans f.2.2

private theorem boundedBlackTree_ext {M K : ℕ} {x y : BoundedBlackTree M K}
    (h : x.2.2.1 = y.2.2.1) : x = y := by
  obtain ⟨⟨n, hn⟩, ⟨a, ha⟩, ⟨t, ht⟩⟩ := x
  obtain ⟨⟨n', hn'⟩, ⟨a', ha'⟩, ⟨t', ht'⟩⟩ := y
  dsimp only at h
  subst h
  have h1 : n = n' := ht.2.1.symm.trans ht'.2.1
  have h2 : a = a' := ht.2.2.symm.trans ht'.2.2
  subst h1
  subst h2
  rfl

private theorem toList_injective {b M K : ℕ} :
    Function.Injective (OrderedBlackForest.toList : OrderedBlackForest b M K → _) := by
  intro f g h
  unfold OrderedBlackForest.toList at h
  have h' := List.ofFn_injective h
  apply Subtype.ext
  funext i
  exact boundedBlackTree_ext (congrFun h' i)

private theorem exists_toList {b M K : ℕ} (L : List TwoTypeTree) (hlen : L.length = b)
    (hL : GraftListValid M K L) : ∃ f : OrderedBlackForest b M K, f.toList = L := by
  subst hlen
  obtain ⟨hroot, hM, hK⟩ := hL
  have hle (g : TwoTypeTree → ℕ) (i : Fin L.length) : g L[i.1] ≤ (L.map g).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (List.getElem_mem i.2))
  refine ⟨⟨fun i => ⟨⟨count L[i.1] .even, ?_⟩, ⟨count L[i.1] .odd, ?_⟩,
      ⟨L[i.1], hroot _ (List.getElem_mem i.2), rfl, rfl⟩⟩, ?_, ?_⟩, ?_⟩
  · have := hle (fun t => count t .even) i
    omega
  · have := hle (fun t => count t .odd) i
    omega
  · refine Eq.trans ?_ hM
    calc _ = ∑ i : Fin L.length, count L[i.1] .even := rfl
      _ = _ := by
        rw [← List.sum_ofFn, List.ofFn_getElem_eq_map L (fun t => count t .even)]
  · refine Eq.trans ?_ hK
    calc _ = ∑ i : Fin L.length, count L[i.1] .odd := rfl
      _ = _ := by
        rw [← List.sum_ofFn, List.ofFn_getElem_eq_map L (fun t => count t .odd)]
  · exact List.ofFn_getElem

/-- The white-first minimum remainder among the possible deletions. -/
noncomputable def forestRemainder {k N A : ℕ} (hk : 0 < k)
    (f : OrderedBlackForest k N A) : ℕ × ℕ :=
  ofLex (Finset.univ.inf' (⟨⟨0, hk⟩, Finset.mem_univ _⟩)
    (fun i : Fin k => toLex (A - (f.1 i).2.1.1, N - (f.1 i).1.1)))

private theorem eraseGraft_count_sum (d : RootGraftData) (i : Fin d.grafts.length)
    (c : VertexType) :
    ((d.eraseGraft i).map fun t => count t c).sum =
      (d.grafts.map fun t => count t c).sum - count (d.grafts.get i) c := by
  have h := List.take_append_drop i.val d.grafts
  rw [← List.getElem_cons_drop i.isLt] at h
  have he := congrArg (fun L : List TwoTypeTree => (L.map fun t => count t c).sum) h
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at he
  simp only [RootGraftData.eraseGraft, List.map_append, List.sum_append, List.get_eq_getElem]
  omega

private theorem nonDominantCounts_toList {k N A : ℕ} (hk : 0 < k)
    (f : OrderedBlackForest k N A) (D : List ℕ) :
    nonDominantCounts ⟨D, f.toList⟩ = forestRemainder hk f := by
  let d : RootGraftData := ⟨D, f.toList⟩
  have hlen : d.grafts.length = k := toList_length f
  obtain ⟨j, hj⟩ : ∃ j, dominantGraft d = some j := by
    cases h : dominantGraft d with
    | none => have := (dominantGraft_eq_none_iff d).1 h; simp_all
    | some j => exact ⟨j, rfl⟩
  have hkey (i : Fin d.grafts.length) :
      ((nonDominantCountsAt_BW d i).2, (nonDominantCountsAt_BW d i).1) =
        (A - (f.1 (i.cast hlen)).2.1.1, N - (f.1 (i.cast hlen)).1.1) := by
    have hg : d.grafts.get i = (f.1 (i.cast hlen)).2.2.1 := by
      have hi : i.val < (List.ofFn fun j => (f.1 j).2.2.1).length := by
        rw [List.length_ofFn]
        exact (i.cast hlen).isLt
      change (List.ofFn (fun j => (f.1 j).2.2.1))[i.val]'hi = _
      rw [List.getElem_ofFn]
      rfl
    have hv := toList_valid f
    simp only [nonDominantCountsAt_BW, eraseGraft_count_sum, hg]
    rw [show (d.grafts.map fun t => count t .odd).sum = A from hv.2.2,
      show (d.grafts.map fun t => count t .even).sum = N from hv.2.1]
    rw [(f.1 (i.cast hlen)).2.2.2.2.1, (f.1 (i.cast hlen)).2.2.2.2.2]
  change nonDominantCounts d = _
  rw [nonDominantCounts, nonDominantGrafts, hj]
  change ((nonDominantCountsAt_BW d j).2, (nonDominantCountsAt_BW d j).1) = _
  apply (toLex : (ℕ × ℕ) ≃ (ℕ ×ₗ ℕ)).injective
  rw [forestRemainder, toLex_ofLex]
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    have h := dominantGraft_minimizer d hj (i.cast hlen.symm)
    have hi : (i.cast hlen.symm).cast hlen = i := Fin.ext rfl
    rw [hkey j, hkey (i.cast hlen.symm), hi] at h
    rw [hkey j]
    exact h
  · rw [hkey]
    exact Finset.inf'_le _ (Finset.mem_univ (j.cast hlen))

private def graftKey (L : List TwoTypeTree) (i : ℕ) : ℕ ×ₗ ℕ :=
  toLex (((L.eraseIdx i).map fun t => count t .odd).sum,
    ((L.eraseIdx i).map fun t => count t .even).sum)

private theorem lexKey_eq_graftKey (d : RootGraftData) (i : Fin d.grafts.length) :
    (toLex ((nonDominantCountsAt_BW d i).2, (nonDominantCountsAt_BW d i).1) : ℕ ×ₗ ℕ) =
      graftKey d.grafts i.1 := by
  simp only [graftKey, nonDominantCountsAt_BW, RootGraftData.eraseGraft,
    List.eraseIdx_eq_take_drop_succ]

private theorem dominantGraft_eq_some_of (d : RootGraftData) (j : Fin d.grafts.length)
    (hmin : ∀ i : Fin d.grafts.length, graftKey d.grafts j.1 ≤ graftKey d.grafts i.1)
    (hfirst : ∀ i : Fin d.grafts.length, i < j →
      graftKey d.grafts i.1 ≠ graftKey d.grafts j.1) :
    dominantGraft d = some j := by
  obtain ⟨k, hk⟩ : ∃ k, dominantGraft d = some k := by
    cases hd : dominantGraft d with
    | none =>
        have hg := (dominantGraft_eq_none_iff d).1 hd
        have hj := j.isLt
        simp [hg] at hj
    | some k => exact ⟨k, rfl⟩
  have hk1 := dominantGraft_minimizer d hk
  have hk2 := dominantGraft_first_minimizer d hk
  simp only [lexKey_eq_graftKey] at hk1 hk2
  have heq : graftKey d.grafts k.1 = graftKey d.grafts j.1 := le_antisymm (hk1 j) (hmin k)
  rw [hk]
  congr 1
  rcases lt_trichotomy k j with hlt | heq' | hgt
  · exact absurd heq (hfirst k hlt)
  · exact heq'
  · exact absurd heq.symm (hk2 j hgt)

private theorem graftKey_congr {L L' : List TwoTypeTree}
    (h : L.map (fun t => (count t .even, count t .odd)) =
      L'.map (fun t => (count t .even, count t .odd))) (i : ℕ) :
    graftKey L i = graftKey L' i := by
  have he := congrArg (fun l => ((l.eraseIdx i).map Prod.fst).sum) h
  have ho := congrArg (fun l => ((l.eraseIdx i).map Prod.snd).sum) h
  simp only [List.eraseIdx_map, List.map_map, Function.comp_def] at he ho
  simp only [graftKey, he, ho]

/-- The dominant index depends only on the ordered list of graft colour counts. -/
private theorem domIdx_congr {d d' : RootGraftData}
    (h : d.grafts.map (fun t => (count t .even, count t .odd)) =
      d'.grafts.map (fun t => (count t .even, count t .odd))) :
    (dominantGraft d).map Fin.val = (dominantGraft d').map Fin.val := by
  have hlen : d.grafts.length = d'.grafts.length := by simpa using congrArg List.length h
  have hkey := graftKey_congr h
  cases hd : dominantGraft d with
  | none =>
      have hL : d.grafts = [] := (dominantGraft_eq_none_iff _).1 hd
      have hL' : d'.grafts = [] := by
        rw [hL] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      rw [(dominantGraft_eq_none_iff _).2 hL']
      rfl
  | some k =>
      have hk1 := dominantGraft_minimizer _ hd
      have hk2 := dominantGraft_first_minimizer _ hd
      simp only [lexKey_eq_graftKey] at hk1 hk2
      have hk' : k.1 < d'.grafts.length := hlen ▸ k.isLt
      have hd' : dominantGraft d' = some ⟨k.1, hk'⟩ := by
        apply dominantGraft_eq_some_of
        · intro i
          have := hk1 ⟨i.1, hlen.symm ▸ i.isLt⟩
          simpa only [hkey] using this
        · intro i hi
          have := hk2 ⟨i.1, hlen.symm ▸ i.isLt⟩ (by simpa only [Fin.lt_def] using hi)
          simpa only [hkey] using this
      rw [hd']
      rfl

private theorem nonDominantCounts_of_dominantGraft {d : RootGraftData}
    {k : Fin d.grafts.length} (hk : dominantGraft d = some k) :
    nonDominantCounts d = (((d.grafts.eraseIdx k.1).map fun t => count t .odd).sum,
      ((d.grafts.eraseIdx k.1).map fun t => count t .even).sum) := by
  simp only [nonDominantCounts, nonDominantGrafts, hk, RootGraftData.eraseGraft,
    List.eraseIdx_eq_take_drop_succ]

private theorem nonDominantCounts_mk (D : List ℕ) (L : List TwoTypeTree) :
    nonDominantCounts ⟨D, L⟩ = nonDominantCounts ⟨[], L⟩ := by
  have hm := domIdx_congr (d := ⟨D, L⟩) (d' := ⟨[], L⟩) rfl
  cases hd : dominantGraft (⟨[], L⟩ : RootGraftData) with
  | none =>
      have hL : L = [] := (dominantGraft_eq_none_iff _).1 hd
      have hd' : dominantGraft (⟨D, L⟩ : RootGraftData) = none :=
        (dominantGraft_eq_none_iff _).2 hL
      simp only [nonDominantCounts, nonDominantGrafts, hd, hd']
  | some k =>
      rw [hd, Option.map_some] at hm
      obtain ⟨k', hk', hkk⟩ := Option.map_eq_some_iff.mp hm
      rw [nonDominantCounts_of_dominantGraft hk', nonDominantCounts_of_dominantGraft hd, hkk]

/-- The joint root summary atom factors into its root-count atom and the
conditional forest remainder atom. -/
theorem forestRemainder_cond_atom (w : VertexType → ℕ → ℝ≥0) (N A a k : ℕ)
    (hk : 0 < k)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (hf : 0 < orderedBlackForestNormalizer w k (N - 1) (A - a))
    (r : ℕ × ℕ) :
    rootConditioningSummaryLaw w N A h ((a, k), r) =
      ((rootConditioningSummaryLaw w N A h).map Prod.fst) (a, k) *
        ((orderedBlackForestPMF w k (N - 1) (A - a) hf).map (forestRemainder hk)) r := by
  classical
  let p := shiftedRootCountLaw w N A h
  let g (t : CountCell .even N A) :=
    (((rootGraftData t.1.tree).whiteDegree, (rootGraftData t.1.tree).graftCount),
      (rootGraftData t.1.tree).grafts)
  let J := p.map g
  let F (z : (ℕ × ℕ) × List TwoTypeTree) := (z.1, nonDominantCounts ⟨[], z.2⟩)
  have he : J.map F = rootConditioningSummaryLaw w N A h := by
    rw [PMF.map_comp, rootConditioningSummaryLaw, shiftedRootDataLaw, PMF.map_comp]
    congr 1
    funext t
    change ((g t).1, nonDominantCounts ⟨[], (g t).2⟩) = _
    cases hd : rootGraftData t.1.tree
    simp only [Function.comp_apply, g, hd, rootConditioningSummary, nonDominantCounts_mk]
  have hmar : ((rootConditioningSummaryLaw w N A h).map Prod.fst) =
      p.map (fun t => (g t).1) := by
    rw [← he, PMF.map_comp, PMF.map_comp]
    rfl
  rw [hmar, ← he, PMF.map_apply F J, PMF.map_apply (forestRemainder hk), ← ENNReal.tsum_mul_left]
  let κ (f : OrderedBlackForest k (N - 1) (A - a)) := ((a, k), f.toList)
  have hκ : Function.Injective κ := fun _ _ he => toList_injective (congrArg Prod.snd he)
  rw [← hκ.tsum_eq]
  · apply tsum_congr
    intro f
    have hF : F (κ f) = ((a, k), forestRemainder hk f) := by
      exact congrArg (Prod.mk (a, k)) (nonDominantCounts_toList hk f [])
    simp only [hF, Prod.mk.injEq, true_and, eq_self]
    by_cases hr : r = forestRemainder hk f
    · simp only [ite_eq_left hr, κ]
      exact rootGrafts_condLaw w N A a k h hf f
    · simp [hr]
  · intro z hz
    simp only [Function.mem_support] at hz
    split at hz
    next hF =>
      have hzJ : z ∈ J.support := hz
      obtain ⟨t, -, ht⟩ := (PMF.mem_support_map_iff g p z).mp hzJ
      subst z
      have ha : (rootGraftData t.1.tree).whiteDegree = a :=
        (congrArg (fun s => s.1.1) hF).symm
      have hk' : (rootGraftData t.1.tree).grafts.length = k :=
        (congrArg (fun s => s.1.2) hF).symm
      have htB := count_even_rootGraftData t.1.tree
      have htW := count_odd_rootGraftData t.1.tree
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      have htcB : count ⟨t.1.tree, .even⟩ .even = N := htroot.symm ▸ t.2.2.1
      have htcW : count ⟨t.1.tree, .even⟩ .odd = A := htroot.symm ▸ t.2.2.2
      have hb : (rootGraftData t.1.tree).blackCount = N - 1 := by omega
      have hw : (rootGraftData t.1.tree).whiteCount = A - a := by omega
      have hroots : ∀ s ∈ (rootGraftData t.1.tree).grafts, s.rootType = .even := by
        simp only [rootGraftData, rootGrafts, List.mem_flatMap, List.mem_map]
        rintro s ⟨u, -, v, -, rfl⟩
        rfl
      obtain ⟨f, hf⟩ := exists_toList _ hk' ⟨hroots, hb, hw⟩
      exact ⟨f, by simp only [κ, g, hf, ha, RootGraftData.graftCount, hk']⟩
    next _ => exact (hz rfl).elim

/-- Exponential tilting preserves an ordered forest law with fixed counts and length. -/
theorem orderedForest_tilt (w : VertexType → ℕ → ℝ≥0) (c d : VertexType → ℝ≥0)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) (k N A : ℕ)
    (h : 0 < orderedBlackForestNormalizer w k N A) :
    ∃ ht : 0 < orderedBlackForestNormalizer (twoTypeTilt w c d) k N A,
      orderedBlackForestPMF (twoTypeTilt w c d) k N A ht =
        orderedBlackForestPMF w k N A h := by
  let C := c .even ^ N * c .odd ^ A * d .even ^ A * d .odd ^ (N - k)
  have hC : 0 < C := mul_pos
    (mul_pos (mul_pos (pow_pos (hc .even) _) (pow_pos (hc .odd) _)) (pow_pos (hd .even) _))
    (pow_pos (hd .odd) _)
  have hw (f : OrderedBlackForest k N A) :
      orderedBlackForestWeight (twoTypeTilt w c d) f = C * orderedBlackForestWeight w f := by
    have hcount (i : Fin k) (t : VertexType) : count (f.1 i).2.2.1 t =
        match t with | .even => (f.1 i).1.1 | .odd => (f.1 i).2.1.1 := by
      cases t
      · exact (f.1 i).2.2.2.2.1
      · exact (f.1 i).2.2.2.2.2
    have hnonempty (i : Fin k) : 1 ≤ (f.1 i).1.1 := by
      have ht := one_le_count_rootType (f.1 i).2.2.1
      rw [(f.1 i).2.2.2.1, hcount i .even] at ht
      exact ht
    have hsub : (∑ i : Fin k, ((f.1 i).1.1 - 1)) = N - k := by
      have hh := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ)
        (fun i _ => Nat.sub_add_cancel (hnonempty i))
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, f.2.1] at hh
      omega
    unfold orderedBlackForestWeight
    -- Each factor uses the counts of its own tree, and the sums of those counts are fixed.
    calc
      _ = ∏ i : Fin k, (c .even ^ (f.1 i).1.1 * c .odd ^ (f.1 i).2.1.1 *
          d .even ^ (f.1 i).2.1.1 * d .odd ^ ((f.1 i).1.1 - 1)) *
          twoTypeWeight w (f.1 i).2.2.1 := by
        apply Finset.prod_congr rfl
        intro i _
        rw [twoTypeWeight_tilt_even _ _ _ _ (f.1 i).2.2.2.1, hcount i .even, hcount i .odd]
      _ = _ := by
        simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, f.2.1, f.2.2, hsub, C]
  have hZ : orderedBlackForestNormalizer (twoTypeTilt w c d) k N A =
      C * orderedBlackForestNormalizer w k N A := by
    unfold orderedBlackForestNormalizer
    simp_rw [hw, ← Finset.mul_sum]
  have ht := hZ.symm ▸ mul_pos hC h
  refine ⟨ht, ?_⟩
  ext f
  simp only [orderedBlackForestPMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply, ← ENNReal.ofNNReal_finsetSum]
  change ((orderedBlackForestWeight (twoTypeTilt w c d) f : ℝ≥0) : ℝ≥0∞) /
    (orderedBlackForestNormalizer (twoTypeTilt w c d) k N A : ℝ≥0∞) = _
  rw [hw f, hZ]
  exact_mod_cast (ENNReal.mul_div_mul_left (orderedBlackForestWeight w f)
    (orderedBlackForestNormalizer w k N A) (ENNReal.coe_ne_zero.mpr hC.ne') ENNReal.coe_ne_top)

/-- Atom convergence to a probability mass function gives weak convergence
on a countable discrete space. -/
theorem tendsto_discrete_pmf {T : Type*} [Countable T] [TopologicalSpace T] [DiscreteTopology T]
    [MeasurableSpace T] [BorelSpace T] (q : ℕ → PMF T) (Q : PMF T)
    (hterm : ∀ r, Tendsto (fun n => q n r) atTop (𝓝 (Q r))) :
    Tendsto (β := ProbabilityMeasure T) (fun n => ⟨(q n).toMeasure, inferInstance⟩)
      atTop (𝓝 ⟨Q.toMeasure, inferInstance⟩) := by
  classical
  refine tendsto_of_forall_isOpen_le_liminf' fun G _ => ?_
  change Q.toMeasure G ≤ atTop.liminf (fun n => (q n).toMeasure G)
  rw [PMF.toMeasure_apply_eq_toOuterMeasure _ G, PMF.toOuterMeasure_apply, ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let A := F.filter (· ∈ G)
  rw [show (∑ r ∈ F, G.indicator Q r) = ∑ r ∈ A, Q r by
    simp [A, Finset.sum_filter, Set.indicator]]
  rw [← (tendsto_finsetSum A fun r _ => hterm r).liminf_eq]
  apply liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [← PMF.toOuterMeasure_apply_finset, ← PMF.toMeasure_apply_eq_toOuterMeasure _ _]
  exact measure_mono fun r hr => (Finset.mem_filter.mp hr).2

/-- A positive fiber of a converging law on a countable discrete space
has a converging conditional distribution. -/
theorem tendsto_discrete_conditional {S T : Type*} [Countable S] [Countable T]
    [MetricSpace S] [MetricSpace T] [DiscreteTopology S] [DiscreteTopology T]
    [MeasurableSpace S] [MeasurableSpace T] [BorelSpace S] [BorelSpace T]
    (p : ℕ → PMF (S × T)) (q : ℕ → PMF T) (P : ProbabilityMeasure (S × T))
    (hp : Tendsto (β := ProbabilityMeasure (S × T)) (fun n => ⟨(p n).toMeasure, inferInstance⟩)
      atTop (𝓝 P))
    (s : S) (hs : 0 < (P : Measure (S × T)) (Prod.fst ⁻¹' {s}))
    (hcond : ∀ᶠ n in atTop, ∀ r, p n (s,r) = ((p n).map Prod.fst) s * q n r) :
    ∃ Q : ProbabilityMeasure T,
      Tendsto (β := ProbabilityMeasure T) (fun n => ⟨(q n).toMeasure, inferInstance⟩)
        atTop (𝓝 Q) := by
  classical
  let C : Set (S × T) := Prod.fst ⁻¹' ({s} : Set S)
  let a (r : T) := (P : Measure (S × T)) {(s, r)}
  have hsum : ∑' r, a r = (P : Measure (S × T)) C := by
    have hu : (⋃ r : T, ({(s, r)} : Set (S × T))) = C := by
      ext z
      rcases z with ⟨x, y⟩
      simp [C, eq_comm]
    rw [← hu, measure_iUnion]
    · intro r r' h
      simpa using h
    · exact fun _ => measurableSet_singleton _
  have hn0 : (∑' r, a r) ≠ 0 := hsum.trans_ne hs.ne'
  have hnt : (∑' r, a r) ≠ ⊤ := hsum.trans_ne (measure_ne_top _ _)
  let Q := PMF.normalize a hn0 hnt
  have hc : Tendsto (fun n => ((p n).map Prod.fst) s) atTop
      (𝓝 ((P : Measure (S × T)) C)) := by
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hp
      (E := C) (by simp)
    apply h.congr
    intro n
    change (p n).toMeasure C = ((p n).map Prod.fst) s
    rw [← PMF.toMeasure_apply_singleton _ s (measurableSet_singleton _),
      ← PMF.toMeasure_map _ _ measurable_fst, Measure.map_apply measurable_fst
        (measurableSet_singleton _)]
  have hterm (r : T) : Tendsto (fun n => q n r) atTop (𝓝 (Q r)) := by
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hp
      (E := {(s,r)}) (by simp)
    have h : Tendsto (fun n => p n (s,r)) atTop (𝓝 (a r)) := ht.congr fun n =>
      PMF.toMeasure_apply_singleton (p n) (s,r) (measurableSet_singleton _)
    rw [PMF.normalize_apply, hsum]
    apply (ENNReal.Tendsto.div h (Or.inr hs.ne') hc (Or.inl (measure_ne_top _ _))).congr'
    filter_upwards [hcond, hc.eventually (lt_mem_nhds hs)] with n hn hnpos
    rw [hn r]
    calc
      _ = (((p n).map Prod.fst) s * q n r) / (((p n).map Prod.fst) s * 1) := by rw [mul_one]
      _ = q n r := by
        rw [ENNReal.mul_div_mul_left _ _ hnpos.ne' (PMF.apply_ne_top _ _), div_one]
  exact ⟨⟨Q.toMeasure, inferInstance⟩, tendsto_discrete_pmf q Q hterm⟩


open BGW.Probability.WeightedBridge (Bridge normalizer)

private theorem forest_scalar_normalizer_pos {v : ℕ → ℝ≥0} (hv : ∀ k, 0 < v k)
    (n m : ℕ) (hn : 0 < n) :
    0 < normalizer v n m := by
  classical
  let x : Bridge n m := ⟨fun i => if i = ⟨0, hn⟩ then m else 0, by simp⟩
  unfold normalizer
  exact Finset.sum_pos' (fun _ _ => zero_le) ⟨x, Finset.mem_univ _, Finset.prod_pos fun i _ => hv _⟩

/-- Forest cells at positive sizes are possible when there are enough black vertices. -/
theorem orderedForest_pos {w : VertexType → ℕ → ℝ≥0} (hw : ∀ c i, 0 < w c i)
    {k N A : ℕ} (hk : 0 < k) (hkN : k ≤ N) (hA : 0 < A) :
    0 < orderedBlackForestNormalizer w k N A := by
  have hn := hk.trans_le hkN
  have hB := forest_scalar_normalizer_pos (hw .even) N A hn
  have hW := forest_scalar_normalizer_pos (hw .odd) A (N - k) hA
  suffices 0 < (orderedBlackForestNormalizer w k N A : ℝ) by exact_mod_cast this
  rw [orderedBlackForestNormalizer_eq w k N A hk hkN]
  exact mul_pos (mul_pos (div_pos (by exact_mod_cast hk) (by exact_mod_cast hn))
    (by exact_mod_cast hB)) (by exact_mod_cast hW)

/-- A root with one white child and (k-1) leaf grafts gives a lower bound
for the probability of the root-count fiber ((1,k)). -/
theorem one_white_root_mass_lower (w : VertexType → ℕ → ℝ≥0) (N A k : ℕ)
    (hk : 0 < k) (hkN : k ≤ N) (hA : 0 < A)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) :
    ((w .even 0 * w .odd k * w .even 0 ^ (k - 1) *
      countNormalizer w .even (N - 1 - (k - 1)) (A - 1) : ℝ≥0) : ℝ≥0∞) /
        (rootCountNormalizer (Function.update w .even (degreeShift (w .even)))
          w .even N A : ℝ≥0∞) ≤
      ((rootConditioningSummaryLaw w N A h).map Prod.fst) (1, k) := by
  classical
  let Ω := CountCell .even (N - 1 - (k - 1)) (A - 1)
  let leaf : TwoTypeTree := ⟨.node [], .even⟩
  let d (s : Ω) : RootGraftData := ⟨[k], s.1 :: List.replicate (k - 1) leaf⟩
  have hd (s : Ω) : (d s).Realizable := by
    refine ⟨?_, ?_⟩
    · simp [d]; omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | he
      · exact s.2.1
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp he
        rfl
  have htrees (s : Ω) := ((rootGraftData_realizable_iff (d s)).mp (hd s)).exists
  choose t ht using htrees
  have hleafB : count leaf .even = 1 := rfl
  have hleafW : count leaf .odd = 0 := rfl
  have hb (s : Ω) : count ⟨t s, .even⟩ .even = N := by
    rw [count_even_rootGraftData, ht s]
    simp only [RootGraftData.blackCount, d, List.map_cons, List.sum_cons, List.map_replicate,
      List.sum_replicate, s.2.2.1, hleafB, smul_eq_mul, mul_one]
    omega
  have ha (s : Ω) : count ⟨t s, .even⟩ .odd = A := by
    rw [count_odd_rootGraftData, ht s]
    simp only [RootGraftData.whiteDegree, RootGraftData.whiteCount, d, List.length_cons,
      List.length_nil, Nat.zero_add, List.map_cons, List.sum_cons, List.map_replicate,
      List.sum_replicate, s.2.2.2, hleafW, smul_eq_mul, mul_zero, add_zero]
    omega
  let T (s : Ω) : CountCell .even N A := ⟨⟨t s, .even⟩, rfl, hb s, ha s⟩
  have hTi : Function.Injective T := by
    intro x y heq
    have hh := congrArg (fun z : CountCell .even N A => rootGraftData z.1.tree) heq
    change rootGraftData (t x) = rootGraftData (t y) at hh
    rw [ht, ht] at hh
    have hxy := congrArg RootGraftData.grafts hh
    apply Subtype.ext
    exact (List.cons.inj hxy).1
  let p := shiftedRootCountLaw w N A h
  let g (t : CountCell .even N A) :=
    ((rootGraftData t.1.tree).whiteDegree, (rootGraftData t.1.tree).graftCount)
  have hg (s : Ω) : g (T s) = (1, k) := by
    change ((rootGraftData (t s)).whiteDegree, (rootGraftData (t s)).graftCount) = _
    rw [ht]
    simp [RootGraftData.whiteDegree, RootGraftData.graftCount, d]
    omega
  have hleaf : twoTypeWeight w leaf = w .even 0 := by
    simp [leaf, twoTypeWeight, parityWeights_fst_eq_prod_parityDegrees, parityDegrees_node]
  let Z := rootCountNormalizer (Function.update w .even (degreeShift (w .even))) w .even N A
  let c := w .even 0 * w .odd k * w .even 0 ^ (k - 1)
  have hweight (s : Ω) : p (T s) = ((c * twoTypeWeight w s.1 : ℝ≥0) : ℝ≥0∞) / Z := by
    change rootCountPMF (Function.update w .even (degreeShift (w .even))) w .even N A h (T s) = _
    rw [rootCountPMF_apply, rootGraftDataWeight_eq]
    change (rootGraftDataWeight w (rootGraftData (t s)) : ℝ≥0∞) / Z = _
    rw [ht]
    congr 1
    push_cast
    congr 1
    simp only [rootGraftDataWeight, d, RootGraftData.whiteDegree, List.length_cons,
      List.length_nil, Nat.zero_add, degreeShift_succ, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.map_replicate, List.prod_replicate, hleaf, c]
    ac_rfl
  rw [rootConditioningSummaryLaw, shiftedRootDataLaw, PMF.map_comp, PMF.map_comp]
  change ((c * countNormalizer w .even (N - 1 - (k - 1)) (A - 1) : ℝ≥0) : ℝ≥0∞) / Z ≤
    (p.map g) (1,k)
  rw [PMF.map_apply]
  let mass (x : CountCell .even N A) :=
    @ite ℝ≥0∞ ((1,k) = g x) (Classical.propDecidable _) (p x) 0
  change _ ≤ ∑' x, mass x
  calc
    _ = ∑ s : Ω, p (T s) := by
      simp only [hweight, countNormalizer, Finset.mul_sum, ENNReal.ofNNReal_finsetSum,
        ENNReal.sum_div]
      exact Finset.sum_congr (Finset.ext fun s => by simp) fun _ _ => rfl
    _ = ∑ x ∈ Finset.univ.map (⟨T, hTi⟩ : Ω ↪ CountCell .even N A), mass x := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun s _ => by simp [mass, hg]
    _ ≤ _ := ENNReal.sum_le_tsum _

end MinimalFactorizationsLongCycle.Proofs.N10
