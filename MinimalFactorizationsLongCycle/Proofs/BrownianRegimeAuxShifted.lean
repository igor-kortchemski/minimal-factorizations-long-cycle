/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferCondLawAux
public import BGW.Multitype.TwoType.ExceptionalRootTransferRerootPathAux
public import BGW.Laminations.FactorizationBrownianReductionsAuxCoding
public import BGW.Skorokhod.CompleteMetricInterpolation
public import BGW.Tree.Excursion
public import BGW.MetricMeasure.WeakPerturbation
public import BGW.Skorokhod.Continuous
public import BGW.Skorokhod.Separable
public import BGW.Skorokhod.Measurable
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Dominant-graft transfer for finite tree path pushforwards

On each finite box of root summaries, the ordinary laws on the selected cells control
closed path events. The Skorokhod distance estimate compares the selected graft path
and the entire shifted tree on the same box.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open BGW BGW.Multitype.TwoType BGW.Skorokhod
open scoped ENNReal NNReal BigOperators

namespace MinimalFactorizationsLongCycle.Proofs.N10

private def InBox (C : ℕ) (d : RootGraftData) : Prop :=
  0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
    (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C

private theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun a => Set.indicator_le_self s p a).trans (le_of_eq p.tsum_coe)

private theorem pmf_compl_le {α : Type*} (p : PMF α) (s : Set α) (δ : ℝ≥0∞)
    (h : 1 - δ ≤ p.toOuterMeasure s) : p.toOuterMeasure sᶜ ≤ δ := by
  have hsum : p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    simp_rw [Set.indicator_self_add_compl_apply]
    exact p.tsum_coe
  have hc : p.toOuterMeasure sᶜ = 1 - p.toOuterMeasure s :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (pmf_toOuterMeasure_le_one p s)) (by rw [add_comm]; exact hsum)
  rw [hc]
  exact (tsub_le_tsub_left h 1).trans (tsub_le_iff_right.mpr le_add_tsub)

private theorem exists_dominantGraftTree {d : RootGraftData} (hb : 0 < d.graftCount) :
    ∃ g, dominantGraftTree d = some g := by
  cases hj : dominantGraft d with
  | none =>
    have := (dominantGraft_eq_none_iff d).mp hj
    simp [RootGraftData.graftCount, this] at hb
  | some k => exact ⟨d.grafts.get k, by simp [dominantGraftTree, hj]⟩

private theorem weighted_summary_event_le (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (a b U V : ℕ) (hb : 0 < b)
    (hcell : 0 < countNormalizer w .even (N - 1 - V) (A - a - U)) (Ev : TwoTypeTree → Prop) :
    (shiftedRootCountLaw w N A h).toOuterMeasure
      {t | rootConditioningSummary (rootGraftData t.1.tree) = ((a, b), (U, V)) ∧
        ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev g} ≤
      ((shiftedRootCountLaw w N A h).map fun t =>
        rootConditioningSummary (rootGraftData t.1.tree)) ((a, b), (U, V)) *
      (countPMF w .even (N - 1 - V) (A - a - U) hcell).toOuterMeasure {c | Ev c.1} := by
  classical
  set p := shiftedRootCountLaw w N A h with hp
  let F : CountCell .even N A → ((ℕ × ℕ) × (ℕ × ℕ)) × Option TwoTypeTree := fun t =>
    (rootConditioningSummary (rootGraftData t.1.tree), dominantGraftTree (rootGraftData t.1.tree))
  let S : Set (((ℕ × ℕ) × (ℕ × ℕ)) × Option TwoTypeTree) :=
    {x | x.1 = ((a, b), (U, V)) ∧ ∃ g, x.2 = some g ∧ Ev g}
  have hpre : {t : CountCell .even N A |
      rootConditioningSummary (rootGraftData t.1.tree) = ((a, b), (U, V)) ∧
      ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev g} = F ⁻¹' S := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  let κ : CountCell .even (N - 1 - V) (A - a - U) →
      ((ℕ × ℕ) × (ℕ × ℕ)) × Option TwoTypeTree := fun c => (((a, b), (U, V)), some c.1)
  have hκ : Function.Injective κ := by
    intro c c' hcc
    apply Subtype.ext
    simpa [κ] using hcc
  have hsupp : Function.support (S.indicator (p.map F)) ⊆ Set.range κ := by
    intro x hx
    have hxS : x ∈ S := by
      by_contra hn
      exact hx (Set.indicator_of_notMem hn _)
    have hxp : x ∈ (p.map F).support := by
      intro h0
      exact hx (by rw [Set.indicator_of_mem hxS]; exact h0)
    obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hxp
    obtain ⟨hs, g, hg, -⟩ := hxS
    simp only [F, rootConditioningSummary, Prod.mk.injEq] at hs hg
    obtain ⟨⟨ha, hbb⟩, hUV⟩ := hs
    have hb' : 0 < (rootGraftData t.1.tree).graftCount := by rw [hbb]; exact hb
    have hdc := dominantGraftCounts_eq t hb'
    simp only [hUV] at hdc
    obtain ⟨-, -, hcounts⟩ := hdc
    have hcg : dominantGraftCounts (rootGraftData t.1.tree) = (count g .even, count g .odd) := by
      simp [dominantGraftCounts, hg]
    rw [hcg, ha, Prod.mk.injEq] at hcounts
    have hroot : g.rootType = .even := by
      have hmem : g ∈ (rootGraftData t.1.tree).grafts := by
        simp only [dominantGraftTree, Option.map_eq_some_iff] at hg
        obtain ⟨k, -, rfl⟩ := hg
        exact List.get_mem _ _
      obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hmem
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
      rfl
    refine ⟨⟨g, hroot, hcounts.1, hcounts.2⟩, ?_⟩
    simp only [κ, F, rootConditioningSummary, ha, hbb, hUV, hg]
  rw [← hκ.tsum_eq hsupp]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases hc : Ev c.1
  · rw [Set.indicator_of_mem (show κ c ∈ S from ⟨rfl, c.1, rfl, hc⟩),
      Set.indicator_of_mem (show c ∈ {c : CountCell .even (N - 1 - V) (A - a - U) | Ev c.1}
        from hc)]
    by_cases hs0 : (p.map fun t => rootConditioningSummary (rootGraftData t.1.tree))
        ((a, b), (U, V)) = 0
    · have hle : (p.map F) (κ c) ≤
          (p.map fun t => rootConditioningSummary (rootGraftData t.1.tree)) ((a, b), (U, V)) := by
        have hcomp : (p.map fun t => rootConditioningSummary (rootGraftData t.1.tree)) =
            (p.map F).map Prod.fst := by
          rw [PMF.map_comp]
          rfl
        rw [hcomp, PMF.map_apply]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (κ c))
        simp [κ]
      rw [hs0] at hle
      simpa only [hs0, zero_mul] using hle
    · exact le_of_eq (dominantGraft_condLaw w N A a b U V hb h
        (pos_iff_ne_zero.mpr hs0) hcell c)
  · rw [Set.indicator_of_notMem (show κ c ∉ S from fun h' => by
        obtain ⟨-, g, hg, hEg⟩ := h'
        simp only [κ, Option.some.injEq] at hg
        exact hc (hg ▸ hEg)),
      Set.indicator_of_notMem (show c ∉ {c : CountCell .even (N - 1 - V) (A - a - U) | Ev c.1}
        from hc)]
    simp only [mul_zero, le_refl]

private abbrev BoxIndex (C : ℕ) :=
  Fin (C + 1) × Fin (C + 1) × Fin (C + 1) × Fin (C + 1)

private def boxSummary {C : ℕ} (x : BoxIndex C) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((x.1, x.2.1), (x.2.2.1, x.2.2.2))

private theorem boxSummary_injective (C : ℕ) : Function.Injective (@boxSummary C) := by
  rintro ⟨a, b, U, V⟩ ⟨a', b', U', V'⟩ h
  simp only [boxSummary, Prod.mk.injEq, Fin.val_inj] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
  rfl

private theorem sum_boxSummary_le_one {C : ℕ} (p : PMF ((ℕ × ℕ) × (ℕ × ℕ))) :
    ∑ x : BoxIndex C, p (boxSummary x) ≤ 1 := by
  let f : BoxIndex C ↪ (ℕ × ℕ) × (ℕ × ℕ) := ⟨boxSummary, boxSummary_injective C⟩
  calc
    _ = ∑ x ∈ Finset.univ.map f, p x := (Finset.sum_map _ f p).symm
    _ ≤ ∑' x, p x := ENNReal.sum_le_tsum _
    _ = 1 := p.tsum_coe

private theorem shifted_box_event_le (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) (C : ℕ)
    (hcell : ∀ a U V : Fin (C + 1),
      0 < countNormalizer w .even (N - 1 - (V : ℕ)) (A - (a : ℕ) - (U : ℕ)))
    (E : CountCell .even N A → Prop) (Ev : ℕ → ℕ → ℕ → TwoTypeTree → Prop)
    (hE : ∀ t, InBox C (rootGraftData t.1.tree) → E t →
      let d := rootGraftData t.1.tree
      ∃ g, dominantGraftTree d = some g ∧
        Ev d.whiteDegree (nonDominantCounts d).1 (nonDominantCounts d).2 g)
    (q : ℝ≥0∞) (hq : ∀ x : BoxIndex C,
      (countPMF w .even (N - 1 - (x.2.2.2 : ℕ)) (A - (x.1 : ℕ) - (x.2.2.1 : ℕ))
        (hcell x.1 x.2.2.1 x.2.2.2)).toOuterMeasure
          {c | Ev x.1 x.2.2.1 x.2.2.2 c.1} ≤ q) :
    (shiftedRootCountLaw w N A h).toOuterMeasure {t | E t} ≤
      (shiftedRootDataLaw w N A h).toOuterMeasure {d | ¬ InBox C d} + q := by
  classical
  let p := (shiftedRootCountLaw w N A h).map fun t =>
    rootConditioningSummary (rootGraftData t.1.tree)
  let G : BoxIndex C → Set (CountCell .even N A) := fun x =>
    {t | rootConditioningSummary (rootGraftData t.1.tree) = boxSummary x ∧
      ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev x.1 x.2.2.1 x.2.2.2 g}
  have hcover : {t | E t} ⊆ {t : CountCell .even N A | ¬ InBox C (rootGraftData t.1.tree)} ∪
      ⋃ x ∈ (Finset.univ : Finset (BoxIndex C)), G x := by
    intro t ht
    by_cases hbox : InBox C (rootGraftData t.1.tree)
    · right
      obtain ⟨hb, ha, hbC, hU, hV⟩ := hbox
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      refine ⟨(⟨_, Nat.lt_succ_of_le ha⟩, ⟨_, Nat.lt_succ_of_le hbC⟩,
        ⟨_, Nat.lt_succ_of_le hU⟩, ⟨_, Nat.lt_succ_of_le hV⟩), rfl,
        hE t ⟨hb, ha, hbC, hU, hV⟩ ht⟩
    · exact Or.inl hbox
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  gcongr
  · rw [shiftedRootDataLaw, PMF.toOuterMeasure_map_apply]
    rfl
  · refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ x : BoxIndex C, p (boxSummary x) * q := by
        refine Finset.sum_le_sum fun x _ => ?_
        rcases Nat.eq_zero_or_pos (x.2.1 : ℕ) with hb0 | hb
        · have hempty : G x = ∅ := by
            ext t
            simp only [G, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hs
            simp only [rootConditioningSummary, boxSummary, Prod.mk.injEq] at hs
            have hg : (rootGraftData t.1.tree).grafts = [] := by
              rw [← List.length_eq_zero_iff]
              exact hs.1.2.trans hb0
            have hnone := (dominantGraft_eq_none_iff _).mpr hg
            simp [dominantGraftTree, hnone]
          rw [hempty, measure_empty]
          exact zero_le
        · exact (weighted_summary_event_le w N A h x.1 x.2.1 x.2.2.1 x.2.2.2 hb _
            (Ev x.1 x.2.2.1 x.2.2.2)).trans (mul_le_mul_right (hq x) _)
      _ ≤ q := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_left (sum_boxSummary_le_one p) q).trans_eq (one_mul q)

private theorem eventually_on_tail {n₀ : ℕ} {P : Set.Ici n₀ → Prop}
    (h : ∀ᶠ n in atTop, P n) : ∀ᶠ n in atTop, ∃ hn : n₀ ≤ n, P ⟨n, hn⟩ := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨k.1, fun n hn => ⟨k.2.trans hn, hk _ hn⟩⟩

private theorem blackIncrements_even_blocks (ts : List BGW.PlaneTree)
    (G : List ℕ → ℤ) (F : ℕ → List ℕ → ℤ) (r : ℕ) (hr : r < 2) (f : ℕ → ℕ)
    (hGF : ∀ i u, G (f i :: u) = F i u) :
    (((ts.mapIdx fun i t => t.vertices.map (List.cons (f i))).flatten).filter
      fun u => u.length % 2 = r).map G =
      (ts.mapIdx fun i s => (s.vertices.filter fun u =>
        u.length % 2 = (r + 1) % 2).map (F i)).flatten := by
  induction ts generalizing r F f with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append, List.map_append]
      rw [ih (fun i => F (i + 1)) r hr (fun i => f (i + 1))
        (fun i u => hGF (i + 1) u)]
      congr 1
      have hp : (s.vertices.filter fun u => (f 0 :: u).length % 2 = r) =
          s.vertices.filter fun u => u.length % 2 = (r + 1) % 2 := by
        apply List.filter_congr
        intro u hu
        simp only [List.length_cons, decide_eq_decide]
        omega
      simp only [List.filter_map, Function.comp_def, hp, List.map_map]
      apply List.map_congr_left
      intro u hu
      exact hGF 0 u

private theorem mapIdx_even_blocks_apply (ts : List BGW.PlaneTree) (r : ℕ) :
    (ts.mapIdx fun i s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
      (fun u => (grandchildDegreeAt (ts.getD i .leaf) u : ℤ) - 1)).flatten =
      (ts.map fun s => (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2).map
        (fun u => (grandchildDegreeAt s u : ℤ) - 1)).flatten := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.map_cons]
      congr 1

private theorem blackRootWhiteResidualIncrements_node (ts : List BGW.PlaneTree) :
    blackRootWhiteResidualIncrements (.node ts) = (ts.map blackIncrements).flatten := by
  simp only [blackRootWhiteResidualIncrements, oddDepthAddresses,
    BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil, Nat.zero_mod,
    decide_eq_true_eq]
  rw [ite_eq_right (by decide)]
  have hb := blackIncrements_even_blocks ts
    (fun u => (grandchildDegreeAt (.node ts) u : ℤ) - 1)
    (fun i u => (grandchildDegreeAt (ts.getD i .leaf) u : ℤ) - 1)
    1 (by decide) id (by
      intro i u
      simp only [grandchildDegreeAt, BGW.PlaneTree.fringe?_node_cons,
        List.getD_eq_getElem?_getD]
      cases h : ts[i]? with
      | some s => simp [h]
      | none => cases u <;> simp [BGW.PlaneTree.leaf, h])
  simp only [id_eq] at hb
  rw [mapIdx_even_blocks_apply ts 1] at hb
  rw [hb]
  norm_num only [Nat.add_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  rfl

private theorem blackIncrements_eq_grafts (t : BGW.PlaneTree) :
    blackIncrements t = (((rootGraftData t).graftCount : ℤ) - 1) ::
      ((rootGraftData t).grafts.map fun g => blackIncrements g.tree).flatten := by
  cases t with
  | node ts =>
    have hword : blackIncrements (.node ts) =
        ((grandchildDegreeAt (.node ts) [] : ℤ) - 1) ::
          (ts.map blackRootWhiteResidualIncrements).flatten := by
      have hb := blackIncrements_even_blocks ts
        (fun u => (grandchildDegreeAt (.node ts) u : ℤ) - 1)
        (fun i u => (grandchildDegreeAt (ts.getD i .leaf) u : ℤ) - 1)
        0 (by decide) id (by
          intro i u
          simp only [grandchildDegreeAt, BGW.PlaneTree.fringe?_node_cons,
            List.getD_eq_getElem?_getD]
          cases h : ts[i]? with
          | some s => simp [h]
          | none => cases u <;> simp [BGW.PlaneTree.leaf, h])
      simp only [id_eq, Nat.zero_add, Nat.one_mod] at hb
      rw [mapIdx_even_blocks_apply ts 0] at hb
      simp only [blackIncrements, evenDepthAddresses, BGW.PlaneTree.vertices_node,
        List.filter_cons, List.length_nil, Nat.zero_mod, decide_true, ite_true, List.map_cons]
      rw [hb]
      rfl
    have hroot : grandchildDegreeAt (.node ts) [] = (rootGraftData (.node ts)).graftCount := by
      simp [grandchildDegreeAt, rootGraftData, RootGraftData.graftCount, rootGrafts, List.length_flatMap]
    have hwhite (s : BGW.PlaneTree) :
        blackRootWhiteResidualIncrements s = (s.children.map blackIncrements).flatten := by
      have hs := blackRootWhiteResidualIncrements_node s.children
      rw [BGW.PlaneTree.node_children] at hs
      exact hs
    rw [hword, hroot]
    congr 1
    simp only [rootGraftData, rootGrafts, BGW.PlaneTree.children_node, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def, List.flatten_flatten]
    rw [show blackRootWhiteResidualIncrements = fun s => (s.children.map blackIncrements).flatten
      from funext hwhite]

private noncomputable def selectedGraftOrLeaf (d : RootGraftData) : TwoTypeTree :=
  (dominantGraftTree d).getD ⟨.node [], .even⟩

private noncomputable def selectedGraftPath (d : RootGraftData) (B : ℝ) : D 1 ℝ :=
  blackResidualPath (selectedGraftOrLeaf d).tree B

private theorem isTreeExcursion_blackIncrements (t : BGW.PlaneTree) :
    IsTreeExcursion (blackIncrements t) :=
  BGW.Laminations.LongCycleFactorization.AuxCoding.isTreeExcursion_blackIncrements_aux t

private theorem tc_sum_take_sub_le {l : List ℤ} (h : ∀ a ∈ l, -1 ≤ a) {i j : ℕ}
    (hij : i ≤ j) : (l.take i).sum - ((j : ℤ) - i) ≤ (l.take j).sum := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h' | h'
    · subst h'
      simp
    · have hprev := ih (by omega)
      rcases lt_or_ge j l.length with hj | hj
      · rw [List.sum_take_succ _ _ hj]
        have := h _ (List.getElem_mem hj)
        push_cast at hprev ⊢
        linarith
      · rw [List.take_of_length_le (by omega : l.length ≤ j + 1)]
        rw [List.take_of_length_le hj] at hprev
        push_cast at hprev ⊢
        linarith

private theorem tc_bound_one (s0 M R : ℝ) (hM : 1 ≤ M) (hs0 : 0 ≤ s0) (hR : 0 ≤ R) :
    1 / M ≤ (s0 + R + 1) / (s0 + M + R) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 hM), mul_nonneg hR (sub_nonneg.2 hM)]

private theorem tc_bound_up (s0 M R i : ℝ) (hi : 0 ≤ i) (hiM : i + 1 ≤ M) (hs0 : 0 ≤ s0)
    (hR : 0 ≤ R) :
    (i + 1) / M - (s0 + i) / (s0 + M + R) ≤ (s0 + R + 1) / (s0 + M + R) := by
  have hM : 0 < M := by linarith
  have hN : 0 < s0 + M + R := by linarith
  have key : (i + 1) / M ≤ (2 * s0 + i + R + 1) / (s0 + M + R) := by
    rw [div_le_div_iff₀ hM hN]
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hiM), mul_nonneg hR (sub_nonneg.2 hiM),
      mul_nonneg hs0 hM.le]
  have e : (2 * s0 + i + R + 1) / (s0 + M + R) - (s0 + i) / (s0 + M + R) =
      (s0 + R + 1) / (s0 + M + R) := by
    rw [div_sub_div_same]
    congr 1
    ring
  linarith

private theorem tc_bound_down (s0 M R i : ℝ) (hi : 0 ≤ i) (hM : 1 ≤ M) (hs0 : 0 ≤ s0)
    (hR : 0 ≤ R) :
    (s0 + i + 1) / (s0 + M + R) - i / M ≤ (s0 + R + 1) / (s0 + M + R) := by
  have hN : 0 < s0 + M + R := by linarith
  have h1 : i / (s0 + M + R) ≤ i / M :=
    div_le_div_of_nonneg_left hi (by linarith) (by linarith)
  have e : (s0 + i + 1) / (s0 + M + R) = (s0 + 1) / (s0 + M + R) + i / (s0 + M + R) := by
    rw [← add_div]
    congr 1
    ring
  have h2 : (s0 + 1) / (s0 + M + R) ≤ (s0 + R + 1) / (s0 + M + R) :=
    div_le_div_of_nonneg_right (by linarith) hN.le
  linarith

private theorem tc_bound_end (s0 M R : ℝ) (hs0 : 0 ≤ s0) (hN : 0 < s0 + M + R) :
    1 - (s0 + M) / (s0 + M + R) ≤ (s0 + R + 1) / (s0 + M + R) := by
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
  linarith

private theorem tc_dist_le {a b : ℤ} {B D : ℝ} (hB : 0 < B) (h : |((a - b : ℤ) : ℝ)| ≤ D) :
    dist ((a : ℝ) / B) ((b : ℝ) / B) ≤ D / B := by
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hB]
  push_cast at h
  exact div_le_div_of_nonneg_right h hB.le

private theorem tc_stepPath_apply (x : List ℤ) (B : ℝ) (s : Set.Icc (0 : ℝ) 1) :
    BGW.Skorokhod.stepPath x B s = ((x.take ⌊(x.length : ℝ) * s⌋₊).sum : ℝ) / B := rfl

/-- A monotone time change through the block nodes of a contiguous tree-code block. -/
private theorem exists_block_timeChange (pre y suf : List ℤ)
    (hx : IsTreeExcursion (pre ++ y ++ suf)) (hy : IsTreeExcursion y)
    (hpre : 1 ≤ pre.length) (B : ℝ) (hB : 0 < B) :
    ∃ σ : BGW.Skorokhod.TimeChange 1,
      (∀ k : ℕ, 0 < k → k < y.length → ∃ s : Set.Icc (0 : ℝ) 1,
        (s : ℝ) = ((pre.length + k : ℕ) : ℝ) / (pre ++ y ++ suf).length ∧
          (σ s : ℝ) = (k : ℝ) / y.length) ∧
      (∀ s, |(σ s : ℝ) - s| ≤ ((pre.length + suf.length + 1 : ℕ) : ℝ) /
        (pre ++ y ++ suf).length) ∧
      (∀ s, dist (BGW.Skorokhod.stepPath (pre ++ y ++ suf) B s)
        (BGW.Skorokhod.stepPath y B (σ s)) ≤ ((pre.length + suf.length : ℕ) : ℝ) / B) := by
  obtain ⟨hxge, hxsum, hxpre⟩ := hx
  obtain ⟨hyge, hysum, hypre⟩ := hy
  have hlen : (pre ++ y ++ suf).length = pre.length + y.length + suf.length := by
    simp only [List.length_append]
  have hM1 : 1 ≤ y.length := by
    rcases Nat.eq_zero_or_pos y.length with h | h
    · rw [List.eq_nil_of_length_eq_zero h] at hysum
      simp at hysum
    · exact h
  -- prefix sums
  have hblock : ∀ i ≤ y.length, ((pre ++ y ++ suf).take (pre.length + i)).sum =
      ((pre ++ y ++ suf).take pre.length).sum + (y.take i).sum := by
    intro i hi
    rw [List.append_assoc, List.take_length_add_append, List.take_left,
      List.take_append_of_le_length hi, List.sum_append]
  have hSxN : ((pre ++ y ++ suf).take (pre ++ y ++ suf).length).sum = -1 := by
    rw [List.take_length]
    exact hxsum
  have hSxup : ∀ k ≤ (pre ++ y ++ suf).length,
      ((pre ++ y ++ suf).take k).sum ≤ ((pre ++ y ++ suf).length : ℤ) - k - 1 := by
    intro k hk
    have := tc_sum_take_sub_le hxge hk
    rw [hSxN] at this
    linarith
  have hSxlow : ∀ k ≤ (pre ++ y ++ suf).length, -1 ≤ ((pre ++ y ++ suf).take k).sum := by
    intro k hk
    rcases Nat.lt_or_ge k (pre ++ y ++ suf).length with h | h
    · have := hxpre k h
      linarith
    · rw [show k = (pre ++ y ++ suf).length by omega, hSxN]
  have hSyM : (y.take y.length).sum = -1 := by rw [List.take_length]; exact hysum
  have hSyM1 : (y.take (y.length - 1)).sum = 0 := by
    have h1 := hypre (y.length - 1) (by omega)
    have h2 := tc_sum_take_sub_le hyge (show y.length - 1 ≤ y.length by omega)
    rw [hSyM] at h2
    push_cast [Nat.cast_sub hM1] at h2
    linarith
  have hSs0 : 0 ≤ ((pre ++ y ++ suf).take pre.length).sum ∧
      ((pre ++ y ++ suf).take pre.length).sum ≤ suf.length := by
    refine ⟨hxpre _ (by omega), ?_⟩
    have h1 := hblock y.length le_rfl
    rw [hSyM] at h1
    have h2 := hSxup (pre.length + y.length) (by omega)
    rw [h1, hlen] at h2
    push_cast at h2
    linarith
  -- nodes
  set s0 := pre.length with hs0def
  set M := y.length with hMdef
  set R := suf.length with hRdef
  set N := (pre ++ y ++ suf).length with hNdef
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0 : (M : ℝ) ≠ 0 := by linarith
  have hs0R : (1 : ℝ) ≤ s0 := by exact_mod_cast hpre
  have hRR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hNR : (N : ℝ) = s0 + M + R := by rw [hlen]; norm_num
  have hNpos : (0 : ℝ) < N := by rw [hNR]; linarith
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  let Xn : ℕ → ℕ := fun i => if i = 0 then 0 else if i < M then s0 + i else N
  have hXn_gap : ∀ i j, i ≤ j → j ≤ M → Xn i + (j - i) ≤ Xn j := by
    intro i j hij hjM
    simp only [Xn]
    split_ifs <;> omega
  have hXn_le : ∀ i ≤ M, Xn i ≤ N := by
    intro i hi
    simp only [Xn]
    split_ifs <;> omega
  have hXn_low : ∀ i < M, Xn i ≤ s0 + i := by
    intro i hi
    simp only [Xn]
    split_ifs <;> omega
  have hXn_high : ∀ i, 0 < i → i ≤ M → s0 + i ≤ Xn i := by
    intro i hi hiM
    simp only [Xn]
    split_ifs <;> omega
  have hXn_mid : ∀ i, 0 < i → i < M → Xn i = s0 + i := by
    intro i hi hiM
    simp only [Xn]
    split_ifs <;> omega
  have hXn0 : Xn 0 = 0 := by simp [Xn]
  have hXnM : Xn M = N := by
    simp only [Xn]
    split_ifs <;> omega
  let xnode : Fin (M + 1) → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(Xn i : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hNpos.le,
      (div_le_one hNpos).mpr (by exact_mod_cast hXn_le i (by omega))⟩
  let ynode : Fin (M + 1) → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(i : ℝ) / M, div_nonneg (Nat.cast_nonneg _) (by linarith),
      (div_le_one (by linarith)).mpr (by exact_mod_cast (show (i : ℕ) ≤ M by omega))⟩
  obtain ⟨σ, hσnode, -⟩ := BGW.Skorokhod.exists_timeChange_of_finite_secant_bounds
    xnode ynode 0 (Fin.last M)
    (by simp [xnode, hXn0]) (by simp [xnode, hXnM, hN0])
    (by simp [ynode]) (by simp [ynode, hM0])
    (c := 1 / M) (C := N) (by positivity)
    (by
      calc (1 : ℝ) / M ≤ 1 := (div_le_one (by linarith)).mpr hMR
        _ ≤ N := by rw [hNR]; linarith)
    (by
      intro i j hij
      have hij' : (Xn i : ℝ) / N ≤ Xn j / N := hij
      rw [div_le_div_iff_of_pos_right hNpos] at hij'
      have hle : (i : ℕ) ≤ j := by
        by_contra hlt
        have h1 := hXn_gap j i (by omega) (by omega)
        have h2 : (Xn j : ℝ) + 1 ≤ Xn i := by exact_mod_cast (by omega : Xn j + 1 ≤ Xn i)
        linarith
      have hgap : ((Xn i : ℕ) : ℝ) + (((j : ℕ) : ℝ) - (i : ℕ)) ≤ Xn j := by
        have h1 := hXn_gap i j hle (by omega)
        have hc : ((Xn i + (j - i) : ℕ) : ℝ) ≤ Xn j := by exact_mod_cast h1
        push_cast [Nat.cast_sub hle] at hc
        linarith
      have hdij : (0 : ℝ) ≤ ((j : ℕ) : ℝ) - (i : ℕ) := by
        have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast hle
        linarith
      have hup : (Xn j : ℝ) - Xn i ≤ N * (((j : ℕ) : ℝ) - (i : ℕ)) := by
        rcases Nat.eq_or_lt_of_le hle with h | h
        · rw [h]
          simp
        · have h1 : (Xn j : ℝ) ≤ N := by exact_mod_cast hXn_le j (by omega)
          have h2 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) - (i : ℕ) := by
            have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
            linarith
          have h3 : (0 : ℝ) ≤ Xn i := Nat.cast_nonneg _
          nlinarith
      simp only [xnode, ynode]
      rw [div_sub_div_same, div_sub_div_same]
      constructor
      · rw [one_div_mul_eq_div]
        apply div_le_div_of_nonneg_right _ (by linarith)
        rw [div_le_iff₀ hNpos]
        linarith [mul_comm (N : ℝ) (((j : ℕ) : ℝ) - (i : ℕ))]
      · have e : (N : ℝ) * (((Xn j : ℝ) - Xn i) / N) = (Xn j : ℝ) - Xn i := by
          field_simp
        rw [e]
        exact (div_le_self hdij hMR).trans (by linarith))
  have hσval : ∀ i (hi : i ≤ M), (σ (xnode ⟨i, by omega⟩) : ℝ) = (i : ℝ) / M := by
    intro i hi
    exact congrArg Subtype.val (hσnode ⟨i, by omega⟩)
  have hlow : ∀ i (hi : i ≤ M) (s : Set.Icc (0 : ℝ) 1), (Xn i : ℝ) / N ≤ s →
      (i : ℝ) / M ≤ σ s := by
    intro i hi s hs
    rw [← hσval i hi]
    exact σ.monotone (show xnode ⟨i, by omega⟩ ≤ s from hs)
  have hupp : ∀ i (hi : i ≤ M) (s : Set.Icc (0 : ℝ) 1), (s : ℝ) < Xn i / N →
      (σ s : ℝ) < (i : ℝ) / M := by
    intro i hi s hs
    rw [← hσval i hi]
    exact σ.strictMono (show s < xnode ⟨i, by omega⟩ from hs)
  -- the pointwise analysis
  have hcase : ∀ s : Set.Icc (0 : ℝ) 1,
      |(σ s : ℝ) - s| ≤ ((s0 + R + 1 : ℕ) : ℝ) / N ∧
        |((pre ++ y ++ suf).take ⌊(N : ℝ) * s⌋₊).sum - (y.take ⌊(M : ℝ) * σ s⌋₊).sum| ≤
          (s0 : ℤ) + R := by
    intro s
    have hs0' : (0 : ℝ) ≤ s := s.2.1
    have hs1' : (s : ℝ) ≤ 1 := s.2.2
    have hu0 : (0 : ℝ) ≤ σ s := (σ s).2.1
    have hu1 : (σ s : ℝ) ≤ 1 := (σ s).2.2
    have hMu : (0 : ℝ) ≤ M * σ s := mul_nonneg (Nat.cast_nonneg _) hu0
    set k := ⌊(N : ℝ) * s⌋₊ with hkdef
    have hk1 : (k : ℝ) ≤ N * s := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hs0')
    have hk2 : (N : ℝ) * s < k + 1 := Nat.lt_floor_add_one _
    have hkN : k ≤ N := by
      have : (k : ℝ) ≤ N := hk1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hs1')
      exact_mod_cast this
    have hδ : ((s0 + R + 1 : ℕ) : ℝ) / N = ((s0 : ℝ) + R + 1) / (s0 + M + R) := by
      rw [hNR]
      norm_num
    rw [hδ]
    have hsk : (k : ℝ) / N ≤ s := by rw [div_le_iff₀ hNpos, mul_comm]; exact hk1
    have hsk' : (s : ℝ) < (k + 1) / N := by rw [lt_div_iff₀ hNpos, mul_comm]; exact hk2
    rcases Nat.lt_or_ge k s0 with hA | hBC
    · -- before the block
      have hu : (σ s : ℝ) < 1 / M := by
        have := hupp 1 hM1 s (by
          calc (s : ℝ) < (k + 1) / N := hsk'
            _ ≤ Xn 1 / N := by
              apply div_le_div_of_nonneg_right _ hNpos.le
              exact_mod_cast (show k + 1 ≤ Xn 1 by
                have := hXn_high 1 (by omega) hM1; omega))
        simpa using this
      have hfl : ⌊(M : ℝ) * σ s⌋₊ = 0 := by
        rw [Nat.floor_eq_zero, mul_comm]
        rwa [lt_div_iff₀ (by linarith)] at hu
      have h1 := tc_bound_one s0 M R hMR (by linarith) hRR
      constructor
      · rw [abs_sub_le_iff]
        constructor
        · linarith
        · have hs : (s : ℝ) < s0 / N := by
            calc (s : ℝ) < (k + 1) / N := hsk'
              _ ≤ s0 / N := by
                apply div_le_div_of_nonneg_right _ hNpos.le
                exact_mod_cast (show k + 1 ≤ s0 by omega)
          rw [hNR] at hs
          have h2 : (s0 : ℝ) / (s0 + M + R) ≤ (s0 + R + 1) / (s0 + M + R) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
          linarith
      · rw [hfl, List.take_zero, List.sum_nil, sub_zero]
        have hlo := hxpre k (by omega)
        have hup := tc_sum_take_sub_le hxge (show k ≤ s0 by omega)
        have hs0R' := hSs0.2
        rw [abs_le]
        constructor <;> omega
    rcases Nat.lt_or_ge k (s0 + M) with hB' | hC
    · -- inside the block
      obtain ⟨i, hi⟩ : ∃ i, k = s0 + i := ⟨k - s0, by omega⟩
      have hiM : i < M := by omega
      have hlo : (i : ℝ) / M ≤ σ s := hlow i hiM.le s (by
        calc ((Xn i : ℕ) : ℝ) / N ≤ k / N := by
              apply div_le_div_of_nonneg_right _ hNpos.le
              exact_mod_cast (show Xn i ≤ k by have := hXn_low i hiM; omega)
          _ ≤ s := hsk)
      have hhi : (σ s : ℝ) < (↑(i + 1) : ℝ) / M := hupp (i + 1) (by omega) s (by
        calc (s : ℝ) < (k + 1) / N := hsk'
          _ ≤ Xn (i + 1) / N := by
            apply div_le_div_of_nonneg_right _ hNpos.le
            exact_mod_cast (show k + 1 ≤ Xn (i + 1) by
              have := hXn_high (i + 1) (by omega) (by omega); omega))
      have hfl : ⌊(M : ℝ) * σ s⌋₊ = i := by
        rw [Nat.floor_eq_iff hMu, mul_comm]
        rw [div_le_iff₀ (by linarith)] at hlo
        rw [lt_div_iff₀ (by linarith)] at hhi
        push_cast at hhi
        exact ⟨hlo, hhi⟩
      have hiR : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hiM' : (i : ℝ) + 1 ≤ M := by exact_mod_cast hiM
      have hki : (k : ℝ) = s0 + i := by rw [hi]; norm_num
      have hsk2 : ((s0 : ℝ) + i) / (s0 + M + R) ≤ s := by
        rw [← hNR, ← hki]
        exact hsk
      have hsk3 : (s : ℝ) < ((s0 : ℝ) + i + 1) / (s0 + M + R) := by
        rw [← hNR, ← hki]
        exact hsk'
      constructor
      · rw [abs_sub_le_iff]
        constructor
        · have := tc_bound_up s0 M R i hiR hiM' (by linarith) hRR
          push_cast at hhi
          linarith
        · have := tc_bound_down s0 M R i hiR hMR (by linarith) hRR
          linarith
      · rw [hfl, hi, hblock i hiM.le, add_sub_cancel_right]
        have h1 := hSs0.1
        have h2 := hSs0.2
        rw [abs_le]
        constructor <;> omega
    · -- after the block
      have hlo : ((M - 1 : ℕ) : ℝ) / M ≤ σ s := hlow (M - 1) (by omega) s (by
        calc ((Xn (M - 1) : ℕ) : ℝ) / N ≤ k / N := by
              apply div_le_div_of_nonneg_right _ hNpos.le
              exact_mod_cast (show Xn (M - 1) ≤ k by
                have := hXn_low (M - 1) (by omega); omega)
          _ ≤ s := hsk)
      have hMm1 : ((M - 1 : ℕ) : ℝ) = M - 1 := by rw [Nat.cast_sub hM1]; norm_num
      have hm1 : M - 1 ≤ ⌊(M : ℝ) * σ s⌋₊ := by
        apply Nat.le_floor
        have h := hlo
        rw [div_le_iff₀ (by linarith)] at h
        rw [mul_comm]
        exact h
      have hm2 : ⌊(M : ℝ) * σ s⌋₊ ≤ M := by
        have h := Nat.floor_le hMu
        have : (⌊(M : ℝ) * σ s⌋₊ : ℝ) ≤ M :=
          h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hu1)
        exact_mod_cast this
      rw [hMm1] at hlo
      constructor
      · rw [abs_sub_le_iff]
        constructor
        · have hks : ((s0 : ℝ) + M) / (s0 + M + R) ≤ s := by
            rw [← hNR]
            calc ((s0 : ℝ) + M) / N ≤ k / N := by
                  apply div_le_div_of_nonneg_right _ hNpos.le
                  exact_mod_cast hC
              _ ≤ s := hsk
          have := tc_bound_end s0 M R (by linarith) (by linarith)
          linarith
        · have h1 := tc_bound_one s0 M R hMR (by linarith) hRR
          have h2 : (1 : ℝ) - (M - 1) / M = 1 / M := by rw [sub_div, div_self hM0]; ring
          linarith
      · have hval : (y.take ⌊(M : ℝ) * σ s⌋₊).sum = 0 ∨
            (y.take ⌊(M : ℝ) * σ s⌋₊).sum = -1 := by
          rcases (show ⌊(M : ℝ) * σ s⌋₊ = M - 1 ∨ ⌊(M : ℝ) * σ s⌋₊ = M by omega) with h | h
          · left
            rw [h]
            exact hSyM1
          · right
            rw [h]
            exact hSyM
        have hup := hSxup k hkN
        have hlo' := hSxlow k hkN
        rw [abs_le]
        rcases hval with h | h <;> rw [h] <;> constructor <;> omega
  refine ⟨σ, fun k hk hkM => ⟨xnode ⟨k, by omega⟩, ?_, hσval k (by omega)⟩, fun s => ?_,
    fun s => ?_⟩
  · simp only [xnode, hXn_mid k hk hkM]
  · exact (hcase s).1
  · rw [tc_stepPath_apply, tc_stepPath_apply]
    apply tc_dist_le hB
    have h := (hcase s).2
    have h' : |(((pre ++ y ++ suf).take ⌊(N : ℝ) * s⌋₊).sum -
        (y.take ⌊(M : ℝ) * σ s⌋₊).sum : ℤ)| ≤ ((s0 + R : ℕ) : ℤ) := by
      push_cast
      exact h
    exact_mod_cast h'

private theorem length_blackIncrements (t : BGW.PlaneTree) :
    (blackIncrements t).length = count ⟨t, .even⟩ .even := by
  rw [blackIncrements, List.length_map]
  exact length_evenDepthAddresses
    (⟨⟨t, .even⟩, rfl, rfl, rfl⟩ : CountCell .even (count ⟨t, .even⟩ .even)
      (count ⟨t, .even⟩ .odd))

private theorem length_flatten_grafts (L : List TwoTypeTree)
    (hL : ∀ g ∈ L, g.rootType = .even) :
    ((L.map fun g => blackIncrements g.tree).flatten).length =
      (L.map fun g => count g .even).sum := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    have hg : g = ⟨g.tree, .even⟩ := TwoTypeTree.ext rfl (hL g List.mem_cons_self)
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons,
      ih fun h hh => hL h (List.mem_cons_of_mem _ hh)]
    rw [length_blackIncrements, ← hg]

private theorem blackIncrements_leaf : blackIncrements (.node []) = [-1] := by
  rw [blackIncrements_eq_grafts]
  simp [ rootGraftData, rootGrafts, RootGraftData.graftCount]

/-- The first three properties of the dominant-graft comparison: node alignment, time
displacement and the uniform spatial error. -/
private theorem dominantGraft_timeChange {N A : ℕ} (t : CountCell .even N A)
    (B : ℝ) (hB : 0 < B) :
    let d := rootGraftData t.1.tree
    let E := d.whiteDegree + d.graftCount + (nonDominantCounts d).1 +
      (nonDominantCounts d).2 + 2
    let index := ((dominantGraft d).map Fin.val).getD 0
    let start := 1 + ((d.grafts.take index).map fun u => count u .even).sum
    let M := (dominantGraftCounts d).1
    ∃ σ : BGW.Skorokhod.TimeChange 1,
      (∀ k : ℕ, 0 < k → k < M → ∃ s : Set.Icc (0 : ℝ) 1,
        (s : ℝ) = ((start + k : ℕ) : ℝ) / N ∧ (σ s : ℝ) = (k : ℝ) / M) ∧
      (⨆ s, |((σ s : ℝ)) - s|) ≤ (E : ℝ) / N ∧
      (⨆ s, dist (blackResidualPath t.1.tree B s) (selectedGraftPath d B (σ s))) ≤
        2 * (E : ℝ) / B := by
  intro d E index start M
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hroot : ∀ g ∈ d.grafts, g.rootType = .even := by
    intro g hg
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
    rfl
  have hcountN : (blackIncrements t.1.tree).length = N := by
    rw [length_blackIncrements]
    have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
    rw [htroot]
    exact t.2.2.1
  cases hj : dominantGraft d with
  | none =>
    have hg : d.grafts = [] := (dominantGraft_eq_none_iff d).mp hj
    have hM : M = 0 := by
      simp [M, dominantGraftCounts, dominantGraftTree, hj]
    have hpath : ∀ s, blackResidualPath t.1.tree B s =
        selectedGraftPath d B s := by
      intro s
      have h1 : blackIncrements t.1.tree = [-1] := by
        rw [blackIncrements_eq_grafts]
        simp only [d] at hg
        simp [RootGraftData.graftCount, hg]
      have h2 : (selectedGraftOrLeaf d).tree = .node [] := by
        simp [selectedGraftOrLeaf, dominantGraftTree, hj]
      simp only [selectedGraftPath, blackResidualPath, h1, h2, blackIncrements_leaf]
    refine ⟨OrderIso.refl _, fun k hk hkM => by omega, ?_, ?_⟩
    · apply ciSup_le
      intro s
      simp only [OrderIso.refl_apply, sub_self, abs_zero]
      positivity
    · apply ciSup_le
      intro s
      simp only [OrderIso.refl_apply, hpath, dist_self]
      positivity
  | some j =>
    have hdecomp : d.grafts = d.grafts.take j.1 ++ d.grafts.get j :: d.grafts.drop (j.1 + 1) := by
      change d.grafts = d.grafts.take j.1 ++ d.grafts[j.1] :: d.grafts.drop (j.1 + 1)
      rw [List.getElem_cons_drop j.isLt, List.take_append_drop]
    have hindex : index = j.1 := by simp [index, hj]
    have hMval : M = count (d.grafts.get j) .even := by
      simp [M, dominantGraftCounts, dominantGraftTree, hj]
    have hV : (nonDominantCounts d).2 = ((d.grafts.take j.1).map fun u => count u .even).sum +
        ((d.grafts.drop (j.1 + 1)).map fun u => count u .even).sum := by
      simp [nonDominantCounts, nonDominantGrafts, hj, RootGraftData.eraseGraft]
    let pre : List ℤ := ((d.graftCount : ℤ) - 1) ::
      ((d.grafts.take j.1).map fun g => blackIncrements g.tree).flatten
    let y : List ℤ := blackIncrements (d.grafts.get j).tree
    let suf : List ℤ := ((d.grafts.drop (j.1 + 1)).map fun g => blackIncrements g.tree).flatten
    have hx : blackIncrements t.1.tree = pre ++ y ++ suf := by
      rw [blackIncrements_eq_grafts]
      change (((d.graftCount : ℤ) - 1) :: (d.grafts.map fun g => blackIncrements g.tree).flatten)
        = _
      conv_lhs => rw [hdecomp]
      simp only [pre, y, suf, List.map_append, List.map_cons, List.flatten_append,
        List.flatten_cons, List.cons_append, List.append_assoc]
    have hpre : pre.length = start := by
      simp only [pre, start, List.length_cons, hindex]
      rw [length_flatten_grafts _ fun g hg => hroot g (List.mem_of_mem_take hg)]
      ring
    have hylen : y.length = M := by
      rw [hMval, length_blackIncrements]
      have hgj : d.grafts.get j = ⟨(d.grafts.get j).tree, .even⟩ :=
        TwoTypeTree.ext rfl (hroot _ (List.get_mem _ _))
      rw [← hgj]
    have hsuf : suf.length = ((d.grafts.drop (j.1 + 1)).map fun u => count u .even).sum :=
      length_flatten_grafts _ fun g hg => hroot g (List.mem_of_mem_drop hg)
    have hxlen : (pre ++ y ++ suf).length = N := by rw [← hx, hcountN]
    have hEge : pre.length + suf.length + 2 ≤ E := by
      have : pre.length + suf.length = 1 + (nonDominantCounts d).2 := by
        rw [hV, hsuf]
        simp only [pre, List.length_cons]
        rw [length_flatten_grafts _ fun g hg => hroot g (List.mem_of_mem_take hg)]
        ring
      have hk : d.graftCount = d.grafts.length := rfl
      have hjlt := j.isLt
      simp only [E]
      omega
    have hxe : IsTreeExcursion (pre ++ y ++ suf) := by
      rw [← hx]
      exact isTreeExcursion_blackIncrements _
    obtain ⟨σ, h1, h2, h3⟩ := exists_block_timeChange pre y suf hxe
      (isTreeExcursion_blackIncrements _) (by simp [pre]) B hB
    have hdom : (selectedGraftOrLeaf d).tree = (d.grafts.get j).tree := by
      simp [selectedGraftOrLeaf, dominantGraftTree, hj]
    have hNpos : (0 : ℝ) < N := by
      have h1 : 1 ≤ pre.length := by simp [pre]
      have : 0 < N := by
        rw [← hxlen, List.length_append, List.length_append]
        omega
      exact_mod_cast this
    refine ⟨σ, fun k hk hkM => ?_, ?_, ?_⟩
    · obtain ⟨s, hs1, hs2⟩ := h1 k hk (by rw [hylen]; exact hkM)
      refine ⟨s, ?_, ?_⟩
      · rw [hs1, hxlen, hpre]
      · rw [hs2, hylen]
    · apply ciSup_le
      intro s
      refine (h2 s).trans ?_
      rw [hxlen]
      apply div_le_div_of_nonneg_right _ hNnn
      exact_mod_cast (by omega : pre.length + suf.length + 1 ≤ E)
    · apply ciSup_le
      intro s
      have h := h3 s
      simp only [selectedGraftPath, blackResidualPath, hdom, hx]
      refine h.trans ?_
      have hD : ((pre.length + suf.length : ℕ) : ℝ) ≤ 2 * E := by
        have h4 : ((pre.length + suf.length : ℕ) : ℝ) ≤ E := by
          exact_mod_cast (by omega : pre.length + suf.length ≤ E)
        have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
        linarith
      exact div_le_div_of_nonneg_right hD hB.le

/-- J1 consequence of the constructed graft time change; no arbitrary clock or spatial error is
assumed. -/
private theorem selectedGraft_j1Dist_le {N A : ℕ} (t : CountCell .even N A)
    (B : ℝ) (hB : 0 < B) :
    BGW.Skorokhod.j1Dist (blackResidualPath t.1.tree B)
      (selectedGraftPath (rootGraftData t.1.tree) B) ≤
      ((rootGraftData t.1.tree).whiteDegree + (rootGraftData t.1.tree).graftCount +
        (nonDominantCounts (rootGraftData t.1.tree)).1 +
        (nonDominantCounts (rootGraftData t.1.tree)).2 + 2 : ℕ) / (N : ℝ) +
      (2 * ((rootGraftData t.1.tree).whiteDegree + (rootGraftData t.1.tree).graftCount +
        (nonDominantCounts (rootGraftData t.1.tree)).1 +
        (nonDominantCounts (rootGraftData t.1.tree)).2 + 2) : ℕ) / B := by
  obtain ⟨σ, -, h1, h2⟩ := dominantGraft_timeChange t B hB
  refine (BGW.Skorokhod.j1Dist_le_timeChange_cost zero_le_one _ _ σ).trans ?_
  have hE0 : (0 : ℝ) ≤ ((rootGraftData t.1.tree).whiteDegree +
      (rootGraftData t.1.tree).graftCount + (nonDominantCounts (rootGraftData t.1.tree)).1 +
      (nonDominantCounts (rootGraftData t.1.tree)).2 + 2 : ℕ) / (N : ℝ) := by positivity
  have hE1 : (0 : ℝ) ≤ (2 * ((rootGraftData t.1.tree).whiteDegree +
      (rootGraftData t.1.tree).graftCount + (nonDominantCounts (rootGraftData t.1.tree)).1 +
      (nonDominantCounts (rootGraftData t.1.tree)).2 + 2) : ℕ) / B := by positivity
  apply max_le
  · refine h1.trans ?_
    linarith
  · refine h2.trans ?_
    push_cast at h2 hE0 hE1 ⊢
    linarith

private theorem j1Dist_box_le {N A C : ℕ} (t : CountCell .even N A) (B : ℝ)
    (hB : 0 < B) (hb : InBox C (rootGraftData t.1.tree)) :
    BGW.Skorokhod.j1Dist (blackResidualPath t.1.tree B)
      (selectedGraftPath (rootGraftData t.1.tree) B) ≤
      (4 * C + 2 : ℝ) / N + (2 * (4 * C + 2) : ℝ) / B := by
  obtain ⟨-, ha, hb, hU, hV⟩ := hb
  have hs : (rootGraftData t.1.tree).whiteDegree + (rootGraftData t.1.tree).graftCount +
      (nonDominantCounts (rootGraftData t.1.tree)).1 +
      (nonDominantCounts (rootGraftData t.1.tree)).2 + 2 ≤ 4 * C + 2 := by omega
  refine (selectedGraft_j1Dist_le t B hB).trans ?_
  push_cast
  have hs' : ((rootGraftData t.1.tree).whiteDegree : ℝ) +
      (rootGraftData t.1.tree).graftCount + (nonDominantCounts (rootGraftData t.1.tree)).1 +
      (nonDominantCounts (rootGraftData t.1.tree)).2 + 2 ≤ 4 * C + 2 := by exact_mod_cast hs
  gcongr

/-- The probability law of a path sampled from a discrete count cell. -/
noncomputable def treeCellPathLaw {Ω : Type*} (p : PMF Ω) (f : Ω → D 1 ℝ) :
    ProbabilityMeasure (D 1 ℝ) :=
  let _ : MeasurableSpace Ω := ⊤
  ⟨p.toMeasure.map f, inferInstance⟩

private theorem treeCellPathLaw_apply {Ω : Type*} (p : PMF Ω)
    (f : Ω → BGW.Skorokhod.D 1 ℝ) {S : Set (BGW.Skorokhod.D 1 ℝ)} (hS : MeasurableSet S) :
    (treeCellPathLaw p f : Measure (BGW.Skorokhod.D 1 ℝ)) S = p.toOuterMeasure (f ⁻¹' S) := by
  let : MeasurableSpace Ω := ⊤
  change (p.toMeasure.map f) S = _
  rw [Measure.map_apply measurable_from_top hS, PMF.toMeasure_apply_eq_toOuterMeasure]

/-- Bounded-cell path convergence transfers to the shifted-root tree. -/
theorem tendsto_shifted_tree_path (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (B : ℕ → ℝ)
    (h : ∀ n, 0 < rootCountNormalizer
      (Function.update (w n) .even (degreeShift (w n .even))) (w n) .even (N n) (A n))
    (limit : ProbabilityMeasure (D 1 ℝ))
    (hN : Tendsto N atTop atTop) (hB : Tendsto B atTop atTop)
    (hordinary : ∀ C : ℕ, ∃ n₀ : ℕ,
      ∃ hc : ∀ (n : Set.Ici n₀) (a U V : ℕ), a ≤ C → U ≤ C → V ≤ C →
        0 < countNormalizer (w n) .even (N n - 1 - V) (A n - a - U),
      ∀ (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C),
        Tendsto (fun n : Set.Ici n₀ =>
          treeCellPathLaw
            (countPMF (w n) .even (N n - 1 - V) (A n - a - U) (hc n a U V ha hU hV))
            (fun t => blackResidualPath t.1.tree (B n))) atTop (𝓝 limit))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ n in atTop,
      1 - ENNReal.ofReal ε ≤ (shiftedRootDataLaw (w n) (N n) (A n) (h n)).toOuterMeasure
        {d | 0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
          (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C}) :
    Tendsto (fun n => treeCellPathLaw (shiftedRootCountLaw (w n) (N n) (A n) (h n))
      (fun t => blackResidualPath t.1.tree (B n))) atTop (𝓝 limit) := by
  have hNR : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hpath (C : ℕ) : Tendsto (fun n => (4 * C + 2 : ℝ) / N n +
      (2 * (4 * C + 2) : ℝ) / B n) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (hNR.const_div_atTop (4 * C + 2 : ℝ)).add (hB.const_div_atTop (2 * (4 * C + 2) : ℝ))
  have hoff {η : ℝ} (hη : 0 < η) : ∃ C : ℕ, ∀ᶠ n in atTop,
      (shiftedRootDataLaw (w n) (N n) (A n) (h n)).toOuterMeasure {d | ¬ InBox C d} ≤
        ENNReal.ofReal η := by
    obtain ⟨C, hC⟩ := htight η hη
    exact ⟨C, hC.mono fun n hn => pmf_compl_le _ _ _ hn⟩
  let Ω := fun n => CountCell .even (N n) (A n)
  let : ∀ n, MeasurableSpace (Ω n) := fun _ => ⊤
  let p := fun n => shiftedRootCountLaw (w n) (N n) (A n) (h n)
  let P : (n : ℕ) → ProbabilityMeasure (Ω n) := fun n => ⟨(p n).toMeasure, inferInstance⟩
  let F : (n : ℕ) → Ω n → BGW.Skorokhod.D 1 ℝ :=
    fun n t => blackResidualPath t.1.tree (B n)
  let G : (n : ℕ) → Ω n → BGW.Skorokhod.D 1 ℝ :=
    fun n t => selectedGraftPath (rootGraftData t.1.tree) (B n)
  have hF : ∀ n, Measurable (F n) := fun _ => measurable_from_top
  have hG : ∀ n, Measurable (G n) := fun _ => measurable_from_top
  change Tendsto (fun n => (P n).map (F n)) atTop (𝓝 limit)
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hF hG
  · intro ε hε
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨C, hC⟩ := hoff (half_pos hη)
    filter_upwards [hC, (hpath C).eventually_lt_const hε,
      hB.eventually_gt_atTop 0] with n hn hsmall hBn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    change ((p n).toMeasure {t | ε < dist (F n t) (G n t)}).toReal < η
    rw [PMF.toMeasure_apply_eq_toOuterMeasure]
    have hsub : {t | ε < dist (F n t) (G n t)} ⊆
        {t | ¬ InBox C (rootGraftData t.1.tree)} := by
      intro t ht hbox
      exact (not_lt_of_ge ((j1Dist_box_le t (B n) hBn hbox).trans hsmall.le)) ht
    rw [shiftedRootDataLaw, PMF.toOuterMeasure_map_apply] at hn
    have hm := (measure_mono (μ := (p n).toOuterMeasure) hsub).trans hn
    exact (ENNReal.toReal_le_of_le_ofReal (half_pos hη).le hm).trans_lt (half_lt_self hη)
  · apply tendsto_of_forall_isClosed_limsup_le'
    intro S hS
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ hfinite
    let η : ℝ := (δ : ℝ) / 2
    have hη : 0 < η := half_pos (by exact_mod_cast hδ)
    have hadd : ENNReal.ofReal η + ENNReal.ofReal η = (δ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_add hη.le hη.le, show η + η = (δ : ℝ) by dsimp [η]; ring,
        ENNReal.ofReal_coe_nnreal]
    obtain ⟨C, hC⟩ := hoff hη
    obtain ⟨n₀, hc, hlim⟩ := hordinary C
    let K : (n : Set.Ici n₀) → (x : BoxIndex C) →
        0 < countNormalizer (w n) .even (N n - 1 - (x.2.2.2 : ℕ))
          (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) :=
      fun n x => hc n x.1 x.2.2.1 x.2.2.2 (Nat.lt_succ_iff.mp x.1.2)
        (Nat.lt_succ_iff.mp x.2.2.1.2) (Nat.lt_succ_iff.mp x.2.2.2.2)
    let q : ℝ≥0∞ := (limit : Measure _) S + ENNReal.ofReal η
    have hboxEv : ∀ᶠ n : Set.Ici n₀ in atTop, ∀ x : BoxIndex C,
        (treeCellPathLaw (countPMF (w n) .even (N n - 1 - (x.2.2.2 : ℕ))
          (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) (K n x))
          (fun t => blackResidualPath t.1.tree (B n)) : Measure _) S ≤ q := by
      rw [eventually_all]
      intro x
      have hl := hlim x.1 x.2.2.1 x.2.2.2 (Nat.lt_succ_iff.mp x.1.2)
        (Nat.lt_succ_iff.mp x.2.2.1.2) (Nat.lt_succ_iff.mp x.2.2.2.2)
      have hs := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl hS
      exact (eventually_lt_of_limsup_lt (hs.trans_lt
        (ENNReal.lt_add_right hfinite.ne (ENNReal.ofReal_pos.mpr hη).ne'))).mono
        fun _ hn => hn.le
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hC, eventually_on_tail hboxEv] with n hn ⟨hn₀, hnEv⟩
    let n' : Set.Ici n₀ := ⟨n, hn₀⟩
    have hm := shifted_box_event_le (w n) (N n) (A n) (h n) C
      (fun a U V => K n' (a, 0, U, V))
      (fun t => G n t ∈ S) (fun _ _ _ g => blackResidualPath g.tree (B n) ∈ S)
      (by
        intro t hbox ht
        obtain ⟨g, hg⟩ := exists_dominantGraftTree hbox.1
        exact ⟨g, hg, by simpa [G, selectedGraftPath, selectedGraftOrLeaf, hg]
          using ht⟩) q
      (fun x => by
        have he := hnEv x
        rw [treeCellPathLaw_apply _ _ hS.measurableSet] at he
        exact he)
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hG n) hS.measurableSet]
    change (p n).toMeasure (G n ⁻¹' S) ≤ _
    rw [PMF.toMeasure_apply_eq_toOuterMeasure]
    refine hm.trans ((add_le_add_left hn q).trans_eq ?_)
    dsimp [q]
    rw [add_left_comm, hadd]
end MinimalFactorizationsLongCycle.Proofs.N10
