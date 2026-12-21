/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
public import MinimalFactorizationsLongCycle.StatementDefs.Trees

import Mathlib.Analysis.Real.Pi.Bounds
import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxContour
import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPrefix
import BGW.Laminations.FactorizationBrownianReductionsAuxComplement
import BGW.Laminations.FactorizationBrownianReductionsAuxContour
import BGW.Laminations.FactorizationBrownianReductionsAuxSpanning
import BGW.Laminations.FactorizationBrownianReductionsAuxSubtree
import BGW.Laminations.Convergence
import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxClock
import BGW.Multitype.TwoType.OrdinaryVervaat


/-!
# Deterministic convergence of laminations
-/

public section

open Set Filter Topology TopologicalSpace
open scoped BGW.Laminations

namespace MinimalFactorizationsLongCycle.Proofs

open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.Laminations
open BGW.Multitype.TwoType BGW.Skorokhod
open BGW.Laminations.LongCycleFactorization
open BGW.Laminations.LongCycleFactorization.AuxSpanning
open BGW.Combinatorics.NonCrossingPartition
open BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPrefix
open scoped BigOperators

/-! ## Comparison of the prefix forest and its partition -/

private theorem prefix_swap_length {n K : ℕ} (hn : K < n)
    (f : MinimalFactorization (finRotate n)) : (f.1.1.take K).length = K := by
  by_cases hk : K = 0
  · simp [hk]
  rw [List.length_take, min_eq_left]
  have hn₂ : 2 ≤ n := by omega
  have hall (i j : Fin n) : (finRotate n).SameCycle i j :=
    (isCycle_finRotate_of_le hn₂).sameCycle
      (by rw [← Equiv.Perm.mem_support, support_finRotate_of_le hn₂]; simp)
      (by rw [← Equiv.Perm.mem_support, support_finRotate_of_le hn₂]; simp)
  let P := cyclePartition (finRotate n)
  have he (i : Fin n) : P.part i = Finset.univ := by
    ext j
    simp [P, mem_cyclePartition_part_iff, hall]
  have hparts : P.parts = {Finset.univ} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    let i : Fin n := ⟨0, by omega⟩
    have hi := P.part_mem.mpr (Finset.mem_univ i)
    rw [he i] at hi
    refine ⟨hi, fun B hB => ?_⟩
    obtain ⟨j, hj⟩ := P.nonempty_of_mem_parts hB
    exact (P.part_eq_of_mem hB hj).symm.trans (he j)
  have hfull := f.1.2
  change _ = n - P.parts.card at hfull
  have hcard : P.parts.card = 1 := by rw [hparts, Finset.card_singleton]
  have hlen : f.1.1.length = n - 1 := hfull.trans (congrArg (n - ·) hcard)
  omega

private theorem word_cycle_reachable {n : ℕ} (w : List (Equiv.Perm (Fin n)))
    (hw : ∀ τ ∈ w, τ.IsSwap) {a b : Fin n} (hab : w.reverse.prod.SameCycle a b) :
    (transpositionGraph w).Reachable a b := by
  let G := transpositionGraph w
  have hstep (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ w) (x : Fin n) : G.Reachable x (τ x) := by
    obtain ⟨u, v, huv, rfl⟩ := hw τ hτ
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · subst x
      exact SimpleGraph.Adj.reachable (show G.Adj u v from ⟨huv, hτ⟩)
    · subst x
      exact (SimpleGraph.Adj.reachable (show G.Adj u v from ⟨huv, hτ⟩)).symm
    · rfl
  have hwalk (l : List (Equiv.Perm (Fin n))) (hl : l ⊆ w) (x : Fin n) :
      G.Reachable x (l.prod x) := by
    induction l with
    | nil => simp
    | cons τ l ih =>
      exact (ih (fun _ hm => hl (List.mem_cons_of_mem _ hm))).trans
        (hstep τ (hl (by simp)) _)
  have hpow (m : ℕ) : G.Reachable a ((w.reverse.prod ^ m) a) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hwalk _ (by simp) _)
  obtain ⟨m, -, -, hm⟩ := hab.exists_pow_eq _
  simpa only [hm] using hpow m

private theorem n9_forest_rank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    Nat.card G.edgeSet + Nat.card G.ConnectedComponent = Fintype.card V := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let toEdge : (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet := by
    rintro ⟨c, e, he⟩
    refine ⟨e.map Subtype.val, ?_⟩
    induction e using Sym2.ind with
    | _ u v => exact he
  have hb : Function.Bijective toEdge := by
    constructor
    · rintro ⟨c, e, he⟩ ⟨d, f, hf⟩ hef
      induction e using Sym2.ind with
      | _ u v =>
        induction f using Sym2.ind with
        | _ a b =>
          have heq : s(u.val, v.val) = s(a.val, b.val) := congrArg Subtype.val hef
          have hcd : c = d := by
            rcases Sym2.eq_iff.mp heq with ⟨hu, _⟩ | ⟨hu, _⟩
            · rw [← u.property, hu, a.property]
            · rw [← u.property, hu, b.property]
          subst d
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          exact Sym2.map.injective Subtype.val_injective heq
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := he
        have hu : u ∈ G.connectedComponentMk u := rfl
        have hv : v ∈ G.connectedComponentMk u :=
          SimpleGraph.ConnectedComponent.sound hadj.reachable.symm
        exact ⟨⟨G.connectedComponentMk u, ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩⟩, rfl⟩
  have hverts : ∑ c : G.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  have hedges : ∑ c : G.ConnectedComponent, Fintype.card c.toSimpleGraph.edgeSet =
      Fintype.card G.edgeSet := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.ofBijective toEdge hb)
  calc
    _ = ∑ c : G.ConnectedComponent, (Fintype.card c.toSimpleGraph.edgeSet + 1) := by
      rw [Finset.sum_add_distrib, hedges]
      simp
    _ = ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← SimpleGraph.edgeFinset_card]
      convert (hG.isTree_connectedComponent c).card_edgeFinset using 1
    _ = _ := hverts

private theorem prefix_swap_same_block {n K : ℕ} (hn : K < n)
    (f : MinimalFactorization (finRotate n)) {a b : Fin n} (hab : a ≠ b)
    (hs : Equiv.swap a b ∈ f.1.1.take K) : b ∈ (prefixPartition n K f).1.part a := by
  classical
  let w := f.1.1.take K
  let G := transpositionGraph w
  let P := prefixPartition n K f
  have hw (τ) (hτ : τ ∈ w) : τ.IsSwap := f.2.1 τ (List.mem_of_mem_take hτ)
  have hr {x y : Fin n} (h : y ∈ P.1.part x) : G.Reachable x y := by
    apply word_cycle_reachable w hw
    rwa [prefixPartition_eq_cyclePartition, mem_cyclePartition_part_iff] at h
  let vertex (B : P.1.parts) : Fin n := (P.1.nonempty_of_mem_parts B.2).choose
  let comp (B : P.1.parts) : G.ConnectedComponent := G.connectedComponentMk (vertex B)
  let block (x : Fin n) : P.1.parts := ⟨P.1.part x, P.1.part_mem.mpr (Finset.mem_univ x)⟩
  have hc (x : Fin n) : comp (block x) = G.connectedComponentMk x :=
    SimpleGraph.ConnectedComponent.eq.mpr (hr
      (P.1.nonempty_of_mem_parts (block x).2).choose_spec).symm
  have hsurj : Function.Surjective comp := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x => exact ⟨block x, hc x⟩
  obtain ⟨F, hFG, hacyc, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hcnt : Fintype.card F.ConnectedComponent = Fintype.card G.ConnectedComponent :=
    Fintype.card_congr (Quot.congrRight fun x y => by rw [hreach])
  have hedge : Fintype.card F.edgeSet ≤ K := by
    let toEdge (τ : w.toFinset) : G.edgeSet :=
      let x := (hw τ (List.mem_toFinset.mp τ.2)).choose
      let y := (hw τ (List.mem_toFinset.mp τ.2)).choose_spec.choose
      let h := (hw τ (List.mem_toFinset.mp τ.2)).choose_spec.choose_spec
      ⟨s(x, y), (show G.Adj x y from ⟨h.1, h.2 ▸ List.mem_toFinset.mp τ.2⟩)⟩
    have he : Function.Surjective toEdge := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        change G.Adj x y at he
        let τ : w.toFinset := ⟨Equiv.swap x y, List.mem_toFinset.mpr he.2⟩
        let u := (hw τ (List.mem_toFinset.mp τ.2)).choose
        let v := (hw τ (List.mem_toFinset.mp τ.2)).choose_spec.choose
        have huv : Equiv.swap x y = Equiv.swap u v :=
          (hw τ (List.mem_toFinset.mp τ.2)).choose_spec.choose_spec.2
        have hx := congrArg (fun σ : Equiv.Perm (Fin n) => σ x) huv
        have hy := congrArg (fun σ : Equiv.Perm (Fin n) => σ y) huv
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hx hy
        refine ⟨τ, Subtype.ext (show s(u, v) = s(x, y) from Sym2.eq_iff.mpr ?_)⟩
        rw [Equiv.swap_apply_def] at hx
        split_ifs at hx with h₁ h₂
        · exact Or.inl ⟨h₁.symm, hx.symm⟩
        · exact Or.inr ⟨hx.symm, h₂.symm⟩
        · exact (he.1 hx.symm).elim
    calc
      _ ≤ Fintype.card G.edgeSet := Fintype.card_le_of_injective
        (Set.inclusion (SimpleGraph.edgeSet_mono hFG)) (Set.inclusion_injective _)
      _ ≤ Fintype.card w.toFinset := Fintype.card_le_of_surjective toEdge he
      _ ≤ K := by
        rw [Fintype.card_coe]
        exact (List.toFinset_card_le w).trans_eq (prefix_swap_length hn f)
  have hcard : Fintype.card P.1.parts = n - K := by
    simpa [P, blockCount] using blockCount_prefixPartition_of_lt hn f
  have hrank := n9_forest_rank F hacyc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcnt, Fintype.card_fin] at hrank
  have hle := Fintype.card_le_of_surjective comp hsurj
  have hbij := (Fintype.bijective_iff_surjective_and_card comp).mpr
    ⟨hsurj, by omega⟩
  have h := hbij.1 ((hc a).trans ((SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable (show G.Adj a b from ⟨hab, hs⟩))).trans (hc b).symm))
  have hpart : P.1.part a = P.1.part b := congrArg Subtype.val h
  rw [hpart]
  exact P.1.mem_part (Finset.mem_univ b)

private theorem child_degree_of_fringe {t s : PlaneTree} {v : List ℕ}
    (hv : v ∈ evenDepthAddresses t) (hs : t.fringe? v = some s) :
    childDegreeAt t v = s.rootDegree := by
  have h := AuxCoding.childDegrees_cast_eq_parityDegrees t
  rw [← (AuxCoding.fringeRoots_eq_parityDegrees t).1, List.map_map] at h
  obtain ⟨i, hil, hi⟩ := List.getElem_of_mem hv
  have hcast : (childDegreeAt t v : ℤ) = (AuxCoding.fringeRootDegree t v : ℤ) := by
    simpa [List.getElem?_eq_getElem hil, hi, Function.comp_apply] using
      congrArg (fun l : List ℤ => l[i]?) h
  have heq : childDegreeAt t v = AuxCoding.fringeRootDegree t v := by exact_mod_cast hcast
  simpa [AuxCoding.fringeRootDegree, hs] using heq

private theorem corner_part_iff {n : ℕ} (P : NonCrossingPartition n) (i j : Fin n) :
    j ∈ P.1.part i ↔ contourBlackCorner (blackCornerDualTreeEquiv n P) i =
      contourBlackCorner (blackCornerDualTreeEquiv n P) j := by
  simpa only [blackCornerPartitionOfTree_blackCornerDualTreeEquiv] using
    mem_blackCornerPartitionOfTree_part_iff (blackCornerDualTreeEquiv n P) i j

private theorem corner_even {n : ℕ} (t : {t : PlaneTree // t.size = n + 1}) (i : Fin n) :
    contourBlackCorner t i ∈ evenDepthAddresses t.1 := by
  have hm : contourBlackCorner t i ∈ contourBlackCorners t.1 := List.get_mem _ _
  obtain ⟨hm, he⟩ := List.mem_filter.mp hm
  exact List.mem_filter.mpr ⟨(PlaneTree.mem_vertices_iff _ _).mpr
    ((PlaneTree.mem_vertexContour_iff _ _).mp (List.mem_of_mem_tail hm)), he⟩

private theorem last_corner_eq_root {n : ℕ} (hn : 1 ≤ n)
    (t : {t : PlaneTree // t.size = n + 1}) :
    contourBlackCorner t ⟨n - 1, by omega⟩ = [] := by
  have hh := PlaneTree.getLast?_vertexContour t.1
  rw [List.getLast?_eq_getElem?] at hh
  have hlen : t.1.vertexContour.length - 1 = 2 * (n - 1 + 1) := by
    rw [PlaneTree.length_vertexContour, t.2]
    omega
  rw [hlen, ← LongCycleFactorizationAuxContour.getElem?_blackCorners] at hh
  change (contourBlackCorners t.1)[n - 1]? = some [] at hh
  rw [List.getElem?_eq_getElem (by rw [length_contourBlackCorners]; omega)] at hh
  exact Option.some.inj hh

private theorem block_card_le_three {n K : ℕ} (hn : 1 ≤ n)
    (f : MinimalFactorization (finRotate n)) (h : paperBlackDegreesAtMostTwo (paperPrefixTree K f))
    (i : Fin n) : ((prefixPartition n K f).1.part i).card ≤ 3 := by
  let P := prefixPartition n K f
  let t := blackCornerDualTreeEquiv n P
  let v := contourBlackCorner t i
  have hv := corner_even t i
  by_cases hv0 : v = []
  · have hlast := last_corner_eq_root hn t
    have hpart := part_eq_of_mem_part ((corner_part_iff P i _).mpr (hv0.trans hlast.symm))
    rw [← hpart, ← blackCornerDualTreeEquiv_rootDegree hn P]
    have hd := child_degree_of_fringe hv (show t.1.fringe? v = some t.1 by rw [hv0]; rfl)
    exact (hd ▸ h v hv).trans (by decide)
  · obtain ⟨s, hs, hcard⟩ := (blackCornerDualTreeEquiv_degrees P).1 i hv0
    rw [hcard, ← child_degree_of_fringe hv hs]
    have hd : childDegreeAt t.1 (contourBlackCorner t i) ≤ 2 := h v hv
    omega

private theorem vertexContour_parity (t : PlaneTree) (i : ℕ)
    (hi : i < t.vertexContour.length) : t.vertexContour[i].length % 2 = i % 2 := by
  induction i with
  | zero =>
    have h := PlaneTree.head?_vertexContour t
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at h
    simp [h]
  | succ i ih =>
    have hprev := ih (by omega)
    have hadj := List.isChain_iff_getElem.mp (PlaneTree.isChain_vertexContour t) i hi
    have hdist := PlaneTree.graphDist_add_two_lca t.vertexContour[i] t.vertexContour[i + 1]
    omega

private theorem marked_visit {α : Type*} (A B : List α) (v : α) :
    (A ++ v :: B)[A.length]? = some v := by
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private theorem contour_visit_corner {n : ℕ} (T : {t : PlaneTree // t.size = n + 1})
    {k : ℕ} {v : List ℕ} (hk : 0 < k) (hv : v.length % 2 = 0)
    (hvisit : T.1.vertexContour[k]? = some v) :
    ∃ i : Fin n, k = 2 * (i.1 + 1) ∧ contourBlackCorner T i = v := by
  have hlt : k < T.1.vertexContour.length := List.getElem?_eq_some_iff.mp hvisit |>.1
  have hget : T.1.vertexContour[k] = v := by
    rwa [List.getElem?_eq_getElem hlt, Option.some.injEq] at hvisit
  have he := vertexContour_parity T.1 k hlt
  rw [hget, hv] at he
  rw [PlaneTree.length_vertexContour, T.2] at hlt
  let i : Fin n := ⟨k / 2 - 1, by omega⟩
  have hi : k = 2 * (i.1 + 1) := by dsimp [i]; omega
  refine ⟨i, hi, ?_⟩
  rw [hi, ← LongCycleFactorizationAuxContour.getElem?_blackCorners,
    List.getElem?_eq_getElem (by
      change i.val < (contourBlackCorners T.1).length
      rw [length_contourBlackCorners]
      exact i.isLt)] at hvisit
  exact Option.some.inj hvisit

private theorem two_child_corners {n : ℕ} (T : {t : PlaneTree // t.size = n + 1})
    {v : List ℕ} (hv0 : v ≠ []) (hv : v.length % 2 = 0) {d e : PlaneTree}
    (hs : T.1.fringe? v = some (.node [d, e])) :
    ∃ a b c : Fin n, a < b ∧ b < c ∧
      b.1 = a.1 + d.size ∧ c.1 = b.1 + e.size ∧
      contourBlackCorner T a = v ∧ contourBlackCorner T b = v ∧ contourBlackCorner T c = v := by
  obtain ⟨A, B, _, _, hC, _, _, _, _, _⟩ := AuxContour.contour_split T.1 v _ hs
  let D := d.vertexContour.map fun u => v ++ 0 :: u
  let E := e.vertexContour.map fun u => v ++ 1 :: u
  have hC' : T.1.vertexContour = A ++ v :: (D ++ v :: (E ++ v :: B)) := by
    rw [hC, PlaneTree.vertexContour_node]
    simp [D, E, List.mapIdx_cons, Function.comp_def, List.append_assoc]
  have hA : 0 < A.length := by
    cases A with
    | nil =>
      have hh := PlaneTree.head?_vertexContour T.1
      rw [hC'] at hh
      simp at hh
      exact (hv0 hh).elim
    | cons => simp
  have hA₁ : T.1.vertexContour[A.length]? = some v := hC'.symm ▸ marked_visit A _ v
  let A₁ := A ++ v :: D
  let A₂ := A₁ ++ v :: E
  have hform₁ : T.1.vertexContour = A₁ ++ v :: (E ++ v :: B) := by
    simpa [A₁, List.append_assoc] using hC'
  have hform₂ : T.1.vertexContour = A₂ ++ v :: B := by
    simpa [A₂, List.append_assoc] using hform₁
  have hb₁ : A₁.length = A.length + 2 * d.size := by
    have := PlaneTree.size_pos d
    simp [A₁, D]
    omega
  have hb₂ : A₂.length = A₁.length + 2 * e.size := by
    have := PlaneTree.size_pos e
    simp [A₂, E]
    omega
  obtain ⟨a, ha, hva⟩ := contour_visit_corner T hA hv hA₁
  obtain ⟨b, hb, hvb⟩ := contour_visit_corner T (by omega) hv
    (hform₁.symm ▸ marked_visit A₁ _ v)
  obtain ⟨c, hc, hvc⟩ := contour_visit_corner T (by omega) hv
    (hform₂.symm ▸ marked_visit A₂ _ v)
  have := PlaneTree.size_pos d
  have := PlaneTree.size_pos e
  exact ⟨a, b, c, by omega, by omega, by omega, by omega, hva, hvb, hvc⟩

private theorem three_mem_eq {α : Type*} [DecidableEq α] {B : Finset α}
    (hB : B.card ≤ 3) {a b c : α} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    B = {a, b, c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · simpa [hab, hac, hbc] using hB

private theorem child_sizes_short {t : PlaneTree} {v : List ℕ} {d e : PlaneTree} {z : ℝ}
    (hv : v ∈ evenDepthAddresses t) (hs : t.fringe? v = some (.node [d, e]))
    (h : ¬ paperTwoLargeChildren z t) :
    ((d.size - 1 : ℕ) : ℝ) < z ∨ ((e.size - 1 : ℕ) : ℝ) < z := by
  by_contra! hh
  exact h ⟨v, hv, .node [d, e], hs, ⟨0, by simp⟩, ⟨1, by simp⟩,
    by simp [Fin.ext_iff], hh.1, hh.2⟩

private theorem short_time_gap {ε : ℝ} (hε : 0 < ε) {a b : unitInterval}
    (h : |(a : ℝ) - b| ≤ ε) :
    dist (boundaryPoint a) (boundaryPoint b) ≤ 7 * ε :=
  (AuxComplement.dist_boundaryPoint_le _ _).trans
    ((mul_le_mul_of_nonneg_left h (by positivity)).trans (by
      nlinarith [Real.pi_lt_d2, mul_pos hε (sub_pos.mpr Real.pi_lt_d2)]))

private theorem time_eq_of_label_gap {n : ℕ} {a b : Fin n} {d : PlaneTree} {ε : ℝ}
    (h : b.val = a.val + d.size) (hε : 1 ≤ ε / 2 * n)
    (hd : ((d.size - 1 : ℕ) : ℝ) < ε / 2 * n) :
    |(labelTime a : ℝ) - labelTime b| ≤ ε := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hval : (b.val : ℝ) = a.val + d.size := by exact_mod_cast h
  have hsize : 1 ≤ d.size := PlaneTree.size_pos _
  rw [Nat.cast_sub hsize, Nat.cast_one] at hd
  change |((a.val + 1 : ℕ) : ℝ) / n - ((b.val + 1 : ℕ) : ℝ) / n| ≤ ε
  push_cast
  rw [← sub_div, hval, show (a.val : ℝ) + 1 - (a.val + d.size + 1) =
    -(d.size : ℝ) by ring, abs_div, abs_neg, abs_of_nonneg hn.le,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact (div_le_iff₀ hn).mpr (by linarith)

private theorem close_pair_of_card_three {n K : ℕ} (hn : 1 ≤ n)
    (f : MinimalFactorization (finRotate n)) {ε : ℝ} (hε : 0 < ε)
    (hsmall : 1 ≤ ε / 2 * n)
    (hB2 : paperBlackDegreesAtMostTwo (paperPrefixTree K f))
    (hB3 : ¬ paperTwoLargeChildren (ε / 2 * n) (paperPrefixTree K f))
    (i : Fin n) (hi : 3 ≤ ((prefixPartition n K f).1.part i).card) :
    ∃ a ∈ (prefixPartition n K f).1.part i, ∃ b ∈ (prefixPartition n K f).1.part i,
      a ≠ b ∧ dist (boundaryPoint (labelTime a)) (boundaryPoint (labelTime b)) ≤ 7 * ε := by
  let P := prefixPartition n K f
  let T := blackCornerDualTreeEquiv n P
  let v := contourBlackCorner T i
  have hv := corner_even T i
  have hcard : (P.1.part i).card ≤ 3 := block_card_le_three hn f hB2 i
  change 3 ≤ (P.1.part i).card at hi
  have hv0 : v ≠ [] := by
    intro he
    have hlast := last_corner_eq_root hn T
    have hpart := part_eq_of_mem_part ((corner_part_iff P i _).mpr (he.trans hlast.symm))
    have hroot := blackCornerDualTreeEquiv_rootDegree hn P
    rw [hpart] at hroot
    change T.1.rootDegree = (P.1.part i).card at hroot
    have hd := child_degree_of_fringe hv (show T.1.fringe? v = some T.1 by rw [he]; rfl)
    have h2 : childDegreeAt T.1 v ≤ 2 := hB2 v hv
    have heq : childDegreeAt T.1 v = (P.1.part i).card := hd.trans hroot
    exact (by omega : ¬ (P.1.part i).card ≤ 2) (heq ▸ h2)
  obtain ⟨s, hs, hsize⟩ := (blackCornerDualTreeEquiv_degrees P).1 i hv0
  have hdeg : s.rootDegree = 2 := by omega
  obtain ⟨d, e, rfl⟩ : ∃ d e, s = .node [d, e] := by
    cases s with
    | node l =>
      rw [PlaneTree.rootDegree_node] at hdeg
      obtain ⟨d, e, rfl⟩ := List.length_eq_two.mp hdeg
      exact ⟨d, e, rfl⟩
  have hshort := child_sizes_short hv hs hB3
  obtain ⟨a, b, c, hab, hbc, hd, he, hva, hvb, hvc⟩ :=
    two_child_corners T hv0 (of_decide_eq_true (List.mem_filter.mp hv).2) hs
  have hm {j : Fin n} (hj : contourBlackCorner T j = v) : j ∈ P.1.part i :=
    (corner_part_iff P i j).mpr hj.symm
  rcases hshort with h | h
  · exact ⟨a, hm hva, b, hm hvb, hab.ne, short_time_gap hε (time_eq_of_label_gap hd hsmall h)⟩
  · exact ⟨b, hm hvb, c, hm hvc, hbc.ne, short_time_gap hε (time_eq_of_label_gap he hsmall h)⟩

private theorem same_block_chord_subset {n : ℕ} (P : NonCrossingPartition n)
    {a b : Fin n} (hab : a ≠ b) (hb : b ∈ P.1.part a) (hc : (P.1.part a).card ≤ 3) :
    chord (labelTime a) (labelTime b) ⊆ paperChordUnion (dottedChordRelation P) := by
  classical
  have main (a b : Fin n) (hab : a < b) (hb : b ∈ P.1.part a)
      (hc : (P.1.part a).card ≤ 3) :
      chord (labelTime a) (labelTime b) ⊆ paperChordUnion (dottedChordRelation P) := by
    have ha := P.1.mem_part (Finset.mem_univ a)
    have hcard : 2 ≤ (P.1.part a).card := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ P.1.part a := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact ha
        · exact hb
      simpa [hab.ne] using Finset.card_le_card hsub
    by_cases hmid : ∃ c ∈ P.1.part a, a < c ∧ c < b
    · obtain ⟨c, hcm, hac, hcb⟩ := hmid
      have hB := three_mem_eq hc ha hb hcm hab.ne hac.ne hcb.ne'
      have hpart := part_eq_of_mem_part hb
      have hsucc : cyclicSuccessor (P.1.part b) b = a := by
        have hno : ¬ ((P.1.part b).filter (b < ·)).Nonempty := by
          rintro ⟨j, hj⟩
          rw [hpart, hB] at hj
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with ⟨rfl | rfl | rfl, hj⟩
          · exact hab.not_gt hj
          · exact lt_irrefl _ hj
          · exact hcb.not_gt hj
        rw [cyclicSuccessor_of_not_exists_gt ⟨b, P.1.mem_part (Finset.mem_univ b)⟩ hno]
        apply le_antisymm
        · exact Finset.min'_le _ _ (hpart ▸ ha)
        · apply Finset.le_min'
          intro j hj
          rw [hpart, hB] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · rfl
          · exact hab.le
          · exact hac.le
      intro x hx
      refine mem_iUnion.mpr ⟨(labelTime b, labelTime a), mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · exact ⟨b, hpart ▸ hcard, by rw [hsucc]⟩
      · exact AuxComplement.chord_comm _ _ ▸ hx
    · have hne : ((P.1.part a).filter (a < ·)).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩⟩
      have hsucc : cyclicSuccessor (P.1.part a) a = b := by
        rw [cyclicSuccessor_of_exists_gt hne]
        apply le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hb, hab⟩))
        apply Finset.le_min'
        intro j hj
        exact le_of_not_gt fun h => hmid ⟨j, (Finset.mem_filter.mp hj).1,
          (Finset.mem_filter.mp hj).2, h⟩
      intro x hx
      exact mem_iUnion.mpr ⟨(labelTime a, labelTime b), mem_iUnion.mpr
        ⟨⟨a, hcard, by rw [hsucc]⟩, hx⟩⟩
  rcases hab.lt_or_gt with h | h
  · exact main a b h hb hc
  · have hpart := part_eq_of_mem_part hb
    rw [AuxComplement.chord_comm]
    exact main b a h (hpart ▸ P.1.mem_part (Finset.mem_univ a)) (hpart ▸ hc)

private theorem finiteChordCompact_coe {R : Set (unitInterval × unitInterval)}
    (hf : R.Finite) (hR : R.Nonempty) :
    (finiteChordCompact R hf : Set ClosedDisk) = paperChordUnion R := by
  simp only [finiteChordCompact, hR, dite_eq_left]
  rfl

private theorem move_chord_endpoint {s a b : unitInterval} {x : ClosedDisk} (hx : x ∈ chord s a) :
    ∃ y ∈ chord s b, dist x y ≤ dist (boundaryPoint a) (boundaryPoint b) := by
  obtain ⟨u, v, hu, hv, huv, hx⟩ := hx
  let z : ℂ := u • (boundaryPoint s : ℂ) + v • (boundaryPoint b : ℂ)
  have hz : z ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint b : ℂ) :=
    ⟨u, v, hu, hv, huv, rfl⟩
  refine ⟨⟨z, (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint s).2
    (boundaryPoint b).2 hz⟩, hz, ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← hx]
  have hsub : u • (boundaryPoint s : ℂ) + v • (boundaryPoint a : ℂ) - z =
      v • ((boundaryPoint a : ℂ) - boundaryPoint b) := by
    simp only [z, smul_sub]
    abel
  rw [hsub, norm_smul, Real.norm_of_nonneg hv]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private theorem chord_in_forest {n K : ℕ} (f : MinimalFactorization (finRotate n))
    {a b : Fin n} (hab : a ≠ b) (hs : Equiv.swap a b ∈ f.1.1.take K) :
    chord (labelTime a) (labelTime b) ⊆ paperChordUnion (factorizationChordRelation n K f) :=
  fun _ hx => mem_iUnion.mpr ⟨(labelTime a, labelTime b), mem_iUnion.mpr
    ⟨⟨a, b, hab, hs, rfl⟩, hx⟩⟩

private theorem close_to_prefix_forest {n K : ℕ} (hK : K < n)
    (f : MinimalFactorization (finRotate n)) {r : ℝ} (hr : 0 ≤ r)
    {a b : Fin n} (hab : a ≠ b) (hb : b ∈ (prefixPartition n K f).1.part a)
    (hcard : ((prefixPartition n K f).1.part a).card ≤ 3)
    (hclose : 3 ≤ ((prefixPartition n K f).1.part a).card →
      ∃ u ∈ (prefixPartition n K f).1.part a, ∃ v ∈ (prefixPartition n K f).1.part a,
      u ≠ v ∧ dist (boundaryPoint (labelTime u)) (boundaryPoint (labelTime v)) ≤ r)
    {x : ClosedDisk} (hx : x ∈ chord (labelTime a) (labelTime b)) :
    ∃ y ∈ paperChordUnion (factorizationChordRelation n K f), dist x y ≤ r := by
  classical
  let P := prefixPartition n K f
  let B := P.1.part a
  have ha : a ∈ B := P.1.mem_part (Finset.mem_univ a)
  by_cases hs : Equiv.swap a b ∈ f.1.1.take K
  · exact ⟨x, chord_in_forest f hab hs hx, by simpa using hr⟩
  have htwo : 2 ≤ B.card := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ B := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ha
      · exact hb
    simpa [hab] using Finset.card_le_card hsub
  obtain ⟨c, hac, hacs⟩ := exists_swap_of_two_le f htwo
  have hbc : b ≠ c := fun h => hs (h ▸ hacs)
  have hc : c ∈ B := prefix_swap_same_block hK f hac hacs
  have hB := three_mem_eq hcard ha hb hc hab hac hbc
  change 2 ≤ ((prefixPartition n K f).1.part a).card at htwo
  have hp := part_eq_of_mem_part hb
  obtain ⟨d, hbd, hbds⟩ := exists_swap_of_two_le f (hp ▸ htwo)
  have hd := prefix_swap_same_block hK f hbd hbds
  rw [hp, hB] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have hbcs : Equiv.swap b c ∈ f.1.1.take K := by
    rcases hd with rfl | rfl | rfl
    · rw [Equiv.swap_comm] at hbds
      exact (hs hbds).elim
    · exact (hbd rfl).elim
    · exact hbds
  have h3 : 3 ≤ ((prefixPartition n K f).1.part a).card := by rw [hB]; simp [hab, hac, hbc]
  obtain ⟨u, hu, v, hv, huv, hdist⟩ := hclose h3
  rw [hB] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have hnear :
      dist (boundaryPoint (labelTime a)) (boundaryPoint (labelTime b)) ≤ r ∨
      dist (boundaryPoint (labelTime a)) (boundaryPoint (labelTime c)) ≤ r ∨
      dist (boundaryPoint (labelTime b)) (boundaryPoint (labelTime c)) ≤ r := by
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact (huv rfl).elim
      | exact Or.inl hdist
      | exact Or.inl (by simpa only [dist_comm] using hdist)
      | exact Or.inr (Or.inl hdist)
      | exact Or.inr (Or.inl (by simpa only [dist_comm] using hdist))
      | exact Or.inr (Or.inr hdist)
      | exact Or.inr (Or.inr (by simpa only [dist_comm] using hdist))
  rcases hnear with h | h | h
  · obtain ⟨y, hy, hxy⟩ := move_chord_endpoint (b := labelTime a) hx
    have hy' : y = boundaryPoint (labelTime a) := by
      apply Subtype.ext
      simpa [chord, segment_same] using hy
    refine ⟨y, chord_in_forest f hac hacs ?_, hxy.trans (by simpa only [dist_comm] using h)⟩
    rw [hy']
    exact left_mem_segment ℝ _ _
  · obtain ⟨y, hy, hxy⟩ := move_chord_endpoint (b := labelTime c)
      (AuxComplement.chord_comm _ _ ▸ hx)
    exact ⟨y, chord_in_forest f hbc hbcs hy, hxy.trans h⟩
  · obtain ⟨y, hy, hxy⟩ := move_chord_endpoint (b := labelTime c) hx
    exact ⟨y, chord_in_forest f hac hacs hy, hxy.trans h⟩

/-- Lemma 4.6. Under the degree and descendant bounds, the prefix forest is within
`7 * ε` of the dotted partition in Hausdorff distance. -/
theorem lemma4_6 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    (hB2 : ∀ᶠ n in atTop, paperBlackDegreesAtMostTwo (paperPrefixTree (K n) (f n)))
    (hB3 : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ¬ paperTwoLargeChildren (ε * n) (paperPrefixTree (K n) (f n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      dist (forestCompact n (K n) (f n)) (partitionCompact (prefixPartition n (K n) (f n))) ≤
        7 * ε := by
  have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ε / 2 * n :=
    (Tendsto.const_mul_atTop (half_pos hε) tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop 2, hB2, hB3 (ε / 2) (half_pos hε), hev] with n hn h₂ h₃ hεn
  have hkn := hK n hn
  have hlt : K n < n := by omega
  let P := prefixPartition n (K n) (f n)
  have hcard (i : Fin n) : (P.1.part i).card ≤ 3 := block_card_le_three (by omega) (f n) h₂ i
  have hF : (factorizationChordRelation n (K n) (f n)).Nonempty := by
    have hpos : 0 < ((f n).1.1.take (K n)).length := by rw [prefix_swap_length hlt]; omega
    let τ := ((f n).1.1.take (K n))[0]
    have hτ : τ ∈ (f n).1.1.take (K n) := List.getElem_mem hpos
    obtain ⟨a, b, hab, he⟩ := (f n).2.1 τ (List.mem_of_mem_take hτ)
    exact ⟨(labelTime a, labelTime b), a, b, hab, he ▸ hτ, rfl⟩
  have hsub : paperChordUnion (factorizationChordRelation n (K n) (f n)) ⊆
      paperChordUnion (dottedChordRelation P) := by
    intro x hx
    obtain ⟨_, hx⟩ := mem_iUnion.mp hx
    obtain ⟨⟨a, b, hab, hs, rfl⟩, hx⟩ := mem_iUnion.mp hx
    exact same_block_chord_subset P hab (prefix_swap_same_block hlt (f n) hab hs) (hcard a) hx
  have hP : (dottedChordRelation P).Nonempty := by
    obtain ⟨⟨s, t⟩, hp⟩ := hF
    obtain ⟨x, hx⟩ := nonempty_chord s t
    obtain ⟨q, hq⟩ := mem_iUnion.mp
      (hsub (mem_iUnion.mpr ⟨(s, t), mem_iUnion.mpr ⟨hp, hx⟩⟩))
    exact ⟨q, (mem_iUnion.mp hq).choose⟩
  rw [NonemptyCompacts.dist_eq]
  unfold forestCompact partitionCompact
  rw [finiteChordCompact_coe _ hF, finiteChordCompact_coe _ hP]
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    exact ⟨x, hsub hx, by simp [hε.le]⟩
  · intro x hx
    obtain ⟨_, hx⟩ := mem_iUnion.mp hx
    obtain ⟨⟨a, ha, rfl⟩, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hb, hcases⟩ := dotted_cases P a ha
    have hab := hcases.elim (fun h => h.1.ne) (fun h => h.1.ne')
    exact close_to_prefix_forest hlt (f n) (by positivity) hab hb (hcard a)
      (close_pair_of_card_three (by omega) (f n) hε hεn h₂ h₃ a) hx

/-! ## Completed minima and discrete first returns -/

private theorem tendsto_paperLeftLim (Z : D 1 ℝ) {r : unitInterval} (hr : 0 < r) :
    Tendsto Z (𝓝[<] r) (𝓝 (paperLeftLim Z r)) := by
  simpa only [paperLeftLim, ite_eq_right hr.ne'] using (isCadlag Z).tendsto_nhdsLT_leftLim r

private theorem paperLeftLim_le_value {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    {r : unitInterval} (hr : 0 < r) (hr' : r < 1) : paperLeftLim Z r ≤ Z r :=
  sub_nonneg.mp (hZ.2 r hr hr').2

private theorem windowInf_eq_of_left {Z : D 1 ℝ} {a b : ℝ} {r : unitInterval}
    (hr : 0 < r) (har : a < r) (hrb : (r : ℝ) ≤ b)
    (hlow : ∀ u : unitInterval, a ≤ u → (u : ℝ) ≤ b → paperLeftLim Z r ≤ Z u) :
    unitWindowInf Z a b = paperLeftLim Z r := by
  let A := Z '' {u : unitInterval | (u : ℝ) ∈ Icc a b}
  have hA : A.Nonempty := ⟨Z r, r, ⟨har.le, hrb⟩, rfl⟩
  have hl : ∀ z ∈ A, paperLeftLim Z r ≤ z := by
    rintro z ⟨v, hv, rfl⟩
    exact hlow v hv.1 hv.2
  have hb : BddBelow A := ⟨_, hl⟩
  refine le_antisymm ?_ (le_csInf hA hl)
  let _ : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
  have hev : ∀ᶠ u : unitInterval in 𝓝[<] r, a < (u : ℝ) :=
    (continuous_subtype_val.continuousAt.eventually (eventually_gt_nhds har)).filter_mono
      nhdsWithin_le_nhds
  apply ge_of_tendsto (tendsto_paperLeftLim Z hr)
  filter_upwards [hev, self_mem_nhdsWithin] with u hu hur
  exact csInf_le hb ⟨u, ⟨hu.le, (show (u : ℝ) < r from hur).le.trans hrb⟩, rfl⟩

private theorem local_completed_minimum {Z : D 1 ℝ} {s r b : unitInterval}
    (hs : s < r) (hb : r < b)
    (hlow : ∀ u ∈ Ioo s b, paperLeftLim Z r ≤ Z u) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ (r : ℝ) ∧ ε ≤ 1 - (r : ℝ) ∧
      paperLeftLim Z r = unitWindowInf Z (r - ε) (r + ε) := by
  have hs' : (s : ℝ) < r := hs
  have hb' : (r : ℝ) < b := hb
  let ε := min ((r : ℝ) - s) ((b : ℝ) - r) / 2
  have hε : 0 < ε := by
    apply half_pos
    exact lt_min (sub_pos.mpr hs) (sub_pos.mpr hb)
  have he₁ : (s : ℝ) < r - ε := by
    dsimp [ε]
    linarith [min_le_left ((r : ℝ) - s) ((b : ℝ) - r)]
  have he₂ : (r : ℝ) + ε < b := by
    dsimp [ε]
    linarith [min_le_right ((r : ℝ) - s) ((b : ℝ) - r)]
  refine ⟨ε, hε, by linarith [s.2.1], by linarith [b.2.2], ?_⟩
  symm
  apply windowInf_eq_of_left (bot_le.trans_lt hs) (by linarith) (by linarith)
  intro u hu hu'
  exact hlow u ⟨he₁.trans_le hu, hu'.trans_lt he₂⟩

private theorem no_second_completed_minimum {Z : D 1 ℝ}
    (hH1 : H1' Z) (hH3 : H3 Z)
    {s r b : unitInterval} (hs : 0 < s) (hsr : s < r) (hrb : r < b)
    (hr : paperLeftLim Z r = paperLeftLim Z s)
    (hlow : ∀ u ∈ Ico s b, paperLeftLim Z s ≤ Z u) : False := by
  let L := paperLeftLim Z s
  let A := {u : unitInterval | u ≤ r ∧ Z u < L}
  have hA : ∀ u ∈ A, u < s := by
    intro u hu
    exact lt_of_not_ge fun h => hu.2.not_ge (hlow u ⟨h, hu.1.trans_lt hrb⟩)
  have hsup : sSup A ≤ s := sSup_le fun u hu => (hA u hu).le
  rcases hsup.lt_or_eq with hlt | he
  · obtain ⟨a, ha₁, ha₂⟩ := exists_between hlt
    obtain ⟨d, hd₁, hd₂⟩ := exists_between hrb
    have hwindow (u : unitInterval) (hau : (a : ℝ) ≤ u) (hud : (u : ℝ) ≤ d) : L ≤ Z u := by
      by_cases h : s ≤ u
      · exact hlow u ⟨h, hud.trans_lt hd₂⟩
      · exact le_of_not_gt fun hcontra =>
          (ha₁.trans_le hau).not_ge (le_sSup (show u ∈ A from
            ⟨(lt_of_not_ge h).le.trans hsr.le, hcontra⟩))
    have hmin : unitWindowInf Z a d = L :=
      windowInf_eq_of_left hs ha₂ (hsr.le.trans hd₁.le) hwindow
    have hls : min (paperLeftLim Z s) (Z s) = unitWindowInf Z a d := by
      rw [hmin, min_eq_left (hlow s ⟨le_rfl, hsr.trans hrb⟩)]
    have hlr : min (paperLeftLim Z r) (Z r) = unitWindowInf Z a d := by
      rw [hmin, hr, min_eq_left (hlow r ⟨hsr.le, hrb⟩)]
    exact hsr.ne (hH1 a d (ha₂.trans (hsr.trans hd₁)) ⟨ha₂, hsr.trans hd₁⟩ hls
      ⟨ha₂.trans hsr, hd₁⟩ hlr)
  · have hlocal := local_completed_minimum hsr hrb
      (fun u hu => hr.symm ▸ hlow u ⟨hu.1.le, hu.2⟩)
    have h := hH3 r (hs.trans hsr) (hrb.trans_le le_top) hlocal
    dsimp only at h
    rw [hr] at h
    change 0 < paperJump Z (sSup A) ∧ paperLeftLim Z (sSup A) < L ∧ L < Z (sSup A) at h
    rw [he] at h
    exact lt_irrefl _ h.2.1

private theorem cadlag_right {T : ℝ} {Z : D T ℝ} (t : Icc (0 : ℝ) T) :
    ContinuousWithinAt Z (Ici t) t := by
  rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton t, tendsto_sup]
  exact ⟨(isCadlag Z).isRightContinuous t,
    by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z t⟩

private def padTime (t : unitInterval) : Icc (0 : ℝ) 2 :=
  ⟨1 + (t : ℝ), by linarith [t.2.1], by linarith [t.2.2]⟩

private theorem padTime_continuous : Continuous padTime :=
  (continuous_const.add continuous_subtype_val).subtype_mk _

private theorem padded_value (Z : D 1 ℝ) (t : unitInterval) :
    paperZeroPad Z (padTime t) = Z t := by
  rw [paperZeroPad, zeroPad_apply_of_one_le _ (by have := t.2.1; change 1 ≤ 1 + (t : ℝ); linarith)]
  congr 1
  apply Subtype.ext
  change (Set.projIcc 0 1 zero_le_one (1 + (t : ℝ) - 1) : ℝ) = t
  rw [add_sub_cancel_left, Set.projIcc_of_mem zero_le_one t.2]

private theorem padded_leftLim (Z : D 1 ℝ) (t : unitInterval) :
    Function.leftLim (paperZeroPad Z) (padTime t) = paperLeftLim Z t := by
  let r := padTime t
  have hr : (0 : ℝ) < r := by change 0 < 1 + (t : ℝ); linarith [t.2.1]
  let _ : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨⟨0, by norm_num, by norm_num⟩, hr⟩
  apply leftLim_eq_of_tendsto
  by_cases ht : t = 0
  · have h : ∀ᶠ u in 𝓝[<] r, paperZeroPad Z u = 0 := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact zeroPad_apply_of_lt _ (by
        change (u : ℝ) < 1 + (t : ℝ) at hu
        simpa [ht] using hu)
    have he : (fun _ : Icc (0 : ℝ) 2 => (0 : ℝ)) =ᶠ[𝓝[<] r] paperZeroPad Z :=
      h.mono fun _ hu => hu.symm
    rw [paperLeftLim, ite_eq_left ht]
    exact tendsto_const_nhds.congr' he
  · have ht' : 0 < t := bot_lt_iff_ne_bot.mpr ht
    let drop : Icc (0 : ℝ) 2 → unitInterval :=
      fun u => Set.projIcc 0 1 zero_le_one ((u : ℝ) - 1)
    have hdrop : drop r = t := by
      change Set.projIcc 0 1 zero_le_one (1 + (t : ℝ) - 1) = t
      rw [add_sub_cancel_left, Set.projIcc_of_mem zero_le_one t.2]
    have hcont : Continuous drop :=
      continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)
    have hev : ∀ᶠ u : Icc (0 : ℝ) 2 in 𝓝[<] r, 1 < (u : ℝ) :=
      (continuous_subtype_val.continuousAt.eventually (eventually_gt_nhds
        (show (1 : ℝ) < r by change 1 < 1 + (t : ℝ); have htR : (0 : ℝ) < t := ht'; linarith))).filter_mono nhdsWithin_le_nhds
    have hg : Tendsto drop (𝓝[<] r) (𝓝[<] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hdrop ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hev, self_mem_nhdsWithin] with u hu hu'
      change (u : ℝ) < 1 + (t : ℝ) at hu'
      have hmem : (u : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [u.2.2]⟩
      change (Set.projIcc 0 1 zero_le_one ((u : ℝ) - 1) : ℝ) < t
      rw [Set.projIcc_of_mem zero_le_one hmem]
      linarith
    apply ((tendsto_paperLeftLim Z ht').comp hg).congr'
    filter_upwards [hev] with u hu
    exact (zeroPad_apply_of_one_le Z hu.le).symm

private theorem padded_alignment {w : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    (hw : Tendsto (fun n => paperZeroPad (w n)) atTop (𝓝 (paperZeroPad Z))) :
    ∃ σ : ℕ → TimeChange 2, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ u : Icc (0 : ℝ) 2,
      |(σ n u : ℝ) - u| < δ ∧ |paperZeroPad (w n) (σ n u) - paperZeroPad Z u| < δ := by
  obtain ⟨σ, ht, hv⟩ := tendsto_iff_exists_timeChange.mp hw
  refine ⟨σ, fun δ hδ => ?_⟩
  filter_upwards [ht.eventually (eventually_lt_nhds hδ), hv.eventually (eventually_lt_nhds hδ)]
    with n hn hm u
  have hbd : BddAbove (range fun u : Icc (0 : ℝ) 2 => |(σ n u : ℝ) - u|) :=
    ⟨2, by rintro x ⟨u, rfl⟩; exact TimeChange.abs_sub_le _ (by norm_num) _⟩
  have hbv : BddAbove (range fun u => dist (paperZeroPad (w n) (σ n u)) (paperZeroPad Z u)) := by
    simpa only [dist_comm] using bddAbove_range_dist (paperZeroPad Z) (paperZeroPad (w n)) (σ n)
  exact ⟨(le_ciSup hbd u).trans_lt hn,
    by rw [← Real.dist_eq]; exact (le_ciSup hbv u).trans_lt hm⟩

private theorem inverse_aligned_time {σ : ℕ → TimeChange 2}
    (hσ : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ u : Icc (0 : ℝ) 2, |(σ n u : ℝ) - u| < δ)
    {r : ℕ → Icc (0 : ℝ) 2} {t : Icc (0 : ℝ) 2} (hr : Tendsto r atTop (𝓝 t)) :
    Tendsto (fun n => (σ n).symm (r n)) atTop (𝓝 t) := by
  apply hr.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hσ δ hδ] with n hn
  specialize hn ((σ n).symm (r n))
  rw [OrderIso.apply_symm_apply] at hn
  change dist |(r n : ℝ) - ((σ n).symm (r n) : ℝ)| 0 < δ
  simpa only [Real.dist_eq, sub_zero, abs_abs] using hn

private theorem aligned_value_at {w : ℕ → D 1 ℝ} {Z : D 1 ℝ} {σ : ℕ → TimeChange 2}
    (hσ : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ u : Icc (0 : ℝ) 2,
      |paperZeroPad (w n) (σ n u) - paperZeroPad Z u| < δ)
    {r : ℕ → Icc (0 : ℝ) 2} {q : ℝ}
    (hr : Tendsto (fun n => paperZeroPad Z ((σ n).symm (r n))) atTop (𝓝 q)) :
    Tendsto (fun n => paperZeroPad (w n) (r n)) atTop (𝓝 q) := by
  apply hr.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hσ δ hδ] with n hn
  specialize hn ((σ n).symm (r n))
  rw [OrderIso.apply_symm_apply] at hn
  simpa only [Real.dist_eq, sub_zero, abs_abs, abs_sub_comm] using hn

private theorem aligned_subseq_value {w : ℕ → D 1 ℝ} {Z : D 1 ℝ} {σ : ℕ → TimeChange 2}
    (hσ : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ u : Icc (0 : ℝ) 2,
      |(σ n u : ℝ) - u| < δ ∧ |paperZeroPad (w n) (σ n u) - paperZeroPad Z u| < δ)
    {r : ℕ → unitInterval} {t : unitInterval} (hr : Tendsto r atTop (𝓝 t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : ℝ, (q = paperLeftLim Z t ∨ q = Z t) ∧
      Tendsto (fun n => w (φ n) (r (φ n))) atTop (𝓝 q) := by
  let R := fun n => padTime (r n)
  let u := fun n => (σ n).symm (R n)
  have he : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ u : Icc (0 : ℝ) 2,
      |paperZeroPad (w n) (σ n u) - paperZeroPad Z u| < δ :=
    fun δ hδ => (hσ δ hδ).mono fun _ hn u => (hn u).2
  have hu : Tendsto u atTop (𝓝 (padTime t)) :=
    inverse_aligned_time (fun δ hδ => (hσ δ hδ).mono fun _ hn u => (hn u).1)
      (padTime_continuous.continuousAt.tendsto.comp hr)
  by_cases h : ∃ᶠ n in atTop, u n < padTime t
  · obtain ⟨φ, hφ, hlt⟩ := extraction_of_frequently_atTop h
    refine ⟨φ, hφ, paperLeftLim Z t, Or.inl rfl, ?_⟩
    have hlim : Tendsto (fun n => u (φ n)) atTop (𝓝[<] (padTime t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.comp hφ.tendsto_atTop, Eventually.of_forall hlt⟩
    have hz := ((isCadlag (paperZeroPad Z)).tendsto_nhdsLT_leftLim (padTime t)).comp hlim
    rw [padded_leftLim] at hz
    have hres := aligned_value_at (σ := σ ∘ φ) (w := w ∘ φ)
      (fun δ hδ => hφ.tendsto_atTop.eventually (he δ hδ)) (r := R ∘ φ) hz
    simpa only [R, Function.comp_apply, padded_value] using hres
  · have hge : ∀ᶠ n in atTop, padTime t ≤ u n :=
      (not_frequently.mp h).mono fun _ hn => le_of_not_gt hn
    have hlim : Tendsto u atTop (𝓝[Ici (padTime t)] (padTime t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, hge⟩
    refine ⟨id, strictMono_id, Z t, Or.inr rfl, ?_⟩
    have hz := (cadlag_right (Z := paperZeroPad Z) (padTime t)).tendsto.comp hlim
    rw [padded_value] at hz
    simpa only [R, id_eq, padded_value] using aligned_value_at he hz

private theorem left_level_of_lower_on_open {Z : D 1 ℝ} {a r : unitInterval} {L : ℝ}
    (har : a < r) (h : ∀ u ∈ Ioo a r, L ≤ Z u) : L ≤ paperLeftLim Z r := by
  let _ := nhdsLT_neBot_of_exists_lt ⟨a, har⟩
  apply ge_of_tendsto (tendsto_paperLeftLim Z (bot_le.trans_lt har))
  filter_upwards [Ioo_mem_nhdsLT har] with u hu using h u hu

private theorem right_drop_of_H2 {Z : D 1 ℝ} (hH2 : H2 Z) {s t : unitInterval}
    (hst : s < t) (hj : paperLeftLim Z s < Z s) :
    ∃ r ∈ Ioo s t, Z r < Z s := by
  let ε := ((t : ℝ) - s) / 2
  have hst' : (s : ℝ) < t := hst
  have hε : 0 < ε := half_pos (sub_pos.mpr hst')
  have ht : (s : ℝ) + ε < t := by dsimp [ε]; linarith
  have h := hH2 s (hst.trans_le le_top) (sub_pos.mpr hj) ε hε (by linarith [t.2.2])
  by_contra! hnone
  apply h.not_ge
  change Z s ≤ sInf (Z '' {u : unitInterval | (u : ℝ) ∈ Icc (s : ℝ) (s + ε)})
  refine le_csInf ?_ ?_
  · exact ⟨Z s, s, ⟨le_rfl, by linarith⟩, rfl⟩
  · rintro y ⟨u, hu, rfl⟩
    have hsu : s ≤ u := hu.1
    rcases hsu.eq_or_lt with rfl | hsu
    · exact le_rfl
    · exact hnone u ⟨hsu, hu.2.trans_lt ht⟩

private def ReturnTimes (Z : D 1 ℝ) (s : unitInterval) : Set ℝ :=
  {x | ∃ u : unitInterval, s < u ∧ Z u ≤ paperLeftLim Z s ∧ x = (u : ℝ)}

private theorem first_return_iff_bounds {Z : D 1 ℝ} {s t : unitInterval} (hst : s < t) :
    paperCadlagRel Z s t ↔
      Z t ≤ paperLeftLim Z s ∧ ∀ r ∈ Ioo s t, paperLeftLim Z s < Z r := by
  have hR : BddBelow (ReturnTimes Z s) := by
    refine ⟨s, ?_⟩
    rintro x ⟨u, hu, _, rfl⟩
    exact hu.le
  constructor
  · intro h
    have ht : (t : ℝ) = sInf (ReturnTimes Z s) :=
      (h.resolve_left hst.ne).elim And.right fun h => (hst.not_gt h.1).elim
    have hne : (ReturnTimes Z s).Nonempty := by
      by_contra! hne
      rw [hne, Real.sInf_empty] at ht
      exact (show (0 : ℝ) < t from bot_le.trans_lt hst).ne' ht
    obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf hne hR
    choose v hsv hv huv using hmem
    have hlim : Tendsto v atTop (𝓝 t) := by
      apply tendsto_subtype_rng.mpr
      simpa only [← huv, ← ht] using hu
    have hge (n : ℕ) : t ≤ v n := by
      have h := csInf_le hR (show u n ∈ ReturnTimes Z s from ⟨v n, hsv n, hv n, huv n⟩)
      change (t : ℝ) ≤ v n
      simpa only [← ht, huv] using h
    have hlim' : Tendsto v atTop (𝓝[Ici t] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hge⟩
    refine ⟨le_of_tendsto ((cadlag_right t).tendsto.comp hlim') (Eventually.of_forall hv), ?_⟩
    intro r hr
    by_contra! h
    have hle := csInf_le hR (show (r : ℝ) ∈ ReturnTimes Z s from ⟨r, hr.1, h, rfl⟩)
    rw [← ht] at hle
    exact hr.2.not_ge hle
  · rintro ⟨ht, hin⟩
    have hmem : (t : ℝ) ∈ ReturnTimes Z s := ⟨t, hst, ht, rfl⟩
    apply Or.inr
    left
    refine ⟨hst, le_antisymm ?_ (csInf_le hR hmem)⟩
    apply le_csInf ⟨_, hmem⟩
    rintro x ⟨u, hu, hval, rfl⟩
    exact le_of_not_gt fun h => (hin u ⟨hu, h⟩).not_ge hval

private theorem completed_return_shape {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    (hH1 : H1' Z) (hH3 : H3 Z) {s t : unitInterval} (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (h : paperCadlagRel Z s t) :
    Z t = paperLeftLim Z s ∧
    (∀ r ∈ Ioo s t, paperLeftLim Z s < paperLeftLim Z r ∧ paperLeftLim Z s < Z r) ∧
    ∀ b : unitInterval, t < b → ∃ r ∈ Ioo t b, Z r < paperLeftLim Z s := by
  have hlow := (first_return_iff_bounds hst).mp h
  have hleft : paperLeftLim Z s ≤ paperLeftLim Z t :=
    left_level_of_lower_on_open hst fun r hr => (hlow.2 r hr).le
  have hright := paperLeftLim_le_value hZ (hs.trans hst) ht
  have htval := le_antisymm hlow.1 (hleft.trans hright)
  have htleft := le_antisymm (hright.trans hlow.1) hleft
  refine ⟨htval, ?_, ?_⟩
  · intro r hr
    refine ⟨lt_of_le_of_ne (left_level_of_lower_on_open hr.1 fun u hu =>
      (hlow.2 u ⟨hu.1, hu.2.trans hr.2⟩).le) ?_, hlow.2 r hr⟩
    intro he
    apply no_second_completed_minimum hH1 hH3 hs hr.1 hr.2 he.symm
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hsu
    · exact paperLeftLim_le_value hZ hs (hst.trans ht)
    · exact (hlow.2 u ⟨hsu, hu.2⟩).le
  · intro b hb
    by_contra! hnone
    apply no_second_completed_minimum hH1 hH3 hs hst hb htleft
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hsu
    · exact paperLeftLim_le_value hZ hs (hst.trans ht)
    · rcases lt_trichotomy u t with hut | rfl | htu
      · exact (hlow.2 u ⟨hsu, hut⟩).le
      · exact htval.ge
      · exact hnone u ⟨htu, hu.2⟩

private theorem first_return_of_completed_level {Z : D 1 ℝ}
    (hZ : CadlagStandingConditions Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    {s t : unitInterval} (hs : 0 < s) (hst : s < t) (ht : t < 1) {L : ℝ}
    (hl : L = paperLeftLim Z s ∨ L = Z s) (hr : L = paperLeftLim Z t ∨ L = Z t)
    (hwindow : ∀ r ∈ Ioo s t, L ≤ Z r) : paperCadlagRel Z s t := by
  have hslevel : L = paperLeftLim Z s := by
    rcases hl with h | h
    · exact h
    by_contra! hne
    have hlt : paperLeftLim Z s < Z s :=
      lt_of_le_of_ne (paperLeftLim_le_value hZ hs (hst.trans ht)) (fun he => hne (h.trans he.symm))
    obtain ⟨r, hr, hval⟩ := right_drop_of_H2 hH2 hst hlt
    exact hval.not_ge (h ▸ hwindow r hr)
  have hleft : L ≤ paperLeftLim Z t := left_level_of_lower_on_open hst hwindow
  have hright := paperLeftLim_le_value hZ (hs.trans hst) ht
  have htleft : paperLeftLim Z t = L := hr.elim Eq.symm fun h =>
    le_antisymm (hright.trans_eq h.symm) hleft
  have hsbound : L ≤ Z s := hslevel.trans_le (paperLeftLim_le_value hZ hs (hst.trans ht))
  have htval : Z t = L := by
    by_contra! hne
    have hlt : L < Z t := lt_of_le_of_ne (hleft.trans hright) hne.symm
    have hev := (cadlag_right (Z := Z) t).tendsto.eventually (eventually_gt_nhds hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    obtain ⟨b, hb, hb'⟩ := exists_between (lt_min (sub_pos.mpr (show (t : ℝ) < 1 from ht)) hδ)
    let u : unitInterval := ⟨(t : ℝ) + b, by linarith [t.2.1],
      by linarith [hb'.trans_le (min_le_left (1 - (t : ℝ)) δ)]⟩
    have htu : t < u := show (t : ℝ) < (t : ℝ) + b by linarith
    apply no_second_completed_minimum hH1 hH3 hs hst htu (htleft.trans hslevel)
    intro r h
    rw [← hslevel]
    rcases h.1.eq_or_lt with rfl | hsr
    · exact hsbound
    · by_cases hrt : r < t
      · exact hwindow r ⟨hsr, hrt⟩
      · apply le_of_lt (hball ⟨?_, le_of_not_gt hrt⟩)
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ r from le_of_not_gt hrt))]
        have hru : (r : ℝ) < (t : ℝ) + b := h.2
        linarith [hb'.trans_le (min_le_right (1 - (t : ℝ)) δ)]
  apply (first_return_iff_bounds hst).mpr
  refine ⟨(htval.trans hslevel).le, ?_⟩
  intro r hr
  rw [← hslevel]
  refine lt_of_le_of_ne (hwindow r hr) ?_
  intro he
  have hleft' := left_level_of_lower_on_open hr.1 fun u hu =>
    hwindow u ⟨hu.1, hu.2.trans hr.2⟩
  have hrleft : paperLeftLim Z r = L :=
    le_antisymm ((paperLeftLim_le_value hZ (hs.trans hr.1) (hr.2.trans ht)).trans_eq he.symm)
      hleft'
  apply no_second_completed_minimum hH1 hH3 hs hr.1 hr.2 (hrleft.trans hslevel)
  intro u hu
  rw [← hslevel]
  rcases hu.1.eq_or_lt with rfl | hsu
  · exact hsbound
  · exact hwindow u ⟨hsu, hu.2⟩

private theorem completed_level_of_aligned_window {w : ℕ → D 1 ℝ} {Z : D 1 ℝ}
    (hw : Tendsto (fun n => paperZeroPad (w n)) atTop (𝓝 (paperZeroPad Z)))
    {a b : ℕ → unitInterval} {s t : unitInterval}
    (ha : Tendsto a atTop (𝓝 s)) (hb : Tendsto b atTop (𝓝 t))
    (hdiff : Tendsto (fun n => w n (a n) - w n (b n)) atTop (𝓝 0))
    (hwin : ∀ᶠ n in atTop, ∀ u ∈ Icc (padTime (a n)) (padTime (b n)),
      w n (b n) ≤ paperZeroPad (w n) u) :
    ∃ L : ℝ, (L = paperLeftLim Z s ∨ L = Z s) ∧ (L = paperLeftLim Z t ∨ L = Z t) ∧
      ∀ r ∈ Ioo s t, L ≤ Z r := by
  obtain ⟨σ, hσ⟩ := padded_alignment hw
  obtain ⟨φ, hφ, L, hsL, hL⟩ := aligned_subseq_value hσ ha
  obtain ⟨ψ, hψ, M, htM, hM⟩ := aligned_subseq_value (σ := σ ∘ φ) (w := w ∘ φ)
    (fun δ hδ => hφ.tendsto_atTop.eventually (hσ δ hδ)) (hb.comp hφ.tendsto_atTop)
  let χ := φ ∘ ψ
  have hχ := (hφ.comp hψ).tendsto_atTop
  have hLM : L = M := by
    have hh := tendsto_nhds_unique ((hL.comp hψ.tendsto_atTop).sub hM) (hdiff.comp hχ)
    exact sub_eq_zero.mp hh
  refine ⟨M, hLM ▸ hsL, htM, fun r hr => ?_⟩
  have htime := fun δ hδ => (hσ δ hδ).mono fun _ hn u => (hn u).1
  have has := inverse_aligned_time htime (padTime_continuous.continuousAt.tendsto.comp ha)
  have hbs := inverse_aligned_time htime (padTime_continuous.continuousAt.tendsto.comp hb)
  have hst' : padTime s < padTime r := add_lt_add_right (show (s : ℝ) < r from hr.1) 1
  have htr' : padTime r < padTime t := add_lt_add_right (show (r : ℝ) < t from hr.2) 1
  have hh : ∀ᶠ n in atTop, w n (b n) ≤ paperZeroPad (w n) (σ n (padTime r)) := by
    filter_upwards [hwin, has.eventually (Iio_mem_nhds hst'), hbs.eventually (Ioi_mem_nhds htr')]
      with n h hn₁ hn₂
    exact h _ ⟨((σ n).symm_apply_le).mp hn₁.le, ((σ n).le_symm_apply).mp hn₂.le⟩
  have hv : Tendsto (fun n => paperZeroPad (w n) (σ n (padTime r))) atTop (𝓝 (Z r)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hσ δ hδ] with n hn
    simpa only [Real.dist_eq, padded_value] using (hn (padTime r)).2
  exact le_of_tendsto_of_tendsto hM (hv.comp hχ) (hχ.eventually hh)

open BGW.Laminations.SimplyGeneratedNoncrossingPartition
  (gridTime gridIndex_gridTime stepPath_gridTime le_gridIndex tree_length_pos
    prefix_ge_of_levelSuccessor exists_levelSuccessor_before)

private theorem successor_iff_least {tree : PlaneTree} {i j : ℕ}
    (hij : i < j) (hj : j ≤ (blackIncrements tree).length) :
    IsLevelSuccessor (blackIncrements tree) i j ↔
      IsLeast {k : ℕ | i < k ∧ k ≤ (blackIncrements tree).length ∧
        paperTreeB tree k = paperTreeB tree i - 1} j := by
  have hi := hij.le.trans hj
  constructor
  · intro ⟨_, he, hfirst⟩
    refine ⟨⟨hij, hj, ?_⟩, ?_⟩
    · simpa only [paperTreeB, ite_eq_left hj, ite_eq_left hi] using he
    · intro k hk
      obtain ⟨hik, hkn, he⟩ := hk
      apply le_of_not_gt
      intro hkj
      exact hfirst k hik.le hkj (by simpa only [paperTreeB, ite_eq_left hkn, ite_eq_left hi] using he)
  · intro ⟨hm, hmin⟩
    obtain ⟨_, _, he⟩ := hm
    refine ⟨hij.le, by simpa only [paperTreeB, ite_eq_left hj, ite_eq_left hi] using he, ?_⟩
    intro k hik hkj he'
    by_cases h : i = k
    · subst k
      omega
    · have hkn := hkj.le.trans hj
      exact hkj.not_ge (hmin (show k ∈ _ from ⟨lt_of_le_of_ne hik h, hkn,
        by simpa only [paperTreeB, ite_eq_left hkn, ite_eq_left hi] using he'⟩))

private theorem level_of_grid_successors {x : ℕ → List ℤ} {B : ℕ → ℝ} {Z : D 1 ℝ}
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hB' : Tendsto (fun n => 1 / B n) atTop (𝓝 0))
    (hwalk : Tendsto (fun n => paperZeroPad (stepPath (x n) (B n))) atTop (𝓝 (paperZeroPad Z)))
    (i j : ℕ → ℕ) {s t : unitInterval}
    (ha : Tendsto (fun n => (gridTime (x n) (min (i n) (x n).length) (min_le_right _ _))) atTop (𝓝 s))
    (hb : Tendsto (fun n => (gridTime (x n) (min (j n) (x n).length) (min_le_right _ _))) atTop (𝓝 t))
    (hsucc : ∀ᶠ n in atTop, i n < j n ∧ j n ≤ (x n).length ∧ IsLevelSuccessor (x n) (i n) (j n)) :
    ∃ L : ℝ, (L = paperLeftLim Z s ∨ L = Z s) ∧ (L = paperLeftLim Z t ∨ L = Z t) ∧
      ∀ r ∈ Ioo s t, L ≤ Z r := by
  apply completed_level_of_aligned_window hwalk ha hb
  · apply hB'.congr'
    filter_upwards [hsucc] with n hn
    obtain ⟨hij, hj, hsucc'⟩ := hn
    have hi := hij.le.trans hj
    rw [stepPath_gridTime _ _ (tree_length_pos (hx n)), stepPath_gridTime _ _ (tree_length_pos (hx n)),
      min_eq_left hi, min_eq_left hj, hsucc'.2.1, Int.cast_sub, Int.cast_one]
    ring
  · filter_upwards [hB, hsucc] with n hBn hn
    obtain ⟨hij, hj, hsucc'⟩ := hn
    have hi := hij.le.trans hj
    intro r hr
    let u : unitInterval := projIcc 0 1 zero_le_one ((r : ℝ) - 1)
    have hru : (u : ℝ) = (r : ℝ) - 1 := by
      have hlo : (padTime (gridTime (x n) (min (i n) (x n).length) (min_le_right _ _)) : ℝ) ≤ r :=
        hr.1
      change 1 + (gridTime (x n) (min (i n) (x n).length) (min_le_right _ _) : ℝ) ≤ (r : ℝ) at hlo
      have hpos := (gridTime (x n) (min (i n) (x n).length) (min_le_right _ _)).2.1
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [r.2.2]⟩)
    have hpad : padTime u = r := by apply Subtype.ext; change 1 + (u : ℝ) = r; rw [hru]; ring
    rw [← hpad, padded_value, stepPath_gridTime _ _ (tree_length_pos (hx n)), min_eq_left hj]
    change ((x n).take (j n)).sum / (B n : ℝ) ≤
      (((x n).take ⌊((x n).length : ℝ) * (u : ℝ)⌋₊).sum : ℝ) / B n
    apply (div_le_div_iff_of_pos_right hBn).mpr
    have hfloor (l r : unitInterval) (h : padTime l ≤ padTime r) :
        ⌊((x n).length : ℝ) * (l : ℝ)⌋₊ ≤ ⌊((x n).length : ℝ) * (r : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (le_of_add_le_add_left h) (Nat.cast_nonneg _))
    rw [← hpad] at hr
    have hl := hfloor _ _ hr.1
    have hu := hfloor _ _ hr.2
    rw [gridIndex_gridTime _ (tree_length_pos (hx n)), min_eq_left hi] at hl
    rw [gridIndex_gridTime _ (tree_length_pos (hx n)), min_eq_left hj] at hu
    exact_mod_cast prefix_ge_of_levelSuccessor (hx n).1 hj hsucc' hl hu

private theorem completed_value_lsc (Z : D 1 ℝ) :
    LowerSemicontinuous (fun t => min (Function.leftLim Z t) (Z t)) := by
  intro t c hc
  obtain ⟨b, hcb, hbt⟩ := exists_between hc
  have he : ∀ᶠ s in 𝓝 t, b < Z s := by
    rw [← nhdsLT_sup_nhdsGE t, eventually_sup]
    exact ⟨((isCadlag Z).tendsto_nhdsLT_leftLim t).eventually
        (eventually_gt_nhds (lt_min_iff.mp hbt).1),
      (cadlag_right t).eventually (eventually_gt_nhds (lt_min_iff.mp hbt).2)⟩
  filter_upwards [he, eventually_eventually_nhds.mpr he] with s hs hsn
  exact lt_min (hcb.trans_le (isClosed_Ici.mem_of_mapClusterPt
    ((mapClusterPt_leftLim Z s).mono nhdsWithin_le_nhds) (hsn.mono fun _ h => h.le))) (hcb.trans hs)

private theorem uniform_completed_gap {Z : D 1 ℝ} {a b : unitInterval} (hab : a ≤ b)
    {L : ℝ} (h : ∀ u ∈ Icc a b, L < min (Function.leftLim Z u) (Z u)) :
    ∃ η > 0, ∀ u ∈ Icc a b, L + η ≤ Z u := by
  have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨r, hr, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    hne isCompact_Icc ((completed_value_lsc Z).lowerSemicontinuousOn (Icc a b))
  refine ⟨min (Function.leftLim Z r) (Z r) - L, sub_pos.mpr (h r hr), fun u hu => ?_⟩
  rw [add_sub_cancel]
  exact (hmin hu).trans (min_le_right _ _)

private noncomputable def unpadTime (t : Icc (0 : ℝ) 2) : unitInterval :=
  projIcc 0 1 zero_le_one ((t : ℝ) - 1)

private theorem unpadTime_val {t : Icc (0 : ℝ) 2} (ht : 1 ≤ (t : ℝ)) :
    (unpadTime t : ℝ) = t - 1 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨sub_nonneg.mpr ht, by linarith [t.2.2]⟩)

private theorem padTime_unpadTime {t : Icc (0 : ℝ) 2} (ht : 1 ≤ (t : ℝ)) :
    padTime (unpadTime t) = t := by
  apply Subtype.ext
  change 1 + (unpadTime t : ℝ) = t
  rw [unpadTime_val ht]
  ring

private theorem padTime_strictMono : StrictMono padTime := fun _ _ h =>
  add_lt_add_right (show (_ : ℝ) < _ from h) 1

private noncomputable def alignedIndex (x : List ℤ) (σ : TimeChange 2) (u : unitInterval) : ℕ :=
  ⌊(x.length : ℝ) * (unpadTime (σ (padTime u)) : ℝ)⌋₊

private theorem alignedIndex_le (x : List ℤ) (σ : TimeChange 2) (u : unitInterval) :
    alignedIndex x σ u ≤ x.length := le_gridIndex _ _

private theorem alignedIndex_mono (x : List ℤ) (σ : TimeChange 2) :
    Monotone (alignedIndex x σ) := by
  intro u v huv
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (monotone_projIcc (h := zero_le_one)) ((sub_le_sub_iff_right _).mpr
    (σ.monotone (padTime_strictMono.monotone huv)))

private theorem alignedIndex_hits {x : List ℤ} (hx : 0 < x.length) {σ : TimeChange 2}
    {a b : unitInterval} (hab : a ≤ b) (ha : 1 ≤ (σ (padTime a) : ℝ))
    {k : ℕ} (hak : alignedIndex x σ a ≤ k) (hkb : k ≤ alignedIndex x σ b) :
    ∃ u ∈ Icc a b, alignedIndex x σ u = k := by
  let g := gridTime x k (hkb.trans (alignedIndex_le _ _ _))
  let v := max (σ (padTime a)) (padTime g)
  have hvb : v ≤ σ (padTime b) := by
    apply max_le (σ.monotone (padTime_strictMono.monotone hab))
    have hb : 1 ≤ (σ (padTime b) : ℝ) := ha.trans (σ.monotone (padTime_strictMono.monotone hab))
    rw [← padTime_unpadTime hb]
    apply padTime_strictMono.monotone
    change (k : ℝ) / x.length ≤ (unpadTime (σ (padTime b)) : ℝ)
    apply (div_le_iff₀ (Nat.cast_pos.mpr hx)).mpr
    have hh := Nat.floor_le (mul_nonneg (Nat.cast_nonneg x.length)
      (unpadTime (σ (padTime b))).2.1)
    exact (by exact_mod_cast hkb : (k : ℝ) ≤ (alignedIndex x σ b : ℝ)).trans (by
      simpa only [alignedIndex, mul_comm] using hh)
  have hva : σ (padTime a) ≤ v := le_max_left _ _
  have hv : 1 ≤ (v : ℝ) := ha.trans hva
  let u := unpadTime (σ.symm v)
  have hu : 1 ≤ (σ.symm v : ℝ) := by
    have h := σ.symm.monotone hva
    rw [OrderIso.symm_apply_apply] at h
    exact (le_add_of_nonneg_right a.2.1).trans h
  have hup : padTime u = σ.symm v := padTime_unpadTime hu
  refine ⟨u, ⟨padTime_strictMono.le_iff_le.mp (by rw [hup]; exact σ.le_symm_apply.mpr hva),
    padTime_strictMono.le_iff_le.mp (by rw [hup]; exact σ.symm_apply_le.mpr hvb)⟩, ?_⟩
  unfold alignedIndex
  rw [hup, OrderIso.apply_symm_apply]
  rcases le_total (padTime g) (σ (padTime a)) with h | h
  · rw [show v = σ (padTime a) from max_eq_left h]
    apply le_antisymm hak
    have hg : g ≤ unpadTime (σ (padTime a)) := padTime_strictMono.le_iff_le.mp
      (by rwa [padTime_unpadTime ha])
    have hh := Nat.floor_mono (mul_le_mul_of_nonneg_left (show (g : ℝ) ≤ _ from hg)
      (Nat.cast_nonneg x.length))
    rwa [gridIndex_gridTime x hx] at hh
  · rw [show v = padTime g from max_eq_right h]
    have hg : unpadTime (padTime g) = g := by
      apply Subtype.ext
      rw [unpadTime_val (le_add_of_nonneg_right g.2.1)]
      exact add_sub_cancel_left _ _
    rw [hg, gridIndex_gridTime x hx]

private theorem alignedIndex_dist {x : List ℤ} (hx : 0 < x.length) {σ : TimeChange 2}
    {u : unitInterval} (hu : 1 ≤ (σ (padTime u) : ℝ)) {δ : ℝ}
    (hσ : |(σ (padTime u) : ℝ) - (padTime u : ℝ)| < δ) :
    |(alignedIndex x σ u : ℝ) / x.length - u| < δ + 1 / x.length := by
  let z := unpadTime (σ (padTime u))
  have hz : |(z : ℝ) - u| < δ := by
    rw [show (z : ℝ) - u = (σ (padTime u) : ℝ) - (padTime u : ℝ) by
      rw [show (z : ℝ) = (σ (padTime u) : ℝ) - 1 from unpadTime_val hu]
      change _ = (σ (padTime u) : ℝ) - (1 + (u : ℝ))
      ring]
    exact hσ
  have hp : 0 < (x.length : ℝ) := Nat.cast_pos.mpr hx
  have h₁ : (alignedIndex x σ u : ℝ) / x.length ≤ z := (div_le_iff₀ hp).mpr
    (by simpa only [alignedIndex, mul_comm] using Nat.floor_le (mul_nonneg hp.le z.2.1))
  have h₂ : (z : ℝ) < (alignedIndex x σ u : ℝ) / x.length + 1 / x.length := by
    rw [← add_div, lt_div_iff₀ hp, mul_comm]
    exact Nat.lt_floor_add_one _
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩

private theorem alignedIndex_value {x : List ℤ} {B : ℝ} {σ : TimeChange 2}
    {u : unitInterval} (hu : 1 ≤ (σ (padTime u) : ℝ)) :
    paperZeroPad (stepPath x B) (σ (padTime u)) =
      (((x.take (alignedIndex x σ u)).sum : ℤ) : ℝ) / B := zeroPad_apply_of_one_le _ hu

private theorem approx_grid_successors {x : ℕ → List ℤ} {B : ℕ → ℝ} {Z : D 1 ℝ}
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hlen : Tendsto (fun n => (x n).length) atTop atTop)
    (hwalk : Tendsto (fun n => paperZeroPad (stepPath (x n) (B n))) atTop (𝓝 (paperZeroPad Z)))
    (hZ : CadlagStandingConditions Z) (hH1 : H1' Z) (hH3 : H3 Z)
    {s t : unitInterval} (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (hrel : paperCadlagRel Z s t) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i j : ℕ, i < j ∧ j ≤ (x n).length ∧ IsLevelSuccessor (x n) i j ∧
      |(i : ℝ) / (x n).length - s| < δ ∧ |(j : ℝ) / (x n).length - t| < δ := by
  obtain ⟨σ, hσ⟩ := padded_alignment hwalk
  let L := paperLeftLim Z s
  have hr := completed_return_shape hZ hH1 hH3 hs hst ht hrel
  have hst' : (s : ℝ) < t := hst
  obtain ⟨p₀, hp₁, hp₂⟩ := exists_between
    (lt_min hst' (by linarith : (s : ℝ) < s + δ / 2))
  let p : unitInterval := ⟨p₀, s.2.1.trans hp₁.le, (hp₂.trans_le (min_le_left _ _)).le.trans t.2.2⟩
  have hsp : s < p := hp₁
  have hpt : p < t := hp₂.trans_le (min_le_left _ _)
  have hpclose : (p : ℝ) < s + δ / 2 := hp₂.trans_le (min_le_right _ _)
  obtain ⟨b₀, hb₁, hb₂⟩ := exists_between
    (max_lt (show (p : ℝ) < t from hpt) (by linarith : (t : ℝ) - δ / 2 < t))
  let b : unitInterval := ⟨b₀, p.2.1.trans ((le_max_left _ _).trans hb₁.le), hb₂.le.trans t.2.2⟩
  have hpb : p < b := (le_max_left (p : ℝ) _).trans_lt hb₁
  have hbt : b < t := hb₂
  have hbclose : (t : ℝ) - δ / 2 < b := (le_max_right _ _).trans_lt hb₁
  let v₀ : unitInterval := ⟨min 1 ((t : ℝ) + δ / 2), le_min zero_le_one (by linarith [t.2.1]),
    min_le_left _ _⟩
  have htv₀ : t < v₀ :=
    lt_min (show (t : ℝ) < 1 from ht) (by linarith : (t : ℝ) < (t : ℝ) + δ / 2)
  obtain ⟨v, hv, hvl⟩ := hr.2.2 _ htv₀
  have hvclose : (v : ℝ) < t + δ / 2 :=
    (show (v : ℝ) < min 1 ((t : ℝ) + δ / 2) from hv.2).trans_le (min_le_right _ _)
  obtain ⟨g, hg, hgap⟩ := uniform_completed_gap hpb.le (Z := Z) (L := L) fun r hr' => by
    have rr := hr.2.1 r ⟨hsp.trans_le hr'.1, hr'.2.trans_lt hbt⟩
    rw [← show paperLeftLim Z r = Function.leftLim Z r from
      by simp [paperLeftLim, (hs.trans (hsp.trans_le hr'.1)).ne']]
    exact lt_min rr.1 rr.2
  let η := min g (L - Z v) / 4
  have hη : 0 < η := div_pos (lt_min hg (sub_pos.mpr hvl)) (by norm_num)
  have hηg : 4 * η ≤ g := by dsimp [η]; linarith [min_le_left g (L - Z v)]
  have hηv : 4 * η ≤ L - Z v := by dsimp [η]; linarith [min_le_right g (L - Z v)]
  have hnear := (tendsto_paperLeftLim Z hs).eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨ρ, hρ, hballs⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  obtain ⟨a₀, ha₁, ha₂⟩ := exists_between (max_lt
    (max_lt (show (0 : ℝ) < s from hs) (by linarith : (s : ℝ) - δ / 2 < s))
    (by linarith : (s : ℝ) - ρ < s))
  have ha0 : (0 : ℝ) < a₀ := (le_max_left 0 ((s : ℝ) - δ / 2)).trans_lt
    ((le_max_left _ _).trans_lt ha₁)
  let a : unitInterval := ⟨a₀, ha0.le, ha₂.le.trans s.2.2⟩
  have has : a < s := ha₂
  have haclose : (s : ℝ) - δ / 2 < a :=
    (le_max_right 0 ((s : ℝ) - δ / 2)).trans_lt ((le_max_left _ _).trans_lt ha₁)
  have hleft (r : unitInterval) (h : r ∈ Ico a s) : |Z r - L| < η := by
    apply hballs ⟨?_, h.2⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
      (show (r : ℝ) ≤ s from h.2.le))]
    have h₁ : (s : ℝ) - ρ < a := (le_max_right _ _).trans_lt ha₁
    have h₂ : (a : ℝ) ≤ r := h.1
    linarith
  let d := min η (min (δ / 4) ((a : ℝ) / 2))
  have hd : 0 < d := lt_min hη (lt_min (by positivity) (half_pos ha0))
  have hdη : d ≤ η := min_le_left _ _
  have hdδ : d ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hda : d ≤ (a : ℝ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlen' : Tendsto (fun n => 1 / ((x n).length : ℝ)) atTop (𝓝 0) := by
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hlen)
  filter_upwards [hσ d hd, hB, hlen'.eventually (eventually_lt_nhds (show 0 < δ / 4 by positivity))]
    with n hn hBn hinv
  let I := alignedIndex (x n) (σ n)
  let F : ℕ → ℝ := fun k => (((x n).take k).sum : ℝ) / B n
  have hpad (r : unitInterval) (har : a ≤ r) : 1 ≤ (σ n (padTime r) : ℝ) := by
    have h := (abs_lt.mp (hn (padTime r)).1).1
    change -d < (σ n (padTime r) : ℝ) - (1 + (r : ℝ)) at h
    have hle : (a : ℝ) ≤ r := har
    linarith
  have hvclose' (r : unitInterval) (har : a ≤ r) : |F (I r) - Z r| < d := by
    dsimp only [F, I]
    rw [← alignedIndex_value (hu := hpad r har), ← padded_value Z r]
    exact (hn (padTime r)).2
  have htime (r : unitInterval) (har : a ≤ r) :
      |(I r : ℝ) / (x n).length - r| < δ / 2 :=
    (alignedIndex_dist (tree_length_pos (hx n)) (hpad r har) (hn (padTime r)).1).trans
      (by linarith)
  have hab : a ≤ b := (has.trans (hsp.trans hpb)).le
  have hib : I a ≤ I b := alignedIndex_mono _ _ hab
  obtain ⟨i, hi, himin⟩ := Finset.exists_min_image (Finset.Icc (I a) (I b)) F
    ⟨I a, Finset.mem_Icc.mpr ⟨le_rfl, hib⟩⟩
  obtain ⟨q, hq, hqi⟩ := alignedIndex_hits (tree_length_pos (hx n)) hab (hpad a le_rfl)
    (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  change I q = i at hqi
  have hminl := himin (I a) (Finset.mem_Icc.mpr ⟨le_rfl, hib⟩)
  have hia : F i < L + 2 * η := by
    have h₁ := (abs_lt.mp (hvclose' a le_rfl)).2
    have h₂ := (abs_lt.mp (hleft a ⟨le_rfl, has⟩)).2
    linarith
  have hqp : q < p := by
    by_contra! h
    have hl := hgap q ⟨h, hq.2⟩
    have hvq := (abs_lt.mp (hvclose' q hq.1)).1
    rw [hqi] at hvq
    linarith
  have hilow : L - 2 * η < F i := by
    have hvq := (abs_lt.mp (hvclose' q hq.1)).1
    rw [hqi] at hvq
    by_cases h : q < s
    · have hqv := (abs_lt.mp (hleft q ⟨hq.1, h⟩)).1
      linarith
    · have hqv : L ≤ Z q := by
        rcases (le_of_not_gt h).eq_or_lt with rfl | hsq
        · exact paperLeftLim_le_value hZ hs (hst.trans ht)
        · exact (hr.2.1 q ⟨hsq, hq.2.trans_lt hbt⟩).2.le
      linarith
  have hiv : i ≤ I v := (Finset.mem_Icc.mp hi).2.trans
    (alignedIndex_mono _ _ (hbt.trans hv.1).le)
  have hdrop : F (I v) < F i := by
    have hl := (abs_lt.mp (hvclose' v (hab.trans (hbt.trans hv.1).le))).2
    linarith
  obtain ⟨j, hij, hjv, hj⟩ := exists_levelSuccessor_before (hx n).1 hiv
    (alignedIndex_le _ _ _) (by
      have h := (div_lt_div_iff_of_pos_right hBn).mp hdrop
      exact_mod_cast h)
  have hbj : I b < j := by
    by_contra! h
    have hjm := himin j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1.trans hij.le, h⟩)
    have hlt : F j < F i := by
      apply (div_lt_div_iff_of_pos_right hBn).mpr
      exact_mod_cast (show ((x n).take j).sum < ((x n).take i).sum by rw [hj.2.1]; omega)
    exact hlt.not_ge hjm
  refine ⟨i, j, hij, hjv.trans (alignedIndex_le _ _ _), hj, ?_, ?_⟩
  · have hqtime := abs_lt.mp (htime q hq.1)
    rw [hqi] at hqtime
    have hqa : (a : ℝ) ≤ q := hq.1
    have hq' : (q : ℝ) < p := hqp
    exact abs_lt.mpr ⟨by linarith [hqtime.1], by linarith [hqtime.2]⟩
  · have hbtime := (abs_lt.mp (htime b hab)).1
    have hvtime := (abs_lt.mp (htime v (hab.trans (hbt.trans hv.1).le))).2
    have h₁ : (I b : ℝ) / (x n).length ≤ (j : ℝ) / (x n).length :=
      div_le_div_of_nonneg_right (by exact_mod_cast hbj.le) (Nat.cast_nonneg _)
    have h₂ : (j : ℝ) / (x n).length ≤ (I v : ℝ) / (x n).length :=
      div_le_div_of_nonneg_right (by exact_mod_cast hjv) (Nat.cast_nonneg _)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem choose_grid_successors {x : ℕ → List ℤ} {s t : unitInterval}
    (hx : ∀ n, IsTreeExcursion (x n))
    (h : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∃ i j : ℕ,
      i < j ∧ j ≤ (x n).length ∧ IsLevelSuccessor (x n) i j ∧
        |(i : ℝ) / (x n).length - s| < δ ∧ |(j : ℝ) / (x n).length - t| < δ) :
    ∃ i j : ℕ → ℕ,
      Tendsto (fun n => (i n : ℝ) / (x n).length) atTop (𝓝 (s : ℝ)) ∧
      Tendsto (fun n => (j n : ℝ) / (x n).length) atTop (𝓝 (t : ℝ)) ∧
      ∀ n, i n < j n ∧ j n ≤ (x n).length ∧ IsLevelSuccessor (x n) (i n) (j n) := by
  classical
  let S (n : ℕ) := {p : ℕ × ℕ | p.1 < p.2 ∧ p.2 ≤ (x n).length ∧
    IsLevelSuccessor (x n) p.1 p.2}
  let E (n : ℕ) (p : ℕ × ℕ) := max |(p.1 : ℝ) / (x n).length - s|
    |(p.2 : ℝ) / (x n).length - t|
  have hmin (n : ℕ) : ∃ p ∈ S n, ∀ q ∈ S n, E n p ≤ E n q := by
    have hfin : (S n).Finite := ((finite_Iic (x n).length).prod (finite_Iic _)).subset
      fun _ hp => ⟨hp.1.le.trans hp.2.1, hp.2.1⟩
    have hne : (S n).Nonempty := by
      refine ⟨(0, (x n).length), tree_length_pos (hx n), le_rfl, Nat.zero_le _, ?_, ?_⟩
      · simpa using (hx n).2.1
      · intro j _ hj
        have hpre := (hx n).2.2 j hj
        simp
        omega
    exact (S n).exists_min_image (E n) hfin hne
  choose p hp hm using hmin
  have he (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, E n (p n) < δ := by
    filter_upwards [h δ hδ] with n hn
    obtain ⟨i, j, hij, hj, hsuc, hd₁, hd₂⟩ := hn
    exact (hm n (i, j) ⟨hij, hj, hsuc⟩).trans_lt (max_lt hd₁ hd₂)
  refine ⟨fun n => (p n).1, fun n => (p n).2, Metric.tendsto_nhds.mpr ?_,
    Metric.tendsto_nhds.mpr ?_, hp⟩
  · intro δ hδ
    exact (he δ hδ).mono fun n hn => by
      rw [Real.dist_eq]
      exact (le_max_left _ _).trans_lt hn
  · intro δ hδ
    exact (he δ hδ).mono fun n hn => by
      rw [Real.dist_eq]
      exact (le_max_right _ _).trans_lt hn

private theorem prefix_density_zero {K : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0) := by
  have ht := h.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact ht.congr fun n => by simp only [Function.comp_apply, div_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]

private theorem remaining_count_tendsto {K : ℕ → ℕ}
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (h : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => n - K n) atTop atTop := by
  have ht := tendsto_natCast_atTop_atTop.atTop_mul_pos (show (0 : ℝ) < 1 by norm_num)
    (by simpa only [sub_zero] using tendsto_const_nhds.sub h)
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop (m : ℝ)] with n hn hm
  have hk : K n ≤ n := (hK n hn).2.trans (Nat.sub_le _ _)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcalc : (n : ℝ) * (1 - (K n : ℝ) / n) = ((n - K n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, mul_sub, mul_one, mul_div_cancel₀ _ hn'.ne']
  rw [hcalc] at hm
  exact_mod_cast hm

private theorem prefix_word_length {n K : ℕ} (hn : 1 ≤ n) (hk : K < n)
    (f : MinimalFactorization (finRotate n)) :
    (blackIncrements (paperPrefixTree K f)).length = n - K :=
  length_blackIncrements_dualTree hn _ (blockCount_prefixPartition_of_lt hk f)

private theorem scale_inverse_zero (c : ℝ) :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) / c)) atTop (𝓝 0) := by
  rw [show (fun n : ℕ => 1 / ((n : ℝ) / c)) = fun n : ℕ => c / n by
    funext n
    rw [one_div_div]]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Lemma 4.7. Interior return pairs correspond to limits of discrete first level successors. -/
theorem lemma4_7 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    {c : ℝ} (hc : 0 < c)
    (hB0 : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (Z : D 1 ℝ) (hZ : CadlagStandingConditions Z)
    (hH0 : H0 Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    (hB1 : Tendsto (fun n => paperZeroPad (blackResidualPath (paperPrefixTree (K n) (f n))
      (n / c))) atTop (𝓝 (paperZeroPad Z)))
    (hB2 : ∀ᶠ n in atTop, paperBlackDegreesAtMostTwo (paperPrefixTree (K n) (f n)))
    (hB3 : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ¬ paperTwoLargeChildren (ε * n) (paperPrefixTree (K n) (f n)))
    {s t : unitInterval} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    paperCadlagRel Z s t ↔
      ∃ i j : ℕ → ℕ,
        Tendsto (fun n => (i n : ℝ) / ((n - K n : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)) ∧
        Tendsto (fun n => (j n : ℝ) / ((n - K n : ℕ) : ℝ)) atTop (𝓝 (t : ℝ)) ∧
        ∀ᶠ n in atTop,
          let tree := paperPrefixTree (K n) (f n)
          i n < j n ∧ j n ≤ n - K n ∧
          IsLeast {k : ℕ | i n < k ∧ k ≤ n - K n ∧
            paperTreeB tree k = paperTreeB tree (i n) - 1} (j n) := by
  have _ : H0 Z := hH0
  have _ := hB2
  have _ := hB3
  let x := fun n => blackIncrements (paperPrefixTree (K n) (f n))
  let B := fun n : ℕ => (n : ℝ) / c
  have hx (n : ℕ) : IsTreeExcursion (x n) :=
    AuxCoding.isTreeExcursion_blackIncrements_aux _
  have hevlen : ∀ᶠ n in atTop, (x n).length = n - K n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hk := (hK n hn).2
    exact prefix_word_length (by omega) (by omega) (f n)
  have hlen : Tendsto (fun n => (x n).length) atTop atTop :=
    (remaining_count_tendsto hK (prefix_density_zero hB0)).congr' (hevlen.mono fun _ h => h.symm)
  have hB : ∀ᶠ n in atTop, 0 < B n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_pos (by exact_mod_cast (show 0 < n by omega)) hc
  change Tendsto (fun n => paperZeroPad (stepPath (x n) (B n))) atTop (𝓝 (paperZeroPad Z)) at hB1
  constructor
  · intro h
    obtain ⟨i, j, hi, hj, hsuc⟩ := choose_grid_successors hx
      (approx_grid_successors hx hB hlen hB1 hZ hH1 hH3 hs hst ht h)
    refine ⟨i, j, hi.congr' (hevlen.mono fun n hn => by rw [hn]),
      hj.congr' (hevlen.mono fun n hn => by rw [hn]), ?_⟩
    filter_upwards [hevlen] with n hn
    have hsuc' := hsuc n
    rw [← hn]
    exact ⟨hsuc'.1, hsuc'.2.1, (successor_iff_least hsuc'.1 hsuc'.2.1).mp hsuc'.2.2⟩
  · rintro ⟨i, j, hi, hj, hsuc⟩
    have hevs : ∀ᶠ n in atTop, i n < j n ∧ j n ≤ (x n).length ∧
        IsLevelSuccessor (x n) (i n) (j n) := by
      filter_upwards [hevlen, hsuc] with n hn h
      rw [← hn] at h
      exact ⟨h.1, h.2.1, (successor_iff_least h.1 h.2.1).mpr h.2.2⟩
    have hi' : Tendsto (fun n => gridTime (x n) (min (i n) (x n).length) (min_le_right _ _))
        atTop (𝓝 s) := by
      apply tendsto_subtype_rng.mpr
      apply hi.congr'
      filter_upwards [hevs, hevlen] with n hn hlen'
      change (i n : ℝ) / ↑(n - K n) = ↑(min (i n) (x n).length) / ↑(x n).length
      rw [min_eq_left (hn.1.le.trans hn.2.1), hlen']
    have hj' : Tendsto (fun n => gridTime (x n) (min (j n) (x n).length) (min_le_right _ _))
        atTop (𝓝 t) := by
      apply tendsto_subtype_rng.mpr
      apply hj.congr'
      filter_upwards [hevs, hevlen] with n hn hlen'
      change (j n : ℝ) / ↑(n - K n) = ↑(min (j n) (x n).length) / ↑(x n).length
      rw [min_eq_left hn.2.1, hlen']
    obtain ⟨L, hl, hr, hw⟩ := level_of_grid_successors hx hB (scale_inverse_zero c)
      hB1 i j hi' hj' hevs
    exact first_return_of_completed_level hZ hH1 hH2 hH3 hs hst ht hl hr hw

/-! ## Convergence of the finite chord unions -/

private theorem nonnegative_cadlag {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    (u : unitInterval) : 0 ≤ Z u := by
  rcases eq_or_lt_of_le (bot_le : (0 : unitInterval) ≤ u) with h | hu
  · subst u
    let _ := nhdsGT_neBot_of_exists_gt (show ∃ r : unitInterval, 0 < r from ⟨1, zero_lt_one⟩)
    apply ge_of_tendsto ((isCadlag Z).isRightContinuous 0)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : unitInterval) < 1 from zero_lt_one)] with r hr
    exact (hZ.2 r hr.1 hr.2).1.le
  · rcases (show u ≤ 1 from le_top).lt_or_eq with hu' | rfl
    · exact (hZ.2 u hu hu').1.le
    · exact hZ.1.ge

private theorem left_limit_pos {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z) (hH3 : H3 Z)
    {u : unitInterval} (hu : 0 < u) (hu' : u < 1) : 0 < paperLeftLim Z u := by
  have hn := nonnegative_cadlag hZ
  have hleft := left_level_of_lower_on_open hu fun r _ => hn r
  apply lt_of_le_of_ne hleft
  intro he
  have hlocal := local_completed_minimum (s := 0) (b := 1) hu hu' fun r _ => he.symm.trans_le (hn r)
  have h := hH3 u hu hu' hlocal
  dsimp only at h
  rw [← he] at h
  have hnone : {v : unitInterval | v ≤ u ∧ Z v < 0} = ∅ := by
    ext v
    exact ⟨fun hv => (hv.2.not_ge (hn v)).elim, False.elim⟩
  rw [hnone, csSup_empty] at h
  have hh := h.2.1
  change paperLeftLim Z 0 < 0 at hh
  simp [paperLeftLim] at hh

private theorem stepPath_left_end_zero {x : List ℤ} (hx : IsTreeExcursion x) (B : ℝ) :
    paperLeftLim (stepPath x B) 1 = 0 := by
  have hpos := tree_length_pos hx
  have hidx : x.length - 1 < x.length := by omega
  have hlast := List.sum_take_succ x (x.length - 1) hidx
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x.length), List.take_length, hx.2.1] at hlast
  have hpre := hx.2.2 (x.length - 1) hidx
  have hstep := hx.1 _ (List.getElem_mem hidx)
  have he : (x.take (x.length - 1)).sum = 0 := by omega
  rw [paperLeftLim, ite_eq_right one_ne_zero,
    SimplyGeneratedNoncrossingPartition.leftLim_stepPath _ _ hpos zero_lt_one]
  change (((x.take (⌈(x.length : ℝ) * (1 : ℝ)⌉ - 1).toNat).sum : ℤ) : ℝ) / B = 0
  simp [he]

private theorem left_limit_end_zero {x : ℕ → List ℤ} {B : ℕ → ℝ} {Z : D 1 ℝ}
    (hx : ∀ n, IsTreeExcursion (x n))
    (hwalk : Tendsto (fun n => paperZeroPad (stepPath (x n) (B n))) atTop (𝓝 (paperZeroPad Z))) :
    paperLeftLim Z 1 = 0 := by
  obtain ⟨σ, hσ⟩ := padded_alignment hwalk
  let t := padTime 1
  have ht : (t : ℝ) = 2 := by norm_num [t, padTime]
  let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt
    ⟨padTime 0, padTime_strictMono zero_lt_one⟩
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨n, hn⟩ := (hσ δ hδ).exists
  have htop : σ n t = t := by
    have hh := TimeChange.apply_top (σ n) (show (0 : ℝ) ≤ 2 by norm_num)
    have hte : t = ⟨2, by norm_num, by norm_num⟩ := Subtype.ext ht
    exact hte.symm ▸ hh
  have hmap : Tendsto (σ n) (𝓝[<] t) (𝓝[<] t) := by
    have htend : Tendsto (σ n) (𝓝[<] t) (𝓝 (σ n t)) :=
      (σ n).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [htop] at htend
    refine tendsto_nhdsWithin_iff.mpr ⟨htend, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact htop ▸ (σ n).strictMono hr
  have hlim := ((isCadlag (paperZeroPad (stepPath (x n) (B n)))).tendsto_nhdsLT_leftLim t).comp hmap
  have hz := (isCadlag (paperZeroPad Z)).tendsto_nhdsLT_leftLim t
  have hbound := le_of_tendsto (hlim.sub hz).abs (Eventually.of_forall fun u => (hn u).2.le)
  dsimp only [t] at hbound
  rw [padded_leftLim, padded_leftLim, stepPath_left_end_zero (hx n), zero_sub, abs_neg] at hbound
  simpa only [zero_add] using hbound

private def CornerPair {n : ℕ} (T : {t : PlaneTree // t.size = n + 1}) (a b : Fin n) : Prop :=
  ∃ v ∈ evenDepthAddresses T.1, v ≠ [] ∧ ∃ s,
    T.1.fringe? v = some s ∧ 1 ≤ s.rootDegree ∧
    a.1 = firstBlackCornerIndex T.1 v ∧ b.1 = lastBlackCornerIndex T.1 v

private theorem corner_pair_of_fringe {n : ℕ} (P : NonCrossingPartition n)
    {v : List ℕ} (hv : v ∈ evenDepthAddresses (blackCornerDualTreeEquiv n P).1)
    (hv0 : v ≠ []) {s : PlaneTree}
    (hs : (blackCornerDualTreeEquiv n P).1.fringe? v = some s) (hdeg : 1 ≤ s.rootDegree) :
    ∃ a b : Fin n, CornerPair (blackCornerDualTreeEquiv n P) a b ∧
      a.1 = firstBlackCornerIndex (blackCornerDualTreeEquiv n P).1 v ∧
      b.1 = lastBlackCornerIndex (blackCornerDualTreeEquiv n P).1 v := by
  obtain ⟨i, j, hi, hj, _, _, _⟩ := chord_firstLast_subset_dottedCompacts P hv hv0 hs hdeg
  exact ⟨i, j, ⟨v, hv, hv0, s, hs, hdeg, hi, hj⟩, hi, hj⟩

private theorem corner_pair_in_dotted {n : ℕ} {P : NonCrossingPartition n} {a b : Fin n}
    (hp : CornerPair (blackCornerDualTreeEquiv n P) a b) :
    (labelTime b, labelTime a) ∈ dottedChordRelation P := by
  obtain ⟨v, hv, hv0, s, hs, hdeg, ha, hb⟩ := hp
  obtain ⟨a', b', ha', hb', hp'⟩ := AuxSubtree.lastFirst_mem_dottedRel P hv hv0 hs hdeg
  have he : a' = a := Fin.ext (ha'.trans ha.symm)
  subst a'
  have he' : b' = b := Fin.ext (hb'.trans
    ((congrArg (· + (s.size - 1)) ha).trans ((lastBlackCornerIndex_eq _ hv hv0 hs).symm.trans hb.symm)))
  subst b'
  exact hp'

private theorem prefix_white_count {n K : ℕ} (hn : 1 ≤ n) (hk : K < n)
    (f : MinimalFactorization (finRotate n)) : whiteVertexCount (paperPrefixTree K f) = K + 1 := by
  have h := blockCount_krewerasComplement hn (prefixPartition n K f)
  rw [blockCount_prefixPartition_of_lt hk f] at h
  exact (blackCornerDualTreeEquiv_counts hn (prefixPartition n K f)).2.trans (by omega)

private theorem corner_pair_bounds {n K : ℕ} (hn : 1 ≤ n) (hk : K < n)
    (f : MinimalFactorization (finRotate n)) {a b : Fin n}
    (hp : CornerPair (blackCornerDualTreeEquiv n (prefixPartition n K f)) a b) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ j ≤ (blackIncrements (paperPrefixTree K f)).length ∧
      IsLevelSuccessor (blackIncrements (paperPrefixTree K f)) i j ∧
      i ≤ a.1 + 1 ∧ a.1 + 1 ≤ i + K + 1 ∧
      j ≤ b.1 + 2 ∧ b.1 + 1 ≤ j + 2 * (K + 1) := by
  let T := paperPrefixTree K f
  let x := blackIncrements T
  obtain ⟨v, hv, hv0, s, hs, _, ha, hb⟩ := hp
  change v ∈ evenDepthAddresses T at hv
  change T.fringe? v = some s at hs
  change a.val = firstBlackCornerIndex T v at ha
  change b.val = lastBlackCornerIndex T v at hb
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
  have hi0 : 0 < i := by
    by_contra! h
    obtain rfl : i = 0 := by omega
    have hh (t : PlaneTree) : (evenDepthAddresses t)[0]? = some [] := by
      cases t with
      | node ts => simp [evenDepthAddresses]
    have h := hh T
    rw [List.getElem?_eq_getElem hi, hiv] at h
    exact hv0 (Option.some.inj h)
  have hlen : x.length = (evenDepthAddresses T).length := by simp [x, blackIncrements]
  have hi' : i < x.length := hlen ▸ hi
  have hxs := AuxCoding.isTreeExcursion_blackIncrements_aux T
  have hdrop : (x.take x.length).sum < (x.take i).sum := by
    rw [List.take_length, hxs.2.1]
    exact (by decide : (-1 : ℤ) < 0).trans_le (hxs.2.2 i hi')
  obtain ⟨j, hij, hj, hsucc⟩ := exists_levelSuccessor_before hxs.1 hi'.le le_rfl hdrop
  have hfr : T.fringe? (evenDepthAddresses T)[i] = some s := by rwa [hiv]
  have hji := (AuxSubtree.levelSuccessor_fringe T hi hfr hsucc).1
  have ha' := firstBlackCornerIndex_bounds T hi0 hi
  have hb' := lastBlackCornerIndex_bounds T hi0 hi hfr
  rw [hiv, ← ha] at ha'
  rw [hiv, ← hb] at hb'
  have hw : whiteVertexCount T = K + 1 := prefix_white_count hn hk f
  rw [hw] at ha' hb'
  exact ⟨i, j, hi0, hij, hj, hsucc, ha'.1, by omega, by omega, by omega⟩

private theorem corner_pair_of_successor {n K : ℕ} (f : MinimalFactorization (finRotate n))
    {i j : ℕ} (hi0 : 0 < i) (hij : i + 1 < j)
    (hi : i < (evenDepthAddresses (paperPrefixTree K f)).length)
    (h : IsLevelSuccessor (blackIncrements (paperPrefixTree K f)) i j) :
    ∃ a b : Fin n, CornerPair (blackCornerDualTreeEquiv n (prefixPartition n K f)) a b ∧
      a.1 = firstBlackCornerIndex (paperPrefixTree K f) (evenDepthAddresses (paperPrefixTree K f))[i] ∧
      ∃ s : PlaneTree, (paperPrefixTree K f).fringe? (evenDepthAddresses (paperPrefixTree K f))[i] =
          some s ∧ j = i + blackVertexCount s ∧ b.1 = lastBlackCornerIndex (paperPrefixTree K f)
          (evenDepthAddresses (paperPrefixTree K f))[i] := by
  let T := paperPrefixTree K f
  obtain ⟨s, _, _, hs, _, _, _, _⟩ := AuxCorners.black_index_data T hi0 hi
  have hji := (AuxSubtree.levelSuccessor_fringe T hi hs h).1
  have hdeg : 1 ≤ s.rootDegree := by
    by_contra! hzero
    have hz : s.rootDegree = 0 := by omega
    cases s with
    | node ts =>
      rw [PlaneTree.rootDegree_node, List.length_eq_zero_iff] at hz
      subst ts
      have hb : blackVertexCount (.node []) = 1 := by simp [blackVertexCount, PlaneTree.vertices_node]
      omega
  have hv := List.getElem_mem hi
  have hv0 := AuxCorners.evenDepth_ne_nil T hi0 hi
  obtain ⟨a, b, hab, ha, hb⟩ := corner_pair_of_fringe (prefixPartition n K f) hv hv0 hs hdeg
  exact ⟨a, b, hab, ha, s, hs, hji, hb⟩

private theorem corner_versus_grid {n K i : ℕ} (hk : K < n) (hi : i ≤ n - K)
    (a : Fin n) (ha : i ≤ a.val + 2 * (K + 1)) (ha' : a.val + 1 ≤ i + 2 * (K + 1)) :
    |(labelTime a : ℝ) - (i : ℝ) / ((n - K : ℕ) : ℝ)| ≤ 3 * ((K : ℝ) + 1) / n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : 0 < ((n - K : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hk' : (K : ℝ) ≤ n := by exact_mod_cast hk.le
  have hi' : (i : ℝ) ≤ (n - K : ℕ) := by exact_mod_cast hi
  have hc : (i : ℝ) / ((n - K : ℕ) : ℝ) ≤ 1 := (div_le_one hN).mpr hi'
  have hdiff : (i : ℝ) / ((n - K : ℕ) : ℝ) - (i : ℝ) / n =
      ((i : ℝ) / ((n - K : ℕ) : ℝ)) * ((K : ℝ) / n) := by
    field_simp
    rw [Nat.cast_sub hk.le]
    ring
  have hpos : 0 ≤ (i : ℝ) / ((n - K : ℕ) : ℝ) * ((K : ℝ) / n) := by positivity
  have hcast : |((a.val + 1 : ℕ) : ℝ) - i| ≤ 2 * ((K : ℝ) + 1) := by
    have h₁ : (i : ℝ) ≤ a.val + 2 * ((K : ℝ) + 1) := by exact_mod_cast ha
    have h₂ : (a.val : ℝ) + 1 ≤ i + 2 * ((K : ℝ) + 1) := by exact_mod_cast ha'
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htime : |(labelTime a : ℝ) - (i : ℝ) / n| ≤ 2 * ((K : ℝ) + 1) / n := by
    change |((a.val + 1 : ℕ) : ℝ) / n - (i : ℝ) / n| ≤ _
    rw [← sub_div, abs_div, abs_of_nonneg hn.le]
    exact div_le_div_of_nonneg_right hcast hn.le
  calc
    _ ≤ |(labelTime a : ℝ) - (i : ℝ) / n| +
          |(i : ℝ) / ((n - K : ℕ) : ℝ) - (i : ℝ) / n| := by
      rw [← abs_sub_comm ((i : ℝ) / n) ((i : ℝ) / ((n - K : ℕ) : ℝ))]
      exact abs_sub_le _ _ _
    _ ≤ 2 * ((K : ℝ) + 1) / n + (K : ℝ) / n := by
      rw [hdiff, abs_of_nonneg hpos]
      exact add_le_add htime (mul_le_of_le_one_left (by positivity) hc)
    _ ≤ _ := by apply (le_div_iff₀ hn).mpr; field_simp; linarith

private theorem target_jump_has_return {Z : D 1 ℝ}
    (hZ : CadlagStandingConditions Z) (hH3 : H3 Z) (hEnd : paperLeftLim Z 1 = 0)
    {s : unitInterval} (hs : 0 < s) (hs' : s < 1) (hj : 0 < paperJump Z s) :
    ∃ t : unitInterval, s < t ∧ t < 1 ∧ paperCadlagRel Z s t := by
  let L := paperLeftLim Z s
  have hL : 0 < L := left_limit_pos hZ hH3 hs hs'
  have hl := (tendsto_paperLeftLim Z (show (0 : unitInterval) < 1 from zero_lt_one)).eventually
    (eventually_lt_nhds (hEnd.symm ▸ hL))
  let _ := nhdsLT_neBot_of_exists_lt ⟨s, hs'⟩
  obtain ⟨u, hlu, hu⟩ := (hl.and (show ∀ᶠ u in 𝓝[<] (1 : unitInterval), u ∈ Ioo s 1 from
    Ioo_mem_nhdsLT hs')).exists
  have hmem : (u : ℝ) ∈ ReturnTimes Z s := ⟨u, hu.1, hlu.le, rfl⟩
  have hbd : BddBelow (ReturnTimes Z s) := by
    refine ⟨s, ?_⟩
    rintro x ⟨v, hv, _, rfl⟩
    exact hv.le
  have htU := csInf_le hbd hmem
  have hj' : L < Z s := sub_pos.mp hj
  have hev := (cadlag_right (Z := Z) s).eventually (eventually_gt_nhds hj')
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hlow : (s : ℝ) + ρ ≤ sInf (ReturnTimes Z s) := by
    apply le_csInf ⟨(u : ℝ), hmem⟩
    rintro _ ⟨r, hr, hval, rfl⟩
    by_contra! h
    have hr' : r ∈ Metric.ball s ρ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ r from hr.le))]
      linarith
    exact (hball ⟨hr', hr.le⟩).not_ge hval
  let t : unitInterval := ⟨sInf (ReturnTimes Z s), by linarith [s.2.1], htU.trans hu.2.le⟩
  exact ⟨t, show (s : ℝ) < t by dsimp [t]; linarith, htU.trans_lt hu.2,
    Or.inr (Or.inl ⟨show (s : ℝ) < t by dsimp [t]; linarith, rfl⟩)⟩

private def CornerCoding {n : ℕ} (P : NonCrossingPartition n) :
    Set (unitInterval × unitInterval) :=
  {p | p.1 = p.2 ∨ p = (0, 1) ∨ ∃ a b : Fin n,
    CornerPair (blackCornerDualTreeEquiv n P) a b ∧ p = (labelTime a, labelTime b)}

private def TargetCoding (Z : D 1 ℝ) : Set (unitInterval × unitInterval) :=
  {p | p.1 = p.2 ∨ p = (0, 1) ∨ p.1 < p.2 ∧ paperCadlagRel Z p.1 p.2}

private theorem corner_pair_le {n : ℕ} {T : {t : PlaneTree // t.size = n + 1}} {a b : Fin n}
    (h : CornerPair T a b) : labelTime a ≤ labelTime b := by
  obtain ⟨v, hv, hv0, s, hs, _, ha, hb⟩ := h
  have he := lastBlackCornerIndex_eq T.1 hv hv0 hs
  have hle : a.val ≤ b.val := by omega
  change (((a.val + 1 : ℕ) : ℝ) / n) ≤ ((b.val + 1 : ℕ) : ℝ) / n
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hle) (Nat.cast_nonneg _)

private theorem corner_timing_error {K : ℕ → ℕ} (h : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => 3 * ((K n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := (h.add h₀).const_mul (3 : ℝ)
  rw [add_zero, mul_zero] at he
  exact he.congr fun n => by rw [← add_div, mul_div_assoc]

private theorem close_corner_pairs_of_successors {K : ℕ → ℕ}
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : ∀ n, MinimalFactorization (finRotate n))
    (hK0 : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0))
    {s t : unitInterval} (hs : 0 < s) (hst : s < t)
    {i j : ℕ → ℕ}
    (hi : Tendsto (fun n => (i n : ℝ) / ((n - K n : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)))
    (hj : Tendsto (fun n => (j n : ℝ) / ((n - K n : ℕ) : ℝ)) atTop (𝓝 (t : ℝ)))
    (hsucc : ∀ᶠ n in atTop, i n < j n ∧ j n ≤ n - K n ∧
      IsLeast {k : ℕ | i n < k ∧ k ≤ n - K n ∧
        paperTreeB (paperPrefixTree (K n) (f n)) k =
          paperTreeB (paperPrefixTree (K n) (f n)) (i n) - 1} (j n)) :
    ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∃ a b : Fin n,
      CornerPair (blackCornerDualTreeEquiv n (prefixPartition n (K n) (f n))) a b ∧
      dist (s, t) (labelTime a, labelTime b) < δ := by
  intro δ hδ
  have hinv : Tendsto (fun n => 1 / ((n - K n : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (remaining_count_tendsto hK hK0))
  have hi1 := hi.add hinv
  rw [add_zero] at hi1
  have he1 := hi1.eventually_lt hj hst
  have hep := hi.eventually (eventually_gt_nhds (show (0 : ℝ) < s from hs))
  have hm := (corner_timing_error hK0).eventually (eventually_lt_nhds (half_pos hδ))
  filter_upwards [eventually_ge_atTop 2, hsucc, he1, hep, hm,
    Metric.tendsto_nhds.mp hi (δ / 2) (half_pos hδ),
    Metric.tendsto_nhds.mp hj (δ / 2) (half_pos hδ)] with n hn h hc1 hp hδn hd₁ hd₂
  have hk := (hK n hn).2
  have hkn : K n < n := by omega
  have hN : 0 < ((n - K n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  let T := paperPrefixTree (K n) (f n)
  have hl := prefix_word_length (by omega) hkn (f n)
  have hi0 : 0 < i n := by
    by_contra! h
    obtain hh : i n = 0 := by omega
    simp [hh] at hp
  have hij : i n + 1 < j n := by
    rw [← add_div] at hc1
    have hh := (div_lt_div_iff_of_pos_right hN).mp hc1
    exact_mod_cast hh
  have hi' : i n < (evenDepthAddresses T).length := by
    have he : (blackIncrements (paperPrefixTree (K n) (f n))).length =
        (evenDepthAddresses T).length := by simp [T, blackIncrements]
    omega
  have hs' : IsLevelSuccessor (blackIncrements T) (i n) (j n) := by
    have hbnd : j n ≤ (blackIncrements T).length := by rw [hl]; exact h.2.1
    apply (successor_iff_least h.1 hbnd).mpr
    rw [hl]
    exact h.2.2
  obtain ⟨a, b, hab, ha, u, hu, hj', hb⟩ := corner_pair_of_successor (f n) hi0 hij hi' hs'
  have ha' := firstBlackCornerIndex_bounds T hi0 hi'
  have hb' := lastBlackCornerIndex_bounds T hi0 hi' hu
  rw [← ha] at ha'
  rw [← hb] at hb'
  have hw : whiteVertexCount T = K n + 1 := prefix_white_count (by omega) hkn (f n)
  rw [hw] at ha' hb'
  refine ⟨a, b, hab, ?_⟩
  have hga := corner_versus_grid hkn (h.1.le.trans h.2.1) a (by omega) (by omega)
  have hgb := corner_versus_grid hkn h.2.1 b (by omega) (by omega)
  rw [Prod.dist_eq]
  apply max_lt
  · change |(s : ℝ) - labelTime a| < δ
    have hh := abs_sub_le (s : ℝ) ((i n : ℝ) / ((n - K n : ℕ) : ℝ)) (labelTime a)
    rw [abs_sub_comm ((i n : ℝ) / ((n - K n : ℕ) : ℝ)) (labelTime a)] at hh
    rw [Real.dist_eq, abs_sub_comm] at hd₁
    linarith
  · change |(t : ℝ) - labelTime b| < δ
    have hh := abs_sub_le (t : ℝ) ((j n : ℝ) / ((n - K n : ℕ) : ℝ)) (labelTime b)
    rw [abs_sub_comm ((j n : ℝ) / ((n - K n : ℕ) : ℝ)) (labelTime b)] at hh
    rw [Real.dist_eq, abs_sub_comm] at hd₂
    linarith

private theorem ordered_return_of_completed_level {Z : D 1 ℝ}
    (hZ : CadlagStandingConditions Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    (hEnd : paperLeftLim Z 1 = 0)
    {s t : unitInterval} (hst : s < t) (hne : (s, t) ≠ (0, 1)) {L : ℝ}
    (hl : L = paperLeftLim Z s ∨ L = Z s) (hr : L = paperLeftLim Z t ∨ L = Z t)
    (hw : ∀ u ∈ Ioo s t, L ≤ Z u) : paperCadlagRel Z s t := by
  rcases (show t ≤ 1 from le_top).lt_or_eq with ht | rfl
  · rcases (show 0 ≤ s from bot_le).eq_or_lt with he | hs
    · subst s
      have hL : L = 0 := by
        rcases hl with h | h
        · simpa [paperLeftLim] using h
        by_contra! hh
        have hpos : paperLeftLim Z 0 < Z 0 := by
          rw [paperLeftLim, ite_eq_left rfl, ← h]
          exact lt_of_le_of_ne (h ▸ nonnegative_cadlag hZ 0) (Ne.symm hh)
        obtain ⟨u, hu, hv⟩ := right_drop_of_H2 hH2 hst hpos
        exact hv.not_ge (h ▸ hw u hu)
      exact (hr.elim
        (fun h => (left_limit_pos hZ hH3 hst ht).ne' (h.symm.trans hL))
        (fun h => (hZ.2 t hst ht).1.ne' (h.symm.trans hL))).elim
    · exact first_return_of_completed_level hZ hH1 hH2 hH3 hs hst ht hl hr hw
  · have hs : 0 < s := bot_lt_iff_ne_bot.mpr fun h => hne (Prod.ext h rfl)
    have hL : L = 0 := hr.elim (fun h => h.trans hEnd) (fun h => h.trans hZ.1)
    exact (hl.elim (fun h => (left_limit_pos hZ hH3 hs hst).ne' (h.symm.trans hL))
      (fun h => (hZ.2 s hs hst).1.ne' (h.symm.trans hL))).elim

private theorem corner_extrema {n : ℕ} {T : {t : PlaneTree // t.size = n + 1}} {v : List ℕ}
    (hv : v ∈ evenDepthAddresses T.1) (hv0 : v ≠ []) {a b : Fin n}
    (ha : a.val = firstBlackCornerIndex T.1 v) (hb : b.val = lastBlackCornerIndex T.1 v) :
    contourBlackCorner T a = v ∧ contourBlackCorner T b = v ∧
      ∀ d : Fin n, contourBlackCorner T d = v → a ≤ d ∧ d ≤ b := by
  let L := contourBlackCorners T.1
  have hlen : L.length = n := length_contourBlackCorners T
  have hm := AuxCoding.mem_contourBlackCorners_of_evenDepth hv hv0
  change a.val = L.idxOf v at ha
  change b.val = L.length - 1 - L.reverse.idxOf v at hb
  have hj : L.reverse.idxOf v < L.reverse.length :=
    List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hm)
  refine ⟨?_, ?_, fun d hd => ?_⟩
  · have hh : L[a.val]? = some v := by
      rw [ha, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm)]
      rw [List.getElem_idxOf]
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact a.isLt)] at hh
    exact Option.some.inj hh
  · have hh : L[b.val]? = some v := by
      have he := List.getElem?_reverse' (l := L) (i := L.reverse.idxOf v) (j := b.val)
        (by rw [hb]; simp only [List.length_reverse] at hj; omega)
      rw [← he, List.getElem?_eq_getElem hj, List.getElem_idxOf]
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact b.isLt)] at hh
    exact Option.some.inj hh
  · change L[d.val]'(by rw [hlen]; exact d.isLt) = v at hd
    change a.val ≤ d.val ∧ d.val ≤ b.val
    rw [ha, hb]
    exact ⟨AuxCoding.idxOf_le_of_getElem L _ hd, AuxCoding.getElem_le_last_occurrence L _ hd⟩

private theorem coded_corner_pair {n : ℕ} (P : NonCrossingPartition n) {a b : Fin n}
    (h : CornerPair (blackCornerDualTreeEquiv n P) a b) :
    chord (labelTime a) (labelTime b) ⊆ codedSet (CornerCoding P) := by
  intro z hz
  exact Or.inr (mem_iUnion.mpr ⟨(labelTime a, labelTime b), mem_iUnion.mpr
    ⟨Or.inr (Or.inr ⟨a, b, h, rfl⟩), hz⟩⟩)

private theorem coded_corner_boundary {n : ℕ} (P : NonCrossingPartition n) (a : unitInterval) :
    boundaryPoint a ∈ codedSet (CornerCoding P) :=
  Or.inr (mem_iUnion.mpr ⟨(a, a), mem_iUnion.mpr ⟨Or.inl rfl, left_mem_segment ℝ _ _⟩⟩)

private theorem short_chord_near_endpoint {a b : unitInterval} {z : ClosedDisk}
    (hz : z ∈ chord a b) :
    dist z (boundaryPoint a) ≤ dist (boundaryPoint a) (boundaryPoint b) := by
  obtain ⟨y, hy, hd⟩ := move_chord_endpoint (b := a) hz
  have hy' : y = boundaryPoint a := by
    apply Subtype.ext
    simpa [chord, segment_same] using hy
  rw [hy'] at hd
  exact hd.trans_eq (dist_comm _ _)

private theorem nonroot_chord_near_corners {n K : ℕ}
    (f : MinimalFactorization (finRotate n)) {ε : ℝ} (hε : 0 < ε)
    (hεn : 1 ≤ ε / 2 * n)
    (hB2 : paperBlackDegreesAtMostTwo (paperPrefixTree K f))
    (hB3 : ¬ paperTwoLargeChildren (ε / 2 * n) (paperPrefixTree K f))
    {u w : Fin n} (huw : u < w) (hw : w ∈ (prefixPartition n K f).1.part u)
    (hroot : contourBlackCorner (blackCornerDualTreeEquiv n (prefixPartition n K f)) u ≠ [])
    {x : ClosedDisk} (hx : x ∈ chord (labelTime u) (labelTime w)) :
    ∃ y ∈ codedSet (CornerCoding (prefixPartition n K f)), dist x y ≤ 7 * ε := by
  classical
  let P := prefixPartition n K f
  let T := blackCornerDualTreeEquiv n P
  let v := contourBlackCorner T u
  have hv := corner_even T u
  have hu : u ∈ P.1.part u := P.1.mem_part (Finset.mem_univ _)
  have hew := (corner_part_iff P u w).mp hw
  obtain ⟨s, hs, hcard⟩ := (blackCornerDualTreeEquiv_degrees P).1 u hroot
  have h₂ : s.rootDegree ≤ 2 := (child_degree_of_fringe hv hs) ▸ hB2 v hv
  have h₁ : 1 ≤ s.rootDegree := by
    have hsub : ({u, w} : Finset (Fin n)) ⊆ P.1.part u := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hu
      · exact hw
    have hh := Finset.card_le_card hsub
    rw [hcard] at hh
    simpa [huw.ne] using hh
  obtain ⟨a, b, hab, ha, hb⟩ := corner_pair_of_fringe P hv hroot hs h₁
  obtain ⟨hva, hvb, hbounds⟩ := corner_extrema hv hroot ha hb
  have hua := (hbounds u rfl).1
  have hwb := (hbounds w hew.symm).2
  have hmain : chord (labelTime a) (labelTime b) ⊆ codedSet (CornerCoding P) :=
    coded_corner_pair P hab
  rcases h₂.lt_or_eq with hdeg | hdeg
  · have hset : P.1.part u = {u, w} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hu
        · exact hw
      · rw [hcard]
        simp [huw.ne, show s.rootDegree = 1 by omega]
    have ha' : a ∈ P.1.part u := (corner_part_iff P u a).mpr hva.symm
    have hb' : b ∈ P.1.part u := (corner_part_iff P u b).mpr hvb.symm
    rw [hset] at ha' hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    have hAu : a = u := ha'.resolve_right (fun h => huw.not_ge (h ▸ hua))
    have hBw : b = w := hb'.resolve_left (fun h => huw.not_ge (h ▸ hwb))
    subst u
    subst w
    exact ⟨x, hmain hx, by simp [hε.le]⟩
  · obtain ⟨d, e, rfl⟩ : ∃ d e, s = .node [d, e] := by
      cases s with
      | node children =>
        rw [PlaneTree.rootDegree_node] at hdeg
        obtain ⟨d, e, rfl⟩ := List.length_eq_two.mp hdeg
        exact ⟨d, e, rfl⟩
    obtain ⟨l, m, r, hlm, hmr, hld, hre, hvl, hvm, hvr⟩ :=
      two_child_corners T hroot (of_decide_eq_true (List.mem_filter.mp hv).2) hs
    have hm (j : Fin n) (hj : contourBlackCorner T j = v) : j ∈ P.1.part u :=
      (corner_part_iff P u j).mpr hj.symm
    have hset := three_mem_eq (hcard.trans_le (by simp)) (hm l hvl) (hm m hvm) (hm r hvr)
      hlm.ne (hlm.trans hmr).ne hmr.ne
    have hcases (j : Fin n) (hj : contourBlackCorner T j = v) : j = l ∨ j = m ∨ j = r := by
      simpa only [hset, Finset.mem_insert, Finset.mem_singleton] using hm j hj
    have hal : a = l := (hcases a hva).resolve_right (fun h => h.elim
      (fun he => hlm.not_ge (he ▸ (hbounds l hvl).1))
      (fun he => (hlm.trans hmr).not_ge (he ▸ (hbounds l hvl).1)))
    have hbr : b = r := (hcases b hvb).resolve_left (fun he =>
      (hlm.trans hmr).not_ge (he ▸ (hbounds r hvr).2)) |>.resolve_left
      (fun he => hmr.not_ge (he ▸ (hbounds r hvr).2))
    have hfull : chord (labelTime l) (labelTime r) ⊆ codedSet (CornerCoding P) :=
      hal ▸ hbr ▸ hmain
    have hshort := child_sizes_short hv hs hB3
    have hdist :
        dist (boundaryPoint (labelTime l)) (boundaryPoint (labelTime m)) ≤ 7 * ε ∨
        dist (boundaryPoint (labelTime m)) (boundaryPoint (labelTime r)) ≤ 7 * ε :=
      hshort.imp (fun h => short_time_gap hε (time_eq_of_label_gap hld hεn h))
        (fun h => short_time_gap hε (time_eq_of_label_gap hre hεn h))
    have hc : (u = l ∧ w = m) ∨ (u = l ∧ w = r) ∨ (u = m ∧ w = r) := by
      rcases hcases u rfl with he | he | he <;> rcases hcases w hew.symm with hf | hf | hf
      all_goals first
        | exact Or.inl ⟨he, hf⟩
        | exact Or.inr (Or.inl ⟨he, hf⟩)
        | exact Or.inr (Or.inr ⟨he, hf⟩)
        | exact (by rw [he, hf] at huw; omega : False).elim
    rcases hc with ⟨he, hf⟩ | ⟨he, hf⟩ | ⟨he, hf⟩
    all_goals rw [he, hf] at hx
    · rcases hdist with h | h
      · exact ⟨_, coded_corner_boundary P _, (short_chord_near_endpoint hx).trans h⟩
      · obtain ⟨y, hy, hxy⟩ := move_chord_endpoint (b := labelTime r) hx
        exact ⟨y, hfull hy, hxy.trans h⟩
    · exact ⟨x, hfull hx, by simp [hε.le]⟩
    · rcases hdist with h | h
      · obtain ⟨y, hy, hxy⟩ := move_chord_endpoint (b := labelTime l)
          (AuxComplement.chord_comm _ _ ▸ hx)
        exact ⟨y, hfull (AuxComplement.chord_comm _ _ ▸ hy), hxy.trans
          (by simpa only [dist_comm] using h)⟩
      · exact ⟨_, coded_corner_boundary P _, (short_chord_near_endpoint hx).trans h⟩

private theorem root_chord_near_boundary {n K : ℕ} (hn : 1 ≤ n)
    (f : MinimalFactorization (finRotate n)) {ε : ℝ} (hε : 0 < ε)
    (hεn : 1 ≤ ε / 2 * n)
    (hB2 : paperBlackDegreesAtMostTwo (paperPrefixTree K f))
    (hB3 : ¬ paperTwoLargeChildren (ε / 2 * n) (paperPrefixTree K f))
    {u w : Fin n} (huw : u ≠ w) (hw : w ∈ (prefixPartition n K f).1.part u)
    (hroot : contourBlackCorner (blackCornerDualTreeEquiv n (prefixPartition n K f)) u = [])
    {x : ClosedDisk} (hx : x ∈ chord (labelTime u) (labelTime w)) :
    dist x (boundaryPoint 0) ≤ 7 * ε := by
  classical
  let P := prefixPartition n K f
  let T := blackCornerDualTreeEquiv n P
  let z : Fin n := ⟨n - 1, by omega⟩
  have hz : contourBlackCorner T z = [] := last_corner_eq_root hn T
  have hpart := part_eq_of_mem_part ((corner_part_iff P u z).mpr (hroot.trans hz.symm))
  have hcard := blackCornerDualTreeEquiv_rootDegree hn P
  rw [hpart] at hcard
  change T.1.rootDegree = (P.1.part u).card at hcard
  have hBlack : [] ∈ evenDepthAddresses T.1 := hz ▸ corner_even T z
  have hdegLe : T.1.rootDegree ≤ 2 :=
    (child_degree_of_fringe hBlack (PlaneTree.fringe?_nil _)) ▸ hB2 [] hBlack
  have htwo : 2 ≤ (P.1.part u).card := by
    have hsub : ({u, w} : Finset (Fin n)) ⊆ P.1.part u := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact P.1.mem_part (Finset.mem_univ _)
      · exact hw
    simpa [huw] using Finset.card_le_card hsub
  have hdeg : T.1.rootDegree = 2 := by omega
  obtain ⟨d, e, hde⟩ : ∃ d e, T.1 = .node [d, e] := by
    generalize T.1 = t at hdeg ⊢
    cases t with
    | node ts =>
      rw [PlaneTree.rootDegree_node] at hdeg
      obtain ⟨d, e, rfl⟩ := List.length_eq_two.mp hdeg
      exact ⟨d, e, rfl⟩
  have hshort := child_sizes_short hBlack (by rw [PlaneTree.fringe?_nil, hde]) hB3
  let A := [] :: d.vertexContour.map (List.cons 0)
  let D := e.vertexContour.map (List.cons 1) ++ [[]]
  have hC : T.1.vertexContour = A ++ [] :: D := by
    rw [hde, PlaneTree.vertexContour_node]
    simp [A, D, List.mapIdx_cons, List.append_assoc]
  have hA : A.length = 2 * d.size := by
    simp [A]
    have := PlaneTree.size_pos d
    omega
  have hdpos := PlaneTree.size_pos d
  have hepos := PlaneTree.size_pos e
  have hv : T.1.vertexContour[2 * d.size]? = some [] := by
    rw [← hA, hC]
    exact marked_visit _ _ _
  obtain ⟨a, ha, hva⟩ := contour_visit_corner T (by omega) (by decide) hv
  have hsize := T.2
  rw [hde, PlaneTree.size_node] at hsize
  simp at hsize
  have haz : a ≠ z := by
    intro he
    rw [he] at ha
    dsimp [z] at ha
    omega
  have hset : P.1.part u = {a, z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact (corner_part_iff P u _).mpr (hroot.trans hva.symm)
      · exact (corner_part_iff P u z).mpr (hroot.trans hz.symm)
    · rw [← hcard, hdeg]
      simp [haz]
  have htimea : (labelTime a : ℝ) = d.size / (n : ℝ) := by
    change ((a.val + 1 : ℕ) : ℝ) / n = _
    rw [show a.val + 1 = d.size by omega]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have htimez : labelTime z = 1 := by
    apply Subtype.ext
    change ((n - 1 + 1 : ℕ) : ℝ) / n = 1
    rw [Nat.sub_add_cancel hn, div_self hn'.ne']
  have hnear : dist (boundaryPoint 0) (boundaryPoint (labelTime a)) ≤ 7 * ε := by
    have hcalc {d : PlaneTree} (hdp : 0 < d.size)
        (h : ((d.size - 1 : ℕ) : ℝ) < ε / 2 * n) : (d.size : ℝ) / n ≤ ε := by
      rw [Nat.cast_sub (by omega : 1 ≤ d.size), Nat.cast_one] at h
      exact (div_le_iff₀ hn').mpr (by linarith)
    rcases hshort with hd | he
    · apply short_time_gap hε (a := 0)
      rw [htimea]
      change |0 - (d.size : ℝ) / n| ≤ ε
      simpa only [zero_sub, abs_neg, abs_of_nonneg
        (div_nonneg (Nat.cast_nonneg _) hn'.le)] using hcalc hdpos hd
    · rw [boundaryPoint_zero_eq_one]
      apply short_time_gap hε (a := 1)
      have hd' : (d.size : ℝ) / n ≤ 1 := (div_le_one hn').mpr
        (by exact_mod_cast (show d.size ≤ n by omega))
      change |1 - (labelTime a : ℝ)| ≤ _
      rw [htimea, abs_of_nonneg (sub_nonneg.mpr hd')]
      have hsum : (n : ℝ) = d.size + e.size := by exact_mod_cast (show n = d.size + e.size by omega)
      have heq : 1 - (d.size : ℝ) / n = (e.size : ℝ) / n := by field_simp; linarith
      rw [heq]
      exact hcalc hepos he
  have hh : x ∈ chord 0 (labelTime a) := by
    have hz' : chord (labelTime z) (labelTime a) = chord 0 (labelTime a) := by
      ext w
      change ((w : ℂ) ∈ segment ℝ (boundaryPoint (labelTime z) : ℂ) (boundaryPoint (labelTime a) : ℂ)) ↔ _
      rw [htimez, ← boundaryPoint_zero_eq_one]
      rfl
    have hmu : u ∈ P.1.part u := P.1.mem_part (Finset.mem_univ _)
    change w ∈ P.1.part u at hw
    rw [hset] at hmu hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmu hw
    rcases hmu with he | he <;> rcases hw with hf | hf
    · exact (huw (he.trans hf.symm)).elim
    · rw [he, hf, AuxComplement.chord_comm, hz'] at hx
      exact hx
    · rwa [he, hf, hz'] at hx
    · exact (huw (he.trans hf.symm)).elim
  exact (short_chord_near_endpoint hh).trans hnear

private theorem corner_relation_limit {K : ℕ → ℕ}
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : ∀ n, MinimalFactorization (finRotate n)) {c : ℝ} (hc : 0 < c)
    (hK0 : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 0))
    {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    (hEnd : paperLeftLim Z 1 = 0)
    (hwalk : Tendsto (fun n => paperZeroPad (blackResidualPath (paperPrefixTree (K n) (f n))
      (n / c))) atTop (𝓝 (paperZeroPad Z))) :
    limitRelation (fun n => CornerCoding (prefixPartition n (K n) (f n))) ⊆ TargetCoding Z := by
  rintro ⟨s, t⟩ ⟨φ, hφ, q, hq, hqt⟩
  have h₁ := hqt.fst_nhds
  have h₂ := hqt.snd_nhds
  have hle : s ≤ t := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n => by
    change (q n).1 ≤ (q n).2
    rcases hq n with h | h | ⟨a, b, hab, h⟩
    · exact h.le
    · rw [h]; exact zero_le_one
    · rw [h]; exact corner_pair_le hab)
  rcases hle.eq_or_lt with he | hst
  · exact Or.inl he
  by_cases hne : (s, t) = (0, 1)
  · exact Or.inr (Or.inl hne)
  refine Or.inr (Or.inr ⟨hst, ?_⟩)
  have he : ∀ᶠ n in atTop, 2 ≤ φ n ∧
      ∃ a b : Fin (φ n), CornerPair (blackCornerDualTreeEquiv (φ n)
        (prefixPartition (φ n) (K (φ n)) (f (φ n)))) a b ∧ q n = (labelTime a, labelTime b) := by
    filter_upwards [h₁.eventually_lt h₂ hst, hqt.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (show (s,t) ∈ ({(0,1)} : Set (unitInterval × unitInterval))ᶜ
        from hne)), hφ.tendsto_atTop.eventually (eventually_ge_atTop 2)] with n hn hm hn'
    exact ⟨hn', (hq n).resolve_left hn.ne |>.resolve_left hm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let ψ := fun n => φ (n + N)
  have hψ := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have h2 (n : ℕ) : 2 ≤ ψ n := (hN (n + N) (Nat.le_add_left N n)).1
  choose a b hab he using fun n => (hN (n + N) (Nat.le_add_left N n)).2
  have ha := ((h₁.comp (tendsto_add_atTop_nat N))).congr (fun n => congrArg Prod.fst (he n))
  have hb := ((h₂.comp (tendsto_add_atTop_nat N))).congr (fun n => congrArg Prod.snd (he n))
  let x := fun n => blackIncrements (paperPrefixTree (K (ψ n)) (f (ψ n)))
  let B := fun n => (ψ n : ℝ) / c
  have hK' (n : ℕ) : K (ψ n) < ψ n := by
    have hk := (hK _ (h2 n)).2
    have hp := h2 n
    omega
  have hlen (n : ℕ) : (x n).length = ψ n - K (ψ n) :=
    prefix_word_length (by have := h2 n; omega) (hK' n) _
  have hx (n : ℕ) : IsTreeExcursion (x n) := AuxCoding.isTreeExcursion_blackIncrements_aux _
  choose i j hi0 hij hj hsuc hia hai hjb hbj using
    fun n => corner_pair_bounds (by have := h2 n; omega : 1 ≤ ψ n)
      (hK' n) (f (ψ n)) (hab n)
  have hB : ∀ᶠ n in atTop, 0 < B n := Eventually.of_forall fun n =>
    div_pos (by exact_mod_cast (show 0 < ψ n from (by have := h2 n; omega))) hc
  have hdiff := (corner_timing_error hK0).comp hψ
  have hdist (p : ℕ → ℕ) (g : ∀ n, Fin (ψ n)) (hp : ∀ n, p n ≤ (x n).length)
      (h₁ : ∀ n, p n ≤ (g n).val + 2 * (K (ψ n) + 1))
      (h₂ : ∀ n, (g n).val + 1 ≤ p n + 2 * (K (ψ n) + 1)) :
      Tendsto (fun n => dist (labelTime (g n))
        (gridTime (x n) (min (p n) (x n).length) (min_le_right _ _))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hdiff
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(labelTime (g n) : ℝ) - ((min (p n) (x n).length : ℕ) : ℝ) / (x n).length| ≤ _
    rw [min_eq_left (hp n), hlen]
    exact corner_versus_grid (hK' n) (hlen n ▸ hp n) (g n) (h₁ n) (h₂ n)
  have ha' := ha.congr_dist (hdist i a (fun n => (hij n).le.trans (hj n))
    (fun n => by have := hia n; omega) (fun n => by have := hai n; omega))
  have hb' := hb.congr_dist (hdist j b hj
    (fun n => by have := hjb n; omega) hbj)
  obtain ⟨L, hl, hr, hw⟩ := level_of_grid_successors hx hB
    ((scale_inverse_zero c).comp hψ) (hwalk.comp hψ) i j ha' hb'
    (Eventually.of_forall fun n => ⟨hij n, hj n, hsuc n⟩)
  exact ordered_return_of_completed_level hZ hH1 hH2 hH3 hEnd hst hne hl hr hw

private theorem boundary_near_partitions {K : ℕ → ℕ}
    (f : ∀ n, MinimalFactorization (finRotate n)) {Z : D 1 ℝ}
    (hZ : CadlagStandingConditions Z) (hH0 : H0 Z) (hH3 : H3 Z) (hEnd : paperLeftLim Z 1 = 0)
    (hclose : ∀ s t : unitInterval, 0 < s → s < t → t < 1 → paperCadlagRel Z s t →
      ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∃ a b : Fin n,
        CornerPair (blackCornerDualTreeEquiv n (prefixPartition n (K n) (f n))) a b ∧
        dist (s, t) (labelTime a, labelTime b) < δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : unitInterval, ∃ y ∈ (partitionCompact (prefixPartition n (K n) (f n)) :
      Set ClosedDisk), dist (boundaryPoint u) y ≤ ε := by
  let δ := ε / (8 * Real.pi)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S, _, hS, hcover⟩ := (isCompact_univ : IsCompact (univ : Set unitInterval)).finite_cover_balls hδ
  have hh (u : unitInterval) : ∀ᶠ n in atTop, ∃ y ∈ (partitionCompact (prefixPartition n (K n) (f n)) :
      Set ClosedDisk), dist (boundaryPoint u) y ≤ ε / 2 := by
    obtain ⟨s, hs, hsu⟩ := hH0.exists_dist_lt u hδ
    obtain ⟨t, hst, ht, hret⟩ := target_jump_has_return hZ hH3 hEnd hs.1 hs.2.1 hs.2.2
    filter_upwards [hclose s t hs.1 hst ht hret δ hδ] with n hn
    obtain ⟨a, b, hab, hnear⟩ := hn
    have hm := corner_pair_in_dotted hab
    have hR : (dottedChordRelation (prefixPartition n (K n) (f n))).Nonempty := ⟨_, hm⟩
    refine ⟨boundaryPoint (labelTime a), ?_, ?_⟩
    · unfold partitionCompact
      rw [finiteChordCompact_coe _ hR]
      exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hm, right_mem_segment ℝ _ _⟩⟩
    · have hsa := (max_lt_iff.mp hnear).1
      have h := dist_triangle u s (labelTime a)
      have hd : dist u (labelTime a) ≤ 2 * δ := by linarith
      have hb := AuxComplement.dist_boundaryPoint_le u (labelTime a)
      exact hb.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by
        dsimp [δ]
        field_simp [Real.pi_ne_zero]
        ring))
  filter_upwards [hS.eventually_all.mpr fun u _ => hh u] with n hn u
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hcover (mem_univ u))
  obtain ⟨hsS, hsu⟩ := mem_iUnion.mp hs
  obtain ⟨y, hy, hd⟩ := hn s hsS
  have h₁ := AuxComplement.dist_boundaryPoint_le u s
  have h₂ : dist (boundaryPoint u) (boundaryPoint s) ≤ ε / 2 :=
    h₁.trans ((mul_le_mul_of_nonneg_left (le_of_lt (Metric.mem_ball.mp hsu)) (by positivity)).trans
      (by dsimp [δ]; have := Real.pi_pos; field_simp; linarith))
  exact ⟨y, hy, (dist_triangle _ _ _).trans (by linarith)⟩

private theorem target_compact_coding (Z : D 1 ℝ) :
    codedCompactsOfRelation (TargetCoding Z) = paperCadlagCompacts Z := by
  have hzero : chord 0 1 = chord 0 0 := by
    ext z
    change ((z : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 1 : ℂ)) ↔ _
    rw [← boundaryPoint_zero_eq_one]
    rfl
  have he : codedSet (TargetCoding Z) = paperChordUnion {p | paperCadlagRel Z p.1 p.2} := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨(0,0), mem_iUnion.mpr ⟨Or.inl rfl, hx⟩⟩
      · obtain ⟨⟨a, b⟩, h⟩ := mem_iUnion.mp hx
        obtain ⟨hp, h⟩ := mem_iUnion.mp h
        rcases hp with he | he | ⟨_, he⟩
        · exact mem_iUnion.mpr ⟨(a,b), mem_iUnion.mpr ⟨Or.inl he, h⟩⟩
        · rw [he, hzero] at h
          exact mem_iUnion.mpr ⟨(0,0), mem_iUnion.mpr ⟨Or.inl rfl, h⟩⟩
        · exact mem_iUnion.mpr ⟨(a,b), mem_iUnion.mpr ⟨he, h⟩⟩
    · intro hx
      obtain ⟨⟨a,b⟩, hx⟩ := mem_iUnion.mp hx
      obtain ⟨h, hx⟩ := mem_iUnion.mp hx
      right
      rcases h with he | ⟨hlt, he⟩ | ⟨hlt, he⟩
      · exact mem_iUnion.mpr ⟨(a,b), mem_iUnion.mpr ⟨Or.inl he, hx⟩⟩
      · exact mem_iUnion.mpr ⟨(a,b), mem_iUnion.mpr
          ⟨Or.inr (Or.inr ⟨hlt, Or.inr (Or.inl ⟨hlt, he⟩)⟩), hx⟩⟩
      · exact mem_iUnion.mpr ⟨(b,a), mem_iUnion.mpr
          ⟨Or.inr (Or.inr ⟨hlt, Or.inr (Or.inl ⟨hlt, he⟩)⟩), AuxComplement.chord_comm _ _ ▸ hx⟩⟩
  apply NonemptyCompacts.ext
  exact congrArg closure he

private theorem partition_corner_dist_le {n K : ℕ} (hn : 1 ≤ n)
    (f : MinimalFactorization (finRotate n)) {ε : ℝ} (hε : 0 < ε) (hεn : 1 ≤ ε / 2 * n)
    (hB2 : paperBlackDegreesAtMostTwo (paperPrefixTree K f))
    (hB3 : ¬ paperTwoLargeChildren (ε / 2 * n) (paperPrefixTree K f))
    (hboundary : ∀ u : unitInterval, ∃ y ∈ (partitionCompact (prefixPartition n K f) :
      Set ClosedDisk), dist (boundaryPoint u) y ≤ ε) :
    dist (partitionCompact (prefixPartition n K f))
      (codedCompactsOfRelation (CornerCoding (prefixPartition n K f))) ≤ 7 * ε := by
  let P := prefixPartition n K f
  rw [NonemptyCompacts.dist_eq]
  change Metric.hausdorffDist (partitionCompact P : Set ClosedDisk) (closure (codedSet (CornerCoding P)))
    ≤ 7 * ε
  rw [Metric.hausdorffDist_closure₂]
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    by_cases hR : (dottedChordRelation P).Nonempty
    · unfold partitionCompact at hx
      rw [finiteChordCompact_coe _ hR] at hx
      obtain ⟨_, hx⟩ := mem_iUnion.mp hx
      obtain ⟨⟨u, hu, rfl⟩, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hw, hk⟩ := dotted_cases P u hu
      have main {u w : Fin n} (huw : u < w) (hw : w ∈ P.1.part u)
          (hx : x ∈ chord (labelTime u) (labelTime w)) :
          ∃ y ∈ codedSet (CornerCoding P), dist x y ≤ 7 * ε := by
        by_cases hroot : contourBlackCorner (blackCornerDualTreeEquiv n P) u = []
        · exact ⟨_, coded_corner_boundary P _, root_chord_near_boundary hn f hε hεn hB2 hB3
            huw.ne hw hroot hx⟩
        · exact nonroot_chord_near_corners f hε hεn hB2 hB3 huw hw hroot hx
      rcases hk with h | h
      · exact main h.1 hw hx
      · have hb := part_eq_of_mem_part hw
        have hu' : u ∈ P.1.part (cyclicSuccessor (P.1.part u) u) := by
          rw [hb]
          exact P.1.mem_part (Finset.mem_univ _)
        apply main h.1 hu'
        exact AuxComplement.chord_comm _ _ ▸ hx
    · have hx' : x = boundaryPoint 0 := by
        unfold partitionCompact finiteChordCompact at hx
        rw [dite_eq_right hR] at hx
        exact hx
      rw [hx']
      exact ⟨_, coded_corner_boundary P 0, by simp [hε.le]⟩
  · intro x hx
    have bd (u : unitInterval) : ∀ x ∈ chord u u,
        ∃ y ∈ (partitionCompact P : Set ClosedDisk), dist x y ≤ 7 * ε := by
      intro x hx
      have he : x = boundaryPoint u := by apply Subtype.ext; simpa [chord, segment_same] using hx
      obtain ⟨y, hy, hd⟩ := hboundary u
      rw [he]
      exact ⟨y, hy, hd.trans (by linarith)⟩
    rcases hx with hx | hx
    · exact bd _ x hx
    · obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      obtain ⟨hp, hx⟩ := mem_iUnion.mp hp
      rcases hp with he | he | ⟨a, b, hab, he⟩
      · exact bd p.1 x (by simpa only [he] using hx)
      · rw [he] at hx
        apply bd 0 x
        change ((x : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 1 : ℂ)) at hx
        rw [← boundaryPoint_zero_eq_one] at hx
        exact hx
      · have hd := corner_pair_in_dotted hab
        have hR : (dottedChordRelation P).Nonempty := ⟨_, hd⟩
        refine ⟨x, ?_, by simp [hε.le]⟩
        unfold partitionCompact
        rw [finiteChordCompact_coe _ hR]
        rw [he] at hx
        exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hd, AuxComplement.chord_comm _ _ ▸ hx⟩⟩

private theorem dist_to_raw_cadlag (A : NonemptyCompacts ClosedDisk) (Z : D 1 ℝ) :
    Metric.hausdorffDist (Subtype.val '' (A : Set ClosedDisk)) (paperCadlagSet Z) =
      dist A (paperCadlagCompacts Z) := by
  rw [paperCadlagSet, Metric.hausdorffDist_image isometry_subtype_coe, NonemptyCompacts.dist_eq]
  exact Metric.hausdorffDist_closure₂.symm

/-- Proposition 4.5. The two deterministic compact sequences converge to the càdlàg lamination. -/
theorem proposition4_5 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    {c : ℝ} (hc : 0 < c)
    (hB0 : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (Z : D 1 ℝ) (hZ : CadlagStandingConditions Z)
    (hH0 : H0 Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    (hB1 : Tendsto (fun n => paperZeroPad (blackResidualPath (paperPrefixTree (K n) (f n))
      (n / c))) atTop (𝓝 (paperZeroPad Z)))
    (hB2 : ∀ᶠ n in atTop, paperBlackDegreesAtMostTwo (paperPrefixTree (K n) (f n)))
    (hB3 : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ¬ paperTwoLargeChildren (ε * n) (paperPrefixTree (K n) (f n))) :
    Tendsto (fun n => Metric.hausdorffDist
      (Subtype.val '' (forestCompact n (K n) (f n) : Set ClosedDisk)) (paperCadlagSet Z))
      atTop (𝓝 0) ∧
    Tendsto (fun n => Metric.hausdorffDist
      (Subtype.val '' (partitionCompact (prefixPartition n (K n) (f n)) : Set ClosedDisk))
      (paperCadlagSet Z)) atTop (𝓝 0) := by
  have hK0 := prefix_density_zero hB0
  have hEnd := left_limit_end_zero (fun n => AuxCoding.isTreeExcursion_blackIncrements_aux
    (paperPrefixTree (K n) (f n))) hB1
  let A := fun n => CornerCoding (prefixPartition n (K n) (f n))
  let C := fun n => codedCompactsOfRelation (A n)
  let P := fun n => partitionCompact (prefixPartition n (K n) (f n))
  have hclose (s t : unitInterval) (hs : 0 < s) (hst : s < t) (ht : t < 1)
      (h : paperCadlagRel Z s t) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∃ a b : Fin n,
        CornerPair (blackCornerDualTreeEquiv n (prefixPartition n (K n) (f n))) a b ∧
        dist (s, t) (labelTime a, labelTime b) < δ := by
    obtain ⟨i, j, hi, hj, hsuc⟩ :=
      (lemma4_7 K hK f hc hB0 Z hZ hH0 hH1 hH2 hH3 hB1 hB2 hB3 hs hst ht).mp h
    exact close_corner_pairs_of_successors hK f hK0 hs hst hi hj hsuc δ hδ
  have hforward : ApproximatesRelation (TargetCoding Z) A := by
    rintro ⟨s,t⟩ (he | he | ⟨hst, h⟩) δ hδ
    · exact Eventually.of_forall fun _ => ⟨(s,t), Or.inl he, by simpa⟩
    · exact Eventually.of_forall fun _ => ⟨(s,t), Or.inr (Or.inl he), by simpa⟩
    · by_cases he : (s,t) = ((0,1) : unitInterval × unitInterval)
      · exact Eventually.of_forall fun _ => ⟨(s,t), Or.inr (Or.inl he), by simpa⟩
      have hs : 0 < s := by
        apply bot_lt_iff_ne_bot.mpr
        intro hz
        change s = 0 at hz
        have ht : t < 1 := lt_of_le_of_ne le_top (fun ht => he (Prod.ext hz ht))
        rw [hz] at hst h
        have hw := ((first_return_iff_bounds hst).mp h).1
        rw [paperLeftLim, ite_eq_left rfl] at hw
        exact (hZ.2 t hst ht).1.not_ge hw
      have ht : t < 1 := by
        refine lt_of_le_of_ne le_top fun he => ?_
        subst t
        have hw := (first_return_iff_bounds hst).mp h
        have hleft := left_level_of_lower_on_open hst fun r hr => (hw.2 r hr).le
        rw [hEnd] at hleft
        exact (left_limit_pos hZ hH3 hs hst).not_ge hleft
      filter_upwards [hclose s t hs hst ht h δ hδ] with n hn
      obtain ⟨a, b, hab, hd⟩ := hn
      exact ⟨_, Or.inr (Or.inr ⟨a, b, hab, rfl⟩), hd⟩
  have hC : Tendsto C atTop (𝓝 (paperCadlagCompacts Z)) := by
    rw [← target_compact_coding]
    exact tendsto_codedCompactsOfRelation A (TargetCoding Z) hforward
      (corner_relation_limit hK f hc hK0 hZ hH1 hH2 hH3 hEnd hB1)
  have hPC : Tendsto (fun n => dist (P n) (C n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let ε := δ / 8
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ε / 2 * n :=
      (Tendsto.const_mul_atTop (half_pos hε) tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [eventually_ge_atTop 2, hB2, hB3 _ (half_pos hε), hev,
      boundary_near_partitions f hZ hH0 hH3 hEnd hclose ε hε] with n hn h₂ h₃ he hb
    have hh := partition_corner_dist_le (by omega) (f n) hε he h₂ h₃ hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hh.trans_lt (by dsimp [ε]; linarith)
  have hP := hC.congr_dist (by simpa only [dist_comm] using hPC)
  have hFP : Tendsto (fun n => dist (forestCompact n (K n) (f n)) (P n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [lemma4_6 K hK f hB2 hB3 (show 0 < δ / 8 by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hn.trans_lt (by linarith)
  have hF := hP.congr_dist (by simpa only [dist_comm] using hFP)
  constructor
  · exact (tendsto_iff_dist_tendsto_zero.mp hF).congr fun n => (dist_to_raw_cadlag _ _).symm
  · exact (tendsto_iff_dist_tendsto_zero.mp hP).congr fun n => (dist_to_raw_cadlag _ _).symm

end MinimalFactorizationsLongCycle.Proofs
