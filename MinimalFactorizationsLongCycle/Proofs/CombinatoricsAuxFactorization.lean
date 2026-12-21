/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Combinatorics
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import BGW.Combinatorics.PoissonCayleyAuxBorel
public import BGW.LocallyFinite.Normalization
public import Mathlib.Data.Nat.Factorial.BigOperators
public import BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxPrefix
public import BGW.Laminations.ChordCrossing
public import BGW.Laminations.FactorizationBrownianReductionsAuxSpanning

/-! # Transposition words, prefix forests and first-transposition marginals -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology BGW.Multitype.TwoType

namespace MinimalFactorizationsLongCycle.Proofs

open MinimalFactorizationsLongCycle
open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization
open BGW.Multitype.TwoType
open BGW.Multitype.TwoType.LongCycleFactorization
open BGW.Probability.BridgeConvergence
open BGW.Probability.WeightedBridge

private theorem longCyclePartCount {n : ℕ} (hn : 2 ≤ n) :
    (cyclePartition (finRotate n)).parts.card = 1 := by
  classical
  have hpart (i : Fin n) : (cyclePartition (finRotate n)).part i = Finset.univ := by
    ext j
    simp only [mem_cyclePartition_part_iff, Finset.mem_univ, iff_true]
    apply (isCycle_finRotate_of_le hn).sameCycle <;>
      apply Equiv.Perm.mem_support.mp <;> rw [support_finRotate_of_le hn] <;> exact Finset.mem_univ _
  have hmem : (Finset.univ : Finset (Fin n)) ∈ (cyclePartition (finRotate n)).parts := by
    let i : Fin n := ⟨0, by omega⟩
    simpa only [hpart i] using
      (cyclePartition (finRotate n)).part_mem.mpr (Finset.mem_univ i)
  rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun B hB => by
    obtain ⟨i, hi⟩ := (cyclePartition (finRotate n)).nonempty_of_mem_parts hB
    exact ((cyclePartition (finRotate n)).part_eq_of_mem hB hi).symm.trans (hpart i)⟩,
    Finset.card_singleton]

private theorem longCycleWordLength {n : ℕ} (hn : 2 ≤ n)
    (f : MinimalFactorization (finRotate n)) : f.1.1.length = n - 1 :=
  f.1.2.trans (congrArg (n - ·) (longCyclePartCount hn))

private def shiftWord {n : ℕ} : List (Equiv.Perm (Fin n)) → List (Equiv.Perm (Fin n))
  | [] => []
  | τ :: w => w ++ [finRotate n * τ * (finRotate n)⁻¹]

private def shiftFirst {n : ℕ} (f : MinimalFactorization (finRotate n)) :
    MinimalFactorization (finRotate n) := by
  refine ⟨⟨shiftWord f.1.1, ?_⟩, ?_⟩
  · have hlen : ∀ l : List (Equiv.Perm (Fin n)), (shiftWord l).length = l.length := by
      intro l
      cases l <;> simp [shiftWord]
    rw [hlen, f.1.2]
  · have hs := f.2.1
    have hp := f.2.2
    change (∀ τ ∈ shiftWord f.1.1, Equiv.Perm.IsSwap τ) ∧
      (shiftWord f.1.1).reverse.prod = finRotate n
    generalize f.1.1 = l at hs hp ⊢
    cases l with
    | nil => exact ⟨hs, hp⟩
    | cons τ w =>
      constructor
      · intro s h
        rcases List.mem_append.mp h with h | h
        · exact hs s (by simp [h])
        · change s ∈ [finRotate n * τ * (finRotate n)⁻¹] at h
          simp only [List.mem_singleton] at h
          subst s
          obtain ⟨a, b, hab, rfl⟩ := hs τ (by simp)
          refine ⟨finRotate n a, finRotate n b, (finRotate n).injective.ne hab, ?_⟩
          rw [Equiv.mul_swap_eq_swap_mul]
          group
      · have hprod : w.reverse.prod * τ = finRotate n := by simpa using hp
        simp only [shiftWord, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.prod_cons]
        rw [← hprod]
        group

private theorem shiftFirst_word {n : ℕ} (f : MinimalFactorization (finRotate n))
    {τ : Equiv.Perm (Fin n)} {w : List (Equiv.Perm (Fin n))} (h : f.1.1 = τ :: w) :
    (shiftFirst f).1.1 = w ++ [finRotate n * τ * (finRotate n)⁻¹] := by
  change shiftWord f.1.1 = _
  rw [h]
  rfl

private theorem shiftFirst_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (shiftFirst (n := n)) := by
  intro f g h
  have hf := longCycleWordLength hn f
  have hg := longCycleWordLength hn g
  cases hfw : f.1.1 with
  | nil => simp [hfw] at hf; omega
  | cons τ w =>
    cases hgw : g.1.1 with
    | nil => simp [hgw] at hg; omega
    | cons σ v =>
      have he := congrArg (fun z : MinimalFactorization (finRotate n) => z.1.1) h
      rw [shiftFirst_word f hfw, shiftFirst_word g hgw] at he
      obtain ⟨rfl, hs⟩ := List.append_inj he (by simp [hfw] at hf; simp [hgw] at hg; omega)
      have ht : τ = σ := by
        simpa only [List.cons.injEq, and_true, mul_left_cancel_iff, mul_right_cancel_iff] using hs
      exact Subtype.ext (Subtype.ext (hfw.trans (by rw [hgw, ht])))

/-- Corollary 1.2(i): moving the first factor to the end preserves the uniform law. -/
theorem corollary1_2_i {n : ℕ} (hn : 3 ≤ n) :
    (uniformFactorizationPMF n).map (fun f => f.1.1.take (n - 2)) =
      (uniformFactorizationPMF n).map (fun f => f.1.1.drop 1) := by
  classical
  have hinj := shiftFirst_injective (n := n) (by omega)
  have hmap : (uniformFactorizationPMF n).map shiftFirst = uniformFactorizationPMF n := by
    ext f
    obtain ⟨g, rfl⟩ := Finite.injective_iff_surjective.mp hinj f
    rw [PMF.map_apply, tsum_eq_single g]
    · simp [uniformFactorizationPMF_apply]
    · intro a ha
      exact ite_eq_right (fun h => ha (hinj h.symm))
  let takePrefix (f : MinimalFactorization (finRotate n)) := f.1.1.take (n - 2)
  change (uniformFactorizationPMF n).map takePrefix = _
  calc
    _ = ((uniformFactorizationPMF n).map shiftFirst).map takePrefix :=
      congrArg (PMF.map takePrefix) hmap.symm
    _ = _ := ?_
  rw [PMF.map_comp]
  congr 1
  funext f
  have hf := longCycleWordLength (by omega : 2 ≤ n) f
  cases hfw : f.1.1 with
  | nil => simp [hfw] at hf; omega
  | cons τ w =>
    have hlen : w.length = n - 2 := by simp [hfw] at hf; omega
    simp [takePrefix, Function.comp_apply, shiftFirst_word f hfw, ← hlen]

section
open scoped BGW.Combinatorics.NonCrossing Sym2

noncomputable local instance {n : ℕ} (G : SimpleGraph (Fin n)) :
    DecidableRel G.Adj := Classical.decRel _

private theorem sameCycle_reachable {n : ℕ} (l : List (Equiv.Perm (Fin n)))
    (hs : ∀ τ ∈ l, Equiv.Perm.IsSwap τ) {i j : Fin n}
    (h : l.reverse.prod.SameCycle i j) : (transpositionGraph l).Reachable i j := by
  classical
  let G := transpositionGraph l
  have swapStep (τ : Equiv.Perm (Fin n)) (ht : τ ∈ l) (a : Fin n) :
      G.Reachable a (τ a) := by
    obtain ⟨x, y, hxy, rfl⟩ := hs τ ht
    by_cases hax : a = x
    · subst a
      rw [Equiv.swap_apply_left]
      exact SimpleGraph.Adj.reachable (show G.Adj x y from ⟨hxy, ht⟩)
    by_cases hay : a = y
    · subst a
      rw [Equiv.swap_apply_right]
      exact (SimpleGraph.Adj.reachable (show G.Adj x y from ⟨hxy, ht⟩)).symm
    rw [Equiv.swap_apply_of_ne_of_ne hax hay]
  have prodStep (w : List (Equiv.Perm (Fin n))) (hw : w ⊆ l) (a : Fin n) :
      G.Reachable a (w.prod a) := by
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons τ w ih =>
      exact (ih (fun _ h => hw (List.mem_cons_of_mem _ h))).trans
        (swapStep τ (hw (List.mem_cons_self ..)) _)
  have step (a : Fin n) : G.Reachable a (l.reverse.prod a) :=
    prodStep _ (fun _ h => List.mem_reverse.mp h) a
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ m ih => rw [pow_succ']; exact ih.trans (step _)

/-- Convert an unordered pair to its transposition. -/
private noncomputable def edgeSwap {k : ℕ} (e : Sym2 (Fin k)) : Equiv.Perm (Fin k) :=
  Sym2.lift ⟨fun i j => Equiv.swap i j, fun i j => Equiv.swap_comm i j⟩ e

@[simp] private lemma edgeSwap_mk {k : ℕ} (i j : Fin k) :
    edgeSwap s(i, j) = Equiv.swap i j := rfl

/-- The canonical word of transpositions indexed by the edges of a graph. -/
private noncomputable def edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k)) :
    List (Equiv.Perm (Fin k)) := by
  classical
  exact G.edgeFinset.toList.map edgeSwap

private lemma edgeSwap_injective_on {k : ℕ} (G : SimpleGraph (Fin k)) :
    Set.InjOn edgeSwap G.edgeSet := by
  classical
  intro e he d hd hed
  induction e using Sym2.ind with
  | _ a b =>
    induction d using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := G.not_isDiag_of_mem_edgeSet he
      have hcd : c ≠ d := G.not_isDiag_of_mem_edgeSet hd
      simp only [edgeSwap_mk] at hed
      have ha : a = c ∨ a = d := by
        have h := congrArg (fun τ : Equiv.Perm (Fin k) => τ a) hed
        simp only [Equiv.swap_apply_left] at h
        simp [Equiv.swap_apply_def] at h
        split_ifs at h <;> simp_all
      have hb : b = c ∨ b = d := by
        have h := congrArg (fun τ : Equiv.Perm (Fin k) => τ b) hed
        simp only [Equiv.swap_apply_right] at h
        simp [Equiv.swap_apply_def] at h
        split_ifs at h <;> simp_all
      apply Sym2.eq_iff.mpr
      aesop

private lemma nodup_edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k)) :
    (edgeSwapList G).Nodup := by
  classical
  exact List.Nodup.map_on (fun _ he _ hd h => edgeSwap_injective_on G
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he))
    (SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp hd)) h) (Finset.nodup_toList _)

private lemma mem_edgeSwapList_iff {k : ℕ} (G : SimpleGraph (Fin k))
    (τ : Equiv.Perm (Fin k)) :
    τ ∈ edgeSwapList G ↔ ∃ i j, G.Adj i j ∧ τ = Equiv.swap i j := by
  classical
  constructor
  · intro hτ
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hτ
    induction e using Sym2.ind with
    | _ i j =>
      exact ⟨i, j, SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he), rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    apply List.mem_map.mpr
    refine ⟨s(i, j), ?_, rfl⟩
    exact Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr hij)

private lemma length_edgeSwapList {k : ℕ} (G : SimpleGraph (Fin k)) :
    (edgeSwapList G).length = G.edgeFinset.card := by
  classical
  simp [edgeSwapList]

section ForestRank

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable local instance graphDecidableRel (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

private noncomputable def componentVertexEquiv (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.supp) ≃ V := by
  classical
  exact Equiv.sigmaFiberEquiv G.connectedComponentMk

private noncomputable def componentEdgeTo (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) → G.edgeSet := by
  rintro ⟨c, e, he⟩
  refine ⟨e.map (fun u => u.val), ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    change G.Adj u v
    exact he

omit [Fintype V] [DecidableEq V] in
private lemma componentEdgeTo_bijective (G : SimpleGraph V) :
    Function.Bijective (componentEdgeTo G) := by
  classical
  constructor
  · rintro ⟨c, e, he⟩ ⟨d, f, hf⟩ hef
    induction e using Sym2.ind with
    | _ u v =>
      induction f using Sym2.ind with
      | _ a b =>
        simp only [componentEdgeTo, Sym2.map_mk, Subtype.mk.injEq] at hef
        have hab : u.val = a.val ∧ v.val = b.val ∨ u.val = b.val ∧ v.val = a.val :=
          Sym2.eq_iff.mp hef
        have hcd : c = d := by
          rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · rw [← u.property, hu, a.property]
          · rw [← u.property, hu, b.property]
        subst d
        refine Sigma.ext rfl ?_
        apply heq_of_eq
        apply Subtype.ext
        apply Sym2.map.injective Subtype.val_injective
        exact hef
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      have hu : u ∈ G.connectedComponentMk u := rfl
      have hv : v ∈ G.connectedComponentMk u := by
        change G.connectedComponentMk v = G.connectedComponentMk u
        exact SimpleGraph.ConnectedComponent.sound hadj.reachable.symm
      refine ⟨⟨G.connectedComponentMk u, ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj⟩⟩, ?_⟩
      apply Subtype.ext
      simp [componentEdgeTo]

private noncomputable def componentEdgeEquiv (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet) ≃ G.edgeSet :=
  Equiv.ofBijective (componentEdgeTo G) (componentEdgeTo_bijective G)

omit [DecidableEq V] in
/-- A finite forest has `n-c` edges, where `c` is its number of components. -/
private lemma card_edgeSet_add_card_components_of_isAcyclic (G : SimpleGraph V)
    (hG : G.IsAcyclic) :
    Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent = Fintype.card V := by
  classical
  have hverts : ∑ c : G.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (componentVertexEquiv G)
  have hedges : ∑ c : G.ConnectedComponent, Fintype.card c.toSimpleGraph.edgeSet =
      Fintype.card G.edgeSet := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (componentEdgeEquiv G)
  have htrees (c : G.ConnectedComponent) :
      Fintype.card c.toSimpleGraph.edgeSet + 1 = Fintype.card c.supp := by
    have h := (hG.isTree_connectedComponent c).card_edgeFinset
    rw [← SimpleGraph.edgeFinset_card]
    exact h
  calc
    Fintype.card G.edgeSet + Fintype.card G.ConnectedComponent =
        ∑ c : G.ConnectedComponent, (Fintype.card c.toSimpleGraph.edgeSet + 1) := by
      rw [Finset.sum_add_distrib, hedges]
      simp
    _ = ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
      apply Finset.sum_congr rfl
      intro c _
      exact htrees c
    _ = Fintype.card V := hverts

end ForestRank

private lemma minimal_word_graph {k : ℕ} (σ : Equiv.Perm (Fin k))
    (l : List (Equiv.Perm (Fin k)))
    (hl : l.length = k - (cyclePartition σ).parts.card)
    (hswaps : ∀ τ ∈ l, τ.IsSwap) (hprod : l.reverse.prod = σ) :
    ∀ i j, (transpositionGraph l).Reachable i j ↔ σ.SameCycle i j := by
  classical
  let G := transpositionGraph l
  let P := cyclePartition σ
  obtain ⟨F, hFG, hFacyc, hreachFG⟩ := G.exists_isAcyclic_reachable_eq_le
  have hFacyc' : F.IsAcyclic := hFacyc
  have hsub : edgeSwapList G ⊆ l := by
    intro τ hτ
    obtain ⟨i, j, hij, rfl⟩ := (mem_edgeSwapList_iff _ _).mp hτ
    exact hij.2
  have hGedges_le : Fintype.card G.edgeSet ≤ k - P.parts.card := by
    rw [← SimpleGraph.edgeFinset_card, ← length_edgeSwapList, ← hl]
    exact ((nodup_edgeSwapList _).subperm hsub).length_le
  let partVertex (B : P.parts) : Fin k :=
    (P.nonempty_of_mem_parts B.2).choose
  have hpartVertex (B : P.parts) : partVertex B ∈ B.1 :=
    (P.nonempty_of_mem_parts B.2).choose_spec
  let partComponent (B : P.parts) : G.ConnectedComponent :=
    G.connectedComponentMk (partVertex B)
  have hpartComponent (i : Fin k) :
      partComponent ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ =
        G.connectedComponentMk i := by
    apply SimpleGraph.ConnectedComponent.eq.mpr
    apply sameCycle_reachable l hswaps
    rw [hprod]
    exact (mem_cyclePartition_part_iff σ i _).mp
      (hpartVertex ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩)|>.symm
  have hsurj : Function.Surjective partComponent := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ i =>
      exact ⟨⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩, hpartComponent i⟩
  have hcomp_le : Fintype.card G.ConnectedComponent ≤ P.parts.card := by
    simpa using Fintype.card_le_of_surjective partComponent hsurj
  have hcompeq : Fintype.card F.ConnectedComponent =
      Fintype.card G.ConnectedComponent := by
    let e : F.ConnectedComponent ≃ G.ConnectedComponent := by
      unfold SimpleGraph.ConnectedComponent
      exact Quot.congrRight (fun a b => by rw [hreachFG])
    exact Fintype.card_congr e
  change l.length = k - P.parts.card at hl
  have hrank := card_edgeSet_add_card_components_of_isAcyclic
    F hFacyc'
  have hcardP : P.parts.card ≤ k := by
    simpa [P] using P.card_parts_le_card
  have hF_le_G : Fintype.card F.edgeSet ≤ Fintype.card G.edgeSet := by
    exact Fintype.card_le_of_injective (Set.inclusion (SimpleGraph.edgeSet_mono hFG))
      (Set.inclusion_injective (SimpleGraph.edgeSet_mono hFG))
  rw [hcompeq] at hrank
  simp only [Fintype.card_fin] at hrank
  have hcomp_eq : Fintype.card G.ConnectedComponent = P.parts.card := by omega
  have hbij : Function.Bijective partComponent :=
    (Fintype.bijective_iff_surjective_and_card partComponent).mpr
      ⟨hsurj, by simpa using hcomp_eq.symm⟩
  refine fun i j => ⟨?_, ?_⟩
  · intro hij
    have hcomponents : G.connectedComponentMk i = G.connectedComponentMk j :=
      SimpleGraph.ConnectedComponent.eq.mpr hij
    have hparts := hbij.1 (show partComponent
        ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ =
        partComponent ⟨P.part j, P.part_mem.mpr (Finset.mem_univ j)⟩ by
      rw [hpartComponent, hpartComponent, hcomponents])
    have hpart : P.part i = P.part j := congrArg Subtype.val hparts
    apply (mem_cyclePartition_part_iff σ i j).mp
    rw [hpart]
    exact P.mem_part (Finset.mem_univ j)
  · intro hij
    apply sameCycle_reachable l hswaps
    rwa [hprod]

private theorem codedSet_boundary (E : Set (unitInterval × unitInterval)) :
    codedSet E ∩ unitCircleInDisk =
      {boundaryPoint 0} ∪ {x | ∃ p ∈ E, x = boundaryPoint p.1 ∨ x = boundaryPoint p.2} := by
  ext x
  have ends {s t : unitInterval} (hx : x ∈ chord s t) (hn : x ∈ unitCircleInDisk) :
      x = boundaryPoint s ∨ x = boundaryPoint t :=
    (BrownianAux.endpoint_mem_segment_of_norm_one (BrownianAux.norm_boundaryPoint s)
      (BrownianAux.norm_boundaryPoint t) hn hx).imp Subtype.ext Subtype.ext
  constructor
  · rintro ⟨hx, hn⟩
    rcases hx with hx | hx
    · exact Or.inl ((ends hx hn).elim id id)
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
      obtain ⟨he, h⟩ := Set.mem_iUnion.mp hp
      exact Or.inr ⟨p, he, ends h hn⟩
  · rintro (rfl | ⟨⟨s,t⟩, hp, rfl | rfl⟩)
    · exact ⟨Or.inl (left_mem_segment ℝ _ _), BrownianAux.norm_boundaryPoint _⟩
    · refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨(s,t), Set.mem_iUnion.mpr ⟨hp, ?_⟩⟩),
        BrownianAux.norm_boundaryPoint _⟩
      exact left_mem_segment ℝ _ _
    · refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨(s,t), Set.mem_iUnion.mpr ⟨hp, ?_⟩⟩),
        BrownianAux.norm_boundaryPoint _⟩
      exact right_mem_segment ℝ _ _

private theorem coe_factorizationCompacts {n K : ℕ} (f : MinimalFactorization (finRotate n)) :
    (factorizationCompacts n K f : Set ClosedDisk) = codedSet (factorizationChordRelation n K f) := by
  change closure (codedSet _) = _
  apply IsClosed.closure_eq
  apply IsCompact.isClosed
  apply IsCompact.union (isCompact_chord 0 0)
  have hfin : (factorizationChordRelation n K f).Finite := by
    apply Set.Finite.subset (Set.finite_range fun p : Fin n × Fin n =>
      (labelTime p.1, labelTime p.2))
    rintro p ⟨a, b, _, _, rfl⟩
    exact ⟨(a, b), rfl⟩
  exact hfin.isCompact_biUnion fun p _ => isCompact_chord p.1 p.2

private theorem reachable_has_edge {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (h : G.Reachable i j) : ∃ k, G.Adj i k := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact (hij rfl).elim
  | cons h _ => exact ⟨_, h⟩

/-- Lemma 2.2: prefix cycles are forest components, and their chords have the same endpoints. -/
theorem lemma2_2 {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n - 1)
    (f : MinimalFactorization (finRotate n)) :
    (∀ i j : Fin n, (transpositionForest (f.1.1.take K)).Reachable i j ↔
      Equiv.Perm.SameCycle (f.1.1.take K).reverse.prod i j) ∧
    ((dottedCompacts (prefixPartition n K f) : Set ClosedDisk) ∩ unitCircleInDisk) =
      ((factorizationCompacts n K f : Set ClosedDisk) ∩ unitCircleInDisk) := by
  classical
  let P := prefixPartition n K f
  let l := f.1.1.take K
  let G := transpositionForest l
  have hlen : l.length = n - (cyclePartition l.reverse.prod).parts.card := by
    have hc := LongCycleFactorizationAuxPrefix.blockCount_prefixPartition_of_lt (by omega : K < n) f
    change (prefixPartition n K f).1.parts.card = n - K at hc
    rw [prefixPartition_eq_cyclePartition] at hc
    change l.length = n - _
    simp only [l, List.length_take, longCycleWordLength (by omega : 2 ≤ n) f, min_eq_left hKn]
    omega
  have hre : ∀ i j, G.Reachable i j ↔ l.reverse.prod.SameCycle i j :=
    minimal_word_graph _ l hlen (fun τ hτ => f.2.1 τ (List.mem_of_mem_take hτ)) rfl
  refine ⟨hre, ?_⟩
  have hpart (i j : Fin n) : j ∈ P.1.part i ↔ G.Reachable i j := by
    rw [show P.1 = cyclePartition l.reverse.prod from prefixPartition_eq_cyclePartition n K f,
      mem_cyclePartition_part_iff, hre]
  have hd (i : Fin n) : 2 ≤ (P.1.part i).card ↔ ∃ j, G.Adj i j := by
    constructor
    · intro hi
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hi
      by_cases hia : i = a
      · exact reachable_has_edge G (hia ▸ hab) ((hpart i b).mp hb)
      · exact reachable_has_edge G hia ((hpart i a).mp ha)
    · rintro ⟨j, hj⟩
      exact Finset.one_lt_card.mpr
        ⟨i, P.1.mem_part (Finset.mem_univ _), j, (hpart i j).mpr hj.reachable, hj.ne⟩
  rw [coe_dottedCompacts, coe_factorizationCompacts, codedSet_boundary, codedSet_boundary]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    have hsucc := (AuxSpanning.dotted_cases P i hi).1
    have hcard : 2 ≤ (P.1.part (cyclicSuccessor (P.1.part i) i)).card := by
      rwa [AuxSpanning.part_eq_of_mem_part hsucc]
    have hfact (a : Fin n) (ha : 2 ≤ (P.1.part a).card) :
        ∃ p ∈ factorizationChordRelation n K f, boundaryPoint (labelTime a) =
          boundaryPoint p.1 ∨ boundaryPoint (labelTime a) = boundaryPoint p.2 := by
      obtain ⟨b, hb⟩ := (hd a).mp ha
      exact ⟨(labelTime a, labelTime b), ⟨a, b, hb.1, hb.2, rfl⟩, Or.inl rfl⟩
    rcases hx with rfl | rfl
    · exact hfact i hi
    · exact hfact _ hcard
  · rintro ⟨_, ⟨a, b, hab, hs, rfl⟩, hx⟩
    have he : G.Adj a b := ⟨hab, hs⟩
    have hdotted (i : Fin n) (hi : 2 ≤ (P.1.part i).card) :
        ∃ p ∈ dottedChordRelation P, boundaryPoint (labelTime i) = boundaryPoint p.1 ∨
          boundaryPoint (labelTime i) = boundaryPoint p.2 :=
      ⟨_, ⟨i, hi, rfl⟩, Or.inl rfl⟩
    rcases hx with rfl | rfl
    · exact hdotted a ((hd a).mpr ⟨b, he⟩)
    · exact hdotted b ((hd b).mpr ⟨a, he.symm⟩)

end

section
open scoped BGW.Combinatorics.NonCrossing

private theorem rotate_value {n : ℕ} (a : Fin n) :
    (finRotate n a).val = if a.val + 1 = n then 0 else a.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    rw [coe_finRotate]
    congr 1
    simp [Fin.ext_iff]

private theorem sameCycle_rotate {n : ℕ} (a b : Fin n) : (finRotate n).SameCycle a b := by
  by_cases hn : 2 ≤ n
  · apply (isCycle_finRotate_of_le hn).sameCycle <;>
      apply Equiv.Perm.mem_support.mp <;> rw [support_finRotate_of_le hn] <;> exact Finset.mem_univ _
  · have he : a = b := by apply Fin.ext; have := a.isLt; have := b.isLt; omega
    exact he.sameCycle _

private def intervalCycle (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : Equiv.Perm (Fin (i + j)) :=
  finRotate (i + j) * Equiv.swap ⟨i + j - 1, by omega⟩ ⟨i - 1, by omega⟩

private theorem intervalCycle_apply_left {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (k : Fin i) :
    intervalCycle i j hi hj (Fin.castAdd j k) = Fin.castAdd j (finRotate i k) := by
  let a : Fin (i + j) := ⟨i + j - 1, by omega⟩
  let b : Fin (i + j) := ⟨i - 1, by omega⟩
  change finRotate (i + j) (Equiv.swap a b (Fin.castAdd j k)) = _
  apply Fin.ext
  rw [Fin.val_castAdd, rotate_value]
  have hk := k.isLt
  have ha : Fin.castAdd j k ≠ a := by
    intro h
    have h := congrArg Fin.val h
    change k.val = i + j - 1 at h
    omega
  by_cases he : k.val + 1 = i
  · have hb : Fin.castAdd j k = b := Fin.ext (by change k.val = i - 1; omega)
    rw [hb, Equiv.swap_apply_right, rotate_value, ite_eq_left he]
    exact ite_eq_left (by change i + j - 1 + 1 = i + j; omega)
  · have hb : Fin.castAdd j k ≠ b := by
      intro h
      have h := congrArg Fin.val h
      change k.val = i - 1 at h
      omega
    rw [Equiv.swap_apply_of_ne_of_ne ha hb, rotate_value, ite_eq_right he]
    change (if k.val + 1 = i + j then 0 else k.val + 1) = _
    rw [ite_eq_right (by omega)]

private theorem intervalCycle_apply_right {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (k : Fin j) :
    intervalCycle i j hi hj (Fin.natAdd i k) = Fin.natAdd i (finRotate j k) := by
  let a : Fin (i + j) := ⟨i + j - 1, by omega⟩
  let b : Fin (i + j) := ⟨i - 1, by omega⟩
  change finRotate (i + j) (Equiv.swap a b (Fin.natAdd i k)) = _
  apply Fin.ext
  rw [Fin.val_natAdd, rotate_value]
  have hk := k.isLt
  have hb : Fin.natAdd i k ≠ b := by
    intro h
    have h := congrArg Fin.val h
    change i + k.val = i - 1 at h
    omega
  by_cases he : k.val + 1 = j
  · have ha : Fin.natAdd i k = a := Fin.ext (by change i + k.val = i + j - 1; omega)
    rw [ha, Equiv.swap_apply_left, rotate_value, ite_eq_left he, add_zero]
    change (if i - 1 + 1 = i + j then 0 else i - 1 + 1) = i
    rw [ite_eq_right (by omega)]
    omega
  · have ha : Fin.natAdd i k ≠ a := by
      intro h
      have h := congrArg Fin.val h
      change i + k.val = i + j - 1 at h
      omega
    rw [Equiv.swap_apply_of_ne_of_ne ha hb, rotate_value, ite_eq_right he]
    change (if i + k.val + 1 = i + j then 0 else i + k.val + 1) = i + (k.val + 1)
    rw [ite_eq_right (by omega), add_assoc]

private theorem cycleParts_of_two_intervals {i j n : ℕ} (hi : 0 < i) (hj : 0 < j)
    (e : Fin (i + j) ≃ Fin n) (σ : Equiv.Perm (Fin n))
    (hleft : ∀ k : Fin i, σ (e (Fin.castAdd j k)) = e (Fin.castAdd j (finRotate i k)))
    (hright : ∀ k : Fin j, σ (e (Fin.natAdd i k)) = e (Fin.natAdd i (finRotate j k))) :
    ∃ B C : Finset (Fin n), B ≠ C ∧ B.card = i ∧ C.card = j ∧
      (cyclePartition σ).parts = {B, C} := by
  classical
  let L : Fin i ↪ Fin n := (Fin.castAddEmb j).trans e.toEmbedding
  let R : Fin j ↪ Fin n := (Fin.natAddEmb i).trans e.toEmbedding
  let B := Finset.univ.map L
  let C := Finset.univ.map R
  have hdisj (a : Fin i) (b : Fin j) : L a ≠ R b := by
    intro h
    have h' := congrArg Fin.val (e.injective h)
    change a.val = i + b.val at h'
    have := a.isLt
    omega
  have hcover (a : Fin n) : (∃ b, L b = a) ∨ ∃ b, R b = a := by
    obtain ⟨z, rfl⟩ := e.surjective a
    refine Fin.addCases (motive := fun z => (∃ b, L b = e z) ∨ ∃ b, R b = e z)
      (fun b => Or.inl ⟨b, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) z
  have hl (m : ℕ) (a : Fin i) : (σ ^ m) (L a) = L ((finRotate i ^ m) a) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; exact hleft _
  have hr (m : ℕ) (a : Fin j) : (σ ^ m) (R a) = R ((finRotate j ^ m) a) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; exact hright _
  have hcross (a : Fin i) (b : Fin j) : ¬ σ.SameCycle (L a) (R b) := by
    intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    rw [hl] at hm
    exact hdisj _ _ hm
  have hB (a : Fin i) : (cyclePartition σ).part (L a) = B := by
    ext x
    rw [mem_cyclePartition_part_iff]
    obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := hcover x
    · obtain ⟨m, hm⟩ := (sameCycle_rotate a b).exists_nat_pow_eq
      simp only [B, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun _ => ⟨b, rfl⟩, fun _ => ⟨(m : ℤ), by rw [zpow_natCast, hl, hm]⟩⟩
    · simp only [B, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun h => (hcross a b h).elim, fun ⟨u, h⟩ => (hdisj u b h).elim⟩
  have hC (a : Fin j) : (cyclePartition σ).part (R a) = C := by
    ext x
    rw [mem_cyclePartition_part_iff]
    obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := hcover x
    · simp only [C, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun h => (hcross b a h.symm).elim, fun ⟨u, h⟩ => (hdisj b u h.symm).elim⟩
    · obtain ⟨m, hm⟩ := (sameCycle_rotate a b).exists_nat_pow_eq
      simp only [C, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun _ => ⟨b, rfl⟩, fun _ => ⟨(m : ℤ), by rw [zpow_natCast, hr, hm]⟩⟩
  let a₀ : Fin i := ⟨0, hi⟩
  let b₀ : Fin j := ⟨0, hj⟩
  have hne : B ≠ C := by
    intro he
    have hc : L a₀ ∈ C := by rw [← he]; exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hc
    exact hdisj a₀ b hb.symm
  refine ⟨B, C, hne, by simp [B], by simp [C], ?_⟩
  ext D
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hm
    obtain ⟨a, ha⟩ := (cyclePartition σ).nonempty_of_mem_parts hm
    have he := (cyclePartition σ).part_eq_of_mem hm ha
    obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := hcover a
    · exact Or.inl (he.symm.trans (hB b))
    · exact Or.inr (he.symm.trans (hC b))
  · rintro (rfl | rfl)
    · rw [← hB a₀]; exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ _)
    · rw [← hC b₀]; exact (cyclePartition σ).part_mem.mpr (Finset.mem_univ _)

private theorem cycleParts_after_first_swap {n : ℕ} (a b : Fin n) (hab : a.val < b.val) :
    ∃ B C : Finset (Fin n), B ≠ C ∧ B.card = b.val - a.val ∧ C.card = n - (b.val - a.val) ∧
      (cyclePartition (finRotate n * Equiv.swap a b)).parts = {B, C} := by
  have hb := b.isLt
  let i := b.val - a.val
  let j := n - i
  have hi : 0 < i := by omega
  have hj : 0 < j := by omega
  have hsum : i + j = n := by omega
  let : NeZero n := ⟨by omega⟩
  let s : Fin n := ⟨a.val + 1, by omega⟩
  let e₀ : Fin (i + j) ≃ Fin n :=
    ⟨Fin.cast hsum, Fin.cast hsum.symm, by intro x; rfl, by intro x; rfl⟩
  let e : Fin (i + j) ≃ Fin n := e₀.trans (Equiv.addRight s)
  have he (k : Fin (i + j)) : e k = Fin.cast hsum k + s := rfl
  have ha' : e ⟨i + j - 1, by omega⟩ = a := by
    apply Fin.ext
    rw [he, Fin.val_add_eq_ite]
    simp only [Fin.val_cast, s]
    rw [ite_eq_left (by omega)]
    omega
  have hb' : e ⟨i - 1, by omega⟩ = b := by
    apply Fin.ext
    rw [he, Fin.val_add_eq_ite]
    simp only [Fin.val_cast, s]
    rw [ite_eq_right (by omega)]
    omega
  have hc (k : Fin (i + j)) : finRotate n (e k) = e (finRotate (i + j) k) := by
    have hrot (m : ℕ) [NeZero m] (z : Fin m) : finRotate m z = z + 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
      exact finRotate_apply z
    have hcast : finRotate n (Fin.cast hsum k) = Fin.cast hsum (finRotate (i + j) k) := by
      apply Fin.ext
      simp only [rotate_value, Fin.val_cast, hsum]
    rw [he, he, ← hcast, hrot, hrot]
    ac_rfl
  have hcomm (k : Fin (i + j)) :
      (finRotate n * Equiv.swap a b) (e k) = e (intervalCycle i j hi hj k) := by
    simp only [intervalCycle, Equiv.Perm.mul_apply, ← ha', ← hb',
      ← Function.Injective.map_swap e.injective, hc]
  exact cycleParts_of_two_intervals hi hj e _
    (fun k => (hcomm _).trans (congrArg e (intervalCycle_apply_left hi hj k)))
    (fun k => (hcomm _).trans (congrArg e (intervalCycle_apply_right hi hj k)))

private def firstSwapFiberEquiv {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) (hab : a ≠ b)
    (hc : (cyclePartition (finRotate n * Equiv.swap a b)).parts.card = 2) :
    {f : MinimalFactorization (finRotate n) // firstTransposition f = Equiv.swap a b} ≃
      MinimalFactorization (finRotate n * Equiv.swap a b) := by
  let τ := Equiv.swap a b
  let γ := finRotate n
  have hτ : τ * τ = 1 := Equiv.swap_mul_self _ _
  have splitWord (f : {f : MinimalFactorization (finRotate n) // firstTransposition f = τ}) :
      f.1.1.1 = τ :: f.1.1.1.drop 1 := by
    have hlen := longCycleWordLength (by omega : 2 ≤ n) f.1
    have hf := f.2
    change f.1.1.1.headD 1 = τ at hf
    cases h : f.1.1.1 with
    | nil => simp [h] at hlen; omega
    | cons t w =>
      rw [h] at hf
      change t = τ at hf
      simp [hf]
  let forward (f : {f : MinimalFactorization (finRotate n) // firstTransposition f = τ}) :
      MinimalFactorization (γ * τ) := by
    refine ⟨⟨f.1.1.1.drop 1, ?_⟩, ?_, ?_⟩
    · rw [List.length_drop, longCycleWordLength (by omega : 2 ≤ n), hc]
      omega
    · exact fun t ht => f.1.2.1 t (List.mem_of_mem_drop ht)
    · have hp := f.1.2.2
      rw [splitWord f, List.reverse_cons, List.prod_append, List.prod_singleton] at hp
      change (f.1.1.1.drop 1).reverse.prod = γ * τ
      calc
        _ = (f.1.1.1.drop 1).reverse.prod * (τ * τ) := by rw [hτ, mul_one]
        _ = γ * τ := by rw [← mul_assoc, hp]
  let backward (f : MinimalFactorization (γ * τ)) :
      {f : MinimalFactorization (finRotate n) // firstTransposition f = τ} := by
    refine ⟨⟨⟨τ :: f.1.1, ?_⟩, ?_, ?_⟩, rfl⟩
    · rw [List.length_cons, f.1.2, hc, longCyclePartCount (by omega : 2 ≤ n)]
      omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Equiv.Perm.swap_isSwap_iff.mpr hab
      · exact f.2.1 _ ht
    · rw [List.reverse_cons, List.prod_append, List.prod_singleton, f.2.2, mul_assoc, hτ, mul_one]
  exact ⟨forward, backward, fun f => Subtype.ext (Subtype.ext (Subtype.ext (splitWord f).symm)),
    fun f => Subtype.ext (Subtype.ext rfl)⟩

private theorem firstTransposition_mass {n : ℕ} (hn : 3 ≤ n) (a b : Fin n)
    (hab : a.val < b.val) :
    ((uniformFactorizationPMF n).map firstTransposition) (Equiv.swap a b) =
      ((((Nat.factorial (n - 2) : ℝ≥0) / (n : ℝ≥0) ^ (n - 2)) *
        factorizationWeight (b.val - a.val) *
        factorizationWeight (n - (b.val - a.val)) : ℝ≥0) : ℝ≥0∞) := by
  classical
  obtain ⟨B, C, hne, hB, hC, hparts⟩ := cycleParts_after_first_swap a b hab
  have hcount : (cyclePartition (finRotate n * Equiv.swap a b)).parts.card = 2 := by
    rw [hparts, Finset.card_pair hne]
  have hcard := card_minimalFactorization (finRotate n * Equiv.swap a b)
  rw [hcount, hparts, Finset.prod_pair hne, hB, hC] at hcard
  let S : Set (MinimalFactorization (finRotate n)) := {f | firstTransposition f = Equiv.swap a b}
  have hsum : ((uniformFactorizationPMF n).map firstTransposition) (Equiv.swap a b) =
      ∑' f : S, uniformFactorizationPMF n f.1 := by
    rw [PMF.map_apply, tsum_subtype]
    apply tsum_congr
    intro f
    by_cases h : firstTransposition f = Equiv.swap a b
    · rw [ite_eq_left h.symm, Set.indicator_of_mem (show f ∈ S from h)]
    · rw [ite_eq_right (Ne.symm h), Set.indicator_of_notMem (show f ∉ S from h)]
  have he := Fintype.card_congr (firstSwapFiberEquiv hn a b (by
    intro h; rw [h] at hab; exact (lt_irrefl _ hab)) hcount)
  rw [hsum]
  simp_rw [uniformFactorizationPMF_apply]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ((Fintype.card S : ℕ) : ℝ≥0∞) * _ = _
  rw [show Fintype.card S = Fintype.card (MinimalFactorization (finRotate n * Equiv.swap a b)) from he]
  rw [← ENNReal.coe_natCast, hcard]
  have hn0 : (n : ℝ≥0) ^ (n - 2) ≠ 0 := by positivity
  simp only [ENNReal.coe_mul, ENNReal.coe_div hn0, ENNReal.coe_pow, ENNReal.coe_natCast]
  rw [div_eq_mul_inv]
  ac_rfl

/-- Corollary 1.2(ii): the first-transposition mass at its two given endpoints. -/
theorem corollary1_2_ii_law {n a i : ℕ} (hn : 3 ≤ n) (ha : 1 ≤ a) (hi : 1 ≤ i)
    (hai : a + i ≤ n) :
    ((uniformFactorizationPMF n).map firstTransposition)
        (Equiv.swap ⟨a - 1, by omega⟩ ⟨a + i - 1, by omega⟩) =
      (((((Nat.factorial (n - 2) : ℝ≥0) / (n : ℝ≥0) ^ (n - 2)) *
        factorizationWeight i * factorizationWeight (n - i) : ℝ≥0)) : ℝ≥0∞) := by
  have h := firstTransposition_mass hn (⟨a - 1, by omega⟩ : Fin n)
    (⟨a + i - 1, by omega⟩ : Fin n) (by change a - 1 < a + i - 1; omega)
  simpa only [show a + i - 1 - (a - 1) = i by omega] using h

end

local instance {n : ℕ} : MeasurableSpace (MinimalFactorization (finRotate n)) := ⊤
local instance {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

private def swapAtGap {n i : ℕ} (a : Fin (n - i)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨a.val, by have := a.isLt; omega⟩ ⟨a.val + i, by have := a.isLt; omega⟩

private theorem swapAtGap_injective {n i : ℕ} (hi : 0 < i) :
    Function.Injective (swapAtGap (n := n) (i := i)) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have hsup := congrArg Equiv.Perm.support h
  have ea : (⟨a.val, by omega⟩ : Fin n) ≠ ⟨a.val + i, by omega⟩ := by
    intro he
    have := congrArg Fin.val he
    change a.val = a.val + i at this
    omega
  have eb : (⟨b.val, by omega⟩ : Fin n) ≠ ⟨b.val + i, by omega⟩ := by
    intro he
    have := congrArg Fin.val he
    change b.val = b.val + i at this
    omega
  simp only [swapAtGap, Equiv.Perm.support_swap ea, Equiv.Perm.support_swap eb] at hsup
  have hab : (⟨a.val, by omega⟩ : Fin n) ∈ ({⟨b.val, by omega⟩, ⟨b.val + i, by omega⟩} :
      Finset (Fin n)) := by rw [← hsup]; simp
  have hba : (⟨b.val, by omega⟩ : Fin n) ∈ ({⟨a.val, by omega⟩, ⟨a.val + i, by omega⟩} :
      Finset (Fin n)) := by rw [hsup]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at hab hba
  exact Fin.ext (by omega)

private theorem gapEvent_mass {n i : ℕ} (hn : 3 ≤ n) (hi : 0 < i) :
    ((uniformFactorizationPMF n).toMeasure (firstTranspositionGapEvent i)).toReal =
      ((n - i : ℕ) : ℝ) * (((n - 2).factorial : ℝ) / (n : ℝ) ^ (n - 2) *
        (factorizationWeight i : ℝ) * (factorizationWeight (n - i) : ℝ)) := by
  classical
  let e := swapAtGap (n := n) (i := i)
  have he : firstTranspositionGapEvent (n := n) i = firstTransposition ⁻¹' Set.range e := by
    ext f
    constructor
    · rintro ⟨a, b, hs, hab, hgap⟩
      have ha := a.isLt
      have hb := b.isLt
      refine ⟨⟨a.val, by omega⟩, ?_⟩
      change Equiv.swap a ⟨a.val + i, by omega⟩ = firstTransposition f
      rw [hs, show (⟨a.val + i, by omega⟩ : Fin n) = b from Fin.ext (by change a.val + i = b.val; omega)]
    · rintro ⟨a, h⟩
      have ha := a.isLt
      exact ⟨⟨a.val, by omega⟩, ⟨a.val + i, by omega⟩, h.symm, by change a.val < a.val + i; omega,
        by change a.val + i - a.val = i; omega⟩
  have he' : (↑(Finset.univ.image e) : Set (Equiv.Perm (Fin n))) = Set.range e := by simp
  rw [he, ← PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (by trivial),
    ← he', PMF.toMeasure_apply_finset]
  -- Express the sum on the image using the injective list of possible lesser endpoints.
  rw [Finset.sum_image (swapAtGap_injective hi).injOn]
  have hw (a : Fin (n - i)) :
      ((uniformFactorizationPMF n).map firstTransposition) (e a) =
        (((((n - 2).factorial : ℝ≥0) / (n : ℝ≥0) ^ (n - 2)) *
          factorizationWeight i * factorizationWeight (n - i) : ℝ≥0) : ℝ≥0∞) := by
    have ha := a.isLt
    have h := firstTransposition_mass hn (⟨a.val, by omega⟩ : Fin n)
      (⟨a.val+i, by omega⟩ : Fin n) (by change a.val < a.val + i; omega)
    simpa [e, swapAtGap] using h
  change (∑ a : Fin (n - i), ((uniformFactorizationPMF n).map firstTransposition) (e a)).toReal = _
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal, NNReal.coe_mul,
    NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]

private theorem factorizationWeight_real (k : ℕ) :
    (factorizationWeight k : ℝ) = (k : ℝ) ^ (k - 2) / ((k - 1).factorial : ℝ) := by
  simp [factorizationWeight]

/-- Corollary 1.2(ii): the fixed-gap masses converge to the Borel probabilities. -/
theorem corollary1_2_ii_borel {i : ℕ} (hi : 1 ≤ i) :
    Tendsto
      (fun n => ((uniformFactorizationPMF n).toMeasure
        (firstTranspositionGapEvent i)).toReal)
      atTop
      (𝓝 (((i : ℝ) ^ (i - 2) / (Nat.factorial (i - 1) : ℝ)) *
        Real.exp (-(i : ℝ)))) := by
  let b (n : ℕ) : ℝ := 1 - (i : ℝ) / n
  let F (n : ℕ) : ℝ := ∏ j ∈ Finset.range (i - 1), (1 - ((i : ℝ) - j) / n)
  have oneSub (q : ℝ) : Tendsto (fun n : ℕ => 1 - q / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat q)
  have hF : Tendsto F atTop (𝓝 1) := by
    simpa only [Finset.prod_const_one] using
      tendsto_finsetProd (Finset.range (i - 1)) (fun j _ => oneSub ((i : ℝ) - j))
  have hb : Tendsto (fun n => b n ^ n) atTop (𝓝 (Real.exp (-(i : ℝ)))) := by
    simpa only [neg_div, ← sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-(i : ℝ))
  have hden : Tendsto (fun n => b n ^ (i + 1)) atTop (𝓝 1) := by
    simpa only [one_pow] using (oneSub (i : ℝ)).pow (i + 1)
  have hp := hb.div hden one_ne_zero
  rw [div_one, Pi.div_def] at hp
  have hp' : Tendsto (fun n => b n ^ (n - i - 1)) atTop (𝓝 (Real.exp (-(i : ℝ)))) := by
    apply hp.congr'
    filter_upwards [eventually_ge_atTop (i + 2)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hbn : b n ≠ 0 := by
      have hi' : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
      exact (sub_pos.mpr ((div_lt_one hn0).mpr hi')).ne'
    conv_lhs =>
      arg 1
      arg 2
      rw [show n = (n - i - 1) + (i + 1) by omega]
    rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ hbn)]
  have h := (hF.mul hp').const_mul (factorizationWeight i : ℝ)
  rw [one_mul, factorizationWeight_real] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (i + 3)] with n hn
  have hn3 : 3 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hfac : (n - 2).factorial =
      (n - i - 1).factorial * (n - i).ascFactorial (i - 1) := by
    have h := (Nat.factorial_mul_ascFactorial (n - i - 1) (i - 1)).symm
    rwa [show n - i - 1 + 1 = n - i by omega, show n - i - 1 + (i - 1) = n - 2 by omega] at h
  have hb' : b n = ((n - i : ℕ) : ℝ) / n := by
    dsimp only [b]
    rw [Nat.cast_sub (by omega : i ≤ n), sub_div, div_self hn0]
  have hF' : F n = ((n - i).ascFactorial (i - 1) : ℝ) / (n : ℝ) ^ (i - 1) := by
    dsimp only [F]
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    conv_rhs =>
      arg 2
      rw [← Finset.card_range (i - 1), ← Finset.prod_const]
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    push_cast [Nat.cast_sub (by omega : i ≤ n)]
    rw [add_div, sub_div, sub_div, div_self hn0]
    ring
  rw [gapEvent_mass hn3 hi, factorizationWeight_real i, factorizationWeight_real (n - i), hb', hF', hfac, Nat.cast_mul,
    div_pow, show n - 2 = (i - 1) + (n - i - 1) by omega, pow_add,
    show n - i - 1 = (n - i - 2) + 1 by omega, pow_succ]
  field_simp [hn0]


section
open Set BGW.LocallyFinite

private noncomputable def gapMass (n i : ℕ) : ℝ≥0∞ :=
  (uniformFactorizationPMF n).toMeasure (firstTranspositionGapEvent i)

private noncomputable def borelMass (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((factorizationWeight i : ℝ) * Real.exp (-(i : ℝ)))

private theorem gapMass_tendsto {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun n => gapMass n i) atTop (𝓝 (borelMass i)) := by
  apply (ENNReal.tendsto_toReal_iff (f := fun n => gapMass n i)
    (fun _ => measure_ne_top _ _) (show borelMass i ≠ ∞ from ENNReal.ofReal_ne_top)).mp
  have hnonneg : 0 ≤ (factorizationWeight i : ℝ) * Real.exp (-(i : ℝ)) :=
    mul_nonneg (NNReal.coe_nonneg _) (Real.exp_pos _).le
  rw [borelMass, ENNReal.toReal_ofReal hnonneg, factorizationWeight_real]
  exact corollary1_2_ii_borel hi

private theorem poisson_one_mean : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure 1) = 1 := by
  have h : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) *
      (poissonMeasure 1 {k + 1}).toReal) 1 := by
    convert hasSum_one_poissonMeasure (1 : ℝ≥0) using 1
    funext k
    rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity), Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hs : HasSum (fun k : ℕ => (k : ℝ) * (poissonMeasure 1 {k}).toReal) 1 := by
    simpa using (hasSum_nat_add_iff 1
      (f := fun k : ℕ => (k : ℝ) * (poissonMeasure 1 {k}).toReal)).mp h
  rw [lintegral_countable', ← ENNReal.ofReal_one, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  congr 1
  funext k
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem poisson_one_size_mass {i : ℕ} (hi : 1 ≤ i) :
    bienaymeLaw (poissonMeasure 1) (sizeEvent i) = borelMass i := by
  rw [PoissonCayleyAux.poisson_sizeEvent, borelMass, factorizationWeight_real,
    ← Real.exp_nat_mul]
  have hw := PoissonCayleyAux.sum_wt_size_mul i hi
  rw [← eq_div_iff (by positivity)] at hw
  rw [hw, show (i : ℝ) * -1 = -(i : ℝ) by ring]
  congr 1
  rcases eq_or_lt_of_le hi with rfl | hi2
  · norm_num
  have hf : (i.factorial : ℝ) = i * (i - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega : i ≠ 0), Nat.cast_mul]
  rw [hf, show i - 1 = i - 2 + 1 by omega, pow_succ]
  field_simp

private theorem borelMass_total : (∑' i : ℕ, borelMass (i + 1)) = 1 := by
  have hne : poissonMeasure 1 {1} ≠ 1 := by
    rw [poissonMeasure_singleton]
    norm_num
  have h := tsum_weight_eq_one (poissonMeasure 1) poisson_one_mean.le hne
  rw [← ENNReal.tsum_fiberwise _ PlaneTree.size] at h
  have he (i : ℕ) :
      (∑' t : PlaneTree.size ⁻¹' ({i} : Set ℕ), t.1.weight (fun d => poissonMeasure 1 {d})) =
        bienaymeLaw (poissonMeasure 1) (sizeEvent i) := by
    rw [bienaymeLaw_sizeEvent]
    change (∑' t : {t : PlaneTree | t.size = i}, _) = _
    rw [tsum_subtype]
    apply tsum_congr fun t => ?_
    by_cases ht : t.size = i <;> simp [ht]
  simp_rw [he] at h
  rw [tsum_eq_zero_add' ENNReal.summable, sizeEvent_zero, measure_empty, zero_add] at h
  simpa only [poisson_one_size_mass (Nat.succ_pos _)] using h

private noncomputable def grid (n i : ℕ) (u : unitInterval) : ℝ :=
  (⌊((n - i : ℕ) : ℝ) * (u : ℝ)⌋₊ : ℝ) / n

private theorem grid_measurable (n i : ℕ) : Measurable (grid n i) := by
  unfold grid
  fun_prop

private theorem grid_tendsto (i : ℕ) (u : unitInterval) :
    Tendsto (fun n => grid n i u) atTop (𝓝 (u : ℝ)) := by
  have hdist (n : ℕ) (hn : i + 1 ≤ n) :
      dist (grid n i u) (u : ℝ) ≤ ((i : ℝ) + 1) / n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (n - i)) u.2.1)
    have h₂ := Nat.lt_floor_add_one (((n - i : ℕ) : ℝ) * u.val)
    rw [Nat.cast_sub (by omega : i ≤ n)] at h₁ h₂
    unfold grid
    rw [Real.dist_eq, abs_le]
    constructor
    · have h := mul_le_mul_of_nonneg_left u.2.2 (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
      rw [Nat.cast_sub (by omega : i ≤ n)]
      field_simp [hn'.ne']
      linarith
    · have h := mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) u.2.1
      have hh : grid n i u ≤ (u : ℝ) := by
        unfold grid
        apply (div_le_iff₀ hn').mpr
        rw [Nat.cast_sub (by omega : i ≤ n)]
        linarith
      exact (sub_nonpos.mpr hh).trans (by positivity)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_ge_atTop (i + 1)).mono hdist)
    (tendsto_const_div_atTop_nhds_zero_nat _)

private noncomputable def gridSelected (n i : ℕ) (S : Set ℝ) : Finset (Fin (n - i)) := by
  classical
  exact Finset.univ.filter fun a => ((a.val : ℝ) / n) ∈ S

private theorem grid_mass {n i : ℕ} (hi : i < n) (S : Set ℝ) :
    (volume : Measure unitInterval) (grid n i ⁻¹' S) =
      ((gridSelected n i S).card : ℝ≥0∞) / (n - i : ℕ) := by
  classical
  let m := n - i
  have hm : 0 < m := Nat.sub_pos_of_lt hi
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let cell (a : Fin m) : Set unitInterval := {u | ⌊(m : ℝ) * (u : ℝ)⌋₊ = a.val}
  have hc (a : Fin m) : volume (cell a) = (m : ℝ≥0∞)⁻¹ := by
    let l : unitInterval := ⟨(a.val : ℝ) / m, by
      exact ⟨by positivity, (div_le_one hmR).mpr (by exact_mod_cast a.isLt.le)⟩⟩
    let r : unitInterval := ⟨((a.val : ℝ) + 1) / m, by
      exact ⟨by positivity, (div_le_one hmR).mpr (by exact_mod_cast Nat.succ_le_of_lt a.isLt)⟩⟩
    have he : cell a = Ico l r := by
      ext u
      rw [show u ∈ cell a ↔ ⌊(m : ℝ) * (u : ℝ)⌋₊ = a.val from Iff.rfl,
        Nat.floor_eq_iff (mul_nonneg hmR.le u.2.1), Set.mem_Ico]
      change _ ↔ (a.val : ℝ) / m ≤ u.val ∧ u.val < ((a.val : ℝ) + 1) / m
      rw [div_le_iff₀ hmR, lt_div_iff₀ hmR, mul_comm u.val]
    rw [he, unitInterval.volume_Ico]
    change ENNReal.ofReal (((a.val : ℝ) + 1) / m - (a.val : ℝ) / m) = _
    rw [← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos hmR,
      ENNReal.ofReal_natCast]
  have hme (a : Fin m) : MeasurableSet (cell a) :=
    (measurableSet_singleton a.val).preimage (by fun_prop)
  have he : (grid n i ⁻¹' S) =ᵐ[(volume : Measure unitInterval)]
      ⋃ a ∈ gridSelected n i S, cell a := by
    have hae : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by simp [ae_iff]
    filter_upwards [hae] with u hu
    have hu1 : u.val < 1 := lt_of_le_of_ne u.2.2 (fun h => hu (Subtype.ext h))
    have hfloor : ⌊(m : ℝ) * u.val⌋₊ < m :=
      (Nat.floor_lt (mul_nonneg hmR.le u.2.1)).mpr
        (by simpa using mul_lt_mul_of_pos_left hu1 hmR)
    apply propext
    simp only [Set.mem_preimage, Set.mem_iUnion, gridSelected, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨⟨_, hfloor⟩, h, rfl⟩
    · rintro ⟨a, ha, he⟩
      change ⌊(m : ℝ) * u.val⌋₊ = a.val at he
      simpa only [grid, ← show m = n - i from rfl, he] using ha
  have hdis : PairwiseDisjoint (↑(gridSelected n i S)) cell := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr ?_
    intro u ha hb
    exact hab (Fin.ext (ha.symm.trans hb))
  rw [measure_congr he, measure_biUnion_finset hdis (fun a _ => hme a)]
  simp [hc, div_eq_mul_inv, m, nsmul_eq_mul]

private theorem sortedSwap_inj {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : Equiv.swap a b = Equiv.swap c d) : a = c ∧ b = d := by
  classical
  have hh := congrArg (fun τ : Equiv.Perm (Fin n) => (τ.support : Set (Fin n))) h
  simp only [Equiv.Perm.support_swap hab.ne, Equiv.Perm.support_swap hcd.ne,
    Finset.coe_insert, Finset.coe_singleton, Set.pair_eq_pair_iff] at hh
  rcases hh with hh | ⟨rfl, rfl⟩
  · exact hh
  · exact (lt_asymm hab hcd).elim

private theorem gapEvent_disjoint (n : ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (firstTranspositionGapEvent (n := n) i) (firstTranspositionGapEvent j) := by
  apply Set.disjoint_left.mpr
  rintro f ⟨a, b, hab, alt, hg⟩ ⟨c, d, hcd, clt, hh⟩
  obtain ⟨rfl, rfl⟩ := sortedSwap_inj alt clt (hab.symm.trans hcd)
  exact h (hg.symm.trans hh)

private theorem lowerNormalized_of_swap {n : ℕ} (f : MinimalFactorization (finRotate n))
    {a b : Fin n} (h : firstTransposition f = Equiv.swap a b) (hab : a < b) :
    firstTranspositionLowerNormalized f = (a.val : ℝ) / n := by
  classical
  rw [firstTranspositionLowerNormalized, firstTranspositionLower, h,
    Equiv.Perm.support_swap hab.ne, Finset.sort_insert _ (by simpa using hab.le)
      (by simpa using hab.ne), Finset.sort_singleton]
  rfl

private theorem swapImage_mass {n i : ℕ} (hn : 3 ≤ n) (hi : 0 < i)
    (T : Finset (Fin (n - i))) :
    (uniformFactorizationPMF n).toMeasure
        (firstTransposition ⁻¹' ↑(T.image swapAtGap)) =
      (T.card : ℝ≥0∞) * (((((n - 2).factorial : ℝ≥0) / (n : ℝ≥0) ^ (n - 2)) *
        factorizationWeight i * factorizationWeight (n - i) : ℝ≥0) : ℝ≥0∞) := by
  classical
  rw [← PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (by trivial),
    PMF.toMeasure_apply_finset, Finset.sum_image (swapAtGap_injective hi).injOn]
  have hw (a : Fin (n - i)) :
      ((uniformFactorizationPMF n).map firstTransposition) (swapAtGap a) =
        (((((n - 2).factorial : ℝ≥0) / (n : ℝ≥0) ^ (n - 2)) *
          factorizationWeight i * factorizationWeight (n - i) : ℝ≥0) : ℝ≥0∞) := by
    have ha := a.isLt
    have h := firstTransposition_mass hn (⟨a.val, by omega⟩ : Fin n)
      (⟨a.val + i, by omega⟩ : Fin n) (by change a.val < a.val + i; omega)
    simpa [swapAtGap] using h
  simp only [hw, Finset.sum_const, nsmul_eq_mul]

private theorem gap_grid_mass {n i : ℕ} (hn : 3 ≤ n) (hi : 0 < i) (S : Set ℝ) :
    (uniformFactorizationPMF n).toMeasure
        (firstTranspositionGapEvent i ∩ firstTranspositionLowerNormalized ⁻¹' S) =
      gapMass n i * (volume : Measure unitInterval) (grid n i ⁻¹' S) := by
  classical
  have he (S : Set ℝ) :
      firstTranspositionGapEvent (n := n) i ∩ firstTranspositionLowerNormalized ⁻¹' S =
        firstTransposition ⁻¹' (↑((gridSelected n i S).image swapAtGap) : Set (Equiv.Perm (Fin n))) := by
    ext f
    change f ∈ _ ↔ firstTransposition f ∈ (gridSelected n i S).image swapAtGap
    constructor
    · rintro ⟨⟨a, b, hab, alt, hg⟩, hs⟩
      have hb := b.isLt
      have ha := a.isLt
      refine Finset.mem_image.mpr ⟨(⟨a.val, by omega⟩ : Fin (n - i)), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        exact lowerNormalized_of_swap f hab alt ▸ hs
      · change Equiv.swap a ⟨a.val + i, by omega⟩ = firstTransposition f
        rw [hab, show (⟨a.val + i, by omega⟩ : Fin n) = b from
          Fin.ext (by change a.val + i = b.val; omega)]
    · intro h
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
      have hal := a.isLt
      let x : Fin n := ⟨a.val, by omega⟩
      let y : Fin n := ⟨a.val + i, by omega⟩
      have hx : x < y := by change a.val < a.val + i; omega
      have hx' : y.val - x.val = i := by change a.val + i - a.val = i; omega
      have hh : firstTransposition f = Equiv.swap x y := heq.symm
      refine ⟨⟨x, y, hh, hx, hx'⟩, ?_⟩
      change firstTranspositionLowerNormalized f ∈ S
      rw [lowerNormalized_of_swap f hh hx]
      exact (Finset.mem_filter.mp ha).2
  have hall : gapMass n i =
      (uniformFactorizationPMF n).toMeasure (firstTransposition ⁻¹' (↑(Finset.univ.image (swapAtGap (n := n) (i := i))) :
        Set (Equiv.Perm (Fin n)))) := by
    simpa [gapMass, gridSelected] using congrArg (fun U : Set (MinimalFactorization (finRotate n)) =>
      (uniformFactorizationPMF n).toMeasure U) (he Set.univ)
  rw [he, hall, swapImage_mass hn hi, swapImage_mass hn hi, Finset.card_univ, Fintype.card_fin]
  by_cases hin : i < n
  · rw [grid_mass hin]
    simp only [div_eq_mul_inv]
    have h0 : ((n - i : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n - i ≠ 0 by omega)
    calc
      _ = _ * (((n - i : ℕ) : ℝ≥0∞) * ((n - i : ℕ) : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), mul_one]
      _ = _ := by ac_rfl
  · have hzero : n - i = 0 := by omega
    have hc : (gridSelected n i S).card = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hzero] using Finset.card_le_univ (gridSelected n i S))
    simp [hc, hzero]

private theorem gap_integral_le {n : ℕ} (hn : 3 ≤ n) (S : Set ℝ) (hS : MeasurableSet S) :
    (∑' i : ℕ, gapMass n (i + 1) * (volume : Measure unitInterval) (grid n (i + 1) ⁻¹' S)) ≤
      ((uniformFactorizationLaw n).map firstTranspositionLowerNormalized : Measure ℝ) S := by
  classical
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply Measurable.of_discrete hS]
  let E (i : ℕ) : Set (MinimalFactorization (finRotate n)) :=
    firstTranspositionGapEvent (i + 1) ∩ firstTranspositionLowerNormalized ⁻¹' S
  have hdis : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    exact (gapEvent_disjoint n (Nat.succ_ne_succ_iff.mpr hij)).mono Set.inter_subset_left Set.inter_subset_left
  simp_rw [← gap_grid_mass hn (Nat.succ_pos _)]
  exact (tsum_meas_le_meas_iUnion_of_disjoint₀ _
    (As := E) (fun _ => (show MeasurableSet (E _) from trivial).nullMeasurableSet)
    (fun _ _ h => (hdis h).aedisjoint)).trans
    (measure_mono (iUnion_subset fun _ => Set.inter_subset_right))

/-- Corollary 1.2(ii): the smaller endpoint divided by the cycle length converges to the
uniform law on the unit interval. -/
theorem corollary1_2_ii_uniform :
    Tendsto
      (fun n => (uniformFactorizationLaw n).map firstTranspositionLowerNormalized)
      atTop (𝓝 uniformUnitIntervalLaw) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro S hS
  let μ : Measure (ℕ × unitInterval) := Measure.count.prod volume
  let f (n : ℕ) (x : ℕ × unitInterval) : ℝ≥0∞ :=
    Set.indicator (grid n (x.1 + 1) ⁻¹' S) (fun _ => gapMass n (x.1 + 1)) x.2
  let g (x : ℕ × unitInterval) : ℝ≥0∞ :=
    Set.indicator (Subtype.val ⁻¹' S) (fun _ => borelMass (x.1 + 1)) x.2
  have hf (n : ℕ) : Measurable (f n) := by
    apply measurable_from_prod_countable_right
    intro i
    change Measurable ((grid n (i + 1) ⁻¹' S).indicator
      (fun _ : unitInterval => gapMass n (i + 1)))
    exact measurable_const.indicator ((grid_measurable n (i + 1)) hS.measurableSet)
  have hg (x : ℕ × unitInterval) : g x ≤ liminf (fun n => f n x) atTop := by
    by_cases hx : (x.2 : ℝ) ∈ S
    · have h := (grid_tendsto (x.1 + 1) x.2).eventually (hS.mem_nhds hx)
      have ht : Tendsto (fun n => f n x) atTop (𝓝 (borelMass (x.1 + 1))) := by
        apply (gapMass_tendsto (Nat.succ_pos x.1)).congr'
        filter_upwards [h] with n hn
        dsimp only [f]
        rw [Set.indicator_of_mem (show x.2 ∈ grid n (x.1 + 1) ⁻¹' S from hn)]
      rw [ht.liminf_eq]
      exact le_of_eq (Set.indicator_of_mem (show x.2 ∈ Subtype.val ⁻¹' S from hx) _)
    · rw [show g x = 0 from Set.indicator_of_notMem (show x.2 ∉ Subtype.val ⁻¹' S from hx) _]
      exact bot_le
  have hgint : ∫⁻ x, g x ∂μ = (uniformUnitIntervalLaw : Measure ℝ) S := by
    have hm : Measurable g := by
      apply measurable_from_prod_countable_right
      intro i
      change Measurable ((Subtype.val ⁻¹' S).indicator
        (fun _ : unitInterval => borelMass (i + 1)))
      exact measurable_const.indicator (measurable_subtype_coe hS.measurableSet)
    rw [lintegral_prod _ hm.aemeasurable, lintegral_count]
    simp only [g, lintegral_indicator (measurable_subtype_coe hS.measurableSet),
      setLIntegral_const, ENNReal.tsum_mul_right, borelMass_total, one_mul]
    change _ = (volume : Measure unitInterval).map Subtype.val S
    rw [Measure.map_apply measurable_subtype_coe hS.measurableSet]
  have hfint : ∀ᶠ n in atTop, (∫⁻ x, f n x ∂μ) ≤
      ((uniformFactorizationLaw n).map firstTranspositionLowerNormalized : Measure ℝ) S := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [lintegral_prod _ (hf n).aemeasurable, lintegral_count]
    simpa only [f, lintegral_indicator ((grid_measurable n _) hS.measurableSet), setLIntegral_const]
      using gap_integral_le hn S hS.measurableSet
  rw [← hgint]
  exact ((lintegral_mono hg).trans (lintegral_liminf_le hf)).trans (liminf_le_liminf hfint)

end


end MinimalFactorizationsLongCycle.Proofs
