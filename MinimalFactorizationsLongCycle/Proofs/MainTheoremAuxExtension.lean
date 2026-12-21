/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductions
import BGW.Laminations.CadlagAux
import BGW.Laminations.ChordCrossing
import BGW.Laminations.FactorizationBrownianReductionsAuxChords
import Mathlib.Topology.Sets.VietorisTopology

/-!
# Forest prefix extension

The factorization chords are noncrossing. Compactness of the space of chord relations
gives a uniform bound for extensions near a maximal coding-excursion lamination.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open BGW.Combinatorics BGW.Combinatorics.NonCrossing
open BGW.Laminations BGW.Laminations.LongCycleFactorization

namespace MinimalFactorizationsLongCycle.Proofs.N11

private theorem frontTwo {n : ℕ} (f : MinimalFactorization (finRotate n))
    {s t : Equiv.Perm (Fin n)} (hs : s ∈ f.1.1) (ht : t ∈ f.1.1) (hne : s ≠ t) :
    ∃ g : MinimalFactorization (finRotate n), g.1.1.take 2 = [s,t] ∨ g.1.1.take 2 = [t,s] := by
  have move (s t : Equiv.Perm (Fin n)) (u v w : List (Equiv.Perm (Fin n)))
      (hw : f.1.1 = u ++ s :: (v ++ t :: w)) :
      ∃ g : MinimalFactorization (finRotate n), g.1.1.take 2 = [s,t] := by
    let conj (p x : Equiv.Perm (Fin n)) := p * x * p⁻¹
    let l := s :: t :: ((u.map (conj (t * s))) ++ v.map (conj t) ++ w)
    have hprod (p : Equiv.Perm (Fin n)) (a : List (Equiv.Perm (Fin n))) :
        (a.map (conj p)).reverse.prod = conj p a.reverse.prod := by
      induction a with
      | nil => simp [conj]
      | cons x a ih =>
        simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one, ih]
        unfold conj
        group
    have hmem {x : Equiv.Perm (Fin n)} (h : x ∈ u ∨ x ∈ v ∨ x ∈ w ∨ x = s ∨ x = t) :
        x.IsSwap := by
      apply f.2.1
      rw [hw]
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hconj {x : Equiv.Perm (Fin n)} (hx : x.IsSwap) (p : Equiv.Perm (Fin n)) :
        (conj p x).IsSwap := by
      obtain ⟨a,b,hab,rfl⟩ := hx
      refine ⟨p a, p b, p.injective.ne hab, ?_⟩
      unfold conj
      rw [Equiv.mul_swap_eq_swap_mul]
      group
    refine ⟨⟨⟨l, ?_⟩, ?_, ?_⟩, rfl⟩
    · rw [← f.1.2, hw]
      simp only [l, List.length_cons, List.length_append, List.length_map]
      omega
    · intro x hx
      simp only [l, List.mem_cons, List.mem_append, List.mem_map] at hx
      rcases hx with rfl | rfl | ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | hy)
      · exact hmem (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hmem (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact hconj (hmem (Or.inl hy)) _
      · exact hconj (hmem (Or.inr (Or.inl hy))) _
      · exact hmem (Or.inr (Or.inr (Or.inl hy)))
    · change l.reverse.prod = finRotate n
      rw [← f.2.2, hw]
      simp only [l, List.reverse_cons, List.reverse_append, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, hprod, conj]
      group
  obtain ⟨u, v, huv⟩ := List.append_of_mem hs
  rw [huv, List.mem_append, List.mem_cons] at ht
  rcases ht with ht | h | ht
  · obtain ⟨a, b, hab⟩ := List.append_of_mem ht
    obtain ⟨g, hg⟩ := move t s a b v (by rw [huv, hab, List.append_assoc]; rfl)
    exact ⟨g, Or.inr hg⟩
  · exact (hne h.symm).elim
  · obtain ⟨a, b, hab⟩ := List.append_of_mem ht
    obtain ⟨g, hg⟩ := move s t u a b (by rw [huv, hab])
    exact ⟨g, Or.inl hg⟩

private theorem alternating_absent {n : ℕ} (f : MinimalFactorization (finRotate n))
    {a b c d : Fin n} (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hs : Equiv.swap a b ∈ f.1.1) (ht : Equiv.swap c d ∈ f.1.1) : False := by
  have hab := hac.trans hcb
  have hcd := hcb.trans hbd
  have had := hab.trans hbd
  have hne : Equiv.swap a b ≠ Equiv.swap c d := by
    intro h
    have h' := DFunLike.congr_fun h a
    simp [Equiv.swap_apply_of_ne_of_ne hac.ne had.ne] at h'
    exact hab.ne h'.symm
  obtain ⟨g, hg | hg⟩ := frontTwo f hs ht hne
  all_goals
    let P := prefixPartition n 2 g
    have hp := prefixPartition_eq_cyclePartition n 2 g
    rw [hg] at hp
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.prod_cons, List.prod_nil, mul_one] at hp
    have hP := P.2
    have hmA : b ∈ P.1.part a := by
      change b ∈ (prefixPartition n 2 g).1.part a
      rw [hp, mem_cyclePartition_part_iff]
      exact ⟨1, by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
        hac.ne, had.ne, hcb.ne', hbd.ne]⟩
    have hmC : d ∈ P.1.part c := by
      change d ∈ (prefixPartition n 2 g).1.part c
      rw [hp, mem_cyclePartition_part_iff]
      exact ⟨1, by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
        hac.ne', hcb.ne, had.ne', hbd.ne']⟩
    have self (i : Fin n) : i ∈ P.1.part i := by
      change i ∈ (prefixPartition n 2 g).1.part i
      rw [hp, mem_cyclePartition_part_iff]
    have he := hP _ (P.1.part_mem.mpr (Finset.mem_univ a)) _
      (P.1.part_mem.mpr (Finset.mem_univ c)) a c b d hac hcb hbd (self a) hmA (self c) hmC
    have hmem : c ∈ P.1.part a := by rw [he]; exact self c
    change c ∈ (prefixPartition n 2 g).1.part a at hmem
    rw [hp, mem_cyclePartition_part_iff] at hmem
    obtain ⟨j, hj⟩ := hmem
    let σ := ((g.1.1.take 2).reverse.prod)
    have hmap : ∀ i : Fin n, i ∈ ({a,b} : Set (Fin n)) ↔ σ i ∈ ({a,b} : Set (Fin n)) := by
      intro i
      have ha' : σ a = b := by
        simp [σ, hg, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
          hac.ne, had.ne, hcb.ne', hbd.ne]
      have hb' : σ b = a := by
        simp [σ, hg, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne,
          hac.ne, had.ne, hcb.ne', hbd.ne]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr ha'
        · exact Or.inl hb'
      · rintro (hi | hi)
        · exact Or.inr (σ.injective (hi.trans hb'.symm))
        · exact Or.inl (σ.injective (hi.trans ha'.symm))
    have hbij : Set.BijOn σ ({a,b} : Set (Fin n)) ({a,b} : Set (Fin n)) :=
      ⟨fun i hi => (hmap i).mp hi, σ.injective.injOn,
        fun i hi => ⟨σ.symm i, (hmap _).mpr (by simpa using hi), σ.apply_symm_apply i⟩⟩
    have hz := (hbij.perm_zpow j).mapsTo
      (show a ∈ ({a,b} : Set (Fin n)) from Set.mem_insert _ _)
    change (σ ^ j) a ∈ ({a,b} : Set (Fin n)) at hz
    rw [show (σ ^ j) a = c by simpa [σ, hg] using hj] at hz
    simp [hac.ne', hcb.ne] at hz

private theorem labelTime_mono {n : ℕ} : StrictMono (labelTime (n := n)) := by
  intro i j h
  change ((i.val + 1 : ℕ) : ℝ) / n < ((j.val + 1 : ℕ) : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  exact (div_lt_div_iff_of_pos_right hn).mpr (by exact_mod_cast Nat.succ_lt_succ h)

private theorem factorization_nonCrossing {n : ℕ} (k : ℕ)
    (f : MinimalFactorization (finRotate n)) :
    NonCrossingFamily (factorizationChordRelation n k f) := by
  rintro p ⟨a,b,hab,hs,rfl⟩ q ⟨c,d,hcd,ht,rfl⟩
  have main (a b c d : Fin n) (hab : a < b) (hcd : c < d)
      (hs : Equiv.swap a b ∈ f.1.1) (ht : Equiv.swap c d ∈ f.1.1) :
      NonCrossingPair (labelTime a, labelTime b) (labelTime c, labelTime d) := by
    apply nonCrossingPair_of_ordered (labelTime_mono hab) (labelTime_mono hcd)
    have h : b ≤ c ∨ d ≤ a ∨ (a ≤ c ∧ d ≤ b) ∨ (c ≤ a ∧ b ≤ d) := by
      by_contra!
      rcases lt_or_ge a c with hac | hca
      · have : b < d := by omega
        exact alternating_absent f hac (by omega) this hs ht
      · have hca' : c < a := by omega
        exact alternating_absent f hca' (by omega) (by omega) ht hs
    rcases h with h | h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl (labelTime_mono.monotone h)
    · exact Or.inr (Or.inl (labelTime_mono.monotone h))
    · exact Or.inr (Or.inr (Or.inl ⟨labelTime_mono.monotone h₁, labelTime_mono.monotone h₂⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨labelTime_mono.monotone h₁, labelTime_mono.monotone h₂⟩))
  have hs' := List.mem_of_mem_take hs
  have ht' := List.mem_of_mem_take ht
  rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne hcd with hcd | hcd
  · exact main _ _ _ _ hab hcd hs' ht'
  · exact BrownianAux.nonCrossingPair_swap_right
      (main _ _ _ _ hab hcd hs' (by rwa [Equiv.swap_comm]))
  · exact BrownianAux.nonCrossingPair_swap_left
      (main _ _ _ _ hab hcd (by rwa [Equiv.swap_comm]) ht')
  · exact BrownianAux.nonCrossingPair_swap_left (BrownianAux.nonCrossingPair_swap_right
      (main _ _ _ _ hab hcd (by rwa [Equiv.swap_comm]) (by rwa [Equiv.swap_comm])))

private abbrev RelationCompact := NonemptyCompacts (unitInterval × unitInterval)

private theorem factorization_finite {n : ℕ} (k : ℕ)
    (g : MinimalFactorization (finRotate n)) : (factorizationChordRelation n k g).Finite :=
  (Set.finite_range fun q : Fin n × Fin n => (labelTime q.1, labelTime q.2)).subset
    (by rintro p ⟨a,b,_,_,rfl⟩; exact ⟨(a,b),rfl⟩)

private noncomputable def factorizationRelationCompact {n : ℕ} (k : ℕ)
    (g : MinimalFactorization (finRotate n)) : RelationCompact :=
  ⟨⟨insert (0,0) (factorizationChordRelation n k g),
    ((factorization_finite k g).insert _).isCompact⟩, Set.insert_nonempty _ _⟩

private def allTimes : NonemptyCompacts unitInterval :=
  ⟨⟨Set.univ, isCompact_univ⟩, Set.univ_nonempty⟩

private noncomputable def encode (R : RelationCompact) : NonemptyCompacts ClosedDisk :=
  (((R ⊔ ({(0,0)} : RelationCompact)) ×ˢ allTimes)).map
    BrownianAux.chordPoint BrownianAux.continuous_chordPoint

private theorem continuous_encode : Continuous encode := by
  have hsup : UniformContinuous (fun R : RelationCompact =>
      R ⊔ ({(0,0)} : RelationCompact)) :=
    uniformContinuous_id.sup_nonemptyCompacts uniformContinuous_const
  have hprod : UniformContinuous (fun R : RelationCompact =>
      (R ⊔ ({(0,0)} : RelationCompact)) ×ˢ allTimes) :=
    hsup.prod_nonemptyCompacts uniformContinuous_const
  have hmap := (CompactSpace.uniformContinuous_of_continuous BrownianAux.continuous_chordPoint)
    |>.nonemptyCompacts_map
  exact (hmap.comp hprod).continuous

private theorem coe_encode (R : RelationCompact) :
    (encode R : Set ClosedDisk) = codedSet (R : Set _) := by
  rw [encode, NonemptyCompacts.coe_map, NonemptyCompacts.coe_prod, NonemptyCompacts.coe_sup]
  ext z
  rw [BrownianAux.mem_codedSet_iff]
  change z ∈ BrownianAux.chordPoint '' (((R : Set _) ∪ {(0,0)}) ×ˢ Set.univ) ↔ _
  simp only [union_singleton, mem_image, mem_prod, mem_univ, and_true]
  constructor
  · rintro ⟨⟨p,u⟩, hp, rfl⟩
    exact ⟨p, hp, u, rfl⟩
  · rintro ⟨p,hp,u,rfl⟩
    exact ⟨(p,u), hp, rfl⟩

private theorem encode_factorization (n k : ℕ) (g : MinimalFactorization (finRotate n)) :
    encode (factorizationRelationCompact k g) = factorizationCompacts n k g := by
  apply NonemptyCompacts.ext
  rw [coe_encode]
  change codedSet (insert (0,0) (factorizationChordRelation n k g)) =
    closure (codedSet (factorizationChordRelation n k g))
  rw [(isCompact_codedSet_of_isClosed (factorization_finite k g).isClosed).isClosed.closure_eq]
  ext z
  simp only [BrownianAux.mem_codedSet_iff, insert_idem]

private theorem isClosed_compatible :
    IsClosed {z : (unitInterval × unitInterval) × (unitInterval × unitInterval) |
      NonCrossingPair z.1 z.2} := by
  apply IsSeqClosed.isClosed
  intro u x hu hux
  exact NonCrossingPair.of_tendsto ((continuous_fst.tendsto _).comp hux)
    ((continuous_snd.tendsto _).comp hux) hu

private theorem isClosed_noncrossing :
    IsClosed {R : RelationCompact | NonCrossingFamily (R : Set _)} := by
  have h := NonemptyCompacts.isClosed_subsets_of_isClosed isClosed_compatible
  have hprod : Continuous (fun R : RelationCompact => R ×ˢ R) :=
    (uniformContinuous_id.prod_nonemptyCompacts uniformContinuous_id).continuous
  convert h.preimage hprod using 1
  ext R
  simp only [mem_ofPred_eq, mem_preimage, NonemptyCompacts.coe_prod]
  exact ⟨fun h z hz => h _ hz.1 _ hz.2, fun h p hp q hq => h (show (p,q) ∈ _ from ⟨hp,hq⟩)⟩

private theorem encode_eq_of_extension {A B : RelationCompact}
    (hAB : A ≤ B) (hB : NonCrossingFamily (B : Set _)) {f : C(unitInterval, ℝ)}
    (hf : IsCodingExcursion f) (hfA : encode A = continuousCompacts f) :
    encode B = encode A := by
  apply NonemptyCompacts.ext
  rw [coe_encode, coe_encode]
  have hL : (continuousCompacts f : Set ClosedDisk) = codedSet A := by rw [← hfA, coe_encode]
  apply subset_antisymm
  · rw [← hL]
    exact AuxChords.codedSet_subset hf hL (fun p hp q hq => hB p hp q (hAB hq))
  · intro z hz
    obtain ⟨p,hp,u,rfl⟩ := BrownianAux.mem_codedSet_iff.mp hz
    apply BrownianAux.mem_codedSet_iff.mpr
    refine ⟨p, ?_, u, rfl⟩
    rcases hp with rfl | hp
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (hAB hp)

/-- Near a coding-excursion compact, extending the prefix moves its coded forest by
at most the given Hausdorff tolerance. -/
theorem exists_open_forest_extension {e : ℝ} (he : 0 < e) :
    ∃ U : Set (NonemptyCompacts ClosedDisk), IsOpen U ∧
      (∀ f, IsCodingExcursion f → continuousCompacts f ∈ U) ∧
      ∀ n k l (g : MinimalFactorization (finRotate n)), k ≤ l →
        factorizationCompacts n k g ∈ U →
        dist (factorizationCompacts n l g) (factorizationCompacts n k g) ≤ e := by
  let B : Set (RelationCompact × RelationCompact) :=
    {p | (p.1 ⊔ p.2) = p.2 ∧ NonCrossingFamily (p.2 : Set _) ∧
      e ≤ dist (encode p.2) (encode p.1)}
  have hB : IsClosed B := by
    have hs : Continuous (fun p : RelationCompact × RelationCompact => p.1 ⊔ p.2) :=
      NonemptyCompacts.uniformContinuous_sup.continuous
    exact (isClosed_eq hs continuous_snd).inter
      ((isClosed_noncrossing.preimage continuous_snd).inter
        (isClosed_le continuous_const ((continuous_encode.comp continuous_snd).dist
          (continuous_encode.comp continuous_fst))))
  let U := ( (encode ∘ Prod.fst) '' B )ᶜ
  refine ⟨U, (hB.isCompact.image (continuous_encode.comp continuous_fst)).isClosed.isOpen_compl,
    ?_, ?_⟩
  · rintro f hf ⟨⟨A,C⟩, ⟨hAC,hC,hfar⟩, h⟩
    have heq := encode_eq_of_extension (sup_eq_right.mp hAC) hC hf h
    change e ≤ dist (encode C) (encode A) at hfar
    rw [heq, dist_self] at hfar
    exact he.not_ge hfar
  · intro n k l g hkl hU
    let A := factorizationRelationCompact k g
    let C := factorizationRelationCompact l g
    rw [← encode_factorization] at hU
    rw [← encode_factorization, ← encode_factorization]
    apply le_of_not_ge
    intro hfar
    apply hU
    refine ⟨(A,C), ⟨sup_eq_right.mpr ?_, ?_, hfar⟩, rfl⟩
    · intro p hp
      change p ∈ insert (0,0) (factorizationChordRelation n k g) at hp
      change p ∈ insert (0,0) (factorizationChordRelation n l g)
      rcases hp with rfl | ⟨a,b,hab,hs,rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨a,b,hab,List.take_subset_take_left _ hkl hs,rfl⟩
    · rintro p (rfl | hp) q (rfl | hq)
      · exact nonCrossingPair_diagonal_left 0 _
      · exact nonCrossingPair_diagonal_left 0 _
      · exact (nonCrossingPair_diagonal_left 0 _).symm
      · exact factorization_nonCrossing l g p hp q hq

end MinimalFactorizationsLongCycle.Proofs.N11
