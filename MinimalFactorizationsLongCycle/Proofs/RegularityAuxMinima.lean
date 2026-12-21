/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.Proofs.LevyLaw
import BGW.Skorokhod.MeasurableExtrema
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Separated window minima for the inverse-Gaussian process
-/

public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Skorokhod
open scoped NNReal ENNReal

namespace MinimalFactorizationsLongCycle.Proofs.N4

noncomputable section

/-- The difference between two evaluations of a local path. -/
@[expose] def pathIncrement (a b : ℝ≥0) (f : DLoc) := DLoc.eval b f - DLoc.eval a f

/-- An increment between fixed times is measurable. -/
theorem measurable_pathIncrement (a b : ℝ≥0) : Measurable (pathIncrement a b) :=
  (DLoc.measurable_eval b).sub (DLoc.measurable_eval a)

/-- The inverse-Gaussian Lévy path starts at zero. -/
theorem ae_levy_start {c : ℝ} {μ : ProbabilityMeasure DLoc} (hμ : IsIGLevyLaw c μ) :
    ∀ᵐ f ∂μ.toMeasure, DLoc.eval 0 f = 0 := by
  have hs : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton _
  rw [← ae_map_iff (DLoc.measurable_eval 0).aemeasurable hs, hμ.2.1, ae_dirac_iff hs]

/-- A nontrivial inverse-Gaussian increment has the density of its duration. -/
theorem map_increment_density {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) :
    μ.toMeasure.map (pathIncrement a b) =
      volume.withDensity (fun x => ENNReal.ofReal (igDensity c (b - a : ℝ≥0) x)) := by
  unfold pathIncrement
  rw [hμ.2.2.2.1 a b hab.le, LevyLaw.map_eval_eq_marginal hμ,
    LevyLaw.marginal_density hμ.1 (tsub_pos_of_lt hab)]

/-- Evaluation with the separating increment subtracted on the late side. -/
@[expose] def deletedIncrement (a b t : ℝ≥0) (f : DLoc) :=
  if b ≤ t then DLoc.eval t f - pathIncrement a b f else DLoc.eval t f

/-- A fixed evaluation with one increment removed is measurable. -/
theorem measurable_deletedIncrement (a b t : ℝ≥0) :
    Measurable (deletedIncrement a b t) := by
  unfold deletedIncrement
  split
  · exact (DLoc.measurable_eval t).sub (measurable_pathIncrement a b)
  · exact DLoc.measurable_eval t

private theorem indep_finite_deletedIncrement {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b)
    (s : Finset {t : ℝ≥0 // t ≤ a ∨ b ≤ t}) :
    IndepFun (pathIncrement a b)
      (fun f (q : s) => deletedIncrement a b q.1.1 f) μ.toMeasure := by
  classical
  let r : Finset ℝ≥0 := insert 0 (insert a (insert b (s.image fun q => q.1)))
  let n := r.card - 1
  have hn : r.card = n + 1 := by
    have := Finset.card_pos.mpr (⟨0, Finset.mem_insert_self _ _⟩ : r.Nonempty)
    dsimp [n]
    omega
  let e : Fin (n + 1) ≃o r := r.orderIsoOfFin hn
  let v (i : Fin (n + 1)) : ℝ≥0 := (e i).1
  have hv : StrictMono v := e.strictMono
  let idx (t : ℝ≥0) (ht : t ∈ r) := e.symm ⟨t, ht⟩
  have hidx (t : ℝ≥0) (ht : t ∈ r) : v (idx t ht) = t :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have ha : a ∈ r := by simp [r]
  have hb : b ∈ r := by simp [r]
  have hz : (0 : ℝ≥0) ∈ r := by simp [r]
  let ia := idx a ha
  let ib := idx b hb
  have hi : ia < ib := hv.lt_iff_lt.mp (by simpa only [ia, ib, hidx] using hab)
  let k : Fin n := ⟨ia.val, by have := ib.isLt; omega⟩
  have hka : k.castSucc = ia := rfl
  have hkb : k.succ = ib := by
    apply Fin.ext
    have hle : k.succ ≤ ib := by change ia.val + 1 ≤ ib.val; omega
    by_contra hne
    have hlt : k.succ < ib := lt_of_le_of_ne hle (fun h => hne (congrArg Fin.val h))
    have hlo : a < v k.succ := by
      rw [← hidx a ha, ← show ia = idx a ha from rfl, ← hka]
      exact hv Fin.castSucc_lt_succ
    have hhi : v k.succ < b := (hv hlt).trans_le (hidx b hb).le
    have hm := (e k.succ).2
    simp only [r, Finset.mem_insert, Finset.mem_image] at hm
    rcases hm with he | he | he | ⟨q, _, he⟩
    · exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ a from zero_le)) (he ▸ hlo)
    · exact (ne_of_gt hlo) he
    · exact (ne_of_lt hhi) he
    · change q.val = v k.succ at he
      rcases q.2 with h | h
      · exact (not_lt_of_ge (he ▸ h)) hlo
      · exact (not_lt_of_ge (he ▸ h)) hhi
  let I (i : Fin n) (f : DLoc) := pathIncrement (v i.castSucc) (v i.succ) f
  have hI : iIndepFun I μ.toMeasure := hμ.2.2.1 n v hv.monotone
  let U : Finset (Fin n) := {k}
  let V : Finset (Fin n) := Finset.univ.erase k
  have hind := hI.indepFun_finset U V (by simp [U, V])
    (fun i => measurable_pathIncrement _ _)
  let extract (x : U → ℝ) := x ⟨k, by simp [U]⟩
  let get (x : V → ℝ) (j : ℕ) :=
    if hj : j < n ∧ j ≠ k.val then
      x ⟨⟨j, hj.1⟩, by simp [V, Fin.ext_iff, hj.2]⟩ else 0
  have hqr (q : s) : q.1.1 ∈ r :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩)))
  let iq (q : s) := idx q.1.1 (hqr q)
  let recover (x : V → ℝ) (q : s) := ∑ j ∈ Finset.range (iq q).val, get x j
  have hrec : Measurable recover := Measurable.of_eval fun q => by
    apply Finset.measurable_sum
    intro j _
    unfold get
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  have h_extract : (extract ∘ fun f (i : U) => I i f) = pathIncrement a b := by
    funext f
    change pathIncrement (v k.castSucc) (v k.succ) f = _
    rw [hka, hkb, hidx, hidx]
  have h_recover : (recover ∘ fun f (i : V) => I i f) =ᵐ[μ.toMeasure]
      (fun f (q : s) => deletedIncrement a b q.1.1 f) := by
    filter_upwards [ae_levy_start hμ] with f hf
    funext q
    let g (j : ℕ) := DLoc.eval (v ⟨min j n, by omega⟩) f
    have hg (j : ℕ) (hj : j ≤ n) : g j = DLoc.eval (v ⟨j, by omega⟩) f :=
      congrArg (fun i => DLoc.eval (v i) f) (Fin.ext (min_eq_left hj))
    have hv0 : v 0 = 0 :=
      le_antisymm ((hv.monotone (Fin.zero_le (idx 0 hz))).trans (hidx 0 hz).le) zero_le
    have hgn : g (iq q).val = DLoc.eval q.1.1 f := by rw [hg _ (by omega), hidx]
    have hg0 : g 0 = 0 := by rw [hg _ (Nat.zero_le _), show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, hv0, hf]
    have hgap : g (k.val + 1) - g k.val = pathIncrement a b f := by
      rw [hg _ (by omega), hg _ (by omega)]
      change pathIncrement (v k.castSucc) (v k.succ) f = _
      rw [hka, hkb, hidx, hidx]
    have hmem : k.val ∈ Finset.range (iq q).val ↔ b ≤ q.1.1 := by
      have hbi : v ib = b := hidx b hb
      have hqi : v (iq q) = q.1.1 := hidx _ (hqr q)
      calc
        k.val ∈ Finset.range (iq q).val ↔ k.succ ≤ iq q := by
          rw [Finset.mem_range]
          change _ ↔ k.val + 1 ≤ (iq q).val
          omega
        _ ↔ v ib ≤ v (iq q) := by rw [hkb, hv.le_iff_le]
        _ ↔ b ≤ q.1.1 := by rw [hbi, hqi]
    have hterm (j : ℕ) (hj : j ∈ Finset.range (iq q).val) :
        get (fun i : V => I i f) j = (g (j + 1) - g j) -
          (if j = k.val then pathIncrement a b f else 0) := by
      have hj' := Finset.mem_range.mp hj
      by_cases hjk : j = k.val
      · subst j
        simp [get, hgap]
      · simp only [get, dite_eq_left (show j < n ∧ j ≠ k.val from ⟨by omega, hjk⟩),
          hjk, ite_false, sub_zero, I]
        rw [hg _ (by omega), hg _ (by omega)]
        rfl
    change recover (fun i : V => I i f) q = _
    dsimp only [recover]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_range_sub, hgn, hg0, sub_zero, Finset.sum_ite_eq']
    by_cases h : b ≤ q.1.1
    · simp [deletedIncrement, h, hmem.mpr h]
    · have hnot : ¬ k.val ∈ Finset.range (iq q).val := fun hm => h (hmem.mp hm)
      rw [ite_eq_right hnot, sub_zero, deletedIncrement, ite_eq_right h]
  exact (hind.comp (measurable_pi_apply _ : Measurable extract) hrec).congr
    (Eventually.of_forall (congrFun h_extract)) h_recover


/-- The removed increment is independent of all remaining evaluations outside its time interval. -/
theorem indep_deletedIncrement {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {a b : ℝ≥0} (hab : a < b) :
    IndepFun (pathIncrement a b)
      (fun f (q : {t : ℝ≥0 // t ≤ a ∨ b ≤ t}) => deletedIncrement a b q.1 f) μ.toMeasure := by
  classical
  let A := {t : ℝ≥0 // t ≤ a ∨ b ≤ t}
  let ev (f : DLoc) (q : A) := deletedIncrement a b q.1 f
  let m (s : Finset A) := MeasurableSpace.comap (fun f (q : s) => ev f q) inferInstance
  have hm (s : Finset A) : Measurable (fun f (q : s) => ev f q) :=
    Measurable.of_eval fun _ => measurable_deletedIncrement _ _ _
  have hmono : Monotone m := by
    intro s t hst
    change MeasurableSpace.comap (fun f (q : s) => ev f q) inferInstance ≤
      MeasurableSpace.comap (fun f (q : t) => ev f q) inferInstance
    rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
    exact iSup_le fun q => le_iSup_of_le (⟨q.1, hst q.2⟩ : t) le_rfl
  have hsup : MeasurableSpace.comap ev inferInstance = ⨆ s : Finset A, m s := by
    rw [MeasurableSpace.comap_process_pi]
    apply le_antisymm
    · apply iSup_le
      intro q
      refine le_iSup_of_le {q} ?_
      change _ ≤ MeasurableSpace.comap (fun f (i : ({q} : Finset A)) => ev f i) inferInstance
      rw [MeasurableSpace.comap_process_pi]
      exact le_iSup_of_le (⟨q, Finset.mem_singleton_self _⟩ : ({q} : Finset A)) le_rfl
    · apply iSup_le
      intro s
      change MeasurableSpace.comap (fun f (q : s) => ev f q) inferInstance ≤ _
      rw [MeasurableSpace.comap_process_pi]
      exact iSup_le fun q => le_iSup_of_le q.1 le_rfl
  apply IndepFun.symm
  apply (IndepFun_iff_Indep _ _ _).mpr
  change Indep (MeasurableSpace.comap ev inferInstance)
    (MeasurableSpace.comap (pathIncrement a b) inferInstance) _
  rw [hsup]
  exact indep_iSup_of_directed_le
    (fun s => (IndepFun_iff_Indep _ _ _).mp (indep_finite_deletedIncrement hμ hab s).symm)
    (fun s => (hm s).comap_le) (measurable_pathIncrement a b).comap_le hmono.directed_le

/-- A fixed window infimum is the infimum of countably many evaluations. -/
theorem iInf_eval_eq_countable {T : ℝ} {J : Set (Icc (0 : ℝ) T)}
    (hJ : J.OrdConnected) (hne : J.Nonempty) :
    ∃ K : Set J, K.Countable ∧ K.Nonempty ∧
      ∀ f : D T ℝ, (⨅ t : J, f t.1) = ⨅ t : K, f t.1.1 := by
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  obtain ⟨s, hs⟩ := hne
  have hKne : K.Nonempty := by
    let f : D T ℝ := ⟨fun _ => 0, continuous_const.isCadlag⟩
    obtain ⟨q, hq, _⟩ := hK ℝ f univ isOpen_univ ⟨s, hs⟩ (mem_univ _)
    exact ⟨q, hq⟩
  refine ⟨K, hKc, hKne, fun f => ?_⟩
  let : Nonempty K := hKne.to_subtype
  let : Nonempty J := ⟨⟨s, hs⟩⟩
  have hb : BddBelow (range fun t : J => f t.1) :=
    (isBounded_range f).bddBelow.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t.1, rfl⟩)
  have hbK : BddBelow (range fun t : K => f t.1.1) :=
    hb.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t.1, rfl⟩)
  apply le_antisymm
  · exact le_ciInf fun t => ciInf_le hb t.1
  · apply le_ciInf
    intro t
    apply le_of_forall_gt
    intro z hz
    obtain ⟨q, hq, hqz⟩ := hK ℝ f (Iio z) isOpen_Iio t hz
    exact (ciInf_le hbK ⟨q, hq⟩).trans_lt hqz

private theorem indep_ae_ne_of_density {μ : Measure DLoc} [IsProbabilityMeasure μ]
    {X H : DLoc → ℝ} (hX : Measurable X) (hH : Measurable H)
    (h : IndepFun X H μ) {density : ℝ → ℝ≥0∞}
    (hd : μ.map X = volume.withDensity density) :
    ∀ᵐ f ∂μ, X f ≠ H f := by
  let E : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]
  simp only [not_not]
  change μ ((fun f => (X f, H f)) ⁻¹' E) = 0
  rw [← Measure.map_apply (hX.prodMk hH) hE,
    h.map_prod_eq_prod_map_map hX.aemeasurable hH.aemeasurable, Measure.prod_apply_symm hE]
  have hs (y : ℝ) : (fun x => (x, y)) ⁻¹' E = {y} := rfl
  have hz (y : ℝ) : (volume.withDensity density) {y} = 0 :=
    (withDensity_absolutelyContinuous _ _) (Real.volume_singleton (a := y))
  simp_rw [hs, hd, hz, lintegral_zero]

/-- The times of a compact path lying between two real endpoints. -/
@[expose] def timeWindow (T a b : ℝ) : Set (Icc (0 : ℝ) T) :=
  {t | a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b}

private theorem timeWindow_ordConnected (T a b : ℝ) : (timeWindow T a b).OrdConnected where
  out' := by
    intro x hx y hy t ht
    exact ⟨hx.1.trans (show (x : ℝ) ≤ t from ht.1),
      (show (t : ℝ) ≤ y from ht.2).trans hy.2⟩

/-- The infimum of a compact path on a real time window. -/
@[expose] def windowMinimum {T : ℝ} (a b : ℝ) (f : D T ℝ) : ℝ :=
  ⨅ t : timeWindow T a b, f t.1

/-- The infimum of a compact path on a fixed window is measurable. -/
theorem measurable_windowMinimum {T : ℝ} (a b : ℝ) :
    Measurable (windowMinimum (T := T) a b) :=
  measurable_iInf_eval (timeWindow_ordConnected T a b)

/-- Separated windows have distinct infima under the inverse-Gaussian Lévy law. -/
theorem ae_levy_windowMinima_ne {c : ℝ} {μ : ProbabilityMeasure DLoc}
    (hμ : IsIGLevyLaw c μ) {T : ℝ≥0} {a b d e : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (heT : e ≤ T) :
    ∀ᵐ f ∂μ.toMeasure, windowMinimum a b (DLoc.restrict T f) ≠
      windowMinimum d e (DLoc.restrict T f) := by
  let B : ℝ≥0 := ⟨b, ha.trans hab⟩
  let C : ℝ≥0 := ⟨d, (ha.trans hab).trans hbd.le⟩
  let X := pathIncrement B C
  let A := {t : ℝ≥0 // t ≤ B ∨ C ≤ t}
  let L := timeWindow (T : ℝ) a b
  let R := timeWindow (T : ℝ) d e
  have hL : L.Nonempty := ⟨⟨a, ha, hab.trans (hbd.le.trans (hde.trans heT))⟩, le_rfl, hab⟩
  have hR : R.Nonempty := ⟨⟨d, C.2, hde.trans heT⟩, le_rfl, hde⟩
  obtain ⟨K, hK, hKne, hKL⟩ := iInf_eval_eq_countable (timeWindow_ordConnected (T : ℝ) a b) hL
  obtain ⟨M, hM, hMne, hMR⟩ := iInf_eval_eq_countable (timeWindow_ordConnected (T : ℝ) d e) hR
  let : Countable K := hK
  let : Countable M := hM
  let : Nonempty K := hKne.to_subtype
  let : Nonempty M := hMne.to_subtype
  let qK (t : K) : A := ⟨⟨t.1.1.1, t.1.1.2.1⟩, Or.inl t.1.2.2⟩
  let qM (t : M) : A := ⟨⟨t.1.1.1, t.1.1.2.1⟩, Or.inr t.1.2.1⟩
  let Y (f : DLoc) (t : A) := deletedIncrement B C t.1 f
  let H (z : A → ℝ) := (⨅ t : K, z (qK t)) - ⨅ t : M, z (qM t)
  have hY : Measurable Y := Measurable.of_eval fun _ => measurable_deletedIncrement _ _ _
  have hH : Measurable H :=
    (Measurable.iInf fun t : K => measurable_pi_apply (qK t)).sub
      (Measurable.iInf fun t : M => measurable_pi_apply (qM t))
  have hind : IndepFun X (H ∘ Y) μ.toMeasure :=
    (indep_deletedIncrement hμ (show B < C from hbd)).comp measurable_id hH
  filter_upwards [indep_ae_ne_of_density (measurable_pathIncrement B C) (hH.comp hY)
    hind (map_increment_density hμ (show B < C from hbd))] with f hf
  unfold windowMinimum
  rw [hKL, hMR]
  intro heq
  apply hf
  have hKval (q : K) : Y f (qK q) = DLoc.restrict T f q.1.1 := by
    have hn : ¬ C ≤ (qK q).1 := fun h => (not_le_of_gt hbd)
      ((show d ≤ (qK q).1.val from h).trans q.1.2.2)
    simp only [Y, deletedIncrement, ite_eq_right hn]
    rfl
  have hMval (q : M) : Y f (qM q) = DLoc.restrict T f q.1.1 - X f := by
    have h : C ≤ (qM q).1 := q.1.2.1
    simp only [Y, deletedIncrement, ite_eq_left h]
    rfl
  have hMr : (⨅ q : M, DLoc.restrict T f q.1.1 - X f) =
      (⨅ q : M, DLoc.restrict T f q.1.1) - X f :=
    ((OrderIso.addRight (-X f)).map_ciInf
      ((isBounded_range (DLoc.restrict T f)).bddBelow.mono
        (by rintro _ ⟨q, rfl⟩; exact ⟨q.1.1, rfl⟩))).symm
  change X f = H (Y f)
  dsimp only [H]
  simp_rw [hKval, hMval, hMr, heq]
  ring


end

end MinimalFactorizationsLongCycle.Proofs.N4
