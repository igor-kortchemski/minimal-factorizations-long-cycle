/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Levy
public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
import MinimalFactorizationsLongCycle.Proofs.RegularityAuxBridge
import BGW.Skorokhod.MeasurableExtrema
import BGW.Skorokhod.JumpEnumeration
import BGW.Skorokhod.PolishTightness
import BGW.Skorokhod.Prefix
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Path regularity of the excursion (Lemma 4.2)
-/

public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Skorokhod
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MinimalFactorizationsLongCycle.Proofs

open N4

noncomputable section

private theorem completedValue_lowerSemicontinuous (f : D 1 ℝ) :
    LowerSemicontinuous (fun t => min (Function.leftLim f t) (f t)) := by
  intro t c hc
  obtain ⟨b, hcb, hbt⟩ := exists_between hc
  have he : ∀ᶠ s in 𝓝 t, b < f s := by
    rw [← nhdsLT_sup_nhdsGE t, eventually_sup]
    constructor
    · exact ((isCadlag f).tendsto_nhdsLT_leftLim t).eventually
        (eventually_gt_nhds (lt_min_iff.mp hbt).1)
    · rw [← nhdsGT_sup_nhdsWithin_singleton t, eventually_sup, nhdsWithin_singleton]
      exact ⟨((isCadlag f).isRightContinuous t).eventually
        (eventually_gt_nhds (lt_min_iff.mp hbt).2), eventually_pure.mpr (lt_min_iff.mp hbt).2⟩
  filter_upwards [he, eventually_eventually_nhds.mpr he] with s hs hsn
  apply lt_min _ (hcb.trans hs)
  exact hcb.trans_le (isClosed_Ici.mem_of_mapClusterPt
    ((mapClusterPt_leftLim f s).mono nhdsWithin_le_nhds) (hsn.mono fun _ h => h.le))

private theorem inf_le_completedValue (f : D 1 ℝ) (t : unitInterval) :
    (⨅ s, f s) ≤ min (Function.leftLim f t) (f t) := by
  have h (s : unitInterval) : (⨅ u, f u) ≤ f s :=
    ciInf_le (isBounded_range f).bddBelow s
  exact le_min (isClosed_Ici.mem_of_mapClusterPt (mapClusterPt_leftLim f t)
    (Eventually.of_forall h)) (h t)

private def minimumTimes (f : D 1 ℝ) : Set ℝ :=
  {t | ∃ h : t ∈ Icc (0 : ℝ) 1, min (Function.leftLim f ⟨t, h⟩) (f ⟨t, h⟩) = ⨅ s, f s}

private theorem minimumTimes_compact (f : D 1 ℝ) : IsCompact (minimumTimes f) := by
  have heq : minimumTimes f =
      Subtype.val '' {t : unitInterval | min (Function.leftLim f t) (f t) ≤ ⨅ s, f s} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, h.le, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.2, le_antisymm ht (inf_le_completedValue f t)⟩
  rw [heq]
  exact ((completedValue_lowerSemicontinuous f).isClosed_preimage _).isCompact.image
    continuous_subtype_val

private theorem minimumTimes_nonempty (f : D 1 ℝ) : (minimumTimes f).Nonempty := by
  obtain ⟨t, ht⟩ := exists_min_leftLim f zero_le_one
  exact ⟨t, t.2, ht⟩

private theorem cut_eq_sSup (f : D 1 ℝ) : (paperVervaatTime f : ℝ) = sSup (minimumTimes f) := by
  have h : sSup (minimumTimes f) ∈ minimumTimes f :=
    (minimumTimes_compact f).sSup_mem (minimumTimes_nonempty f)
  unfold paperVervaatTime
  change (projIcc 0 1 zero_le_one (sSup (minimumTimes f)) : ℝ) = _
  rw [projIcc_of_mem zero_le_one (Exists.fst h)]

private def suffix (a : ℝ) : Set unitInterval := {t | a ≤ (t : ℝ)}

private theorem suffix_ordConnected (a : ℝ) : (suffix a).OrdConnected where
  out' := by
    intro x hx y _ t ht
    exact (show a ≤ (x : ℝ) from hx).trans (show (x : ℝ) ≤ t from ht.1)

private theorem cut_gt_iff (f : D 1 ℝ) (x : ℝ) :
    x < (paperVervaatTime f : ℝ) ↔
      ∃ q : ℚ, x < (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧
        (⨅ t : suffix q, f t.1) = ⨅ t, f t := by
  constructor
  · intro hx
    let t := paperVervaatTime f
    have ht : min (Function.leftLim f t) (f t) = ⨅ s, f s := by
      have h := (minimumTimes_compact f).sSup_mem (minimumTimes_nonempty f)
      rw [← cut_eq_sSup] at h
      obtain ⟨_, h⟩ := h
      exact h
    obtain ⟨q, hxq, hqt⟩ := exists_rat_btwn hx
    let : Nonempty (suffix (q : ℝ)) := ⟨⟨t, hqt.le⟩⟩
    have hb : BddBelow (range fun s : suffix (q : ℝ) => f s.1) :=
      (isBounded_range f).bddBelow.mono (by rintro _ ⟨s, rfl⟩; exact ⟨s.1, rfl⟩)
    have hlim : (⨅ s : suffix (q : ℝ), f s.1) ≤ Function.leftLim f t := by
      apply isClosed_Ici.mem_of_mapClusterPt ((mapClusterPt_leftLim f t).mono nhdsWithin_le_nhds)
      have hnear : ∀ᶠ s : unitInterval in 𝓝 t, (q : ℝ) < (s : ℝ) :=
        continuous_subtype_val.continuousAt.eventually (eventually_gt_nhds hqt)
      exact hnear.mono fun s hs => ciInf_le hb ⟨s, hs.le⟩
    refine ⟨q, hxq, hqt.le.trans t.2.2, le_antisymm ?_ ?_⟩
    · rw [← ht]
      exact le_min hlim (ciInf_le hb ⟨t, hqt.le⟩)
    · exact le_ciInf fun s => ciInf_le (isBounded_range f).bddBelow s.1
  · rintro ⟨q, hxq, hq, heq⟩
    let : Nonempty (suffix (q : ℝ)) := ⟨⟨1, hq⟩⟩
    have hc : IsCompact (suffix (q : ℝ)) :=
      (isClosed_le continuous_const continuous_subtype_val).isCompact
    obtain ⟨t, ht, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
      (s := suffix (q : ℝ)) ⟨1, hq⟩ hc
      ((completedValue_lowerSemicontinuous f).lowerSemicontinuousOn _)
    have hm : min (Function.leftLim f t) (f t) = ⨅ s, f s := by
      refine le_antisymm ?_ (inf_le_completedValue f t)
      rw [← heq]
      exact le_ciInf fun s => (hmin s.2).trans (min_le_right _ _)
    rw [cut_eq_sSup]
    exact hxq.trans_le (ht.trans (le_csSup (minimumTimes_compact f).bddAbove ⟨t.2, hm⟩))

private theorem measurable_pathInf : Measurable (fun f : D 1 ℝ => ⨅ s, f s) :=
  (lipschitzWith_one_iInf zero_le_one).continuous.measurable

private theorem measurable_cut : Measurable paperVervaatTime := by
  refine Measurable.subtype_mk (f := fun f => (paperVervaatTime f : ℝ)) ?_
  apply measurable_of_Ioi
  intro x
  have heq : (fun f => (paperVervaatTime f : ℝ)) ⁻¹' Ioi x =
      ⋃ q : ℚ, {f : D 1 ℝ | x < (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧
        (⨅ t : suffix q, f t.1) = ⨅ t, f t} := by
    ext f
    simpa only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq] using cut_gt_iff f x
  rw [heq]
  apply MeasurableSet.iUnion
  intro q
  exact MeasurableSet.inter (MeasurableSet.const _)
    (MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_eq_fun (measurable_iInf_eval (suffix_ordConnected q))
        measurable_pathInf))

private theorem measurable_unitPath {α : Type*} [MeasurableSpace α] {F : α → D 1 ℝ}
    (hF : ∀ t, Measurable (fun x => F x t)) : Measurable F := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap F (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
      dense_univ zero_le_one (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact (hF t).comap_le

private theorem measurable_rotation : Measurable paperVervaatRotation := by
  apply measurable_unitPath
  intro t
  change Measurable (fun f : D 1 ℝ =>
    if (paperVervaatTime f : ℝ) + t ≤ 1 then
      f (projIcc 0 1 zero_le_one ((paperVervaatTime f : ℝ) + t)) - ⨅ s, f s
    else f (projIcc 0 1 zero_le_one ((paperVervaatTime f : ℝ) + t - 1)) +
      f 1 - (⨅ s, f s) - f 0)
  have hg : Measurable (fun f => (paperVervaatTime f : ℝ) + (t : ℝ)) :=
    (measurable_subtype_coe.comp measurable_cut).add_const _
  have hp : Measurable (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  have hA := measurable_eval₂.comp
    (measurable_id.prodMk (hp.comp hg))
  have hB := measurable_eval₂.comp
    (measurable_id.prodMk (hp.comp (hg.sub_const 1)))
  exact (hA.sub measurable_pathInf).ite (measurableSet_le hg measurable_const)
    (((hB.add (measurable_eval 1)).sub measurable_pathInf).sub (measurable_eval 0))

/-- The endpoint-corrected Vervaat transform is measurable on unit paths. -/
theorem measurable_paperVervaat : Measurable paperVervaat := by
  classical
  apply measurable_unitPath
  intro t
  let S : Set (D 1 ℝ) := {f | f 0 = Function.leftLim f 1 ∧ Function.leftLim f 1 = f 1}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (measurable_eval 0) (measurable_leftLim_eval 1)).inter
      (measurableSet_eq_fun (measurable_leftLim_eval 1) (measurable_eval 1))
  have heq (f : D 1 ℝ) :
      paperVervaat f t = if f ∈ S then
        Function.update (paperVervaatRotation f : unitInterval → ℝ) 1
          (Function.leftLim (paperVervaatRotation f) 1) t else f t := by
    by_cases h : f ∈ S
    · rw [paperVervaat, dite_eq_left (show f 0 = Function.leftLim f 1 ∧
        Function.leftLim f 1 = f 1 from h), ite_eq_left h]
      rfl
    · rw [paperVervaat, dite_eq_right (show ¬ (f 0 = Function.leftLim f 1 ∧
        Function.leftLim f 1 = f 1) from h), ite_eq_right h]
  simp_rw [heq]
  apply Measurable.ite hS _ (measurable_eval t)
  by_cases ht : t = 1
  · subst t
    simp only [Function.update_self]
    exact (measurable_leftLim_eval 1).comp measurable_rotation
  · simp only [Function.update_of_ne ht]
    exact (measurable_eval t).comp measurable_rotation

/-- The measure used for the excursion construction is a probability measure. -/
theorem isProbabilityMeasure_igExcursionLaw (c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) :
    IsProbabilityMeasure (igExcursionLaw c ν) := by
  exact (Measure.isProbabilityMeasure_map_iff measurable_paperVervaat.aemeasurable).2
    (inferInstanceAs (IsProbabilityMeasure ν.toMeasure))

/-- The paper's Vervaat transform is almost everywhere measurable under the bridge law. -/
theorem aemeasurable_paperVervaat {c : ℝ} (hc : 0 < c) {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    AEMeasurable paperVervaat (ν : Measure (D 1 ℝ)) := by
  have _ := hc
  have _ := hν
  exact measurable_paperVervaat.aemeasurable

private theorem windowMinimum_restrict (f : D 1 ℝ) {a b T : ℝ} (hT : T ≤ 1) (hb : b ≤ T) :
    windowMinimum a b (restrict hT f) = windowMinimum a b f := by
  let J := timeWindow T a b
  let K := timeWindow 1 a b
  let e : J ≃ K :=
    { toFun := fun t => ⟨⟨t.1, t.1.2.1, t.1.2.2.trans hT⟩, t.2⟩
      invFun := fun t => ⟨⟨t.1, t.1.2.1, t.2.2.trans hb⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (⨅ t : J, f (e t).1) = ⨅ t : K, f t.1
  rw [← sInf_range, ← sInf_range]
  exact congrArg sInf (e.surjective.range_comp (fun t : K => f t.1))

private theorem ae_bridge_windowMinima_ne {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) {a b d e : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbd : b < d) (hde : d ≤ e) (he : e < 1) :
    ∀ᵐ f ∂ν.toMeasure, windowMinimum a b f ≠ windowMinimum d e f := by
  let T : ℝ≥0 := ⟨e, ha.trans (hab.trans (hbd.le.trans hde))⟩
  have hT : 0 < T := ha.trans_lt (hab.trans_lt (hbd.trans_le hde))
  have hs : MeasurableSet {f : D (T : ℝ) ℝ | windowMinimum a b f ≠ windowMinimum d e f} :=
    (measurableSet_eq_fun (measurable_windowMinimum a b) (measurable_windowMinimum d e)).compl
  have hL := ae_levy_windowMinima_ne (T := T) (LevyLaw.isLaw hν.1) ha hab hbd hde le_rfl
  have hP := (ae_map_iff (DLoc.measurable_restrict T).aemeasurable hs).2 hL
  have hQ := (prefix_absolutelyContinuous hν hT he).ae_le hP
  filter_upwards [(ae_map_iff (BGW.Skorokhod.measurable_restrict he.le).aemeasurable hs).1 hQ]
    with f hf
  change windowMinimum a b (restrict he.le f) ≠ windowMinimum d e (restrict he.le f) at hf
  rwa [windowMinimum_restrict _ _ (hbd.le.trans hde), windowMinimum_restrict _ _ le_rfl] at hf

private def distinctRationalWindows (f : D 1 ℝ) : Prop :=
  ∀ a b d e : ℚ, 0 ≤ a → a ≤ b → b < d → d ≤ e → e < 1 →
    windowMinimum a b f ≠ windowMinimum d e f

private theorem ae_distinctRationalWindows {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ f ∂ν.toMeasure, distinctRationalWindows f := by
  unfold distinctRationalWindows
  simp only [ae_all_iff]
  intro a b d e h₁ h₂ h₃ h₄ h₅
  exact ae_bridge_windowMinima_ne hν (a := a) (b := b) (d := d) (e := e)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃)
    (by exact_mod_cast h₄) (by exact_mod_cast h₅)

private theorem windowMinimum_zero (f : D 1 ℝ) : windowMinimum 0 0 f = f 0 := by
  let J := timeWindow 1 0 0
  let z : J := ⟨0, le_rfl, le_rfl⟩
  have h (t : J) : t.1 = (0 : unitInterval) := Subtype.ext (le_antisymm t.2.2 t.2.1)
  unfold windowMinimum
  simp_rw [h]
  let : Nonempty J := ⟨z⟩
  exact ciInf_const

private theorem vervaat_at_of_lt_one (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0) {t : unitInterval} (ht : t < 1) :
    paperVervaat f t = paperVervaatRotation f t := by
  unfold paperVervaat
  rw [dite_eq_left ⟨hf.1.trans hf.2.1.symm, hf.2.1.trans hf.2.2.symm⟩]
  exact Function.update_of_ne (ne_of_lt ht) _ _

private def rotationShift (f : D 1 ℝ) (r : unitInterval) : ℝ :=
  if (paperVervaatTime f : ℝ) + r ≤ 1 then paperVervaatTime f else (paperVervaatTime f : ℝ) - 1

private theorem vervaat_at_shift (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    {r : unitInterval} (hr : r < 1) {δ : ℝ}
    (hδ : δ = (paperVervaatTime f : ℝ) ∨ δ = (paperVervaatTime f : ℝ) - 1)
    (hpos : 0 < (r : ℝ) + δ) (hle : (r : ℝ) + δ < 1) :
    paperVervaat f r =
      f ⟨(r : ℝ) + δ, hpos.le, hle.le⟩ - ⨅ t, f t := by
  rw [vervaat_at_of_lt_one f hf hr]
  change (if (paperVervaatTime f : ℝ) + r ≤ 1 then
    f (projIcc 0 1 zero_le_one ((paperVervaatTime f : ℝ) + r)) - (⨅ t, f t)
    else f (projIcc 0 1 zero_le_one ((paperVervaatTime f : ℝ) + r - 1))
      + f 1 - (⨅ t, f t) - f 0) = _
  rcases hδ with h | h <;> subst δ
  · rw [ite_eq_left (by linarith), projIcc_of_mem zero_le_one
      (show (paperVervaatTime f : ℝ) + r ∈ Icc 0 1 from ⟨by linarith, by linarith⟩)]
    apply congrArg (fun z : ℝ => z - ⨅ t, f t)
    apply congrArg (fun u : unitInterval => f u)
    exact Subtype.ext (add_comm _ _)
  · rw [ite_eq_right (by linarith), projIcc_of_mem zero_le_one
      (show (paperVervaatTime f : ℝ) + r - 1 ∈ Icc 0 1 from ⟨by linarith, by linarith⟩),
      hf.1, hf.2.2, add_zero, sub_zero]
    apply congrArg (fun z : ℝ => z - ⨅ t, f t)
    apply congrArg (fun u : unitInterval => f u)
    apply Subtype.ext
    change (paperVervaatTime f : ℝ) + (r : ℝ) - 1 = (r : ℝ) + ((paperVervaatTime f : ℝ) - 1)
    ring

private theorem rotationShift_cases (f : D 1 ℝ) (r : unitInterval) :
    rotationShift f r = (paperVervaatTime f : ℝ) ∨
      rotationShift f r = (paperVervaatTime f : ℝ) - 1 := by
  unfold rotationShift
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem rotationShift_bounds (f : D 1 ℝ) {r : unitInterval} (hr : 0 < r) (hr' : r < 1) :
    0 < (r : ℝ) + rotationShift f r ∧ (r : ℝ) + rotationShift f r ≤ 1 := by
  have hg0 := (paperVervaatTime f).2.1
  have hg1 := (paperVervaatTime f).2.2
  have hr0 : (0 : ℝ) < r := hr
  have hr1 : (r : ℝ) < 1 := hr'
  unfold rotationShift
  split <;> constructor <;> linarith

private theorem sourceTime_injective (f : D 1 ℝ) {r₁ r₂ : unitInterval}
    (h₁ : 0 < r₁) (h₁' : r₁ < 1) (h₂ : 0 < r₂) (h₂' : r₂ < 1)
    (heq : (r₁ : ℝ) + rotationShift f r₁ = (r₂ : ℝ) + rotationShift f r₂) :
    r₁ = r₂ := by
  have h₁₀ : (0 : ℝ) < r₁ := h₁
  have h₂₀ : (0 : ℝ) < r₂ := h₂
  have h₁₁ : (r₁ : ℝ) < 1 := h₁'
  have h₂₁ : (r₂ : ℝ) < 1 := h₂'
  apply Subtype.ext
  rcases rotationShift_cases f r₁ with h | h <;>
    rcases rotationShift_cases f r₂ with k | k <;> linarith only [heq, h, k, h₁₀, h₂₀, h₁₁, h₂₁]

private theorem vervaat_at_seam (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    {r : unitInterval} (hr : r < 1) (hs : (r : ℝ) + rotationShift f r = 1) :
    paperVervaat f r = -(⨅ t, f t) := by
  have he : (paperVervaatTime f : ℝ) + r = 1 := by
    have hg := (paperVervaatTime f).2.2
    have hr' : (r : ℝ) < 1 := hr
    rcases rotationShift_cases f r with h | h <;> linarith
  rw [vervaat_at_of_lt_one f hf hr]
  change (if (paperVervaatTime f : ℝ) + r ≤ 1 then _ else _) = _
  simp only [he, le_refl, ite_true, projIcc_right, show (⟨1, zero_le_one, le_rfl⟩ :
    unitInterval) = 1 from rfl, hf.2.2, zero_sub]


private theorem vervaat_leftLim_at_seam (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    {r : unitInterval} (hr : 0 < r) (hr' : r < 1)
    (hs : (r : ℝ) + rotationShift f r = 1) :
    Function.leftLim (paperVervaat f) r = -(⨅ t, f t) := by
  let g : ℝ := paperVervaatTime f
  have hg0 : 0 ≤ g := (paperVervaatTime f).2.1
  have hg1 : g ≤ 1 := (paperVervaatTime f).2.2
  have hr1 : (r : ℝ) < 1 := hr'
  have he : g + r = 1 := by
    rcases rotationShift_cases f r with h | h <;> dsimp only [g] at * <;> linarith
  let p (u : unitInterval) := projIcc 0 1 zero_le_one (g + u)
  have hp : p r = 1 := by simp [p, he, projIcc_right]
  have hpc : Continuous p := continuous_projIcc.comp (continuous_const.add continuous_subtype_val)
  have hpt : Tendsto p (𝓝[<] r) (𝓝[<] (1 : unitInterval)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp ▸ hpc.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (u : ℝ) < r := hu
    have hgu : g + u < 1 := by linarith
    change p u < (1 : unitInterval)
    rw [show p u = ⟨g + u, add_nonneg hg0 u.2.1, hgu.le⟩ from
      projIcc_of_mem zero_le_one ⟨add_nonneg hg0 u.2.1, hgu.le⟩]
    exact hgu
  have hlim := ((isCadlag f).tendsto_nhdsLT_leftLim (1 : unitInterval)).comp hpt
  rw [hf.2.1] at hlim
  have hnear : (fun u => paperVervaat f u) =ᶠ[𝓝[<] r]
      (fun u => f (p u) - ⨅ t, f t) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u < r := hu
    have hgu : g + u ≤ 1 := by linarith [show (u : ℝ) < r from hu']
    rw [vervaat_at_of_lt_one f hf (hu'.trans hr')]
    change (ite (g + u ≤ 1) _ _) = _
    rw [ite_eq_left hgu]
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
  apply leftLim_eq_of_tendsto
  rw [tendsto_congr' hnear, ← zero_sub (⨅ t, f t)]
  exact hlim.sub_const _

private theorem local_completed_minimum_window (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    {s t r : unitInterval} (hr : r ∈ Ioo s t)
    (hm : min (Function.leftLim (paperVervaat f) r) (paperVervaat f r) =
      unitWindowInf (paperVervaat f) s t)
    {a b : ℝ} (ha : max 0 ((s : ℝ) + rotationShift f r) < a)
    (har : a < (r : ℝ) + rotationShift f r) (hrb : (r : ℝ) + rotationShift f r < b)
    (hb : b < min 1 ((t : ℝ) + rotationShift f r)) :
    windowMinimum a b f = (⨅ u, f u) + unitWindowInf (paperVervaat f) s t := by
  let δ := rotationShift f r
  let m := ⨅ u, f u
  let Z := paperVervaat f
  let z := unitWindowInf Z s t
  let J := timeWindow 1 a b
  let q : J := ⟨⟨(r : ℝ) + δ, by linarith [le_max_left 0 ((s : ℝ) + δ)],
    by linarith [min_le_left 1 ((t : ℝ) + δ)]⟩, har.le, hrb.le⟩
  let : Nonempty J := ⟨q⟩
  have hδ := rotationShift_cases f r
  have hlow : m + z ≤ windowMinimum a b f := by
    apply le_ciInf
    intro w
    have hw : w.1.1 ∈ Icc a b := w.2
    have hu₁ : (s : ℝ) < (w.1 : ℝ) - δ := by linarith [le_max_right 0 ((s : ℝ) + δ), hw.1]
    have hu₂ : (w.1 : ℝ) - δ < (t : ℝ) := by linarith [min_le_right 1 ((t : ℝ) + δ), hw.2]
    let u : unitInterval := ⟨(w.1 : ℝ) - δ, s.2.1.trans hu₁.le, hu₂.le.trans t.2.2⟩
    have huu : (u : ℝ) + δ = (w.1 : ℝ) := sub_add_cancel _ _
    have huv := vervaat_at_shift f hf (show u < 1 from hu₂.trans_le t.2.2) hδ
      (show 0 < (u : ℝ) + δ from by rw [huu]; linarith [le_max_left 0 ((s : ℝ) + δ), hw.1])
      (show (u : ℝ) + δ < 1 from by rw [huu]; linarith [min_le_left 1 ((t : ℝ) + δ), hw.2])
    have huv' : paperVervaat f u = f w.1 - m := by
      rw [huv]
      apply congrArg (fun x : ℝ => x - m)
      apply congrArg (fun w : unitInterval => f w)
      exact Subtype.ext huu
    have hz : z ≤ Z u := BGW.Laminations.cadlagWindowInf_le Z ⟨hu₁.le, hu₂.le⟩
    change m + z ≤ f w.1
    change Z u = f w.1 - m at huv'
    linarith
  have hlocal (u : unitInterval) (hu : u < 1) (ha' : a < (u : ℝ) + δ)
      (hb' : (u : ℝ) + δ < b) : windowMinimum a b f - m ≤ Z u := by
    have hup := vervaat_at_shift f hf hu hδ
      (show 0 < (u : ℝ) + δ from by linarith [le_max_left 0 ((s : ℝ) + δ)])
      (show (u : ℝ) + δ < 1 from by linarith [min_le_left 1 ((t : ℝ) + δ)])
    have hbdd : BddBelow (range fun v : J => f v.1) :=
      (isBounded_range f).bddBelow.mono (by rintro _ ⟨v, rfl⟩; exact ⟨v.1, rfl⟩)
    rw [show Z u = _ from hup]
    exact sub_le_sub_right (ciInf_le hbdd ⟨_, ha'.le, hb'.le⟩) m
  have hr1 : r < 1 := hr.2.trans_le unitInterval.le_one'
  have hl : windowMinimum a b f - m ≤ Function.leftLim Z r := by
    apply isClosed_Ici.mem_of_mapClusterPt ((mapClusterPt_leftLim Z r).mono nhdsWithin_le_nhds)
    have hnear : ∀ᶠ u : unitInterval in 𝓝 r,
        (u : ℝ) < 1 ∧ a < (u : ℝ) + δ ∧ (u : ℝ) + δ < b :=
      (continuous_subtype_val.continuousAt.eventually (eventually_lt_nhds (show (r : ℝ) < 1 from hr1))).and
        (((continuous_subtype_val.add continuous_const).continuousAt.eventually
          (eventually_gt_nhds har)).and ((continuous_subtype_val.add continuous_const).continuousAt.eventually
          (eventually_lt_nhds hrb)))
    exact hnear.mono fun u hu => hlocal u hu.1 hu.2.1 hu.2.2
  have hupper := le_min hl (hlocal r hr1 har hrb)
  change windowMinimum a b f - m ≤ min (Function.leftLim Z r) (Z r) at hupper
  rw [hm] at hupper
  exact le_antisymm (by linarith) hlow


private theorem vervaat_H1' (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    (hw : distinctRationalWindows f) :
    H1' (paperVervaat f) := by
  intro s t _ r₁ r₂ hr₁ hm₁ hr₂ hm₂
  let Z := paperVervaat f
  let level := unitWindowInf Z s t
  let m := ⨅ u, f u
  let q (r : unitInterval) : ℝ := (r : ℝ) + rotationShift f r
  have bounds {r : unitInterval} (hr : r ∈ Ioo s t) : 0 < q r ∧ q r ≤ 1 :=
    rotationShift_bounds f ((show (0 : unitInterval) ≤ s from s.2.1).trans_lt hr.1) (hr.2.trans_le unitInterval.le_one')
  have localWindow {r : unitInterval} (hr : r ∈ Ioo s t)
      (hm : min (paperLeftLim Z r) (Z r) = level) {L U : ℝ}
      (hL : L < q r) (hU : q r < U) (hq : q r < 1) :
      ∃ (a b : ℚ), 0 < a ∧ a < b ∧ b < 1 ∧ L < (a : ℝ) ∧ (b : ℝ) < U ∧
        windowMinimum a b f = m + level := by
    let δ := rotationShift f r
    have h₀ : max (max 0 ((s : ℝ) + δ)) L < q r :=
      max_lt (max_lt (bounds hr).1 (add_lt_add_left (show (s : ℝ) < r from hr.1) δ)) hL
    have h₁ : q r < min (min 1 ((t : ℝ) + δ)) U :=
      lt_min (lt_min hq (add_lt_add_left (show (r : ℝ) < t from hr.2) δ)) hU
    obtain ⟨a, ha, haq⟩ := exists_rat_btwn h₀
    obtain ⟨b, hqb, hb⟩ := exists_rat_btwn h₁
    have ha0 : (0 : ℝ) < a := (le_max_left 0 _).trans_lt ((le_max_left _ _).trans_lt ha)
    have hab : (a : ℝ) < b := haq.trans hqb
    have hb1 : (b : ℝ) < 1 := hb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hr0 : 0 < r := (show (0 : unitInterval) ≤ s from s.2.1).trans_lt hr.1
    rw [paperLeftLim, ite_eq_right (ne_of_gt hr0)] at hm
    exact ⟨a, b, by exact_mod_cast ha0, by exact_mod_cast hab, by exact_mod_cast hb1,
      (le_max_right _ _).trans_lt ha, hb.trans_le (min_le_right _ _),
      local_completed_minimum_window f hf hr hm ((le_max_left _ _).trans_lt ha) haq hqb
        (hb.trans_le (min_le_left _ _))⟩
  have ordered {u v : unitInterval} (hu : u ∈ Ioo s t) (hv : v ∈ Ioo s t)
      (hmu : min (paperLeftLim Z u) (Z u) = level)
      (hmv : min (paperLeftLim Z v) (Z v) = level) (huv : q u < q v) : False := by
    have hu1 : q u < 1 := huv.trans_le (bounds hv).2
    obtain ⟨x, hux, hxv⟩ := exists_between huv
    obtain ⟨a, b, ha, hab, hb, _, hbx, hab'⟩ := localWindow hu hmu (bounds hu).1 hux hu1
    rcases (bounds hv).2.eq_or_lt with hv1 | hv1
    · have hp : 0 < v := (show (0 : unitInterval) ≤ s from s.2.1).trans_lt hv.1
      have hp' : v < 1 := hv.2.trans_le unitInterval.le_one'
      rw [paperLeftLim, ite_eq_right (ne_of_gt hp), vervaat_leftLim_at_seam f hf hp hp' hv1,
        vervaat_at_seam f hf hp' hv1, min_self] at hmv
      have hzero : windowMinimum a b f = 0 := by
        change -m = level at hmv
        rw [hab', ← hmv, add_neg_cancel]
      have hne := hw 0 0 a b le_rfl le_rfl ha hab.le hb
      exact hne (by simpa only [Rat.cast_zero, windowMinimum_zero, hf.1] using hzero.symm)
    · obtain ⟨d, e, _, hde, he, hxd, _, hde'⟩ := localWindow hv hmv hxv hv1 hv1
      have hbd : b < d := by exact_mod_cast hbx.trans hxd
      exact hw a b d e ha.le hab.le hbd hde.le he (hab'.trans hde'.symm)
  rcases lt_trichotomy (q r₁) (q r₂) with h | h | h
  · exact (ordered hr₁ hr₂ hm₁ hm₂ h).elim
  · exact sourceTime_injective f ((show (0 : unitInterval) ≤ s from s.2.1).trans_lt hr₁.1)
      (hr₁.2.trans_le unitInterval.le_one') ((show (0 : unitInterval) ≤ s from s.2.1).trans_lt hr₂.1)
      (hr₂.2.trans_le unitInterval.le_one') h
  · exact (ordered hr₂ hr₁ hm₂ hm₁ h).elim

private theorem windowMinimum_eq_unitWindowInf (f : D 1 ℝ) (a b : ℝ) :
    windowMinimum a b f = unitWindowInf f a b := by
  unfold windowMinimum unitWindowInf
  rw [← sInf_range]
  congr 1
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.1, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

private theorem unitWindowInf_le_completed (f : D 1 ℝ) {a b : ℝ}
    {r : unitInterval} (ha : a < (r : ℝ)) (hb : (r : ℝ) < b) :
    unitWindowInf f a b ≤ min (Function.leftLim f r) (f r) := by
  apply le_min _ (BGW.Laminations.cadlagWindowInf_le f ⟨ha.le, hb.le⟩)
  apply isClosed_Ici.mem_of_mapClusterPt ((mapClusterPt_leftLim f r).mono nhdsWithin_le_nhds)
  have he : ∀ᶠ u : unitInterval in 𝓝 r, (u : ℝ) ∈ Icc a b :=
    continuous_subtype_val.continuousAt.eventually (Icc_mem_nhds ha hb)
  exact he.mono fun u hu => BGW.Laminations.cadlagWindowInf_le f hu

private theorem windowMin_mono (f : D 1 ℝ) {l a b u : ℝ}
    (hla : l ≤ a) (hbu : b ≤ u) (hne : (timeWindow 1 a b).Nonempty) :
    windowMinimum l u f ≤ windowMinimum a b f := by
  let : Nonempty (timeWindow 1 a b) := hne.to_subtype
  apply le_ciInf
  intro t
  rw [windowMinimum_eq_unitWindowInf]
  exact BGW.Laminations.cadlagWindowInf_le f ⟨hla.trans t.2.1, t.2.2.trans hbu⟩

private theorem exists_window_completedValue_le (f : D 1 ℝ) {a b : ℝ}
    (h : (timeWindow 1 a b).Nonempty) :
    ∃ r : unitInterval, r ∈ timeWindow 1 a b ∧
      min (Function.leftLim f r) (f r) ≤ windowMinimum a b f := by
  let : Nonempty (timeWindow 1 a b) := h.to_subtype
  have hc : IsCompact (timeWindow 1 a b) :=
    ((isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)).isCompact
  obtain ⟨r, hr, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn h hc
    ((completedValue_lowerSemicontinuous f).lowerSemicontinuousOn _)
  exact ⟨r, hr, le_ciInf fun t => (hmin t.2).trans (min_le_right _ _)⟩

private def rationalWindowUniqueness (Z : D 1 ℝ) : Prop :=
  ∀ l a b d e u : ℚ, 0 ≤ l → l < a → a ≤ b → b < d → d ≤ e → e < u → u ≤ 1 →
    ¬ (windowMinimum a b Z = windowMinimum l u Z ∧
       windowMinimum d e Z = windowMinimum l u Z)

private theorem measurableSet_rationalWindowUniqueness :
    MeasurableSet {Z | rationalWindowUniqueness Z} := by
  unfold rationalWindowUniqueness
  simp only [Set.ofPred_forall]
  repeat' (apply MeasurableSet.iInter; intro)
  all_goals exact
    ((measurableSet_eq_fun (measurable_windowMinimum _ _) (measurable_windowMinimum _ _)).inter
      (measurableSet_eq_fun (measurable_windowMinimum _ _) (measurable_windowMinimum _ _))).compl

private theorem rationalWindowUniqueness_iff (Z : D 1 ℝ) :
    rationalWindowUniqueness Z ↔ H1' Z := by
  constructor
  · intro h s t _ r₁ r₂ hr₁ hm₁ hr₂ hm₂
    have impossible {r p : unitInterval} (hr : r ∈ Ioo s t) (hp : p ∈ Ioo s t)
        (hmr : min (paperLeftLim Z r) (Z r) = unitWindowInf Z s t)
        (hmp : min (paperLeftLim Z p) (Z p) = unitWindowInf Z s t) (hrp : r < p) : False := by
      have hrs : (s : ℝ) < r := hr.1
      have hpt : (p : ℝ) < t := hp.2
      have hrp' : (r : ℝ) < p := hrp
      obtain ⟨l, hsl, hlr⟩ := exists_rat_btwn hrs
      obtain ⟨a, hla, har⟩ := exists_rat_btwn hlr
      obtain ⟨b, hrb, hbp⟩ := exists_rat_btwn hrp'
      obtain ⟨d, hbd, hdp⟩ := exists_rat_btwn hbp
      obtain ⟨u, hpu, hut⟩ := exists_rat_btwn hpt
      obtain ⟨e, hpe, heu⟩ := exists_rat_btwn hpu
      have hlocal (x : unitInterval) {α β : ℝ} (hα : (s : ℝ) ≤ α) (hβ : β ≤ t)
          (hαx : α < (x : ℝ)) (hxβ : (x : ℝ) < β)
          (hx : min (paperLeftLim Z x) (Z x) = unitWindowInf Z s t) :
          windowMinimum α β Z = unitWindowInf Z s t := by
        have hx0 : 0 < x := show (0 : ℝ) < x from s.2.1.trans_lt (hα.trans_lt hαx)
        rw [paperLeftLim, ite_eq_right (ne_of_gt hx0)] at hx
        refine le_antisymm ?_ ?_
        · rw [windowMinimum_eq_unitWindowInf, ← hx]
          exact unitWindowInf_le_completed Z hαx hxβ
        · rw [← windowMinimum_eq_unitWindowInf]
          exact windowMin_mono Z hα hβ ⟨x, hαx.le, hxβ.le⟩
      have hleft := hlocal r (hsl.le.trans hla.le) (hbp.le.trans hpt.le) har hrb hmr
      have hright := hlocal p (hsl.le.trans (hla.le.trans (har.le.trans (hrb.le.trans hbd.le))))
        (heu.le.trans hut.le) hdp hpe hmp
      have hout := hlocal r hsl.le hut.le hlr (hrp'.trans hpu) hmr
      exact h l a b d e u (by exact_mod_cast s.2.1.trans hsl.le)
        (by exact_mod_cast hla) (by exact_mod_cast har.le.trans hrb.le) (by exact_mod_cast hbd)
        (by exact_mod_cast hdp.le.trans hpe.le) (by exact_mod_cast heu)
        (by exact_mod_cast hut.le.trans t.2.2) ⟨hleft.trans hout.symm, hright.trans hout.symm⟩
    rcases lt_trichotomy r₁ r₂ with hlt | heq | hlt
    · exact (impossible hr₁ hr₂ hm₁ hm₂ hlt).elim
    · exact heq
    · exact (impossible hr₂ hr₁ hm₂ hm₁ hlt).elim
  · intro h l a b d e u hl hla hab hbd hde heu hu ⟨hm₁, hm₂⟩
    have hl0 : (0 : ℝ) ≤ l := by exact_mod_cast hl
    have hu1 : (u : ℝ) ≤ 1 := by exact_mod_cast hu
    have hL : (l : ℝ) < a := by exact_mod_cast hla
    have hAB : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hBD : (b : ℝ) < d := by exact_mod_cast hbd
    have hDE : (d : ℝ) ≤ e := by exact_mod_cast hde
    have hU : (e : ℝ) < u := by exact_mod_cast heu
    have hlu : (l : ℝ) < u := by linarith
    let s : unitInterval := ⟨l, hl0, hlu.le.trans hu1⟩
    let t : unitInterval := ⟨u, hl0.trans hlu.le, hu1⟩
    have hex {α β : ℝ} (hα : (l : ℝ) < α) (hαβ : α ≤ β) (hβ : β < u)
        (heq : windowMinimum α β Z = windowMinimum l u Z) :
        ∃ r : unitInterval, (r : ℝ) ∈ Icc α β ∧ r ∈ Ioo s t ∧
          min (paperLeftLim Z r) (Z r) = unitWindowInf Z s t := by
      have hne : (timeWindow 1 α β).Nonempty :=
        ⟨⟨α, hl0.trans hα.le, hαβ.trans (hβ.le.trans hu1)⟩, le_rfl, hαβ⟩
      obtain ⟨r, hr, hrm⟩ := exists_window_completedValue_le Z hne
      have hs : (s : ℝ) < r := hα.trans_le hr.1
      have ht : (r : ℝ) < t := hr.2.trans_lt hβ
      have hr0 : 0 < r := show (0 : ℝ) < r from hl0.trans_lt hs
      refine ⟨r, hr, ⟨hs, ht⟩, ?_⟩
      rw [paperLeftLim, ite_eq_right (ne_of_gt hr0)]
      exact le_antisymm (hrm.trans_eq (heq.trans (windowMinimum_eq_unitWindowInf Z l u)))
        (unitWindowInf_le_completed Z hs ht)
    obtain ⟨r, hr, hsr, hmr⟩ := hex hL hAB (by linarith) hm₁
    obtain ⟨p, hp, hsp, hmp⟩ := hex (by linarith) hDE hU hm₂
    have hne : r < p := show (r : ℝ) < p from hr.2.trans_lt (hBD.trans_le hp.1)
    exact (ne_of_lt hne) (h s t hlu hsr hmr hsp hmp)

/-- The completed-minimum uniqueness condition of Lemma 4.2. -/
theorem ae_H1'_igExcursionLaw {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ Z ∂igExcursionLaw c ν, H1' Z := by
  have h : ∀ᵐ f ∂ν.toMeasure, rationalWindowUniqueness (paperVervaat f) := by
    filter_upwards [hν.2.1, ae_distinctRationalWindows hν] with f hf hw
    exact (rationalWindowUniqueness_iff _).2 (vervaat_H1' f hf hw)
  exact ((ae_map_iff measurable_paperVervaat.aemeasurable
    measurableSet_rationalWindowUniqueness).2 h).mono fun Z => (rationalWindowUniqueness_iff Z).1

private theorem completed_eq_of_attained {Z : D 1 ℝ} {s t r : unitInterval}
    (hr : r ∈ Ioo s t) (hm : Z r = unitWindowInf Z s t) :
    min (paperLeftLim Z r) (Z r) = unitWindowInf Z s t := by
  have hr0 : 0 < r := (show (0 : unitInterval) ≤ s from s.2.1).trans_lt hr.1
  rw [paperLeftLim, ite_eq_right (ne_of_gt hr0), min_eq_right]
  · exact hm
  · rw [hm]
    refine isClosed_Ici.mem_of_mapClusterPt ((mapClusterPt_leftLim Z r).mono nhdsWithin_le_nhds) ?_
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu
    exact BGW.Laminations.cadlagWindowInf_le Z hu

/-- Lemma 4.2 with the printed attained-value condition (H1). -/
theorem lemma4_2_H1 {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ Z ∂igExcursionLaw c ν, H1 Z := by
  filter_upwards [ae_H1'_igExcursionLaw hν] with Z hZ
  intro s t hst r₁ r₂ hr₁ hm₁ hr₂ hm₂
  exact hZ s t hst hr₁ (completed_eq_of_attained hr₁ hm₁) hr₂ (completed_eq_of_attained hr₂ hm₂)


private theorem vervaat_at_one (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0) :
    paperVervaat f 1 = Function.leftLim (paperVervaat f) 1 := by
  have he : paperVervaat f =ᶠ[𝓝[<] (1 : unitInterval)] paperVervaatRotation f := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact vervaat_at_of_lt_one f hf hu
  have : (𝓝[<] (1 : unitInterval)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hlim := ((isCadlag (paperVervaatRotation f)).tendsto_nhdsLT_leftLim 1).congr' he.symm
  rw [leftLim_eq_of_tendsto hlim]
  unfold paperVervaat
  rw [dite_eq_left ⟨hf.1.trans hf.2.1.symm, hf.2.1.trans hf.2.2.symm⟩]
  exact Function.update_self _ _ _

private theorem vervaat_leftLim_at_shift (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    {r : unitInterval} (hr : 0 < r) {δ : ℝ}
    (hδ : δ = (paperVervaatTime f : ℝ) ∨ δ = (paperVervaatTime f : ℝ) - 1)
    (hpos : 0 < (r : ℝ) + δ) (hlt : (r : ℝ) + δ < 1) :
    Function.leftLim (paperVervaat f) r =
      Function.leftLim f (⟨(r : ℝ) + δ, hpos.le, hlt.le⟩ : unitInterval) - ⨅ t, f t := by
  let p (u : unitInterval) := projIcc 0 1 zero_le_one ((u : ℝ) + δ)
  have hc : Continuous p := continuous_projIcc.comp (continuous_subtype_val.add continuous_const)
  have hpr : p r = ⟨(r : ℝ) + δ, hpos.le, hlt.le⟩ := projIcc_of_mem _ ⟨hpos.le, hlt.le⟩
  have hleft : ∀ᶠ u in 𝓝[<] r, u < r := self_mem_nhdsWithin
  have hnhds : ∀ᶠ u : unitInterval in 𝓝 r, 0 < (u : ℝ) + δ ∧ (u : ℝ) + δ < 1 :=
    (continuous_subtype_val.add continuous_const).continuousAt.eventually (Ioo_mem_nhds hpos hlt)
  have hnear : ∀ᶠ u in 𝓝[<] r, u < r ∧ 0 < (u : ℝ) + δ ∧ (u : ℝ) + δ < 1 :=
    hleft.and (hnhds.filter_mono nhdsWithin_le_nhds)
  have hp : Tendsto p (𝓝[<] r) (𝓝[<] p r) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hnear.mono ?_⟩
    intro u hu
    rw [hpr, show p u = ⟨(u : ℝ) + δ, hu.2.1.le, hu.2.2.le⟩ from projIcc_of_mem _ ⟨hu.2.1.le, hu.2.2.le⟩]
    exact add_lt_add_left (show (u : ℝ) < r from hu.1) δ
  have he : (fun u => paperVervaat f u) =ᶠ[𝓝[<] r] (fun u => f (p u) - ⨅ t, f t) :=
    hnear.mono fun u hu => (vervaat_at_shift f hf (hu.1.trans_le r.2.2) hδ hu.2.1 hu.2.2).trans
      (congrArg (fun x : unitInterval => f x - ⨅ t, f t) (projIcc_of_mem _ ⟨hu.2.1.le, hu.2.2.le⟩).symm)
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
  apply leftLim_eq_of_tendsto
  rw [tendsto_congr' he, ← hpr]
  exact (((isCadlag f).tendsto_nhdsLT_leftLim (p r)).comp hp).sub_const _

private theorem bridge_minimum_unique (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0) (hw : distinctRationalWindows f)
    (hn : (⨅ t, f t) < 0) :
    ∃! q : unitInterval, min (Function.leftLim f q) (f q) = ⨅ t, f t := by
  have bounds (q : unitInterval) (hq : min (Function.leftLim f q) (f q) = ⨅ t, f t) :
      0 < (q : ℝ) ∧ (q : ℝ) < 1 := by
    refine ⟨lt_of_le_of_ne q.2.1 ?_, lt_of_le_of_ne q.2.2 ?_⟩
    · intro he
      have hq0 : q = 0 := Subtype.ext he.symm
      rw [hq0, leftLim_eq_of_isBot (fun u : unitInterval => u.2.1), min_self, hf.1] at hq
      exact (ne_of_lt hn) hq.symm
    · intro he
      have hq1 : q = 1 := Subtype.ext he
      rw [hq1, hf.2.1, hf.2.2, min_self] at hq
      exact (ne_of_lt hn) hq.symm
  have ordered {r p : unitInterval} (hr : min (Function.leftLim f r) (f r) = ⨅ t, f t)
      (hp : min (Function.leftLim f p) (f p) = ⨅ t, f t) (hrp : r < p) : False := by
    obtain ⟨a, ha0, har⟩ := exists_rat_btwn (bounds r hr).1
    obtain ⟨b, hrb, hbp⟩ := exists_rat_btwn (show (r : ℝ) < p from hrp)
    obtain ⟨d, hbd, hdp⟩ := exists_rat_btwn hbp
    obtain ⟨e, hpe, he1⟩ := exists_rat_btwn (bounds p hp).2
    have hwin {a b : ℝ} {q : unitInterval} (ha : a < (q : ℝ)) (hb : (q : ℝ) < b)
        (hq : min (Function.leftLim f q) (f q) = ⨅ t, f t) : windowMinimum a b f = ⨅ t, f t := by
      let : Nonempty (timeWindow 1 a b) := ⟨⟨q, ha.le, hb.le⟩⟩
      refine le_antisymm ?_ (le_ciInf fun u => ciInf_le (isBounded_range f).bddBelow u.1)
      rw [windowMinimum_eq_unitWindowInf, ← hq]
      exact unitWindowInf_le_completed f ha hb
    exact hw a b d e (by exact_mod_cast ha0.le) (by exact_mod_cast har.le.trans hrb.le)
      (by exact_mod_cast hbd) (by exact_mod_cast hdp.le.trans hpe.le)
      (by exact_mod_cast he1) ((hwin har hrb hr).trans (hwin hdp hpe hp).symm)
  obtain ⟨q, hq⟩ := exists_min_leftLim f zero_le_one
  refine ⟨q, hq, fun r hr => ?_⟩
  rcases lt_trichotomy r q with hlt | heq | hlt
  · exact (ordered hr hq hlt).elim
  · exact heq
  · exact (ordered hq hr hlt).elim

private theorem vervaat_completed_positive (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0) (hw : distinctRationalWindows f)
    (hn : (⨅ t, f t) < 0) (hj : ∀ t : unitInterval, Function.leftLim f t ≤ f t) :
    let Z := paperVervaat f
    Z 1 = 0 ∧ ∀ r : unitInterval, 0 < r → r < 1 → 0 < Function.leftLim Z r ∧
      Function.leftLim Z r ≤ Z r := by
  dsimp only
  let g := paperVervaatTime f
  let m := ⨅ t, f t
  have hg : min (Function.leftLim f g) (f g) = m := by
    have hk := (minimumTimes_compact f).sSup_mem (minimumTimes_nonempty f)
    rw [← cut_eq_sSup] at hk
    obtain ⟨_, hs⟩ := hk
    exact hs
  have hgleft : Function.leftLim f g = m := (min_eq_left (hj g)).symm.trans hg
  have hg0 : 0 < (g : ℝ) := by
    have hg' : g ≠ 0 := by
      intro he
      rw [he, leftLim_eq_of_isBot (fun u : unitInterval => u.2.1), hf.1] at hgleft
      exact (ne_of_lt hn) hgleft.symm
    exact lt_of_le_of_ne g.2.1 (fun h => hg' (Subtype.ext h.symm))
  have hg1 : (g : ℝ) < 1 := by
    refine lt_of_le_of_ne g.2.2 (fun h => ?_)
    rw [show g = 1 from Subtype.ext h, hf.2.1] at hgleft
    exact (ne_of_lt hn) hgleft.symm
  have huniq : ∀ q : unitInterval, min (Function.leftLim f q) (f q) = m → q = g :=
    fun _ hq => (bridge_minimum_unique f hf hw hn).unique hq hg
  constructor
  · rw [vervaat_at_one f hf]
    have hpos : 0 < ((1 : unitInterval) : ℝ) + ((g : ℝ) - 1) := by change 0 < 1 + ((g : ℝ) - 1); linarith
    have hlt : ((1 : unitInterval) : ℝ) + ((g : ℝ) - 1) < 1 := by change 1 + ((g : ℝ) - 1) < 1; linarith
    rw [vervaat_leftLim_at_shift f hf zero_lt_one (Or.inr rfl) hpos hlt]
    have hq : (⟨((1 : unitInterval) : ℝ) + ((g : ℝ) - 1), hpos.le, hlt.le⟩ : unitInterval) = g := by
      apply Subtype.ext
      change 1 + ((g : ℝ) - 1) = g
      ring
    rw [hq, hgleft, sub_self]
  · intro r hr hr'
    let δ := rotationShift f r
    obtain ⟨hq0, hq1⟩ := rotationShift_bounds f hr hr'
    rcases hq1.eq_or_lt with hseam | hmid
    · rw [vervaat_leftLim_at_seam f hf hr hr' hseam, vervaat_at_seam f hf hr' hseam]
      exact ⟨neg_pos.mpr hn, le_rfl⟩
    · let q : unitInterval := ⟨(r : ℝ) + δ, hq0.le, hmid.le⟩
      have hqne : q ≠ g := by
        intro he
        have hreal : (r : ℝ) + δ = g := congrArg Subtype.val he
        have hr0' : (0 : ℝ) < r := hr
        have hr1' : (r : ℝ) < 1 := hr'
        rcases rotationShift_cases f r with h | h <;> change δ = _ at h <;>
          linarith only [h, hreal, hr0', hr1']
      have hpos : m < Function.leftLim f q := by
        have hbound := inf_le_completedValue f q
        rw [min_eq_left (hj q)] at hbound
        exact lt_of_le_of_ne hbound (fun he => hqne (huniq q ((min_eq_left (hj q)).trans he.symm)))
      rw [vervaat_leftLim_at_shift f hf hr (rotationShift_cases f r) hq0 hmid,
        vervaat_at_shift f hf hr' (rotationShift_cases f r) hq0 hmid]
      exact ⟨sub_pos.mpr hpos, sub_le_sub_right (hj q) m⟩


private def standingCertificate (Z : D 1 ℝ) : Prop :=
  Z 1 = 0 ∧ (∀ n, Function.leftLim Z (unitJumpTimeCover n Z) ≤ Z (unitJumpTimeCover n Z)) ∧
    ∀ a b : ℚ, 0 < a → a ≤ b → b < 1 → 0 < windowMinimum a b Z

private theorem measurableSet_standingCertificate : MeasurableSet {Z | standingCertificate Z} := by
  have hj (n : ℕ) := measurable_id.prodMk (unitJumpTimeCover_spec.1 n)
  unfold standingCertificate
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_eq_fun (measurable_eval 1) measurable_const).inter
    ((MeasurableSet.iInter fun n => measurableSet_le
      (measurable_unitLeftLim.comp (hj n)) (measurable_eval₂.comp (hj n))).inter ?_)
  repeat' (apply MeasurableSet.iInter; intro)
  exact measurableSet_lt measurable_const (measurable_windowMinimum _ _)

private theorem standingCertificate_implies (Z : D 1 ℝ) (h : standingCertificate Z) :
    CadlagStandingConditions Z := by
  refine ⟨h.1, fun t ht ht' => ⟨?_, ?_⟩⟩
  · obtain ⟨a, ha0, hat⟩ := exists_rat_btwn (show (0 : ℝ) < t from ht)
    obtain ⟨b, htb, hb1⟩ := exists_rat_btwn (show (t : ℝ) < 1 from ht')
    have hpos := h.2.2 a b (by exact_mod_cast ha0) (by exact_mod_cast hat.le.trans htb.le)
      (by exact_mod_cast hb1)
    rw [windowMinimum_eq_unitWindowInf] at hpos
    exact hpos.trans_le (BGW.Laminations.cadlagWindowInf_le Z ⟨hat.le, htb.le⟩)
  · rw [paperJump, paperLeftLim, ite_eq_right (ne_of_gt ht), sub_nonneg]
    by_cases hj : Z t = Function.leftLim Z t
    · exact hj.ge
    · obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 Z t hj
      simpa only [hn] using h.2.1 n

/-- The standing conditions preceding Lemma 4.2 hold under the excursion law. -/
theorem ae_cadlagStandingConditions_igExcursionLaw {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ Z ∂igExcursionLaw c ν, CadlagStandingConditions Z := by
  have h : ∀ᵐ f ∂ν.toMeasure, standingCertificate (paperVervaat f) := by
    filter_upwards [hν.2.1, ae_distinctRationalWindows hν, ae_bridge_inf_neg hν,
      ae_bridge_no_negativeJump hν] with f hf hw hn hj
    let Z := paperVervaat f
    obtain ⟨hend, hpos⟩ := vervaat_completed_positive f hf hw hn hj
    refine ⟨hend, fun n => ?_, fun a b ha hab hb => ?_⟩
    · let q := unitJumpTimeCover n Z
      rcases eq_or_ne q 0 with hq | hq
      · change Function.leftLim Z q ≤ Z q
        rw [hq, leftLim_eq_of_isBot (fun u : unitInterval => u.2.1)]
      rcases eq_or_ne q 1 with hp | hp
      · change Function.leftLim Z q ≤ Z q
        rw [hp, vervaat_at_one f hf]
      exact (hpos q (lt_of_le_of_ne q.2.1 hq.symm) (lt_of_le_of_ne q.2.2 hp)).2
    · have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
      have hb' : (b : ℝ) < 1 := by exact_mod_cast hb
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      obtain ⟨q, hq, hmin⟩ := exists_window_completedValue_le Z
        (a := a) (b := b) ⟨⟨a, ha'.le, hab'.trans hb'.le⟩, le_rfl, hab'⟩
      have hp := hpos q (ha'.trans_le hq.1) (hq.2.trans_lt hb')
      exact (lt_min hp.1 (hp.1.trans_le hp.2)).trans_le hmin
  exact ((ae_map_iff measurable_paperVervaat.aemeasurable measurableSet_standingCertificate).2 h).mono
    fun Z => standingCertificate_implies Z


private theorem vervaat_has_jump_between (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0) (hj : rationalBridgeJumps f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ r : unitInterval, a < (r : ℝ) ∧ (r : ℝ) < b ∧ 0 < paperJump (paperVervaat f) r := by
  obtain ⟨u, hau, hub⟩ := exists_between hab
  obtain ⟨v, huv, hvb⟩ := exists_between hub
  let U : unitInterval := ⟨u, ha.trans hau.le, hub.le.trans hb⟩
  let V : unitInterval := ⟨v, ha.trans (hau.trans huv).le, hvb.le.trans hb⟩
  let q (r : unitInterval) : ℝ := (r : ℝ) + rotationShift f r
  have hbds {r : unitInterval} (h₁ : a < (r : ℝ)) (h₂ : (r : ℝ) < b) :
      0 < q r ∧ q r ≤ 1 :=
    rotationShift_bounds f (ha.trans_lt h₁) (h₂.trans_le hb)
  have inherit_jump (r : unitInterval) (h₁ : a < (r : ℝ)) (h₂ : (r : ℝ) < b) (h₃ : q r < 1) :
      ∃ s : unitInterval, a < (s : ℝ) ∧ (s : ℝ) < b ∧ 0 < paperJump (paperVervaat f) s := by
    let δ := rotationShift f r
    have hlo : max 0 (a + δ) < q r := max_lt (hbds h₁ h₂).1 (add_lt_add_left h₁ δ)
    have hhi : q r < min 1 (b + δ) := lt_min h₃ (add_lt_add_left h₂ δ)
    obtain ⟨A, hA, hAr⟩ := exists_rat_btwn hlo
    obtain ⟨B, hrB, hB⟩ := exists_rat_btwn hhi
    obtain ⟨x, hAx, hxB, hxj⟩ := hj A B
      (by exact_mod_cast (le_max_left 0 (a + δ)).trans hA.le)
      (by exact_mod_cast hAr.trans hrB)
      (by exact_mod_cast hB.trans_le (min_le_left 1 (b + δ)))
    have hx₀ : 0 < (x : ℝ) := by linarith [le_max_left 0 (a + δ)]
    have hx₁ : (x : ℝ) < 1 := by linarith [min_le_left 1 (b + δ)]
    have hs₀ : a < (x : ℝ) - δ := by linarith [le_max_right 0 (a + δ)]
    have hs₁ : (x : ℝ) - δ < b := by linarith [min_le_right 1 (b + δ)]
    let s : unitInterval := ⟨(x : ℝ) - δ, ha.trans hs₀.le, hs₁.le.trans hb⟩
    refine ⟨s, hs₀, hs₁, ?_⟩
    have hspos : 0 < s := ha.trans_lt hs₀
    have hslt : s < 1 := hs₁.trans_le hb
    have hqeq : (s : ℝ) + δ = x := sub_add_cancel _ _
    have hpos : 0 < (s : ℝ) + δ := hqeq.symm ▸ hx₀
    have hlt : (s : ℝ) + δ < 1 := hqeq.symm ▸ hx₁
    have hxeq : (⟨(s : ℝ) + δ, hpos.le, hlt.le⟩ : unitInterval) = x := Subtype.ext hqeq
    rw [paperJump, paperLeftLim, ite_eq_right (ne_of_gt hspos),
      vervaat_at_shift f hf hslt (rotationShift_cases f r) hpos hlt,
      vervaat_leftLim_at_shift f hf hspos (rotationShift_cases f r) hpos hlt, hxeq]
    linarith
  rcases (hbds (r := U) hau hub).2.eq_or_lt with hU | hU
  · rcases (hbds (r := V) (hau.trans huv) hvb).2.eq_or_lt with hV | hV
    · have hUV := sourceTime_injective f (r₁ := U) (r₂ := V)
        (ha.trans_lt hau) (hub.trans_le hb) (ha.trans_lt (hau.trans huv)) (hvb.trans_le hb)
        (hU.trans hV.symm)
      exact ((ne_of_lt huv) (congrArg Subtype.val hUV)).elim
    · exact inherit_jump V (hau.trans huv) hvb hV
  · exact inherit_jump U hau hub hU

private def rationalJumpDensity (Z : D 1 ℝ) : Prop :=
  ∀ a b : ℚ, 0 ≤ a → a < b → b ≤ 1 →
    ∃ n : ℕ, (a : ℝ) < (unitJumpTimeCover n Z : ℝ) ∧
      (unitJumpTimeCover n Z : ℝ) < b ∧ 0 < paperJump Z (unitJumpTimeCover n Z)

private theorem measurableSet_rationalJumpDensity : MeasurableSet {Z | rationalJumpDensity Z} := by
  have hm (n : ℕ) := measurable_id.prodMk (unitJumpTimeCover_spec.1 n)
  unfold rationalJumpDensity
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  repeat' (apply MeasurableSet.iInter; intro)
  refine MeasurableSet.iUnion fun n => ?_
  have htime := measurable_subtype_coe.comp (unitJumpTimeCover_spec.1 n)
  have heq : MeasurableSet {Z | unitJumpTimeCover n Z = 0} :=
    measurableSet_eq_fun (unitJumpTimeCover_spec.1 n) measurable_const
  have hleft : Measurable (fun Z => paperLeftLim Z (unitJumpTimeCover n Z)) :=
    Measurable.ite heq measurable_const (measurable_unitLeftLim.comp (hm n))
  exact (measurableSet_lt measurable_const htime).inter
    ((measurableSet_lt htime measurable_const).inter
      (measurableSet_lt measurable_const ((measurable_eval₂.comp (hm n)).sub hleft)))

private theorem rationalJumpDensity_implies (Z : D 1 ℝ) (h : rationalJumpDensity Z) : H0 Z := by
  let J := {r : unitInterval | 0 < r ∧ r < 1 ∧ 0 < paperJump Z r}
  have hc : Ioo (0 : unitInterval) 1 ⊆ closure J := by
    intro x hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hx0 : (0 : ℝ) < x := hx.1
    have hx1 : (x : ℝ) < 1 := hx.2
    obtain ⟨a, ha, hax⟩ := exists_rat_btwn (max_lt hx0 (sub_lt_self (x : ℝ) hε))
    obtain ⟨b, hxb, hb⟩ := exists_rat_btwn (lt_min hx1 (lt_add_of_pos_right (x : ℝ) hε))
    obtain ⟨n, hn₁, hn₂, hn₃⟩ := h a b
      (by exact_mod_cast (le_max_left 0 ((x : ℝ) - ε)).trans ha.le)
      (by exact_mod_cast hax.trans hxb)
      (by exact_mod_cast hb.le.trans (min_le_left 1 ((x : ℝ) + ε)))
    let t := unitJumpTimeCover n Z
    refine ⟨t, ⟨?_, ?_, hn₃⟩, ?_⟩
    · exact (le_max_left 0 ((x : ℝ) - ε)).trans_lt (ha.trans hn₁)
    · exact hn₂.trans (hb.trans_le (min_le_left 1 ((x : ℝ) + ε)))
    · change dist (x : ℝ) (t : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 ((x : ℝ) - ε), min_le_right 1 ((x : ℝ) + ε)]
  have hs := closure_minimal hc isClosed_closure
  rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from zero_ne_one)] at hs
  exact fun x => hs ⟨x.2.1, x.2.2⟩

/-- Positive interior jumps in Lemma 4.2 are almost surely dense. -/
theorem ae_H0_igExcursionLaw {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ Z ∂igExcursionLaw c ν, H0 Z := by
  have h : ∀ᵐ f ∂ν.toMeasure, rationalJumpDensity (paperVervaat f) := by
    filter_upwards [hν.2.1, ae_rationalBridgeJumps hν] with f hf hj
    intro a b ha hab hb
    obtain ⟨r, hr₁, hr₂, hr₃⟩ := vervaat_has_jump_between f hf hj (a := a) (b := b)
      (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hb)
    have hr0 : 0 < r := (show (0 : ℝ) ≤ a by exact_mod_cast ha).trans_lt hr₁
    rw [paperJump, paperLeftLim, ite_eq_right (ne_of_gt hr0), sub_pos] at hr₃
    obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 (paperVervaat f) r (ne_of_gt hr₃)
    refine ⟨n, ?_, ?_, ?_⟩
    · rw [hn]
      exact hr₁
    · rw [hn]
      exact hr₂
    · rw [hn, paperJump, paperLeftLim, ite_eq_right (ne_of_gt hr0)]
      exact sub_pos.mpr hr₃
  exact ((ae_map_iff measurable_paperVervaat.aemeasurable measurableSet_rationalJumpDensity).2 h).mono
    fun Z => rationalJumpDensity_implies Z


private theorem vervaat_right_drop (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    (hneg : (⨅ t, f t) < 0) (hjump : ∀ t : unitInterval, Function.leftLim f t ≤ f t)
    (hdrop : bridgeRightDrop f) {r : unitInterval} (hr : r < 1)
    (hj : 0 < paperJump (paperVervaat f) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : unitInterval, r < t ∧ (t : ℝ) < (r : ℝ) + ε ∧ t < 1 ∧
      paperVervaat f t < paperVervaat f r := by
  let g := paperVervaatTime f
  let m := ⨅ t, f t
  let Z := paperVervaat f
  let δ := rotationShift f r
  have hδ := rotationShift_cases f r
  have hg : min (Function.leftLim f g) (f g) = m := by
    have hk := (minimumTimes_compact f).sSup_mem (minimumTimes_nonempty f)
    rw [← cut_eq_sSup] at hk
    obtain ⟨_, hs⟩ := hk
    exact hs
  have hgleft := (min_eq_left (hjump g)).symm.trans hg
  have hg0 : 0 < (g : ℝ) := by
    refine lt_of_le_of_ne g.2.1 (fun h => ?_)
    rw [show g = 0 from Subtype.ext h.symm,
      leftLim_eq_of_isBot (fun u : unitInterval => u.2.1), hf.1] at hgleft
    exact (ne_of_lt hneg) hgleft.symm
  have hg1 : (g : ℝ) < 1 := by
    refine lt_of_le_of_ne g.2.2 (fun h => ?_)
    rw [show g = 1 from Subtype.ext h, hf.2.1] at hgleft
    exact (ne_of_lt hneg) hgleft.symm
  have hδ₀ (h : r = 0) : δ = g := by
    have hc : (g : ℝ) + (r : ℝ) ≤ 1 := by rw [h]; simpa only [show ((0 : unitInterval) : ℝ) = 0 from rfl, add_zero] using hg1.le
    exact ite_eq_left hc
  have hbds : 0 < (r : ℝ) + δ ∧ (r : ℝ) + δ < 1 := by
    rcases eq_or_ne r 0 with he | he
    · rw [hδ₀ he, he, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_add]
      exact ⟨hg0, hg1⟩
    · have hpos : 0 < r := lt_of_le_of_ne r.2.1 he.symm
      obtain ⟨h₀, h₁⟩ := rotationShift_bounds f hpos hr
      rcases h₁.eq_or_lt with hseam | hlt
      · rw [paperJump, paperLeftLim, ite_eq_right he, vervaat_at_seam f hf hr hseam,
          vervaat_leftLim_at_seam f hf hpos hr hseam, sub_self] at hj
        exact (lt_irrefl _ hj).elim
      · exact ⟨h₀, hlt⟩
  let q : unitInterval := ⟨(r : ℝ) + δ, hbds.1.le, hbds.2.le⟩
  have hqv : Z r = f q - m := vervaat_at_shift f hf hr hδ hbds.1 hbds.2
  have hqj : Function.leftLim f q < f q := by
    rcases eq_or_ne r 0 with he | he
    · have hqg : q = g := by
        apply Subtype.ext
        change (r : ℝ) + δ = g
        rw [hδ₀ he, he, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_add]
      rw [paperJump, paperLeftLim, ite_eq_left he, sub_zero, hqv, sub_pos] at hj
      rw [hqg, hgleft]
      simpa only [hqg] using hj
    · have hrl := vervaat_leftLim_at_shift f hf (lt_of_le_of_ne r.2.1 he.symm) hδ hbds.1 hbds.2
      rw [paperJump, paperLeftLim, ite_eq_right he, hqv, hrl, sub_pos] at hj
      linarith
  let η := min ε (min (1 - (r : ℝ)) (1 - (q : ℝ)))
  have hη : 0 < η := lt_min hε (lt_min (sub_pos.mpr hr) (sub_pos.mpr hbds.2))
  obtain ⟨u, hqu, huη, huu⟩ := hdrop q hbds.1 hbds.2 hqj η hη
  have hηε : η ≤ ε := min_le_left _ _
  have hηr : η ≤ 1 - (r : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hηq : η ≤ 1 - (q : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have hrt : (r : ℝ) < (u : ℝ) - δ := by linarith [show (q : ℝ) < u from hqu, show (q : ℝ) = (r : ℝ) + δ from rfl]
  have ht1 : (u : ℝ) - δ < 1 := by linarith [show (q : ℝ) = (r : ℝ) + δ from rfl]
  let t : unitInterval := ⟨(u : ℝ) - δ, r.2.1.trans hrt.le, ht1.le⟩
  have hsum : (t : ℝ) + δ = u := sub_add_cancel _ _
  have hpos : 0 < (t : ℝ) + δ := hsum.symm ▸ (hbds.1.trans hqu)
  have hlt : (t : ℝ) + δ < 1 := by rw [hsum]; linarith
  have htv := vervaat_at_shift f hf (show t < 1 from ht1) hδ hpos hlt
  rw [show (⟨(t : ℝ) + δ, hpos.le, hlt.le⟩ : unitInterval) = u from Subtype.ext hsum] at htv
  refine ⟨t, hrt, ?_, ht1, ?_⟩
  · change (u : ℝ) - δ < (r : ℝ) + ε
    linarith [show (q : ℝ) = (r : ℝ) + δ from rfl]
  · rw [htv, hqv]
    exact sub_lt_sub_right huu _


private def rationalRightDrop (Z : D 1 ℝ) (r : unitInterval) : Prop :=
  ∀ n : ℕ, ∃ q : ℚ, (r : ℝ) < q ∧ (q : ℝ) < 1 ∧ (q : ℝ) < (r : ℝ) + 1 / (n + 1 : ℝ) ∧
    Z (projIcc 0 1 zero_le_one q) < Z r

private theorem measurableSet_rationalRightDrop {R : D 1 ℝ → unitInterval} (hR : Measurable R) :
    MeasurableSet {Z | rationalRightDrop Z (R Z)} := by
  have ht := measurable_subtype_coe.comp hR
  have hv := measurable_eval₂.comp (measurable_id.prodMk hR)
  simp only [rationalRightDrop, Set.ofPred_forall, Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
    (measurableSet_lt ht measurable_const).inter
      ((MeasurableSet.const _).inter ((measurableSet_lt measurable_const (ht.add_const _)).inter
        (measurableSet_lt (measurable_eval _) hv)))

private noncomputable def dropCertificate (Z : D 1 ℝ) : Prop :=
  (0 < paperJump Z 0 → rationalRightDrop Z 0) ∧
  ∀ n, let r := unitJumpTimeCover n Z
       r < 1 → 0 < paperJump Z r → rationalRightDrop Z r

private theorem measurable_paperJump_at {R : D 1 ℝ → unitInterval} (hR : Measurable R) :
    Measurable (fun Z => paperJump Z (R Z)) := by
  have hm := measurable_id.prodMk hR
  have hzero := measurableSet_eq_fun hR (measurable_const (a := (0 : unitInterval)))
  exact (measurable_eval₂.comp hm).sub
    (Measurable.ite hzero measurable_const (measurable_unitLeftLim.comp hm))

private theorem measurableSet_dropCertificate : MeasurableSet {Z | dropCertificate Z} := by
  unfold dropCertificate
  simp only [Set.ofPred_and, imp_iff_not_or, Set.ofPred_or, Set.ofPred_forall]
  refine ((measurableSet_lt measurable_const (measurable_paperJump_at measurable_const)).compl.union
    (measurableSet_rationalRightDrop measurable_const)).inter ?_
  refine MeasurableSet.iInter fun n => ?_
  let hm := unitJumpTimeCover_spec.1 n
  exact (measurableSet_lt hm measurable_const).compl.union
    ((measurableSet_lt measurable_const (measurable_paperJump_at hm)).compl.union
      (measurableSet_rationalRightDrop hm))

private theorem dropCertificate_implies (Z : D 1 ℝ) (h : dropCertificate Z) : H2 Z := by
  intro r hr hrj ε hε _
  have hd : rationalRightDrop Z r := by
    rcases eq_or_ne r 0 with he | he
    · subst r
      exact h.1 hrj
    · rw [paperJump, paperLeftLim, ite_eq_right he, sub_pos] at hrj
      obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 Z r (ne_of_gt hrj)
      have hd' := h.2 n
      simp only [hn] at hd'
      exact hd' hr (by rw [paperJump, paperLeftLim, ite_eq_right he, sub_pos]; exact hrj)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨q, hq₁, hq₂, hq₃, hq₄⟩ := hd n
  let t : unitInterval := ⟨q, r.2.1.trans hq₁.le, hq₂.le⟩
  have hq : projIcc 0 1 zero_le_one (q : ℝ) = t := projIcc_of_mem _ t.2
  rw [hq] at hq₄
  exact (BGW.Laminations.cadlagWindowInf_le Z (t := t) ⟨hq₁.le, by linarith⟩).trans_lt hq₄

private theorem rationalRightDrop_of (Z : D 1 ℝ) (r : unitInterval)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, r < t ∧ (t : ℝ) < (r : ℝ) + ε ∧
      t < 1 ∧ Z t < Z r) : rationalRightDrop Z r := by
  intro n
  let ε : ℝ := 1 / (n + 1 : ℝ)
  obtain ⟨t, hrt, hbound, ht1, hval⟩ := h ε (by dsimp [ε]; positivity)
  have ht : (t : ℝ) < min 1 ((r : ℝ) + ε) := lt_min ht1 hbound
  obtain ⟨δ, hδ, hclose⟩ := exists_right_oscillation Z t (sub_pos.mpr hval)
  have hb : (t : ℝ) < min (min 1 ((r : ℝ) + ε)) ((t : ℝ) + δ) := lt_min ht (lt_add_of_pos_right _ hδ)
  obtain ⟨q, htq, hq⟩ := exists_rat_btwn hb
  have hq₁ : (q : ℝ) < 1 := hq.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hq₂ : (q : ℝ) < (r : ℝ) + ε := hq.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  let p : unitInterval := ⟨q, t.2.1.trans htq.le, hq₁.le⟩
  have hp := hclose p htq.le (hq.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hp
  refine ⟨q, (show (r : ℝ) < t from hrt).trans htq, hq₁, hq₂, ?_⟩
  rw [show projIcc 0 1 zero_le_one (q : ℝ) = p from projIcc_of_mem _ p.2]
  linarith [hp.2]

/-- At each positive jump, the excursion immediately takes lower values as in (H2). -/
theorem ae_H2_igExcursionLaw {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ Z ∂igExcursionLaw c ν, H2 Z := by
  have h : ∀ᵐ f ∂ν.toMeasure, dropCertificate (paperVervaat f) := by
    filter_upwards [hν.2.1, ae_bridge_inf_neg hν, ae_bridge_no_negativeJump hν,
      ae_bridge_rightDrop hν] with f hf hneg hj hd
    refine ⟨fun h₀ => ?_, fun n hr h₁ => ?_⟩
    · exact rationalRightDrop_of _ _ (fun ε hε => vervaat_right_drop f hf hneg hj hd zero_lt_one h₀ hε)
    · exact rationalRightDrop_of _ _ (fun ε hε => vervaat_right_drop f hf hneg hj hd hr h₁ hε)
  exact ((ae_map_iff measurable_paperVervaat.aemeasurable measurableSet_dropCertificate).2 h).mono
    fun Z => dropCertificate_implies Z


private theorem leftLim_le_of_values_below (Z : D 1 ℝ) {s : unitInterval} {L : ℝ}
    (h : ∀ v < (s : ℝ), ∃ t : unitInterval, v < (t : ℝ) ∧ t < s ∧ Z t < L) :
    Function.leftLim Z s ≤ L := by
  by_contra! hL
  obtain ⟨η, hη, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
    ((isCadlag Z).tendsto_nhdsLT_leftLim s |>.eventually (eventually_gt_nhds hL))
  obtain ⟨w, hw, hws, hfw⟩ := h ((s : ℝ) - η) (sub_lt_self _ hη)
  have hmem : w ∈ Metric.ball s η ∩ Iio s := by
    refine ⟨?_, hws⟩
    change dist (w : ℝ) (s : ℝ) < η
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (show (w : ℝ) < s from hws))]
    linarith
  exact (not_lt_of_ge hfw.le) (hnear hmem)

private theorem right_rational_below (f : D 1 ℝ) (s : unitInterval) {b L : ℝ}
    (hs : (s : ℝ) < b) (hb : b ≤ 1) (hval : f s < L) :
    ∃ a : ℚ, (s : ℝ) < a ∧ (a : ℝ) < b ∧ f (projIcc 0 1 zero_le_one a) < L := by
  obtain ⟨δ, hδ, hdist⟩ := exists_right_oscillation f s (sub_pos.mpr hval)
  obtain ⟨a, hsa, hab⟩ := exists_rat_btwn (lt_min hs (lt_add_of_pos_right (s : ℝ) hδ))
  have ha0 : (0 : ℝ) ≤ a := s.2.1.trans hsa.le
  let t : unitInterval := ⟨a, ha0, (hab.le.trans (min_le_left _ _)).trans hb⟩
  have ha := hdist t hsa.le (hab.trans_le (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at ha
  exact ⟨a, hsa, hab.trans_le (min_le_left _ _), by
    rw [show projIcc 0 1 zero_le_one (a : ℝ) = t from projIcc_of_mem _ t.2]
    linarith [ha.2]⟩

private theorem vervaat_crossing_window (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    {s t : unitInterval} {L lo hi : ℝ}
    (hc : localUpcrossing (paperVervaat f) s 0 t L)
    (hq0 : 0 < (s : ℝ) + rotationShift f s) (hq1 : (s : ℝ) + rotationShift f s < 1)
    (hlo : lo < (s : ℝ) + rotationShift f s) (hhi : (s : ℝ) + rotationShift f s < hi) :
    let q : unitInterval := ⟨(s : ℝ) + rotationShift f s, hq0.le, hq1.le⟩
    let m := ⨅ r, f r
    ∃ A B : ℚ, 0 ≤ A ∧ A < B ∧ B < 1 ∧ lo < (A : ℝ) ∧ (B : ℝ) < hi ∧
      f (projIcc 0 1 zero_le_one A) < m + L ∧ localUpcrossing f q A B (m + L) := by
  intro q m
  let Z := paperVervaat f
  let δ := rotationShift f s
  have hδ := rotationShift_cases f s
  obtain ⟨hs0, hst, hright, hleft⟩ := hc
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hslt : s < 1 := hst.trans_le ht1
  let lo' := max (max 0 δ) lo
  let hi' := min (min 1 ((t : ℝ) + δ)) hi
  have hlo' : lo' < (q : ℝ) := max_lt (max_lt hq0 (by
    change δ < (s : ℝ) + δ
    linarith)) hlo
  have hhi' : (q : ℝ) < hi' := lt_min (lt_min hq1 (by
    change (s : ℝ) + δ < (t : ℝ) + δ
    linarith)) hhi
  have hleft' : ∀ v < (q : ℝ), ∃ w : unitInterval, v < (w : ℝ) ∧ w < q ∧
      lo' < (w : ℝ) ∧ f w < m + L := by
    intro v hv
    have hvs : max lo' v - δ < (s : ℝ) := by
      have hh := max_lt hlo' hv
      change max lo' v < (s : ℝ) + δ at hh
      linarith
    obtain ⟨z, hz, hzs, hzL⟩ := hleft _ hvs
    have hzlo : lo' < (z : ℝ) + δ := by linarith [le_max_left lo' v]
    have hzv : v < (z : ℝ) + δ := by linarith [le_max_right lo' v]
    have hzq : (z : ℝ) + δ < (q : ℝ) := add_lt_add_left (show (z : ℝ) < s from hzs) δ
    have hz0 : 0 < (z : ℝ) + δ :=
      ((le_max_left 0 δ).trans (le_max_left (max 0 δ) lo)).trans_lt hzlo
    have hz1 : (z : ℝ) + δ < 1 := hzq.trans hq1
    let w : unitInterval := ⟨(z : ℝ) + δ, hz0.le, hz1.le⟩
    have hz' : Z z = f w - m := vervaat_at_shift f hf (hzs.trans hslt) hδ hz0 hz1
    refine ⟨w, hzv, hzq, hzlo, ?_⟩
    change Z z < L at hzL
    linarith
  obtain ⟨w, _, hwq, hwlo, hwL⟩ := hleft' lo' hlo'
  obtain ⟨A, hwA, hAq, hfA⟩ := right_rational_below f w (show (w : ℝ) < q from hwq) q.2.2 hwL
  obtain ⟨B, hqB, hBhi⟩ := exists_rat_btwn hhi'
  have ha0 : (0 : ℝ) ≤ A := w.2.1.trans hwA.le
  have hab : (A : ℝ) < B := hAq.trans hqB
  have hb1 : (B : ℝ) < 1 := hBhi.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨A, B, by exact_mod_cast ha0, by exact_mod_cast hab, by exact_mod_cast hb1,
    (le_max_right _ _).trans_lt (hwlo.trans hwA), hBhi.trans_le (min_le_right _ _), hfA,
    hAq, hqB, ?_, ?_⟩
  · intro y hqy hyB
    have hy0 : 0 < (y : ℝ) := hq0.trans_le hqy
    have hy1 : (y : ℝ) < 1 := hyB.trans_lt hb1
    have huS : (s : ℝ) ≤ (y : ℝ) - δ := by linarith [show (q : ℝ) ≤ y from hqy]
    have hby : (y : ℝ) < (t : ℝ) + δ := hyB.trans_lt
      (hBhi.trans_le ((min_le_left (min 1 ((t : ℝ) + δ)) hi).trans (min_le_right 1 ((t : ℝ) + δ))))
    have huT : (y : ℝ) - δ < (t : ℝ) := by linarith
    let r : unitInterval := ⟨(y : ℝ) - δ, s.2.1.trans huS, huT.le.trans ht1⟩
    have hqr : (r : ℝ) + δ = y := sub_add_cancel _ _
    have hh0 : 0 < (r : ℝ) + δ := hqr.symm ▸ hy0
    have hh1 : (r : ℝ) + δ < 1 := hqr.symm ▸ hy1
    have hrV := vervaat_at_shift f hf (show r < 1 from huT.trans_le ht1) hδ hh0 hh1
    rw [show (⟨(r : ℝ) + δ, hh0.le, hh1.le⟩ : unitInterval) = y from Subtype.ext hqr] at hrV
    have hL : L ≤ Z r := hright r huS huT.le
    change Z r = f y - m at hrV
    linarith
  · intro v hv
    obtain ⟨z, hz₁, hz₂, _, hz⟩ := hleft' v hv
    exact ⟨z, hz₁, hz₂, hz⟩

private theorem vervaat_minimum_window (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    {a b t : unitInterval} (ht : t ∈ Ioo a b)
    (hm : min (Function.leftLim (paperVervaat f) t) (paperVervaat f t) =
      unitWindowInf (paperVervaat f) a b)
    {lo hi : ℝ} (h0 : 0 < (t : ℝ) + rotationShift f t)
    (h1 : (t : ℝ) + rotationShift f t < 1)
    (hlo : lo < (t : ℝ) + rotationShift f t) (hhi : (t : ℝ) + rotationShift f t < hi) :
    ∃ l u : ℚ, 0 < l ∧ l ≤ u ∧ u < 1 ∧ lo < (l : ℝ) ∧ (u : ℝ) < hi ∧
      windowMinimum l u f = (⨅ s, f s) + unitWindowInf (paperVervaat f) a b := by
  let δ := rotationShift f t
  let q : ℝ := (t : ℝ) + δ
  have hl : max (max 0 ((a : ℝ) + δ)) lo < q :=
    max_lt (max_lt h0 (add_lt_add_left (show (a : ℝ) < t from ht.1) δ)) hlo
  have hu : q < min (min 1 ((b : ℝ) + δ)) hi :=
    lt_min (lt_min h1 (add_lt_add_left (show (t : ℝ) < b from ht.2) δ)) hhi
  obtain ⟨l, hl', hlq⟩ := exists_rat_btwn hl
  obtain ⟨u, hqu, hu'⟩ := exists_rat_btwn hu
  have hl0 : (0 : ℝ) < l := (le_max_left 0 _).trans_lt ((le_max_left _ _).trans_lt hl')
  have hlu : (l : ℝ) < u := hlq.trans hqu
  have hu1 : (u : ℝ) < 1 := hu'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  exact ⟨l, u, by exact_mod_cast hl0, by exact_mod_cast hlu.le, by exact_mod_cast hu1,
    (le_max_right _ _).trans_lt hl', hu'.trans_le (min_le_right _ _),
    local_completed_minimum_window f hf ht hm ((le_max_left _ _).trans_lt hl') hlq hqu
      (hu'.trans_le (min_le_left _ _))⟩

private theorem vervaat_minimum_not_seam (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    (hneg : ∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, 0 < t ∧ (t : ℝ) < ε ∧ f t < 0)
    {a b t : unitInterval} (ht : t ∈ Ioo a b)
    (hm : Function.leftLim (paperVervaat f) t = unitWindowInf (paperVervaat f) a b) :
    (t : ℝ) + rotationShift f t < 1 := by
  have ht0 : 0 < t := a.2.1.trans_lt ht.1
  have ht1 : t < 1 := ht.2.trans_le b.2.2
  rcases (rotationShift_bounds f ht0 ht1).2.eq_or_lt with hseam | hlt
  · exfalso
    let g : ℝ := paperVervaatTime f
    have hgt : g + (t : ℝ) = 1 := by
      have hg := (paperVervaatTime f).2.2
      have ht' : (t : ℝ) < 1 := ht1
      rcases rotationShift_cases f t with h | h <;> dsimp only [g] at * <;> linarith
    obtain ⟨u, hu0, hub, hun⟩ := hneg ((b : ℝ) - t) (sub_pos.mpr ht.2)
    let v : unitInterval := ⟨(t : ℝ) + u, add_nonneg t.2.1 u.2.1, by linarith [b.2.2]⟩
    have hv1 : v < 1 := show (t : ℝ) + u < 1 by linarith [b.2.2]
    have hvu : (v : ℝ) + (g - 1) = u := by change (t : ℝ) + u + (g - 1) = u; linarith
    have hvpos : 0 < (v : ℝ) + (g - 1) := hvu.symm ▸ hu0
    have hvlt : (v : ℝ) + (g - 1) < 1 := by rw [hvu]; linarith [t.2.1, b.2.2]
    have he := vervaat_at_shift f hf hv1 (Or.inr rfl) hvpos hvlt
    rw [show (⟨(v : ℝ) + (g - 1), hvpos.le, hvlt.le⟩ : unitInterval) = u from Subtype.ext hvu] at he
    rw [vervaat_leftLim_at_seam f hf ht0 ht1 hseam] at hm
    have hle := BGW.Laminations.cadlagWindowInf_le (paperVervaat f) (t := v)
      ⟨by change (a : ℝ) ≤ (t : ℝ) + u; linarith [show (a : ℝ) < t from ht.1, u.2.1],
       by change (t : ℝ) + u ≤ b; linarith⟩
    linarith
  · exact hlt

private theorem vervaat_strict_cross (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    (hw : distinctRationalWindows f) (hc : strictRationalCrossings f)
    (hneg : ∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, 0 < t ∧ (t : ℝ) < ε ∧ f t < 0)
    {a b t s : unitInterval} (ht : t ∈ Ioo a b)
    (hm : Function.leftLim (paperVervaat f) t = unitWindowInf (paperVervaat f) a b)
    (htj : Function.leftLim (paperVervaat f) t ≤ paperVervaat f t)
    (hs : localUpcrossing (paperVervaat f) s 0 t (unitWindowInf (paperVervaat f) a b)) :
    Function.leftLim (paperVervaat f) s < unitWindowInf (paperVervaat f) a b ∧
      unitWindowInf (paperVervaat f) a b < paperVervaat f s := by
  let Z := paperVervaat f
  let L := unitWindowInf Z a b
  let m := ⨅ s, f s
  have ht0 : 0 < t := a.2.1.trans_lt ht.1
  have ht1 : t < 1 := ht.2.trans_le b.2.2
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2.1.trans_le t.2.2
  have hmin : min (Function.leftLim Z t) (Z t) = L := (min_eq_left htj).trans hm
  obtain ⟨htq0, _⟩ := rotationShift_bounds f ht0 ht1
  have htq1 := vervaat_minimum_not_seam f hf hneg ht hm
  obtain ⟨hsq0, hsq1⟩ := rotationShift_bounds f hs0 hs1
  rcases hsq1.eq_or_lt with hseam | hsq1
  · exfalso
    have hll := leftLim_le_of_values_below Z hs.2.2.2
    have hrl : L ≤ Z s := hs.2.2.1 s le_rfl hs.2.1.le
    rw [vervaat_leftLim_at_seam f hf hs0 hs1 hseam] at hll
    rw [vervaat_at_seam f hf hs1 hseam] at hrl
    have hL : L = -m := le_antisymm hrl hll
    obtain ⟨l, u, hl, hlu, hu, _, _, hwin⟩ :=
      vervaat_minimum_window f hf ht hmin htq0 htq1 htq0 htq1
    have hzero : windowMinimum l u f = 0 := by
      change windowMinimum l u f = m + L at hwin
      rw [hwin, hL, add_neg_cancel]
    exact hw 0 0 l u le_rfl le_rfl hl hlu hu (by
      simpa only [Rat.cast_zero, windowMinimum_zero, hf.1] using hzero.symm)
  · let Q (r : unitInterval) := (r : ℝ) + rotationShift f r
    have hne : Q s ≠ Q t := fun he => (ne_of_lt (show s < t from hs.2.1))
      (sourceTime_injective f hs0 hs1 ht0 ht1 he)
    have hsep : ∃ A B l u : ℚ, 0 ≤ A ∧ A < B ∧ B < 1 ∧ 0 < l ∧ l ≤ u ∧ u < 1 ∧
        (B < l ∨ u < A) ∧ (windowMinimum l u f = m + L) ∧
        f (projIcc 0 1 zero_le_one A) < m + L ∧
        localUpcrossing f (⟨Q s, hsq0.le, hsq1.le⟩ : unitInterval) A B (m + L) := by
      rcases lt_or_gt_of_ne hne with hst | hts
      · obtain ⟨d, hsd, hdt⟩ := exists_between hst
        obtain ⟨A, B, hA, hAB, hB, _, hBd, hfa, hcross⟩ :=
          vervaat_crossing_window f hf hs hsq0 hsq1 hsq0 hsd
        obtain ⟨l, u, hl, hlu, hu, hdl, _, hwin⟩ :=
          vervaat_minimum_window f hf ht hmin htq0 htq1 hdt htq1
        exact ⟨A, B, l, u, hA, hAB, hB, hl, hlu, hu, Or.inl (by exact_mod_cast hBd.trans hdl),
          hwin, hfa, hcross⟩
      · obtain ⟨d, htd, hds⟩ := exists_between hts
        obtain ⟨A, B, hA, hAB, hB, hdA, _, hfa, hcross⟩ :=
          vervaat_crossing_window f hf hs hsq0 hsq1 hds hsq1
        obtain ⟨l, u, hl, hlu, hu, _, hud, hwin⟩ :=
          vervaat_minimum_window f hf ht hmin htq0 htq1 htq0 htd
        exact ⟨A, B, l, u, hA, hAB, hB, hl, hlu, hu, Or.inr (by exact_mod_cast hud.trans hdA),
          hwin, hfa, hcross⟩
    obtain ⟨A, B, l, u, hA, hAB, hB, hl, hlu, hu, hsep, hwin, hfa, hcross⟩ := hsep
    rw [← hwin] at hfa hcross
    have h := hc A B l u hA hAB hB hl.le hlu hu hsep _ hfa hcross
    rw [hwin] at h
    rw [vervaat_leftLim_at_shift f hf hs0 (rotationShift_cases f s) hsq0 hsq1,
      vervaat_at_shift f hf hs1 (rotationShift_cases f s) hsq0 hsq1]
    constructor <;> linarith [h.1, h.2]


private def lastBelow (Z : D 1 ℝ) (t : unitInterval) (L : ℝ) : unitInterval :=
  sSup {u : unitInterval | u ≤ t ∧ Z u < L}

private theorem vervaat_lastBelow (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    (hw : distinctRationalWindows f) (hc : strictRationalCrossings f)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, 0 < t ∧ (t : ℝ) < ε ∧ f t < 0)
    (hnoj : ∀ t : unitInterval, Function.leftLim f t ≤ f t)
    (hdrop : bridgeRightDrop f)
    {a b t : unitInterval} (ht : t ∈ Ioo a b)
    (hm : paperLeftLim (paperVervaat f) t = unitWindowInf (paperVervaat f) a b) :
    let Z := paperVervaat f
    let L := paperLeftLim Z t
    let s := lastBelow Z t L
    0 < paperJump Z s ∧ paperLeftLim Z s < L ∧ L < Z s := by
  intro Z L s
  have ht0 : 0 < t := a.2.1.trans_lt ht.1
  have ht1 : t < 1 := ht.2.trans_le b.2.2
  have hL : L = unitWindowInf Z a b := hm
  have hm' : Function.leftLim Z t = unitWindowInf Z a b := by
    simpa only [paperLeftLim, ite_eq_right (ne_of_gt ht0)] using hm
  have hneg : (⨅ u, f u) < 0 := by
    obtain ⟨u, _, _, hu⟩ := hnear 1 zero_lt_one
    exact (ciInf_le (isBounded_range f).bddBelow u).trans_lt hu
  have hv := (vervaat_completed_positive f hf hw hneg hnoj).2 t ht0 ht1
  have hLpos : 0 < L := by
    rw [hL, ← hm']
    exact hv.1
  let S : Set unitInterval := {u | u ≤ t ∧ Z u < L}
  by_cases hS : S.Nonempty
  · have hsle : s ≤ a := by
      apply sSup_le
      intro u hu
      by_contra! h
      have hle : L ≤ Z u := hL.symm ▸ BGW.Laminations.cadlagWindowInf_le Z
        (t := u) ⟨h.le, hu.1.trans ht.2.le⟩
      exact (not_lt_of_ge hle) hu.2
    have hst : s < t := hsle.trans_lt ht.1
    have hnot : s ∉ S := by
      intro hss
      obtain ⟨q, hsq, hqt, hq⟩ := right_rational_below Z s hst t.2.2 hss.2
      let u : unitInterval := ⟨q, s.2.1.trans hsq.le, hqt.le.trans t.2.2⟩
      rw [show projIcc 0 1 zero_le_one (q : ℝ) = u from projIcc_of_mem _ u.2] at hq
      exact (not_lt_of_ge (le_sSup (s := S) (a := u) ⟨hqt.le, hq⟩)) hsq
    have hspos : 0 < s := by
      by_contra! hs
      obtain ⟨u, hu⟩ := hS
      have ueq : u = s := le_antisymm (le_sSup hu) (hs.trans u.2.1)
      exact hnot (ueq ▸ hu)
    have hright (u : unitInterval) (hsu : s ≤ u) (hut : u ≤ t) : L ≤ Z u := by
      apply le_of_not_gt
      intro hu
      have H : u ∈ S := ⟨hut, hu⟩
      have he : u = s := le_antisymm (le_sSup H) hsu
      exact hnot (he ▸ H)
    have hleft (v : ℝ) (hvs : v < (s : ℝ)) :
        ∃ u : unitInterval, v < (u : ℝ) ∧ u < s ∧ Z u < L := by
      by_cases hv : 0 ≤ v
      · let v' : unitInterval := ⟨v, hv, hvs.le.trans s.2.2⟩
        obtain ⟨u, hu, hvu⟩ := lt_sSup_iff.mp (show v' < s from hvs)
        exact ⟨u, hvu, lt_of_le_of_ne (le_sSup hu) (fun h => hnot (h ▸ hu)), hu.2⟩
      · obtain ⟨u, hu⟩ := hS
        exact ⟨u, (lt_of_not_ge hv).trans_le u.2.1,
          lt_of_le_of_ne (le_sSup hu) (fun h => hnot (h ▸ hu)), hu.2⟩
    have hc' : localUpcrossing Z s 0 t (unitWindowInf Z a b) :=
      hL ▸ ⟨hspos, hst, hright, hleft⟩
    have ⟨hl, hr⟩ := vervaat_strict_cross f hf hw hc hnear ht hm' hv.2 hc'
    rw [← hL] at hl hr
    rw [paperJump, paperLeftLim, ite_eq_right (ne_of_gt hspos), sub_pos]
    exact ⟨hl.trans hr, hl, hr⟩
  · have hs0 : s = 0 := by
      change sSup S = 0
      rw [Set.not_nonempty_iff_eq_empty.mp hS]
      exact le_antisymm (sSup_le fun _ h => h.elim) (sSup (∅ : Set unitInterval)).2.1
    have hright (u : unitInterval) (hut : u ≤ t) : L ≤ Z u :=
      le_of_not_gt (fun hu => hS ⟨u, hut, hu⟩)
    have hL0 : L ≤ Z 0 := hright 0 ht0.le
    have hL0' : L < Z 0 := by
      refine lt_of_le_of_ne hL0 (fun he => ?_)
      have hz0 : 0 < paperJump Z 0 := by simpa [paperJump, paperLeftLim, ← he] using hLpos
      obtain ⟨u, _, hut, _, hval⟩ := vervaat_right_drop f hf hneg hnoj hdrop
        (r := 0) zero_lt_one hz0 (show (0 : ℝ) < t from ht0)
      have hut' : (u : ℝ) ≤ t := by simpa only [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_add]
        using hut.le
      exact not_lt_of_ge (hright u hut') (hval.trans_eq he.symm)
    rw [hs0, paperJump, paperLeftLim, ite_eq_left rfl, sub_zero]
    exact ⟨hLpos.trans hL0', hLpos, hL0'⟩


private theorem lastBelow_eq_countable (Z : D 1 ℝ) (t : unitInterval) (L : ℝ) :
    lastBelow Z t L = (if Z t < L then t else 0) ⊔
      ⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t ∧ Z (projIcc 0 1 zero_le_one q) < L then
        projIcc 0 1 zero_le_one q else 0 := by
  let S : Set unitInterval := {u | u ≤ t ∧ Z u < L}
  let p (q : ℚ) := projIcc 0 1 zero_le_one (q : ℝ)
  let r (q : ℚ) := if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t ∧ Z (p q) < L then p q else 0
  change sSup S = (if Z t < L then t else 0) ⊔ ⨆ q, r q
  apply le_antisymm
  · apply sSup_le
    intro u hu
    rcases hu.1.eq_or_lt with he | hlt
    · subst u
      rw [ite_eq_left hu.2]
      exact le_sup_left
    · obtain ⟨q, huq, hqt, hq⟩ := right_rational_below Z u hlt t.2.2 hu.2
      have h0 := u.2.1.trans huq.le
      have hp : p q = ⟨q, h0, hqt.le.trans t.2.2⟩ := projIcc_of_mem _ ⟨h0, hqt.le.trans t.2.2⟩
      have hr : r q = p q := ite_eq_left ⟨h0, hqt.le, hq⟩
      have hup : u ≤ p q := hp ▸ huq.le
      have hpr : p q ≤ ⨆ i, r i := hr ▸ le_iSup r q
      exact hup.trans (hpr.trans le_sup_right)
  · refine sup_le ?_ (iSup_le fun q => ?_)
    · by_cases h : Z t < L
      · rw [ite_eq_left h]
        exact le_sSup (s := S) ⟨le_rfl, h⟩
      · exact (ite_eq_right h).symm ▸ (sSup S).2.1
    · unfold r
      split
      · rename_i h
        have hp : p q = ⟨q, h.1, h.2.1.trans t.2.2⟩ :=
          projIcc_of_mem _ ⟨h.1, h.2.1.trans t.2.2⟩
        exact le_sSup (s := S) ⟨hp.symm ▸ h.2.1, h.2.2⟩
      · exact (sSup S).2.1

private theorem measurable_lastBelow (l u : ℚ) :
    Measurable (fun p : D 1 ℝ × unitInterval => lastBelow p.1 p.2 (windowMinimum l u p.1)) := by
  simp_rw [lastBelow_eq_countable]
  have hL : Measurable (fun p : D 1 ℝ × unitInterval => windowMinimum l u p.1) :=
    (measurable_windowMinimum l u).comp measurable_fst
  refine (Measurable.ite (measurableSet_lt measurable_eval₂ hL) measurable_snd measurable_const).sup ?_
  apply Measurable.iSup
  intro q
  have ht : Measurable (fun p : D 1 ℝ × unitInterval => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  exact Measurable.ite
    ((MeasurableSet.const _).inter ((measurableSet_le measurable_const ht).inter
      (measurableSet_lt ((measurable_eval _).comp measurable_fst) hL))) measurable_const measurable_const

private theorem measurable_paperLeftLim :
    Measurable (fun p : D 1 ℝ × unitInterval => paperLeftLim p.1 p.2) :=
  Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const measurable_unitLeftLim

private def badCrossingAt (l u : ℚ) : Set (D 1 ℝ × unitInterval) :=
  {p | 0 ≤ l ∧ u ≤ 1 ∧ (l : ℝ) < p.2 ∧ (p.2 : ℝ) < u ∧
    paperLeftLim p.1 p.2 = windowMinimum l u p.1 ∧
    let L := windowMinimum l u p.1
    let s := lastBelow p.1 p.2 L
    ¬ (0 < paperJump p.1 s ∧ paperLeftLim p.1 s < L ∧ L < p.1 s)}

private theorem measurableSet_badCrossingAt (l u : ℚ) : MeasurableSet (badCrossingAt l u) := by
  have hL : Measurable (fun p : D 1 ℝ × unitInterval => windowMinimum l u p.1) :=
    (measurable_windowMinimum l u).comp measurable_fst
  have ht : Measurable (fun p : D 1 ℝ × unitInterval => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hj := measurable_fst.prodMk (measurable_lastBelow l u)
  have he := measurable_eval₂.comp hj
  have hl := measurable_paperLeftLim.comp hj
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const ht).inter ((measurableSet_lt ht measurable_const).inter
      ((measurableSet_eq_fun measurable_paperLeftLim hL).inter
        ((measurableSet_lt measurable_const (he.sub hl)).inter
          ((measurableSet_lt hl hL).inter (measurableSet_lt hL he))).compl))))

private def badCrossing : Set (D 1 ℝ) := ⋃ l : ℚ, ⋃ u : ℚ, Prod.fst '' badCrossingAt l u

private theorem badCrossing_analytic : AnalyticSet badCrossing := by
  let : StandardBorelSpace (D 1 ℝ) := standardBorelSpace_D
  apply AnalyticSet.iUnion
  intro l
  exact AnalyticSet.iUnion fun u =>
    (measurableSet_badCrossingAt l u).analyticSet_image measurable_fst

private theorem H3_of_notMem_badCrossing (Z : D 1 ℝ) (hZ : Z ∉ badCrossing) : H3 Z := by
  intro t ht ht' ⟨ε, hε, hε0, hε1, hm⟩
  let L := paperLeftLim Z t
  obtain ⟨a, haT, hat⟩ := exists_rat_btwn (sub_lt_self (t : ℝ) hε)
  obtain ⟨b, htb, hbT⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
  have ha0 : (0 : ℝ) ≤ a := (sub_nonneg.mpr hε0).trans haT.le
  have hb1 : (b : ℝ) ≤ 1 := hbT.le.trans (by linarith)
  have hL : L = windowMinimum a b Z := by
    rw [windowMinimum_eq_unitWindowInf]
    apply le_antisymm
    · rw [show L = unitWindowInf Z ((t : ℝ) - ε) ((t : ℝ) + ε) from hm]
      exact BGW.Laminations.le_cadlagWindowInf _ ⟨t, hat.le, htb.le⟩ fun r hr =>
        BGW.Laminations.cadlagWindowInf_le Z ⟨haT.le.trans hr.1, hr.2.trans hbT.le⟩
    · have hmin := (unitWindowInf_le_completed Z hat htb).trans (min_le_left _ _)
      rwa [show L = Function.leftLim Z t by simp only [L, paperLeftLim, ite_eq_right (ne_of_gt ht)]]
  by_contra hn
  apply hZ
  refine mem_iUnion₂.mpr ⟨a, b, ⟨(Z, t), ?_, rfl⟩⟩
  exact ⟨by exact_mod_cast ha0, by exact_mod_cast hb1, hat, htb, hL, by
    rw [← hL]; exact hn⟩

private theorem ae_vervaat_notMem_badCrossing {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ f ∂ν.toMeasure, paperVervaat f ∉ badCrossing := by
  filter_upwards [hν.2.1, ae_distinctRationalWindows hν, ae_bridge_strictRationalCrossings hν,
    ae_bridge_negative_near_zero hν, ae_bridge_no_negativeJump hν, ae_bridge_rightDrop hν]
    with f hf hw hc hnear hnoj hd
  intro hbad
  obtain ⟨l, u, ⟨⟨Z, t⟩, hwit, heq⟩⟩ := mem_iUnion₂.mp hbad
  dsimp only at heq
  subst Z
  obtain ⟨hl, hu, hlt, htu, hm, hbad'⟩ := hwit
  let l' : unitInterval := ⟨l, by exact_mod_cast hl, hlt.le.trans t.2.2⟩
  let u' : unitInterval := ⟨u, t.2.1.trans htu.le, by exact_mod_cast hu⟩
  have hwin : unitWindowInf (paperVervaat f) l' u' = windowMinimum l u (paperVervaat f) :=
    (windowMinimum_eq_unitWindowInf _ _ _).symm
  have h := vervaat_lastBelow f hf hw hc hnear hnoj hd
    (a := l') (b := u') ⟨hlt, htu⟩ (hm.trans hwin.symm)
  exact hbad' (hm ▸ h)

private theorem ae_H3_igExcursionLaw {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) : ∀ᵐ Z ∂igExcursionLaw c ν, H3 Z := by
  let : StandardBorelSpace (D 1 ℝ) := standardBorelSpace_D
  have h0 : ν.toMeasure (paperVervaat ⁻¹' badCrossing) = 0 := by
    have h := ae_iff.1 (ae_vervaat_notMem_badCrossing hν)
    simp only [not_not] at h
    change ν.toMeasure {f | paperVervaat f ∈ badCrossing} = 0
    exact h
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null h0
  have hdis : Disjoint (paperVervaat '' Nᶜ) badCrossing := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨f, hf, rfl⟩ hz
    exact hf (hN hz)
  obtain ⟨W, hW, hWB, hWm⟩ := (hNm.compl.analyticSet_image measurable_paperVervaat).measurablySeparable
    badCrossing_analytic hdis
  have hWae : ∀ᵐ Z ∂igExcursionLaw c ν, Z ∈ W := by
    apply (ae_map_iff measurable_paperVervaat.aemeasurable hWm).2
    exact (measure_eq_zero_iff_ae_notMem.1 hN0).mono fun f hf => hW ⟨f, hf, rfl⟩
  exact hWae.mono fun Z hZ => H3_of_notMem_badCrossing Z (fun hz => Set.disjoint_left.mp hWB hz hZ)

/-- Lemma 4.2 with the standing conditions and completed-minimum uniqueness. -/
theorem lemma4_2 {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ Z ∂igExcursionLaw c ν,
      CadlagStandingConditions Z ∧ H0 Z ∧ H1' Z ∧ H2 Z ∧ H3 Z := by
  filter_upwards [ae_cadlagStandingConditions_igExcursionLaw hν, ae_H0_igExcursionLaw hν,
    ae_H1'_igExcursionLaw hν, ae_H2_igExcursionLaw hν, ae_H3_igExcursionLaw hν] with Z h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩


end

end MinimalFactorizationsLongCycle.Proofs
