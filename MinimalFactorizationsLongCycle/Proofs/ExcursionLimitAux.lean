/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees
import BGW.Skorokhod.VervaatMinimumContinuity
import BGW.Skorokhod.VervaatRotationTimeChange
import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLTAux

/-!
# Padded rotation at a completed minimum
-/

open Filter MeasureTheory Set Topology
open BGW.Skorokhod BGW.Multitype.TwoType BGW.Probability.BridgeConvergence

namespace MinimalFactorizationsLongCycle.Proofs.N8

noncomputable section

private abbrev I := unitInterval
private abbrev J := Icc (0 : ℝ) 2

private def finish : J := ⟨2, by norm_num, by norm_num⟩

private theorem timeChange_zero (σ : TimeChange 1) : σ 0 = 0 :=
  σ.apply_zero zero_le_one

private theorem timeChange_one (σ : TimeChange 1) : σ 1 = 1 :=
  σ.apply_top zero_le_one

private def clip (t : ℝ) : I := projIcc 0 1 zero_le_one t

private theorem clip_val (t : I) : clip (t : ℝ) = t := projIcc_val _ t

private theorem timeChange_of_real (F : ℝ → ℝ) (hF : Continuous F)
    (hmono : StrictMono F) (h0 : F 0 = 0) (h2 : F 2 = 2) :
    ∃ τ : TimeChange 2, ∀ t : J, (τ t : ℝ) = F t := by
  let ψ : J → J := fun t => ⟨F t, by
    constructor
    · simpa only [h0] using hmono.monotone t.2.1
    · simpa only [h2] using hmono.monotone t.2.2⟩
  have hsurj : Function.Surjective ψ := by
    intro t
    have ht : (t : ℝ) ∈ Icc (F 0) (F 2) := by simpa only [h0, h2] using t.2
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
      hF.continuousOn ht
    exact ⟨⟨x, hx⟩, Subtype.ext hxt⟩
  exact ⟨StrictMono.orderIsoOfSurjective ψ (fun _ _ h => hmono h) hsurj, fun _ => rfl⟩

/-- Shift the central interval and interpolate to the fixed endpoints. -/
private theorem exists_paddingShift {δ η : ℝ} (hδ : 0 ≤ δ) (hδη : δ < η) (hη : η ≤ 1) :
    ∃ τ : TimeChange 2,
      (∀ t : J, (t : ℝ) ≤ 1 → (τ t : ℝ) = (1 + δ) * t) ∧
      (∀ t : J, 1 ≤ (t : ℝ) → (t : ℝ) ≤ 2 - η → (τ t : ℝ) = t + δ) ∧
      (∀ t : J, |(τ t : ℝ) - t| ≤ δ) := by
  have hη0 := hδ.trans_lt hδη
  let F (t : ℝ) := t + δ * min t (min 1 ((2 - t) / η))
  have hfirst (t : ℝ) (ht : t ≤ 1) : F t = (1 + δ) * t := by
    have htη : t ≤ (2 - t) / η := by
      apply (le_div_iff₀ hη0).2
      have hh := mul_le_mul_of_nonneg_right ht hη0.le
      linarith
    simp only [F, min_eq_left (le_min ht htη)]
    ring
  have hcentral (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ 2 - η) : F t = t + δ := by
    have h : 1 ≤ (2 - t) / η := (le_div_iff₀ hη0).2 (by linarith)
    simp [F, min_eq_left h, min_eq_right ht]
  have hF : Continuous F := continuous_id.add
    (continuous_const.mul (continuous_id.min
      (continuous_const.min ((continuous_const.sub continuous_id).div_const η))))
  have hform (t : ℝ) : F t = min ((1 + δ) * t)
      (min (t + δ) ((1 - δ / η) * t + 2 * (δ / η))) := by
    simp only [F, mul_min_of_nonneg _ _ hδ, add_min]
    congr 1
    · ring
    · congr 1 <;> ring
  have hmono : StrictMono F := by
    intro s t hst
    rw [hform, hform]
    apply lt_min
    · exact (min_le_left _ _).trans_lt (mul_lt_mul_of_pos_left hst (by linarith))
    · apply lt_min
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
      · have hp : 0 < 1 - δ / η := sub_pos.mpr ((div_lt_one hη0).2 hδη)
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
          (add_lt_add_left (mul_lt_mul_of_pos_left hst hp) _)
  have h2 : F 2 = 2 := by norm_num [F]
  obtain ⟨τ, hτ⟩ := timeChange_of_real F hF hmono (by rw [hfirst 0 (by norm_num), mul_zero]) h2
  refine ⟨τ, fun t ht => (hτ t).trans (hfirst t ht),
    fun t ht ht' => (hτ t).trans (hcentral t ht ht'), ?_⟩
  intro t
  rw [hτ]
  have hp : 0 ≤ min (t : ℝ) (min 1 ((2 - (t : ℝ)) / η)) :=
    le_min t.2.1 (le_min zero_le_one (div_nonneg (sub_nonneg.mpr t.2.2) hη0.le))
  simp only [F, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hδ hp)]
  exact mul_le_of_le_one_right hδ ((min_le_right _ _).trans (min_le_left _ _))

private def rotateValue (f : D 1 ℝ) (a : I) (t : J) : ℝ :=
  if (t : ℝ) < 1 then 0
  else if (t : ℝ) ≤ 2 - a then
    f (clip ((a : ℝ) + t - 1)) - ⨅ s, f s
  else f (clip ((a : ℝ) + t - 2)) - (⨅ s, f s) + (f 1 - f 0)

private theorem rotateValue_first (f : D 1 ℝ) {a q : I} {t : J}
    (ht : 1 ≤ (t : ℝ)) (hq : (q : ℝ) = (a : ℝ) + t - 1) :
    rotateValue f a t = f q - ⨅ s, f s := by
  have h : (t : ℝ) ≤ 2 - a := by linarith [q.2.2]
  simp only [rotateValue, ite_eq_right ht.not_gt, ite_eq_left h, ← hq, clip_val]

private theorem rotateValue_second (f : D 1 ℝ) {a q : I} {t : J}
    (hq0 : 0 < (q : ℝ)) (hq : (q : ℝ) = (a : ℝ) + t - 2) :
    rotateValue f a t = f q - (⨅ s, f s) + (f 1 - f 0) := by
  have h : 2 - (a : ℝ) < t := by linarith
  have ht : 1 ≤ (t : ℝ) := by linarith [a.2.2]
  simp only [rotateValue, ite_eq_right ht.not_gt, ite_eq_right h.not_ge, ← hq, clip_val]

private theorem rotateValue_eq (f : D 1 ℝ) (t : J) :
    paddedVervaat f t = rotateValue f (vervaatTime f) t := by
  by_cases ht : (t : ℝ) < 1
  · rw [paddedVervaat, zeroPad_apply_of_lt _ ht, rotateValue, ite_eq_left ht]
  have ht' := le_of_not_gt ht
  rw [paddedVervaat, zeroPad_apply_of_one_le _ ht']
  have htI : (t : ℝ) - 1 ∈ Icc 0 1 := ⟨by linarith, by linarith [t.2.2]⟩
  rw [show projIcc 0 1 zero_le_one ((t : ℝ) - 1) = ⟨(t : ℝ) - 1, htI⟩ from
    projIcc_of_mem zero_le_one htI]
  change (if (vervaatTime f : ℝ) + ((t : ℝ) - 1) ≤ 1 then _ else _) = _
  unfold rotateValue
  rw [ite_eq_right ht]
  split_ifs <;> try linarith
  · have he : (vervaatTime f : ℝ) + ((t : ℝ) - 1) =
        (vervaatTime f : ℝ) + t - 1 := by ring
    rw [he]
    rfl
  · have he : (vervaatTime f : ℝ) + ((t : ℝ) - 1) - 1 =
        (vervaatTime f : ℝ) + t - 2 := by ring
    change (f (clip ((vervaatTime f : ℝ) + ((t : ℝ) - 1) - 1)) + f 1 -
      (⨅ s, f s) - f 0) = _
    rw [he]
    ring

private theorem paperValue_eq (f : D 1 ℝ)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    (hg : paperVervaatTime f = vervaatTime f) {t : J} (ht : (t : ℝ) < 2) :
    paperZeroPad (paperVervaat f) t = rotateValue f (vervaatTime f) t := by
  rw [← rotateValue_eq]
  by_cases hp : (t : ℝ) < 1
  · rw [paperZeroPad, paddedVervaat, zeroPad_apply_of_lt _ hp, zeroPad_apply_of_lt _ hp]
  rw [paperZeroPad, paddedVervaat, zeroPad_apply_of_one_le _ (le_of_not_gt hp),
    zeroPad_apply_of_one_le _ (le_of_not_gt hp)]
  let q := projIcc 0 1 zero_le_one ((t : ℝ) - 1)
  have hq : q ≠ (1 : I) := by
    have hq' : (q : ℝ) = (t : ℝ) - 1 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one
        (show (t : ℝ) - 1 ∈ Icc 0 1 from ⟨by linarith, by linarith⟩))
    intro he
    rw [he] at hq'
    change (1 : ℝ) = (t : ℝ) - 1 at hq'
    linarith
  change paperVervaat f q = vervaatD f q
  unfold paperVervaat
  rw [dite_eq_left ⟨hf.1.trans hf.2.1.symm, hf.2.1.trans hf.2.2.symm⟩]
  change Function.update (paperVervaatRotation f : I → ℝ) 1 _ q = _
  rw [Function.update_of_ne hq]
  change (if (paperVervaatTime f : ℝ) + q ≤ 1 then _ else _) = _
  simp only [hg]
  rfl

private theorem paperValue_finish (f : D 1 ℝ) (h : paperVervaat f 1 = 0) :
    paperZeroPad (paperVervaat f) finish = 0 := by
  rw [paperZeroPad, zeroPad_apply_of_one_le _ (by norm_num [finish])]
  change paperVervaat f (projIcc 0 1 zero_le_one (2 - 1)) = 0
  rw [show (2 : ℝ) - 1 = 1 by norm_num, projIcc_right]
  exact h

private theorem exists_paddingChange (μ : TimeChange 1) :
    ∃ ω : TimeChange 2,
      (∀ t : J, (t : ℝ) < 1 → (ω t : ℝ) = t) ∧
      ∀ (t : J) (v : I), (v : ℝ) = (t : ℝ) - 1 → (ω t : ℝ) = 1 + μ v := by
  let G (t : ℝ) := min t 1 + max (t - 2) 0
  let C (t : ℝ) := clip (t - 1)
  have hsum (t : ℝ) : G t + C t = t := by
    change min t 1 + max (t - 2) 0 + max 0 (min 1 (t - 1)) = t
    rcases le_total t 1 with h | h
    · rw [min_eq_left h, max_eq_right (by linarith : t - 2 ≤ 0),
        max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))]
      ring
    rcases le_total t 2 with h' | h'
    · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h'),
        min_eq_right (by linarith : t - 1 ≤ 1), max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h'),
        min_eq_left (by linarith : 1 ≤ t - 1), max_eq_right zero_le_one]
      ring
  have hG : Monotone G := fun _ _ h =>
    add_le_add (min_le_min_right _ h) (max_le_max_right _ (sub_le_sub_right h _))
  have hC : Monotone C := fun _ _ h => monotone_projIcc _ (sub_le_sub_right h _)
  let F (t : ℝ) := G t + μ (C t)
  have hmono : StrictMono F := by
    intro s t hst
    rcases (hC hst.le).lt_or_eq with h | h
    · exact add_lt_add_of_le_of_lt (hG hst.le) (μ.strictMono h)
    · have hGst : G s < G t := by
        have hreal := congrArg Subtype.val h
        linarith [hsum s, hsum t]
      exact add_lt_add_of_lt_of_le hGst ((congrArg (fun q => (μ q : ℝ)) h).le)
  have hF : Continuous F :=
    ((continuous_id.min continuous_const).add
      ((continuous_id.sub continuous_const).max continuous_const)).add
      (continuous_subtype_val.comp (μ.continuous.comp
        (continuous_projIcc.comp (continuous_id.sub continuous_const))))
  have hfirst (t : ℝ) (ht : t ≤ 1) : F t = t := by
    have hc : C t = 0 := projIcc_of_le_left zero_le_one (by linarith)
    rw [show F t = G t + μ (C t) from rfl, hc, timeChange_zero μ]
    change G t + 0 = t
    rw [add_zero]
    simp [G, min_eq_left ht, max_eq_right (by linarith : t - 2 ≤ 0)]
  have hlast (t : J) (v : I) (hv : (v : ℝ) = (t : ℝ) - 1) : F t = 1 + μ v := by
    have hc : C t = v := by rw [show C t = clip ((t : ℝ) - 1) from rfl, ← hv, clip_val]
    have hG' : G t = 1 := by
      have ht : 1 ≤ (t : ℝ) := by linarith [v.2.1]
      simp [G, min_eq_right ht, max_eq_right (sub_nonpos.mpr t.2.2)]
    rw [show F t = G t + μ (C t) from rfl, hc, hG']
  have h2 : F 2 = 2 := by
    rw [show F 2 = F (finish : ℝ) from rfl, hlast finish 1 (by norm_num [finish]),
      timeChange_one μ]
    norm_num
  obtain ⟨ω, hω⟩ := timeChange_of_real F hF hmono (hfirst 0 zero_le_one) h2
  exact ⟨ω, fun t ht => (hω t).trans (hfirst t ht.le), fun t v hv => (hω t).trans (hlast t v hv)⟩

private theorem abs_sub_sub_le {x y m n e : ℝ}
    (hxy : |x - y| ≤ e) (hmn : |m - n| ≤ e) : |(x - m) - (y - n)| ≤ 2 * e := by
  rw [show (x - m) - (y - n) = (x - y) + -(m - n) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

private theorem abs_add_bound {x y e d : ℝ} (hx : |x| ≤ e) (hy : |y| ≤ d) :
    |x + y| ≤ e + d :=
  (abs_add_le _ _).trans (add_le_add hx hy)

private theorem dist_paddedVervaat_le (u f : D 1 ℝ) (σ : TimeChange 1) (b : I) {e : ℝ}
    (_he : 0 ≤ e)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    (hg : paperVervaatTime f = vervaatTime f) (hfend : paperVervaat f 1 = 0)
    (hcut : u (vervaatTime u) = ⨅ s, u s)
    (hb : 0 < (b : ℝ)) (hba : σ b < vervaatTime u) (har : vervaatTime u < σ (vervaatTime f))
    (hD : ∀ t, |(σ t : ℝ) - t| ≤ e)
    (hP : ∀ t, |u (σ t) - f t| ≤ e)
    (hM : |(⨅ s, u s) - (⨅ s, f s)| ≤ e)
    (hA : |(vervaatTime u : ℝ) - vervaatTime f| ≤ e)
    (hwindow : ∀ q : I, b ≤ q → q < vervaatTime f → |f q - (⨅ s, f s)| ≤ e) :
    dist (paddedVervaat u) (paperZeroPad (paperVervaat f)) ≤ 6 * e := by
  let g := vervaatTime f
  let a := vervaatTime u
  let r := σ g
  let δ : ℝ := (r : ℝ) - a
  let η : ℝ := (r : ℝ) - σ b
  have hb' : (0 : ℝ) < σ b := by
    have hh := σ.strictMono (show (0 : I) < b from hb)
    rwa [timeChange_zero σ] at hh
  have hba' : (σ b : ℝ) < a := hba
  have har' : (a : ℝ) < r := har
  have hbg : b < g := σ.lt_iff_lt.mp (hba.trans har)
  have hδ : 0 ≤ δ := sub_nonneg.mpr har'.le
  have hδη : δ < η := sub_lt_sub_left hba' _
  have hη : η ≤ 1 := by dsimp [η]; linarith [r.2.2]
  have hδe : δ ≤ 2 * e := by
    have hh := (abs_le.mp (hA)).1
    have hh' := (abs_le.mp (hD g)).2
    dsimp [δ, r, a, g] at *
    linarith only [hh, hh']
  obtain ⟨μ, hμ, hμD⟩ := exists_rotated_timeChange σ g r rfl hD
  obtain ⟨ω, hωearly, hωlate⟩ := exists_paddingChange μ
  obtain ⟨τ, hτearly, hτmid, hτD⟩ := exists_paddingShift hδ hδη hη
  let κ : TimeChange 2 := ω.trans τ
  let endMid : J := ⟨2 + (b : ℝ) - g, by
    constructor <;> linarith [b.2.1, g.2.2, show (b : ℝ) < g from hbg]⟩
  have hmid0 : (1 : ℝ) ≤ endMid := by dsimp [endMid]; linarith [b.2.1, g.2.2]
  have hωmid : (ω endMid : ℝ) = 2 - η := by
    let v : I := ⟨(endMid : ℝ) - 1, by
      constructor <;> linarith [hmid0, endMid.2.2]⟩
    rw [hωlate endMid v rfl, hμ v]
    have hv : (g : ℝ) + v = 1 + b := by dsimp [v, endMid]; ring
    rw [ite_eq_right (show ¬ (g : ℝ) + v ≤ 1 by linarith [hb]), hv]
    have hbv : (1 : ℝ) + b - 1 = b := by ring
    rw [hbv, projIcc_val]
    dsimp [η]
    ring
  have hκmid : (κ endMid : ℝ) = 2 + (σ b : ℝ) - a := by
    change (τ (ω endMid) : ℝ) = _
    rw [hτmid _ (by rw [hωmid]; linarith) (by rw [hωmid]), hωmid]
    dsimp [δ, η]
    ring
  have hκfinish : κ finish = finish := TimeChange.apply_top κ (by norm_num)
  have hD' (t : J) : |(κ t : ℝ) - t| ≤ 5 * e := by
    have hw : |(ω t : ℝ) - t| ≤ 3 * e := by
      by_cases ht : (t : ℝ) < 1
      · rw [hωearly t ht, sub_self, abs_zero]; linarith
      let v : I := ⟨(t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩
      rw [hωlate t v rfl, show 1 + (μ v : ℝ) - t = (μ v : ℝ) - v by dsimp [v]; ring]
      exact (hμD v).trans (by linarith only [hD g])
    change |(τ (ω t) : ℝ) - t| ≤ _
    rw [show (τ (ω t) : ℝ) - t = ((τ (ω t) : ℝ) - ω t) + ((ω t : ℝ) - t) by ring]
    exact (abs_add_bound (hτD (ω t)) hw).trans (by linarith)
  have hu0 : |u 0| ≤ e := by simpa only [timeChange_zero σ, hf.1, sub_zero] using hP 0
  have hu1 : |u 1| ≤ e := by simpa only [timeChange_one σ, hf.2.2, sub_zero] using hP 1
  have huend : |u 1 - u 0| ≤ 2 * e := by
    have h := abs_add_bound hu1 (show |-u 0| ≤ e by rwa [abs_neg])
    rw [← sub_eq_add_neg, ← two_mul] at h
    exact h
  have hclose (q : I) (hq : σ b ≤ q) (hq' : q < r) : |u q - (⨅ s, u s)| ≤ 3 * e := by
    let p := σ.symm q
    have hp : b ≤ p := by simpa [p] using σ.symm.monotone hq
    have hp' : p < g := by simpa [p, r] using σ.symm.strictMono hq'
    have h := abs_sub_sub_le (hP p) hM
    rw [show σ p = q from σ.apply_symm_apply q] at h
    rw [show u q - (⨅ s, u s) = (u q - (⨅ s, u s) - (f p - (⨅ s, f s))) +
      (f p - (⨅ s, f s)) by ring]
    exact (abs_add_bound h (hwindow p hp hp')).trans_eq (by ring)
  have hvalue (t : J) :
      dist (paperZeroPad (paperVervaat f) t) (paddedVervaat u (κ t)) ≤ 6 * e := by
    rw [dist_comm, Real.dist_eq, rotateValue_eq]
    by_cases hfinish : t = finish
    · subst t
      rw [hκfinish, paperValue_finish f hfend, sub_zero,
        rotateValue_second u (q := a) (by linarith [hb', hba']) (by dsimp [finish]; ring),
        hcut, sub_self, zero_add]
      exact huend.trans (by linarith)
    have ht2 : (t : ℝ) < 2 := lt_of_le_of_ne t.2.2 fun h => hfinish (Subtype.ext h)
    rw [paperValue_eq f hf hg ht2]
    by_cases ht : (t : ℝ) < 1
    · have hκearly : (κ t : ℝ) < 1 + δ := by
        change (τ (ω t) : ℝ) < _
        have hh : (ω t : ℝ) ≤ 1 := by rw [hωearly t ht]; exact ht.le
        rw [hτearly _ hh, hωearly t ht]
        simpa only [mul_one] using mul_lt_mul_of_pos_left ht (by linarith : 0 < 1 + δ)
      rw [show rotateValue f g t = 0 from ite_eq_left ht, sub_zero]
      by_cases hlt : (κ t : ℝ) < 1
      · rw [show rotateValue u a (κ t) = 0 from ite_eq_left hlt, abs_zero]
        linarith
      have hκ1 := le_of_not_gt hlt
      let q : I := ⟨(a : ℝ) + κ t - 1, by
        constructor <;> dsimp [δ] at hκearly <;> linarith [a.2.1, r.2.2]⟩
      rw [rotateValue_first u hκ1 (show (q : ℝ) = _ from rfl)]
      exact (hclose q (by change (σ b : ℝ) ≤ (a : ℝ) + κ t - 1; linarith)
        (by change (a : ℝ) + κ t - 1 < r; dsimp [δ] at hκearly; linarith)).trans (by linarith)
    have ht1 := le_of_not_gt ht
    by_cases htmid : t ≤ endMid
    · let v : I := ⟨(t : ℝ) - 1, ⟨by linarith, by linarith⟩⟩
      have hωt := hωlate t v rfl
      have hw1 : 1 ≤ (ω t : ℝ) := by rw [hωt]; linarith [(μ v).2.1]
      have hωt' : (ω t : ℝ) ≤ 2 - η := by
        rw [← hωmid]
        exact ω.monotone htmid
      have hκt : (κ t : ℝ) = 1 + μ v + δ := by
        change (τ (ω t) : ℝ) = _
        rw [hτmid _ hw1 hωt', hωt]
      have hκ1 : 1 ≤ (κ t : ℝ) := by linarith [(μ v).2.1]
      rcases le_or_gt ((g : ℝ) + v) 1 with hgv | hgv
      · let q : I := ⟨(g : ℝ) + v, add_nonneg g.2.1 v.2.1, hgv⟩
        have hq : (q : ℝ) = (g : ℝ) + t - 1 := by dsimp [q, v]; ring
        have hμt : (μ v : ℝ) = (σ q : ℝ) - r := by
          rw [hμ v, ite_eq_left hgv, projIcc_of_mem zero_le_one q.2]
        rw [rotateValue_first f ht1 hq, rotateValue_first u hκ1
          (show (σ q : ℝ) = (a : ℝ) + κ t - 1 by rw [hκt, hμt]; dsimp [δ]; ring)]
        exact (abs_sub_sub_le (hP q) hM).trans (by linarith)
      · let q : I := ⟨(g : ℝ) + v - 1, by
          constructor <;> linarith [g.2.2, v.2.2]⟩
        have hq0 : 0 < (q : ℝ) := by dsimp [q]; linarith
        have hq : (q : ℝ) = (g : ℝ) + t - 2 := by dsimp [q, v]; ring
        have hσq : 0 < (σ q : ℝ) := by
          have hh := σ.strictMono (show (0 : I) < q from hq0)
          rwa [timeChange_zero σ] at hh
        have hμt : (μ v : ℝ) = (σ q : ℝ) + 1 - r := by
          rw [hμ v, ite_eq_right hgv.not_ge, projIcc_of_mem zero_le_one q.2]
        rw [rotateValue_second f hq0 hq, rotateValue_second u hσq
          (show (σ q : ℝ) = (a : ℝ) + κ t - 2 by rw [hκt, hμt]; dsimp [δ]; ring),
          hf.1, hf.2.2, sub_self, add_zero]
        rw [show u (σ q) - (⨅ s, u s) + (u 1 - u 0) - (f q - (⨅ s, f s)) =
          ((u (σ q) - (⨅ s, u s)) - (f q - (⨅ s, f s))) + (u 1 - u 0) by ring]
        exact (abs_add_bound (abs_sub_sub_le (hP q) hM) huend).trans (by linarith)
    · have htmid : (endMid : ℝ) < t := lt_of_not_ge htmid
      have htmid' : (κ endMid : ℝ) < κ t := κ.strictMono htmid
      have hκt2 : (κ t : ℝ) < 2 := by
        have hh : κ t < κ finish := κ.strictMono ht2
        rwa [hκfinish] at hh
      let p : I := ⟨(g : ℝ) + t - 2, by
        have hmid : (endMid : ℝ) = 2 + (b : ℝ) - g := rfl
        constructor <;> linarith [b.2.1, g.2.2]⟩
      let q : I := ⟨(a : ℝ) + κ t - 2, by
        constructor <;> linarith [a.2.2]⟩
      have hp : b ≤ p := by
        change (b : ℝ) ≤ (g : ℝ) + t - 2
        change 2 + (b : ℝ) - g < (t : ℝ) at htmid
        linarith
      have hp' : p < g := by change (g : ℝ) + t - 2 < g; linarith
      have hq : σ b ≤ q := by change (σ b : ℝ) ≤ (a : ℝ) + κ t - 2; linarith
      have hq' : q < r := by change (a : ℝ) + κ t - 2 < r; linarith
      rw [rotateValue_second f (hb.trans_le (show (b : ℝ) ≤ p from hp)) rfl,
        rotateValue_second u (hb'.trans_le (show (σ b : ℝ) ≤ q from hq)) rfl,
        hf.1, hf.2.2, sub_self, add_zero]
      rw [show u q - (⨅ s, u s) + (u 1 - u 0) - (f p - (⨅ s, f s)) =
        ((u q - (⨅ s, u s)) + (u 1 - u 0)) + -(f p - (⨅ s, f s)) by ring]
      exact (abs_add_bound (abs_add_bound (hclose q hq hq') huend)
        (show |-(f p - (⨅ s, f s))| ≤ e by rw [abs_neg]; exact hwindow p hp hp')).trans_eq (by ring)
  let : Nonempty J := ⟨finish⟩
  rw [dist_comm, dist_eq_j1Dist]
  exact (j1Dist_le_timeChange_cost (by norm_num) _ _ κ).trans
    (max_le ((ciSup_le hD').trans (by linarith)) (ciSup_le hvalue))

/-- The padded rotations converge when the approximating cuts attain the minimum
as a path value and the limiting cut attains it as a left limit. -/
public theorem tendsto_paddedRotation {u : ℕ → D 1 ℝ} {f : D 1 ℝ}
    (hu : Tendsto u atTop (𝓝 f))
    (hcut : ∀ᶠ n in atTop, u n (vervaatTime (u n)) = ⨅ s, u n s)
    (hf : f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0)
    (hg : paperVervaatTime f = vervaatTime f)
    (hint : 0 < (vervaatTime f : ℝ) ∧ (vervaatTime f : ℝ) < 1)
    (huniq : ∀ t : unitInterval,
      min (Function.leftLim f t) (f t) = ⨅ s, f s → t = vervaatTime f)
    (hleft : Function.leftLim f (vervaatTime f) = ⨅ s, f s)
    (hend : paperVervaat f 1 = 0) :
    Tendsto (fun n => paddedVervaat (u n)) atTop (𝓝 (paperZeroPad (paperVervaat f))) := by
  let g := vervaatTime f
  let m := ⨅ s, f s
  have hmf : m ≤ f g := ciInf_le (isBounded_range f).bddBelow _
  rcases hmf.eq_or_lt with heq | hjump
  · have hc : ContinuousAt f g := (continuousAt_iff_leftLim_eq f g).2 (hleft.trans heq)
    have hc1 : ContinuousAt f (1 : I) := (continuousAt_iff_leftLim_eq f 1).2 (hf.2.1.trans hf.2.2.symm)
    have hv := (continuousAt_vervaatD hf.1 hc1 huniq hint hc).1.tendsto.comp hu
    have hh := continuous_zeroPad.continuousAt.tendsto.comp hv
    have he : paddedVervaat f = paperZeroPad (paperVervaat f) := by
      apply BGW.Skorokhod.ext
      intro t
      by_cases ht : t = finish
      · subst t
        rw [paperValue_finish f hend, rotateValue_eq,
          rotateValue_second f (q := g) hint.1 (by dsimp [finish]; ring), ← heq, hf.1, hf.2.2]
        ring
      have ht' : (t : ℝ) < 2 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
      rw [paperValue_eq f hf hg ht', rotateValue_eq]
    change Tendsto (fun n => paddedVervaat (u n)) _ (𝓝 (paddedVervaat f)) at hh
    rwa [he] at hh
  obtain ⟨σ, hd, hp⟩ := tendsto_iff_exists_timeChange.mp hu
  have ht := (continuousAt_vervaatTime huniq).tendsto.comp hu
  have hinf := (lipschitzWith_one_iInf zero_le_one).continuous.continuousAt.tendsto.comp hu
  let z n := (σ n).symm (vervaatTime (u n))
  have hz : Tendsto z atTop (𝓝 g) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.mp hd).2 (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp ht (ε / 2) (half_pos hε)] with n hn hn'
    have hdisp := (le_ciSup (bddAbove_displacement zero_le_one (σ n)) (z n)).trans_lt hn
    have hdist : dist (vervaatTime (u n)) (z n) < ε / 2 := by
      simpa only [Subtype.dist_eq, Real.dist_eq, z, OrderIso.apply_symm_apply] using hdisp
    rw [dist_comm] at hdist
    change dist (vervaatTime (u n)) g < ε / 2 at hn'
    exact (dist_triangle (z n) (vervaatTime (u n)) g).trans_lt (by linarith)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := min (ε / 8) ((f g - m) / 4)
  have he : 0 < e := lt_min (by positivity) (div_pos (sub_pos.mpr hjump) (by norm_num))
  have hj : 3 * e < f g - m := by
    have hh : e ≤ (f g - m) / 4 := min_le_right _ _
    linarith
  have hl := ((isCadlag f).tendsto_nhdsLT_leftLim g).eventually
    (Metric.ball_mem_nhds _ he)
  rw [hleft] at hl
  change f ⁻¹' Metric.ball m e ∈ 𝓝[<] g at hl
  rw [Metric.mem_nhdsWithin_iff] at hl
  obtain ⟨d, hd0, hdl⟩ := hl
  have hg0 : 0 < (g : ℝ) := hint.1
  obtain ⟨b₀, hb₀, hb₁⟩ := exists_between (max_lt hg0 (by linarith : (g : ℝ) - d < g))
  let b : I := ⟨b₀, (le_max_left _ _).trans hb₀.le, hb₁.le.trans g.2.2⟩
  have hb : 0 < (b : ℝ) := (le_max_left _ _).trans_lt hb₀
  have hwindow (q : I) (hqb : b ≤ q) (hqg : q < g) : |f q - m| ≤ e := by
    have hmem : q ∈ Metric.ball g d ∩ Iio g := by
      refine ⟨?_, hqg⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hqb' : b₀ ≤ (q : ℝ) := hqb
      have hqg' : (q : ℝ) < g := hqg
      have hh := (le_max_right (0 : ℝ) ((g : ℝ) - d)).trans_lt hb₀
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [← Real.dist_eq]
    exact (show dist (f q) m < e from hdl hmem).le
  have hrcont : Tendsto f (𝓝[≥] g) (𝓝 (f g)) := by
    rw [← nhdsGT_sup_nhdsWithin_singleton, tendsto_sup, nhdsWithin_singleton]
    exact ⟨(isCadlag f).isRightContinuous g, tendsto_pure_nhds f g⟩
  obtain ⟨d', hd'0, hdr⟩ := Metric.mem_nhdsWithin_iff.mp
    (hrcont.eventually (Metric.ball_mem_nhds _ he))
  filter_upwards [hcut, (tendsto_order.mp hd).2 e he, (tendsto_order.mp hp).2 e he,
    Metric.tendsto_nhds.mp ht e he, Metric.tendsto_nhds.mp hinf e he,
    Metric.tendsto_nhds.mp hz d' hd'0, hz.eventually (eventually_gt_nhds (show b < g from hb₁))]
    with n hn hdn hpn htn hmn hzn hbz
  have hDn (t : I) : |(σ n t : ℝ) - t| ≤ e :=
    ((le_ciSup (bddAbove_displacement zero_le_one (σ n)) t).trans_lt hdn).le
  have hPn (t : I) : |u n (σ n t) - f t| ≤ e := by
    rw [← Real.dist_eq]
    exact ((le_ciSup (bddAbove_comp_dist zero_le_one _ _ (σ n)) t).trans_lt hpn).le
  have hmn' : |(⨅ s, u n s) - m| ≤ e := by
    rw [← Real.dist_eq]
    exact hmn.le
  have htn' : |(vervaatTime (u n) : ℝ) - g| ≤ e := by
    rw [← Real.dist_eq, ← Subtype.dist_eq]
    exact htn.le
  have hzg : z n < g := by
    by_contra! hge
    have hnear : |f (z n) - f g| ≤ e := by
      rw [← Real.dist_eq]
      exact (show dist (f (z n)) (f g) < e from hdr ⟨hzn, hge⟩).le
    have hsample := hPn (z n)
    rw [show σ n (z n) = vervaatTime (u n) from (σ n).apply_symm_apply _, hn] at hsample
    linarith [(abs_le.mp hsample).1, (abs_le.mp hnear).1, (abs_le.mp hmn').2]
  have h1 : σ n b < vervaatTime (u n) := by
    simpa only [z, OrderIso.apply_symm_apply] using (σ n).strictMono hbz
  have h2 : vervaatTime (u n) < σ n g := by
    simpa only [z, OrderIso.apply_symm_apply] using (σ n).strictMono hzg
  have hdist := dist_paddedVervaat_le (u n) f (σ n) b he.le hf hg hend hn
    hb h1 h2 hDn hPn hmn' htn' hwindow
  exact hdist.trans_lt (by have hh : e ≤ ε / 8 := min_le_left _ _; linarith)

end

end MinimalFactorizationsLongCycle.Proofs.N8
