/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Laminations
import MinimalFactorizationsLongCycle.Proofs.Regularity
import BGW.Laminations.CadlagAux
import BGW.Laminations.ChordCrossing
import BGW.Laminations.CodedRangeMeasurable
import BGW.Laminations.ContinuousCodingClosed
import BGW.Laminations.FactorizationBrownianReductionsAuxPrefixChords
import BGW.Laminations.TreeDissectionBridgeAux
import BGW.Skorokhod.JumpEnumeration
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lamination coding and reductions for Section 4
-/

public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology BGW.Laminations

namespace MinimalFactorizationsLongCycle.Proofs

open BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.Laminations BGW.Skorokhod
open BGW.Laminations.LongCycleFactorization (vertexAugmentedPrefixLaw)
open BGW.Laminations.BrownianAux (nonCrossingPair_swap_left nonCrossingPair_swap_right)

private def PaperFirstReturn (Z : D 1 ℝ) (s t : unitInterval) : Prop :=
  s < t ∧ (t : ℝ) = sInf {x : ℝ | ∃ u : unitInterval, s < u ∧
    Z u ≤ paperLeftLim Z s ∧ x = (u : ℝ)}

private theorem firstReturn_bounds {Z : D 1 ℝ} {s t : unitInterval}
    (h : PaperFirstReturn Z s t) :
    Z t ≤ paperLeftLim Z s ∧ ∀ r ∈ Ioo s t, paperLeftLim Z s < Z r := by
  obtain ⟨hst, ht⟩ := h
  let A : Set ℝ := {x : ℝ | ∃ u : unitInterval, s < u ∧
    Z u ≤ paperLeftLim Z s ∧ x = (u : ℝ)}
  change (t : ℝ) = sInf A at ht
  have hb : BddBelow A := by
    refine ⟨(s : ℝ), ?_⟩
    rintro _ ⟨u, hu, _, rfl⟩
    exact_mod_cast hu.le
  have hne : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty] at ht
    have htpos : (0 : ℝ) < t := by
      exact_mod_cast (bot_le.trans_lt hst : (0 : unitInterval) < t)
    exact htpos.ne' ht
  have hright : ContinuousWithinAt Z (Ici t) t := by
    rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton t, tendsto_sup]
    exact ⟨(isCadlag Z).isRightContinuous t,
      by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z t⟩
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sInf hne hb
  choose v hsv hv huv using huA
  have hlim : Tendsto v atTop (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    simpa only [← huv, ← ht] using hu
  have hvt (n : ℕ) : t ≤ v n := by
    have hle := csInf_le hb (show u n ∈ A from ⟨v n, hsv n, hv n, huv n⟩)
    rw [← ht, huv n] at hle
    exact_mod_cast hle
  have hlim' : Tendsto v atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hvt⟩
  refine ⟨le_of_tendsto (hright.tendsto.comp hlim') (Eventually.of_forall hv), ?_⟩
  intro r hr
  by_contra! hle
  have hinf := csInf_le hb (show (r : ℝ) ∈ A from ⟨r, hr.1, hle, rfl⟩)
  rw [← ht] at hinf
  exact hr.2.not_ge (by exact_mod_cast hinf)

private theorem firstReturn_no_interleaving {Z : D 1 ℝ} {a b c d : unitInterval}
    (hab : PaperFirstReturn Z a b) (hcd : PaperFirstReturn Z c d)
    (hac : a < c) (hcb : c < b) (hbd : b < d) : False := by
  have ha := firstReturn_bounds hab
  have hc := firstReturn_bounds hcd
  have hlevel : paperLeftLim Z a ≤ paperLeftLim Z c := by
    have hc0 : c ≠ 0 := (bot_le.trans_lt hac).ne'
    rw [show paperLeftLim Z c = Function.leftLim Z c by simp [paperLeftLim, hc0]]
    let _ := nhdsLT_neBot_of_exists_lt ⟨a, hac⟩
    apply ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim c)
    filter_upwards [Ioo_mem_nhdsLT hac] with r hr
    exact (ha.2 r ⟨hr.1, hr.2.trans hcb⟩).le
  exact (hc.2 b ⟨hcb, hbd⟩).not_ge (ha.1.trans hlevel)

private theorem firstReturn_nonCrossing {Z : D 1 ℝ} {a b c d : unitInterval}
    (hab : PaperFirstReturn Z a b) (hcd : PaperFirstReturn Z c d) :
    NonCrossingPair (a, b) (c, d) := by
  apply nonCrossingPair_of_ordered hab.1 hcd.1
  by_cases hbc : b ≤ c
  · exact Or.inl hbc
  by_cases hda : d ≤ a
  · exact Or.inr (Or.inl hda)
  rcases le_total a c with hac | hca
  · rcases le_total d b with hdb | hbd
    · exact Or.inr (Or.inr (Or.inl ⟨hac, hdb⟩))
    · rcases hac.eq_or_lt with rfl | hac
      · exact Or.inr (Or.inr (Or.inr ⟨le_rfl, hbd⟩))
      · rcases hbd.eq_or_lt with h | hbd
        · exact Or.inr (Or.inr (Or.inl ⟨hac.le, h.ge⟩))
        · exact (firstReturn_no_interleaving hab hcd hac (lt_of_not_ge hbc) hbd).elim
  · rcases le_total b d with hbd | hdb
    · exact Or.inr (Or.inr (Or.inr ⟨hca, hbd⟩))
    · rcases hca.eq_or_lt with rfl | hca
      · exact Or.inr (Or.inr (Or.inl ⟨le_rfl, hdb⟩))
      · rcases hdb.eq_or_lt with h | hdb
        · exact Or.inr (Or.inr (Or.inr ⟨hca.le, h.ge⟩))
        · exact (firstReturn_no_interleaving hcd hab hca (lt_of_not_ge hda) hdb).elim

/-- Lemma 4.1. The closure of the càdlàg chord union is a geodesic lamination. -/
theorem lemma4_1 (Z : D 1 ℝ) (hZ : CadlagStandingConditions Z)
    (hH1 : H1 Z) (hH3 : H3 Z) :
    IsGeodesicLamination (paperCadlagCompacts Z) := by
  have _ : CadlagStandingConditions Z ∧ H1 Z ∧ H3 Z := ⟨hZ, hH1, hH3⟩
  -- Closure only requires noncrossing, which follows from the first-return rule.
  refine ⟨{p | paperCadlagRel Z p.1 p.2}, ?_, rfl⟩
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq
  change a = b ∨ PaperFirstReturn Z a b ∨ PaperFirstReturn Z b a at hp
  change c = d ∨ PaperFirstReturn Z c d ∨ PaperFirstReturn Z d c at hq
  rcases hp with rfl | hab | hba
  · exact nonCrossingPair_diagonal_left a (c, d)
  · rcases hq with rfl | hcd | hdc
    · exact (nonCrossingPair_diagonal_left c (a, b)).symm
    · exact firstReturn_nonCrossing hab hcd
    · exact nonCrossingPair_swap_right (firstReturn_nonCrossing hab hdc)
  · rcases hq with rfl | hcd | hdc
    · exact (nonCrossingPair_diagonal_left c (a, b)).symm
    · exact nonCrossingPair_swap_left (firstReturn_nonCrossing hba hcd)
    · exact nonCrossingPair_swap_left (nonCrossingPair_swap_right (firstReturn_nonCrossing hba hdc))

section AlmostSureCoding

private theorem rightContinuous_ge (Z : D 1 ℝ) (s : unitInterval) :
    ContinuousWithinAt Z (Ici s) s := by
  rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton s, tendsto_sup]
  exact ⟨(isCadlag Z).isRightContinuous s,
    by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds Z s⟩

private theorem paperLeftLim_of_pos {Z : D 1 ℝ} {s : unitInterval} (hs : 0 < s) :
    paperLeftLim Z s = Function.leftLim Z s := ite_eq_right hs.ne'

private theorem left_level_ge {Z : D 1 ℝ} {a s : unitInterval} {L : ℝ} (has : a < s)
    (h : ∀ x ∈ Ioo a s, L ≤ Z x) : L ≤ paperLeftLim Z s := by
  rw [paperLeftLim_of_pos (bot_le.trans_lt has)]
  let _ := nhdsLT_neBot_of_exists_lt ⟨a, has⟩
  exact ge_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim s)
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT has) |>.mono h)

private theorem standing_left_le {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    {s : unitInterval} (hs : s < 1) : paperLeftLim Z s ≤ Z s := by
  rcases eq_or_ne s 0 with rfl | hs0
  · have hpos : ∀ᶠ x in 𝓝[>] (0 : unitInterval), 0 ≤ Z x :=
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).mono fun x hx =>
        (hZ.2 x hx.1 hx.2).1.le
    let _ := nhdsGT_neBot_of_exists_gt ⟨(1 : unitInterval), zero_lt_one⟩
    simpa [paperLeftLim] using ge_of_tendsto ((isCadlag Z).isRightContinuous 0) hpos
  · exact sub_nonneg.mp (hZ.2 s (bot_lt_iff_ne_bot.mpr hs0) hs).2

private theorem firstReturn_of_bounds {Z : D 1 ℝ} {s t : unitInterval}
    (hst : s < t) (ht : Z t ≤ paperLeftLim Z s)
    (h : ∀ r ∈ Ioo s t, paperLeftLim Z s < Z r) : PaperFirstReturn Z s t := by
  let A : Set ℝ := {x | ∃ u : unitInterval, s < u ∧ Z u ≤ paperLeftLim Z s ∧ x = (u : ℝ)}
  have hm : (t : ℝ) ∈ A := ⟨t, hst, ht, rfl⟩
  have hlo : ∀ x ∈ A, (t : ℝ) ≤ x := by
    rintro _ ⟨u, hsu, hu, rfl⟩
    exact le_of_not_gt fun hut => (h u ⟨hsu, hut⟩).not_ge hu
  exact ⟨hst, (le_csInf ⟨(t : ℝ), hm⟩ hlo).antisymm (csInf_le ⟨(t : ℝ), hlo⟩ hm)⟩

private theorem lastBelow_le {Z : D 1 ℝ} {r s : unitInterval} {L : ℝ}
    (h : ∀ x ≤ r, Z x < L → x ≤ s) :
    sSup {x : unitInterval | x ≤ r ∧ Z x < L} ≤ s := by
  let S : Set unitInterval := {x | x ≤ r ∧ Z x < L}
  by_cases hn : S.Nonempty
  · exact csSup_le hn fun x hx => h x hx.1 hx.2
  · change sSup S ≤ s
    rw [show S = ∅ from Set.not_nonempty_iff_eq_empty.mp hn, csSup_empty]
    exact bot_le

private theorem window_eq_of_left_level {Z : D 1 ℝ} {a r b : unitInterval} {L : ℝ}
    (har : a < r) (hrb : r < b) (hr : paperLeftLim Z r = L)
    (h : ∀ x ∈ Icc a b, L ≤ Z x) : unitWindowInf Z a b = L := by
  apply le_antisymm _ (le_cadlagWindowInf Z ⟨r, har.le, hrb.le⟩ h)
  rw [← hr]
  exact left_level_ge har fun x hx => cadlagWindowInf_le Z ⟨hx.1.le, hx.2.le.trans hrb.le⟩

private theorem H3_of_open_window {Z : D 1 ℝ} (hH3 : H3 Z)
    {a r b : unitInterval} {L : ℝ} (har : a < r) (hrb : r < b)
    (hr : paperLeftLim Z r = L) (h : ∀ x ∈ Ioo a b, L ≤ Z x) :
    let p : unitInterval := sSup {x : unitInterval | x ≤ r ∧ Z x < L}
    0 < paperJump Z p ∧ paperLeftLim Z p < L ∧ L < Z p := by
  let ε : ℝ := min ((r : ℝ) - a) ((b : ℝ) - r) / 2
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr har) (sub_pos.mpr hrb)) (by norm_num)
  have hlo : (a : ℝ) < (r : ℝ) - ε := by
    have := min_le_left ((r : ℝ) - a) ((b : ℝ) - r)
    dsimp [ε] at hε ⊢
    linarith
  have hhi : (r : ℝ) + ε < b := by
    have := min_le_right ((r : ℝ) - a) ((b : ℝ) - r)
    dsimp [ε] at hε ⊢
    linarith
  have hεr : ε ≤ (r : ℝ) := by linarith [a.2.1]
  have hε1 : ε ≤ 1 - (r : ℝ) := by linarith [b.2.2]
  let l : unitInterval := ⟨(r : ℝ) - ε, ⟨sub_nonneg.mpr hεr, by linarith [r.2.2]⟩⟩
  let u : unitInterval := ⟨(r : ℝ) + ε, ⟨by linarith [r.2.1], by linarith⟩⟩
  have hm : unitWindowInf Z l u = L :=
    window_eq_of_left_level (sub_lt_self _ hε) (lt_add_of_pos_right _ hε) hr
      (fun x hx => h x ⟨hlo.trans_le hx.1, hx.2.trans_lt hhi⟩)
  have hc := hH3 r (bot_le.trans_lt har) (hrb.trans_le le_top)
    ⟨ε, hε, hεr, hε1, hr.trans hm.symm⟩
  simpa only [hr] using hc

-- A second contact with the starting level would violate either the strict crossing in (H3)
-- or the uniqueness of completed minima in (H1′).
private theorem strict_left_between {Z : D 1 ℝ}
    (hZ : CadlagStandingConditions Z) (hH1 : H1' Z) (hH3 : H3 Z)
    {s t : unitInterval} (h : ∀ x ∈ Ioo s t, paperLeftLim Z s ≤ Z x) :
    ∀ r ∈ Ioo s t, paperLeftLim Z s < paperLeftLim Z r := by
  intro r hr
  let L := paperLeftLim Z s
  have hrl : L ≤ paperLeftLim Z r := left_level_ge hr.1 fun x hx =>
    h x ⟨hx.1, hx.2.trans hr.2⟩
  by_contra! hle
  have hre : paperLeftLim Z r = L := hle.antisymm hrl
  let p : unitInterval := sSup {x : unitInterval | x ≤ r ∧ Z x < L}
  have hp := H3_of_open_window hH3 hr.1 hr.2 hre h
  have hps : p ≤ s := lastBelow_le fun x hxr hx => by
    by_contra! hsx
    exact (h x ⟨hsx, hxr.trans_lt hr.2⟩).not_gt hx
  rcases hps.lt_or_eq with hps | he
  · obtain ⟨a, hpa, has⟩ := exists_between hps
    obtain ⟨b, hrb, hbt⟩ := exists_between hr.2
    have hbound : ∀ x ∈ Icc a b, L ≤ Z x := by
      intro x hx
      rcases le_or_gt x r with hxr | hrx
      · by_contra! hlt
        exact (hpa.trans_le hx.1).not_ge (le_csSup (OrderTop.bddAbove _) ⟨hxr, hlt⟩)
      · exact h x ⟨hr.1.trans hrx, hx.2.trans_lt hbt⟩
    have hm := window_eq_of_left_level (has.trans hr.1) hrb hre hbound
    have hsmin : min (paperLeftLim Z s) (Z s) = unitWindowInf Z a b :=
      (min_eq_left (standing_left_le hZ (hr.1.trans (hr.2.trans_le le_top)))).trans hm.symm
    have hrmin : min (paperLeftLim Z r) (Z r) = unitWindowInf Z a b :=
      (min_eq_left (standing_left_le hZ (hr.2.trans_le le_top))).trans (hre.trans hm.symm)
    exact hr.1.ne (hH1 a b (has.trans (hr.1.trans hrb))
      ⟨has, hr.1.trans hrb⟩ hsmin ⟨has.trans hr.1, hrb⟩ hrmin)
  · have hlt : paperLeftLim Z p < L := hp.2.1
    rw [he] at hlt
    exact (lt_irrefl _) hlt

private theorem paperLeftLim_tendsto_right (Z : D 1 ℝ) (s : unitInterval) :
    Tendsto (paperLeftLim Z) (𝓝[>] s) (𝓝 (Z s)) := by
  apply (closed_nhds_basis (Z s)).tendsto_right_iff.2
  rintro S ⟨hS, hclosed⟩
  rcases eq_or_neBot (𝓝[>] s) with hbot | hne
  · simp [hbot]
  have hn := (isCadlag Z).isRightContinuous s |>.eventually hS
  have hex : (Ioi s).Nonempty :=
    Filter.nonempty_of_mem (self_mem_nhdsWithin : Ioi s ∈ 𝓝[>] s)
  obtain ⟨c, hsc, hc⟩ := (nhdsGT_basis_of_exists_gt hex).mem_iff.mp hn
  filter_upwards [Ioo_mem_nhdsGT hsc] with x hx
  rw [paperLeftLim_of_pos (bot_le.trans_lt hx.1)]
  let _ := nhdsLT_neBot_of_exists_lt ⟨s, hx.1⟩
  apply hclosed.mem_of_tendsto ((isCadlag Z).tendsto_nhdsLT_leftLim x)
  filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
  exact hc ⟨hy.1, hy.2.trans hx.2⟩

private theorem paperLeftLim_cont_left (Z : D 1 ℝ) (s : unitInterval) :
    ContinuousWithinAt (paperLeftLim Z) (Iic s) s := by
  by_cases hs : s = 0
  · subst s
    rw [show Iic (0 : unitInterval) = {0} by
      ext x
      simp only [mem_Iic, mem_singleton_iff]
      exact ⟨bot_unique, Eq.le⟩]
    exact continuousWithinAt_singleton
  · have h : ∀ᶠ x in 𝓝[Iic s] s, paperLeftLim Z x = Function.leftLim Z x :=
      (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (bot_lt_iff_ne_bot.mpr hs))).mono
        fun _ hx => paperLeftLim_of_pos hx
    exact ((continuousWithinAt_leftLim_Iic
      ((isCadlag Z).tendsto_nhdsLT_leftLim s)).congr_of_eventuallyEq h
        (paperLeftLim_of_pos (bot_lt_iff_ne_bot.mpr hs)))

private theorem value_drop {Z : D 1 ℝ} (hH2 : H2 Z) {s t : unitInterval}
    (hst : s < t) (hj : paperLeftLim Z s < Z s) : ∃ r ∈ Ioo s t, Z r < Z s := by
  obtain ⟨b, hsb, hbt⟩ := exists_between hst
  have hε : (0 : ℝ) < (b : ℝ) - s := sub_pos.mpr hsb
  have hε1 : (b : ℝ) - s ≤ 1 - (s : ℝ) := sub_le_sub_right b.2.2 _
  have hd := hH2 s (hst.trans_le le_top) (sub_pos.mpr hj) _ hε hε1
  rw [add_sub_cancel] at hd
  obtain ⟨r, hr, hlt⟩ := exists_cadlagWindow_value_lt Z ⟨s, le_rfl, hsb.le⟩ hd
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun e => hlt.ne (congrArg Z e).symm),
    hr.2.trans_lt hbt⟩, hlt⟩

private theorem ordered_return_of_tendsto {Z : D 1 ℝ}
    (hZ : CadlagStandingConditions Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    {u v : ℕ → unitInterval} (hfr : ∀ n, PaperFirstReturn Z (u n) (v n))
    {s t : unitInterval} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hst : s < t) : PaperFirstReturn Z s t := by
  have hlevel : Tendsto (fun n => paperLeftLim Z (u n)) atTop (𝓝 (paperLeftLim Z s)) := by
    by_cases hj : paperLeftLim Z s = Z s
    · have hleft := (paperLeftLim_cont_left Z s).tendsto
      have hright := paperLeftLim_tendsto_right Z s
      have hh : Tendsto (paperLeftLim Z) (𝓝 s) (𝓝 (paperLeftLim Z s)) := by
        rw [← nhdsLE_sup_nhdsGT s, tendsto_sup]
        exact ⟨hleft, hj ▸ hright⟩
      exact hh.comp hu
    -- At a jump, the right drop forces the starting times to approach from the left.
    have hj' := lt_of_le_of_ne (standing_left_le hZ (hst.trans_le le_top)) hj
    obtain ⟨r, hr, hdrop⟩ := value_drop hH2 hst hj'
    have hbound : ∀ᶠ n in atTop, paperLeftLim Z (u n) ≤ Z r := by
      filter_upwards [hu.eventually (Iio_mem_nhds hr.1), hv.eventually (Ioi_mem_nhds hr.2)]
        with n hn hm using ((firstReturn_bounds (hfr n)).2 r ⟨hn, hm⟩).le
    have hright : ∀ᶠ n in atTop, s < u n → Z r < paperLeftLim Z (u n) := by
      have hh := (paperLeftLim_tendsto_right Z s).eventually (eventually_gt_nhds hdrop)
      rw [eventually_nhdsWithin_iff] at hh
      exact hu.eventually hh
    exact (paperLeftLim_cont_left Z s).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu, (hbound.and hright).mono fun _ h =>
        le_of_not_gt fun hs => (h.2 hs).not_ge h.1⟩)
  have hlo : ∀ r ∈ Ioo s t, paperLeftLim Z s ≤ Z r := by
    intro r hr
    apply le_of_tendsto hlevel
    filter_upwards [hu.eventually (Iio_mem_nhds hr.1), hv.eventually (Ioi_mem_nhds hr.2)]
      with n hn hm using ((firstReturn_bounds (hfr n)).2 r ⟨hn, hm⟩).le
  apply firstReturn_of_bounds hst _ (fun r hr =>
    (strict_left_between hZ hH1 hH3 hlo r hr).trans_le
      (standing_left_le hZ (hr.2.trans_le le_top)))
  by_cases ht : t = 1
  · rw [ht, hZ.1]
    by_cases hs : s = 0
    · simp [hs, paperLeftLim]
    exact left_level_ge (bot_lt_iff_ne_bot.mpr hs) fun x hx =>
      (hZ.2 x hx.1 (hx.2.trans_le le_top)).1.le
  by_contra! hbad
  have ht1 : t < 1 := lt_top_iff_ne_top.mpr ht
  have hnear := (rightContinuous_ge Z t).tendsto (Ioi_mem_nhds hbad)
  have hle : paperLeftLim Z t ≤ paperLeftLim Z s := by
    by_contra! hgt
    obtain ⟨L, hL, hLt⟩ := exists_between (lt_min hgt hbad)
    have hl := ((isCadlag Z).tendsto_nhdsLT_leftLim t).eventually
      (eventually_gt_nhds ((lt_min_iff.mp hLt).1.trans_eq
        (paperLeftLim_of_pos (bot_le.trans_lt hst))))
    have hr := (rightContinuous_ge Z t).tendsto.eventually
      (eventually_gt_nhds (lt_min_iff.mp hLt).2)
    rw [eventually_nhdsWithin_iff] at hl hr
    obtain ⟨n, hn, hn', hnL⟩ :=
      ((hv.eventually hl).and ((hv.eventually hr).and
        (hlevel.eventually (eventually_lt_nhds hL)))).exists
    exact (lt_of_le_of_lt (firstReturn_bounds (hfr n)).1 hnL).not_gt
      (if h : v n < t then hn h else hn' (le_of_not_gt h))
  have heq := hle.antisymm (left_level_ge hst hlo)
  obtain ⟨b, htb, hb⟩ := (mem_nhdsGE_iff_exists_Ico_subset' ht1).mp hnear
  have hlow : ∀ x ∈ Ioo s b, paperLeftLim Z s ≤ Z x := by
    intro x hx
    by_cases hxt : x < t
    · exact hlo x ⟨hx.1, hxt⟩
    · exact (hb ⟨le_of_not_gt hxt, hx.2⟩).le
  exact (strict_left_between hZ hH1 hH3 hlow t ⟨hst, htb⟩).ne' heq

private theorem isClosed_paperCadlagRel (Z : D 1 ℝ)
    (hZ : CadlagStandingConditions Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z) :
    IsClosed {p : unitInterval × unitInterval | paperCadlagRel Z p.1 p.2} := by
  apply IsSeqClosed.isClosed
  intro x p hx hp
  rcases p with ⟨s, t⟩
  have hs := hp.fst_nhds
  have ht := hp.snd_nhds
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hf : ∀ᶠ n in atTop, PaperFirstReturn Z (x n).1 (x n).2 := by
      filter_upwards [hs.eventually_lt ht hst] with n hn
      rcases hx n with he | hf | hr
      · exact (hn.ne he).elim
      · exact hf
      · exact (hn.not_gt hr.1).elim
    obtain ⟨φ, hφ, hφf⟩ := extraction_of_frequently_atTop hf.frequently
    exact Or.inr (Or.inl (ordered_return_of_tendsto hZ hH1 hH2 hH3 hφf
      (hs.comp hφ.tendsto_atTop) (ht.comp hφ.tendsto_atTop) hst))
  · exact Or.inl rfl
  · have hf : ∀ᶠ n in atTop, PaperFirstReturn Z (x n).2 (x n).1 := by
      filter_upwards [ht.eventually_lt hs hts] with n hn
      rcases hx n with he | hf | hr
      · exact (hn.ne he.symm).elim
      · exact (hn.not_gt hf.1).elim
      · exact hr
    obtain ⟨φ, hφ, hφf⟩ := extraction_of_frequently_atTop hf.frequently
    exact Or.inr (Or.inr (ordered_return_of_tendsto hZ hH1 hH2 hH3 hφf
      (ht.comp hφ.tendsto_atTop) (hs.comp hφ.tendsto_atTop) hts))

private theorem codedSet_eq_paperChordUnion {R : Set (unitInterval × unitInterval)}
    (h : (0, 0) ∈ R) : codedSet R = paperChordUnion R := by
  apply union_eq_right.mpr
  intro z hz
  exact mem_iUnion₂.mpr ⟨(0, 0), h, hz⟩

/-- Under the excursion law the raw union of Lemma 4.1 is already closed. -/
theorem lemma4_1_raw_ae {c : ℝ} {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    ∀ᵐ Z ∂igExcursionLaw c ν,
      paperCadlagSet Z = Subtype.val '' (paperCadlagCompacts Z : Set ClosedDisk) := by
  filter_upwards [lemma4_2 hν] with Z ⟨hZ, _, hH1, hH2, hH3⟩
  change Subtype.val '' _ = Subtype.val '' closure _
  rw [← codedSet_eq_paperChordUnion (show (0, 0) ∈ {p | paperCadlagRel Z p.1 p.2}
    from Or.inl rfl),
    (isCompact_codedSet_of_isClosed (isClosed_paperCadlagRel Z hZ hH1 hH2 hH3)).isClosed.closure_eq]

noncomputable section

private def rationalTime (q : ℚ) : unitInterval :=
  projIcc 0 1 zero_le_one (q : ℝ)

private theorem rationalTime_between {a b : unitInterval} (hab : a < b) :
    ∃ q : ℚ, rationalTime q ∈ Ioo a b := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  refine ⟨q, ?_⟩
  let r : unitInterval := ⟨q, a.2.1.trans hq₁.le, hq₂.le.trans b.2.2⟩
  rw [show rationalTime q = r from projIcc_of_mem _ r.2]
  exact ⟨hq₁, hq₂⟩

private theorem denseRange_rationalTime : DenseRange rationalTime := by
  intro s
  have hc : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have hs : (s : ℝ) ∈ closure (range fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast _
  have h := image_closure_subset_closure_image hc ⟨(s : ℝ), hs, projIcc_of_mem _ s.2⟩
  rwa [← Set.range_comp'] at h

private def returnCandidate (Z : D 1 ℝ) (s : unitInterval) (q : ℚ) : ℝ :=
  if s < rationalTime q ∧ Z (rationalTime q) < paperLeftLim Z s then (rationalTime q : ℝ) else 1

private def rationalReturn (Z : D 1 ℝ) (s : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (⨅ q : ℚ, returnCandidate Z s q)

private theorem measurable_paperLeftLim_at {s : D 1 ℝ → unitInterval} (hs : Measurable s) :
    Measurable (fun Z => paperLeftLim Z (s Z)) := by
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const
    (measurable_unitLeftLim.comp (measurable_id.prodMk hs))

private theorem measurable_rationalReturn {s : D 1 ℝ → unitInterval} (hs : Measurable s) :
    Measurable (fun Z => rationalReturn Z (s Z)) := by
  apply continuous_projIcc.measurable.comp
  apply Measurable.iInf
  intro q
  exact Measurable.ite ((measurableSet_lt hs measurable_const).inter
    (measurableSet_lt (measurable_eval _) (measurable_paperLeftLim_at hs)))
    measurable_const measurable_const

-- (H1′) and (H3) turn the weak return into a strict undershoot arbitrarily close on the
-- right, unless the return is at time one.
private theorem rationalReturn_eq {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    (hH1 : H1' Z) (hH3 : H3 Z) {s t : unitInterval}
    (hfr : PaperFirstReturn Z s t) : rationalReturn Z s = t := by
  obtain ⟨ht, hinterior⟩ := firstReturn_bounds hfr
  have hlow (q : ℚ) : (t : ℝ) ≤ returnCandidate Z s q := by
    unfold returnCandidate
    split
    · rename_i hq
      exact le_of_not_gt fun h => (hinterior _ ⟨hq.1, h⟩).not_gt hq.2
    · exact t.2.2
  have hbdd : BddBelow (range (returnCandidate Z s)) := ⟨t, by
    rintro _ ⟨q, rfl⟩
    exact hlow q⟩
  have hInf : (⨅ q : ℚ, returnCandidate Z s q) = (t : ℝ) := by
    apply le_antisymm _ (le_ciInf hlow)
    by_contra! h
    let b : unitInterval := ⟨_, t.2.1.trans h.le, (ciInf_le hbdd (0 : ℚ)).trans (by
      unfold returnCandidate
      split
      · exact (rationalTime _).2.2
      · exact le_rfl)⟩
    have htb : t < b := h
    have hlt : ∃ u ∈ Ico t b, Z u < paperLeftLim Z s := by
      by_contra! hn
      have hh : ∀ x ∈ Ioo s b, paperLeftLim Z s ≤ Z x := fun x hx =>
        if hxt : x < t then (hinterior x ⟨hx.1, hxt⟩).le else hn x ⟨le_of_not_gt hxt, hx.2⟩
      exact ((strict_left_between hZ hH1 hH3 hh t ⟨hfr.1, htb⟩).trans_le
        (standing_left_le hZ (htb.trans_le le_top))).not_ge ht
    obtain ⟨u, hu, hZlt⟩ := hlt
    have hnhds := (rightContinuous_ge Z u).tendsto (Iio_mem_nhds hZlt)
    obtain ⟨v, hv, hvL⟩ := (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hu.2).mp hnhds
    obtain ⟨q, hq⟩ := rationalTime_between hv.1
    have hqL := hvL ⟨hq.1.le, hq.2⟩
    have hq' : returnCandidate Z s q = (rationalTime q : ℝ) :=
      ite_eq_left ⟨hfr.1.trans (hu.1.trans_lt hq.1), hqL⟩
    have hqInf := ciInf_le hbdd q
    rw [hq'] at hqInf
    exact (hq.2.trans_le hv.2).not_ge hqInf
  rw [rationalReturn, hInf, projIcc_of_mem _ t.2]

private theorem exists_return_of_barrier {Z : D 1 ℝ} {a b c : unitInterval}
    (hab : a < b) (hbc : b ≤ c)
    (hbarrier : ∀ r ∈ Ioo a b, paperLeftLim Z a < Z r)
    (hc : Z c ≤ paperLeftLim Z a) :
    ∃ d ∈ Icc b c, PaperFirstReturn Z a d := by
  let S : Set ℝ := {x | ∃ r : unitInterval, a < r ∧ Z r ≤ paperLeftLim Z a ∧ x = (r : ℝ)}
  have hm : (c : ℝ) ∈ S := ⟨c, hab.trans_le hbc, hc, rfl⟩
  have hlow : ∀ x ∈ S, (b : ℝ) ≤ x := by
    rintro _ ⟨r, hr, hZr, rfl⟩
    exact le_of_not_gt fun h => (hbarrier r ⟨hr, h⟩).not_ge hZr
  have hl := le_csInf ⟨(c : ℝ), hm⟩ hlow
  have hh := csInf_le ⟨(b : ℝ), hlow⟩ hm
  let d : unitInterval := ⟨sInf S, b.2.1.trans hl, hh.trans c.2.2⟩
  exact ⟨d, ⟨hl, hh⟩, hab.trans_le hl, rfl⟩

private theorem interior_jump_return {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    {s : unitInterval} (hs : 0 < s) (hs1 : s < 1) (hj : 0 < paperJump Z s) :
    ∃ t, PaperFirstReturn Z s t := by
  have hL : 0 ≤ paperLeftLim Z s := left_level_ge hs fun x hx =>
    (hZ.2 x hx.1 (hx.2.trans hs1)).1.le
  have hn := (rightContinuous_ge Z s).tendsto (Ioi_mem_nhds (sub_pos.mp hj))
  obtain ⟨b, hb, hbhigh⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hs1).mp hn
  obtain ⟨t, _, ht⟩ := exists_return_of_barrier hb (show b ≤ 1 from le_top)
    (fun r hr => hbhigh ⟨hr.1.le, hr.2⟩) (by rwa [hZ.1])
  exact ⟨t, ht⟩

private def completedLevel (Z : D 1 ℝ) (t : unitInterval) : ℝ :=
  min (Function.leftLim Z t) (Z t)

private theorem completedLevel_lsc (Z : D 1 ℝ) : LowerSemicontinuous (completedLevel Z) := by
  intro t c hc
  change c < min (Function.leftLim Z t) (Z t) at hc
  have h₁ := (continuousWithinAt_leftLim_Iic
    ((isCadlag Z).tendsto_nhdsLT_leftLim t)).tendsto.eventually
      (eventually_gt_nhds (lt_min_iff.mp hc).1)
  have h₂ := ((isCadlag Z).tendsto_nhdsLT_leftLim t).eventually
    (eventually_gt_nhds (lt_min_iff.mp hc).1)
  have h₃ := (paperLeftLim_tendsto_right Z t).eventually
    (eventually_gt_nhds (lt_min_iff.mp hc).2)
  have h₄ := ((isCadlag Z).isRightContinuous t).eventually
    (eventually_gt_nhds (lt_min_iff.mp hc).2)
  rw [← nhdsLE_sup_nhdsGT t, eventually_sup]
  refine ⟨?_, ?_⟩
  · have hh : ∀ᶠ x in 𝓝[≤] t, c < Z x := by
      rw [← nhdsLT_sup_nhdsWithin_singleton t, eventually_sup, nhdsWithin_singleton]
      exact ⟨h₂, eventually_pure.mpr (lt_min_iff.mp hc).2⟩
    exact (h₁.and hh).mono fun _ h => lt_min h.1 h.2
  · filter_upwards [h₃, h₄, self_mem_nhdsWithin] with x hx hy (hxt : t < x)
    exact lt_min (paperLeftLim_of_pos (bot_le.trans_lt hxt) ▸ hx) hy

private theorem completedLevel_eq_left {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    {t : unitInterval} (ht : 0 < t) (ht1 : t < 1) :
    completedLevel Z t = paperLeftLim Z t := by
  rw [completedLevel, ← paperLeftLim_of_pos ht, min_eq_left (standing_left_le hZ ht1)]

private theorem exists_interior_jump_return_near {Z : D 1 ℝ}
    (hZ : CadlagStandingConditions Z) (hH0 : H0 Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    {s a b t : unitInterval} (hsa : s < a) (hab : a ≤ b) (hbt : b < t)
    (hs : paperLeftLim Z s = Z s) (hfr : PaperFirstReturn Z s t) :
    ∃ p ∈ Ioo s a, ∃ q ∈ Icc b t, 0 < paperJump Z p ∧ PaperFirstReturn Z p q := by
  obtain ⟨ht, hinside⟩ := firstReturn_bounds hfr
  have hstrict := strict_left_between hZ hH1 hH3 (fun r hr => (hinside r hr).le)
  obtain ⟨m, hm, hmin⟩ :=
    LowerSemicontinuousOn.exists_isMinOn (nonempty_Icc.mpr hab) isCompact_Icc
      ((completedLevel_lsc Z).lowerSemicontinuousOn (Icc a b))
  let M := completedLevel Z m
  have hM : Z s < M := by
    rw [← hs, show M = paperLeftLim Z m from completedLevel_eq_left hZ
      (bot_le.trans_lt (hsa.trans_le hm.1)) ((hm.2.trans_lt hbt).trans_le le_top)]
    exact hstrict m ⟨hsa.trans_le hm.1, hm.2.trans_lt hbt⟩
  have hn := (isCadlag Z).isRightContinuous s |>.eventually (eventually_lt_nhds hM)
  obtain ⟨c, hsc, hc⟩ := (nhdsGT_basis_of_exists_gt ⟨a, hsa⟩).mem_iff.mp hn
  obtain ⟨w, hw, hwj⟩ := (dense_iff_inter_open.mp hH0) (Ioo s (min a c))
    isOpen_Ioo (nonempty_Ioo.mpr (lt_min hsa hsc))
  have hwa := hw.2.trans_le (min_le_left _ _)
  have hwM : Z w < M := hc ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩
  -- A drop from a nearby jump gives an interior completed minimum. Its crossing in (H3)
  -- supplies a jump start above the original return level.
  obtain ⟨v, hv, hvw⟩ := value_drop hH2 hwa (sub_pos.mp hwj.2.2)
  have hwn := (paperLeftLim_tendsto_right Z w).eventually (eventually_gt_nhds hvw)
  obtain ⟨d, hwd, hd⟩ := (nhdsGT_basis_of_exists_gt ⟨v, hv.1⟩).mem_iff.mp hwn
  obtain ⟨l, hwl, hl⟩ := exists_between (lt_min hv.1 hwd)
  have hlv := hl.trans_le (min_le_left _ _)
  have hla := hlv.trans hv.2
  have hlZ : Z v < completedLevel Z l := by
    rw [completedLevel_eq_left hZ (bot_le.trans_lt hwl) (hla.trans_le le_top)]
    exact hd ⟨hwl, hl.trans_le (min_le_right _ _)⟩
  obtain ⟨u, hu, hminU⟩ :=
    LowerSemicontinuousOn.exists_isMinOn (nonempty_Icc.mpr hla.le) isCompact_Icc
      ((completedLevel_lsc Z).lowerSemicontinuousOn (Icc l a))
  have hUle : completedLevel Z u ≤ Z v :=
    (hminU (show v ∈ Icc l a from ⟨hlv.le, hv.2.le⟩)).trans (min_le_right _ _)
  have hlu : l < u := lt_of_le_of_ne hu.1 fun e =>
    hlZ.not_ge (e.symm ▸ hUle)
  have hua : u < a := lt_of_le_of_ne hu.2 fun e =>
    (hwM.trans_le (hmin (show a ∈ Icc a b from ⟨le_rfl, hab⟩))).not_ge
      ((e ▸ hUle).trans hvw.le)
  let L := completedLevel Z u
  have hsu : s < u := hw.1.trans (hwl.trans hlu)
  have huL : paperLeftLim Z u = L := (completedLevel_eq_left hZ (bot_le.trans_lt hsu)
    (hua.trans_le le_top)).symm
  have hsL : Z s < L := hs.symm.trans_lt (huL ▸
    hstrict u ⟨hsu, hua.trans (hab.trans_lt hbt)⟩)
  have hUbound : ∀ r ∈ Icc l a, L ≤ Z r :=
    fun r hr => (hminU hr).trans (min_le_right _ _)
  let p : unitInterval := sSup {x : unitInterval | x ≤ u ∧ Z x < L}
  have hp := H3_of_open_window hH3 hlu hua huL (fun r hr => hUbound r ⟨hr.1.le, hr.2.le⟩)
  have hpl : p ≤ l := lastBelow_le fun x hxu hx => by
    by_contra! hlx
    exact (hUbound x ⟨hlx.le, hxu.trans hua.le⟩).not_gt hx
  have hsp : s < p := by
    have hh := (isCadlag Z).isRightContinuous s |>.eventually (eventually_lt_nhds hsL)
    obtain ⟨e, hse, he⟩ := (nhdsGT_basis_of_exists_gt ⟨u, hsu⟩).mem_iff.mp hh
    obtain ⟨x, hsx, hx⟩ := exists_between (lt_min hse hsu)
    exact hsx.trans_le (le_csSup (OrderTop.bddAbove _)
      ⟨hx.le.trans (min_le_right _ _), he ⟨hsx, hx.trans_le (min_le_left _ _)⟩⟩)
  have hpa := hpl.trans_lt hla
  have hbase := hstrict p ⟨hsp, hpa.trans (hab.trans_lt hbt)⟩
  have hbarrier : ∀ r ∈ Ioo p b, paperLeftLim Z p < Z r := by
    intro r hr
    apply hp.2.1.trans_le
    by_cases hru : r ≤ u
    · by_contra! hh
      exact hr.1.not_ge (le_csSup (OrderTop.bddAbove _) ⟨hru, hh⟩)
    by_cases hra : r ≤ a
    · exact hUbound r ⟨hlu.le.trans (le_of_not_ge hru), hra⟩
    · exact (hUle.trans (hvw.le.trans hwM.le)).trans
        ((hmin (show r ∈ Icc a b from ⟨le_of_not_ge hra, hr.2.le⟩)).trans (min_le_right _ _))
  obtain ⟨q, hq, hfrq⟩ := exists_return_of_barrier (hpa.trans_le hab) hbt.le
    hbarrier (ht.trans hbase.le)
  exact ⟨p, ⟨hsp, hpa⟩, q, hq, hp.1, hfrq⟩

private def orderedPair (rev : Bool) (s t : unitInterval) : unitInterval × unitInterval :=
  if rev then (t, s) else (s, t)

private def codedPair (i : ℚ ⊕ (Option ℕ × Bool)) (Z : D 1 ℝ) :
    unitInterval × unitInterval :=
  match i with
  | .inl q => (rationalTime q, rationalTime q)
  | .inr (none, rev) => orderedPair rev 0 1
  | .inr (some n, rev) =>
    let s := unitJumpTimeCover n Z
    if 0 < s ∧ s < 1 ∧ 0 < paperJump Z s then orderedPair rev s (rationalReturn Z s)
    else (0, 0)

private theorem measurable_codedPair (i : ℚ ⊕ (Option ℕ × Bool)) :
    Measurable (codedPair i) := by
  rcases i with q | ⟨n, rev⟩
  · exact measurable_const
  cases n with
  | none => exact measurable_const
  | some n =>
    let s := unitJumpTimeCover n
    have hs := unitJumpTimeCover_spec.1 n
    have ht := measurable_rationalReturn hs
    have he : Measurable (fun Z : D 1 ℝ => Z (s Z)) :=
      measurable_eval₂.comp (measurable_id.prodMk hs)
    have htest : MeasurableSet {Z : D 1 ℝ | 0 < s Z ∧ s Z < 1 ∧ 0 < paperJump Z (s Z)} :=
      (measurableSet_lt measurable_const hs).inter ((measurableSet_lt hs measurable_const).inter
        (measurableSet_lt measurable_const (he.sub (measurable_paperLeftLim_at hs))))
    cases rev
    · exact Measurable.ite htest (hs.prodMk ht) measurable_const
    · exact Measurable.ite htest (ht.prodMk hs) measurable_const

private theorem codedPair_mem {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    (hH1 : H1' Z) (hH3 : H3 Z) (i : ℚ ⊕ (Option ℕ × Bool)) :
    paperCadlagRel Z (codedPair i Z).1 (codedPair i Z).2 := by
  rcases i with q | ⟨n, rev⟩
  · exact Or.inl rfl
  cases n with
  | none =>
    have hz : paperLeftLim Z 0 = 0 := by simp [paperLeftLim]
    have hf := firstReturn_of_bounds zero_lt_one (hZ.1.trans hz.symm).le
      (fun r hr => hz.symm ▸ (hZ.2 r hr.1 hr.2).1)
    cases rev
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)
  | some n =>
    let s := unitJumpTimeCover n Z
    by_cases h : 0 < s ∧ s < 1 ∧ 0 < paperJump Z s
    · obtain ⟨t, ht⟩ := interior_jump_return hZ h.1 h.2.1 h.2.2
      have he := rationalReturn_eq hZ hH1 hH3 ht
      cases rev
      · simpa only [codedPair, ← show s = unitJumpTimeCover n Z from rfl, ite_eq_left h, he,
          orderedPair, Bool.false_eq_true, ite_false] using
          (show paperCadlagRel Z s t from Or.inr (Or.inl ht))
      · simpa only [codedPair, ← show s = unitJumpTimeCover n Z from rfl, ite_eq_left h, he,
          orderedPair, ite_true] using
          (show paperCadlagRel Z t s from Or.inr (Or.inr ht))
    · simp only [codedPair, ← show s = unitJumpTimeCover n Z from rfl, ite_eq_right h]
      exact Or.inl rfl

private theorem jump_pair_in_range {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    (hH1 : H1' Z) (hH3 : H3 Z) {s t : unitInterval} (hs : 0 < s)
    (hj : 0 < paperJump Z s) (hf : PaperFirstReturn Z s t) (rev : Bool) :
    orderedPair rev s t ∈ range (fun i => codedPair i Z) := by
  have hj' : Z s ≠ Function.leftLim Z s := by
    rw [paperJump, paperLeftLim_of_pos hs, sub_pos] at hj
    exact hj.ne'
  obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 Z s hj'
  have h : 0 < s ∧ s < 1 ∧ 0 < paperJump Z s := ⟨hs, hf.1.trans_le le_top, hj⟩
  exact ⟨.inr (some n, rev), by simp only [codedPair, hn, rationalReturn_eq hZ hH1 hH3 hf,
    ite_eq_left h]⟩

private theorem return_pair_mem_closure {Z : D 1 ℝ} (hZ : CadlagStandingConditions Z)
    (hH0 : H0 Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z)
    {s t : unitInterval} (hf : PaperFirstReturn Z s t) (rev : Bool) :
    orderedPair rev s t ∈ closure (range (fun i => codedPair i Z)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have ht : t = 1 := by
      by_contra h
      exact (firstReturn_bounds hf).1.not_gt
        (by simpa [paperLeftLim] using hZ.2 t hf.1 (lt_top_iff_ne_top.mpr h) |>.1)
    subst t
    exact subset_closure ⟨.inr (none, rev), rfl⟩
  rcases (standing_left_le hZ (hf.1.trans_le le_top)).lt_or_eq with hj | he
  · exact subset_closure (jump_pair_in_range hZ hH1 hH3 (bot_lt_iff_ne_bot.mpr hs)
      (sub_pos.mpr hj) hf rev)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ : ℝ := min ε ((t : ℝ) - s) / 3
  have hsep : (s : ℝ) < (t : ℝ) := hf.1
  have hd : 0 < δ := div_pos (lt_min hε (sub_pos.mpr hsep)) (by norm_num)
  have hdε : δ < ε := by
    have := min_le_left ε ((t : ℝ) - s)
    dsimp [δ] at hd ⊢
    linarith
  have hδ : (s : ℝ) + δ ≤ (t : ℝ) - δ := by
    have := min_le_right ε ((t : ℝ) - s)
    dsimp [δ] at hd ⊢
    linarith
  let a : unitInterval := ⟨(s : ℝ) + δ, by linarith [s.2.1], by linarith [t.2.2]⟩
  let b : unitInterval := ⟨(t : ℝ) - δ, by linarith [s.2.1], by linarith [t.2.2]⟩
  obtain ⟨p, hp, q, hq, hpj, hpq⟩ := exists_interior_jump_return_near hZ hH0 hH1 hH2 hH3
    (lt_add_of_pos_right _ hd : s < a) (show a ≤ b from hδ) (sub_lt_self _ hd : b < t) he hf
  have hsp : dist s p < ε := by
    change |(s : ℝ) - p| < ε
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ p from hp.1.le))]
    have hp' : (p : ℝ) < (s : ℝ) + δ := hp.2
    linarith
  have htq : dist t q < ε := by
    change |(t : ℝ) - q| < ε
    rw [abs_of_nonneg (sub_nonneg.mpr (show (q : ℝ) ≤ t from hq.2))]
    have hq' : (t : ℝ) - δ ≤ (q : ℝ) := hq.1
    linarith
  refine ⟨orderedPair rev p q,
    jump_pair_in_range hZ hH1 hH3 (bot_le.trans_lt hp.1) hpj hpq rev, ?_⟩
  cases rev
  · exact max_lt hsp htq
  · exact max_lt htq hsp

private theorem paperCoding_eq_codedRange (Z : D 1 ℝ) (hZ : CadlagStandingConditions Z)
    (hH0 : H0 Z) (hH1 : H1' Z) (hH2 : H2 Z) (hH3 : H3 Z) :
    paperCadlagCompacts Z = codedCompactsOfRelation (range (fun i => codedPair i Z)) := by
  let R : Set (unitInterval × unitInterval) := {p | paperCadlagRel Z p.1 p.2}
  let E := range (fun i => codedPair i Z)
  have hR : IsClosed R := isClosed_paperCadlagRel Z hZ hH1 hH2 hH3
  have hsub : E ⊆ R := by
    rintro _ ⟨i, rfl⟩
    exact codedPair_mem hZ hH1 hH3 i
  have hclose : R ⊆ closure E := by
    rintro ⟨s, t⟩ h
    change s = t ∨ PaperFirstReturn Z s t ∨ PaperFirstReturn Z t s at h
    rcases h with rfl | hf | hf
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.mp (denseRange_rationalTime s) ε hε
      exact ⟨_, ⟨.inl q, rfl⟩, max_lt hq hq⟩
    · exact return_pair_mem_closure hZ hH0 hH1 hH2 hH3 hf false
    · exact return_pair_mem_closure hZ hH0 hH1 hH2 hH3 hf true
  have hlim := tendsto_codedCompactsOfRelation (fun _ => E) R
    (fun p hp ε hε => Eventually.of_forall fun _ => Metric.mem_closure_iff.mp (hclose hp) ε hε)
    (by
      rintro p ⟨φ, hφ, q, hq, hq_lim⟩
      exact hR.mem_of_tendsto hq_lim (Eventually.of_forall fun n => hsub (hq n)))
  rw [tendsto_nhds_unique tendsto_const_nhds hlim]
  apply NonemptyCompacts.ext
  change closure (paperChordUnion R) = closure (codedSet R)
  rw [codedSet_eq_paperChordUnion (show (0, 0) ∈ R from Or.inl rfl)]

/-- The compact coding of Lemma 4.1 is almost everywhere measurable under the excursion law. -/
theorem aemeasurable_paperCadlagCompacts {c : ℝ} (hc : 0 < c) {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    AEMeasurable paperCadlagCompacts (igExcursionLaw c ν) := by
  have _ := hc
  apply (measurable_codedRange measurable_codedPair).aemeasurable.congr
  filter_upwards [lemma4_2 hν] with Z ⟨hZ, hH0, hH1, hH2, hH3⟩
  exact (paperCoding_eq_codedRange Z hZ hH0 hH1 hH2 hH3).symm

end

end AlmostSureCoding

/-- Lemma 4.4. Convergence of the vertex-augmented prefix law transfers from the complementary
index. -/
theorem lemma4_4 (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (L : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hL : ∀ᵐ P ∂L.toMeasure, IsGeodesicLamination P)
    (hcomp : Tendsto
      (fun n => vertexAugmentedPrefixLaw n (n - K n - 1)) atTop (𝓝 L)) :
    Tendsto (fun n => vertexAugmentedPrefixLaw n (K n)) atTop (𝓝 L) := by
  have _ := hL
  -- The library transfer works for arbitrary limit laws.
  apply LongCycleFactorization.tendsto_vertexAugmentedPrefixLaw_of_complement K ?_ L hcomp
  filter_upwards [eventually_ge_atTop 2] with n hn
  have := (hK n hn).2
  omega

section ContinuousCoding

open BGW
open BGW.Combinatorics.NonCrossingPartition
open BGW.Laminations.LongCycleFactorization
open BGW.Laminations.LongCycleFactorization.AuxFactorization (dottedC factC)
open BGW.Laminations.LongCycleFactorization.AuxSpanning
open BGW.Laminations.LongCycleFactorization.AuxChords (alt reps bp_reps half
  chordPoint_mem_chord chordPoint_half_mem_openChord dist_swap_swap)
open scoped BGW.Combinatorics.NonCrossing

noncomputable section

private abbrev CodingConditions (f : C(unitInterval, ℝ)) : Prop :=
  f 0 = 0 ∧ f 1 = 0 ∧ (∀ t, 0 ≤ f t) ∧ C1 f

private theorem eq_of_interval_minima {f : C(unitInterval, ℝ)} (hf : C1 f)
    {a b x y : unitInterval} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hxy : f x = f y) (hmin : ∀ t ∈ Icc a b, f x ≤ f t) : x = y := by
  let Z := ofContinuous (T := 1) f
  have hmem {t : unitInterval} (ht : t ∈ Icc a b) :
      (t : ℝ) ∈ Icc (a : ℝ) (b : ℝ) := ht
  have hval : cadlagWindowInf Z a b = f x := by
    refine le_antisymm (cadlagWindowInf_le Z (hmem (Ioo_subset_Icc_self hx))) ?_
    exact le_cadlagWindowInf Z ⟨x, hmem (Ioo_subset_Icc_self hx)⟩ hmin
  exact hf a b (hx.1.trans hx.2) hx hval.symm hy (hxy.symm.trans hval.symm)

/- The proof of Lemma 4.9 adapts the BGW sequential reduction. The level-set
argument applies C1 on a common window containing two candidate minima. -/
/-- The last time at most a level before a higher point. -/
private theorem exists_last_le {f : C(unitInterval, ℝ)} {a w : unitInterval} (haw : a ≤ w)
    {h : ℝ} (ha : f a ≤ h) (hw : h < f w) :
    ∃ c, a ≤ c ∧ c < w ∧ f c = h ∧ ∀ x, c < x → x ≤ w → h < f x := by
  let S : Set unitInterval := Icc a w ∩ {x | f x ≤ h}
  have hSc : IsCompact S :=
    (isClosed_Icc.inter (isClosed_le f.continuous continuous_const)).isCompact
  obtain ⟨c, ⟨⟨hac, hcw⟩, hch⟩, hcmax⟩ := hSc.exists_isGreatest ⟨a, ⟨le_rfl, haw⟩, ha⟩
  have hcw' : c < w := lt_of_le_of_ne hcw fun h' => by
    rw [h'] at hch
    exact absurd hch (not_le.mpr hw)
  have hgt : ∀ x, c < x → x ≤ w → h < f x := fun x hcx hxw => by
    by_contra hle
    exact absurd (hcmax ⟨⟨hac.trans hcx.le, hxw⟩, not_lt.mp hle⟩) (not_le.mpr hcx)
  refine ⟨c, hac, hcw', le_antisymm hch (not_lt.mp fun hlt => ?_), hgt⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hcw'.le f.continuous.continuousOn ⟨hlt, hw⟩
  exact absurd (hgt x hx.1 hx.2.le) (by rw [hfx]; exact lt_irrefl h)

/-- The first time at most a level after a higher point. -/
private theorem exists_first_le {f : C(unitInterval, ℝ)} {w b : unitInterval} (hwb : w ≤ b)
    {h : ℝ} (hw : h < f w) (hb : f b ≤ h) :
    ∃ d, w < d ∧ d ≤ b ∧ f d = h ∧ ∀ x, w ≤ x → x < d → h < f x := by
  let S : Set unitInterval := Icc w b ∩ {x | f x ≤ h}
  have hSc : IsCompact S :=
    (isClosed_Icc.inter (isClosed_le f.continuous continuous_const)).isCompact
  obtain ⟨d, ⟨⟨hwd, hdb⟩, hdh⟩, hdmin⟩ := hSc.exists_isLeast ⟨b, ⟨hwb, le_rfl⟩, hb⟩
  have hwd' : w < d := lt_of_le_of_ne hwd fun h' => by
    rw [← h'] at hdh
    exact absurd hdh (not_le.mpr hw)
  have hgt : ∀ x, w ≤ x → x < d → h < f x := fun x hwx hxd => by
    by_contra hle
    exact absurd (hdmin ⟨⟨hwx, hxd.le.trans hdb⟩, not_lt.mp hle⟩) (not_le.mpr hxd)
  refine ⟨d, hwd', hdb, le_antisymm hdh (not_lt.mp fun hlt => ?_), hgt⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hwd'.le f.continuous.continuousOn ⟨hlt, hw⟩
  exact absurd (hgt x hx.1.le hx.2) (by rw [hfx]; exact lt_irrefl h)

/-- Every nondegenerate coding chord is approached by coding chords whose left endpoints
avoid any given finite set. -/
private theorem exists_chord_near_avoiding {f : C(unitInterval, ℝ)} (hf : CodingConditions f)
    {s t : unitInterval} (hst : (s, t) ∈ continuousChordRelation f) (hlt : s < t)
    (hne : boundaryPoint s ≠ boundaryPoint t) {ε : ℝ} (hε : 0 < ε)
    {T : Set unitInterval} (hT : T.Finite) :
    ∃ s' t' : unitInterval, (s', t') ∈ continuousChordRelation f ∧ s' ∉ T ∧
      |(s' : ℝ) - s| < ε ∧ |(t' : ℝ) - t| < ε := by
  obtain ⟨hf0, hf1, hpos, hC1⟩ := hf
  rw [ConditionedDissection.ordered_chord_iff f hlt.le] at hst
  obtain ⟨hfst, hmin⟩ := hst
  have hlt' : (s : ℝ) < t := hlt
  have avoid : ∀ a b : ℝ, a < b → ∃ c, a < c ∧ c < b ∧ c ∉ f '' T := fun a b hab => by
    obtain ⟨c, hc, hcT⟩ := ((Set.Ioo_infinite hab).sdiff (hT.image f)).nonempty
    exact ⟨c, hc.1, hc.2, hcT⟩
  by_cases hZ : ∃ x : unitInterval, s < x ∧ x < t ∧ f x = f s
  · obtain ⟨x₀, hsx, hxt, hfx⟩ := hZ
    have hdipL : ∀ η > 0, ∃ y : unitInterval, (s : ℝ) - η < y ∧ y < s ∧ f y < f s := by
      intro η hη
      by_contra! h
      by_cases hs : s = 0
      · have ht : t < 1 := lt_of_le_of_ne le_top fun ht => by
          exact hne (by rw [show s = (0 : unitInterval) from hs, ht, boundaryPoint_zero_eq_one])
        have hzero : f x₀ = 0 := by rw [hfx, hs, hf0]
        have heq := eq_of_interval_minima hC1
          (a := 0) (b := 1) ⟨hs ▸ hsx, hxt.trans ht⟩ ⟨bot_le.trans_lt hlt, ht⟩
          (hfx.trans hfst) (fun u _ => hzero ▸ hpos u)
        exact hxt.ne heq
      · let a : unitInterval := ⟨max 0 ((s : ℝ) - η / 2),
          le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩
        have has : a < s := by
          change max 0 ((s : ℝ) - η / 2) < (s : ℝ)
          exact max_lt (show (0 : unitInterval) < s from bot_lt_iff_ne_bot.mpr hs) (by linarith)
        have ha : (s : ℝ) - η < a :=
          (show (s : ℝ) - η < (s : ℝ) - η / 2 by linarith).trans_le (le_max_right _ _)
        have heq := eq_of_interval_minima hC1
          (a := a) (b := t) ⟨has, hlt⟩ ⟨has.trans hsx, hxt⟩ hfx.symm
          (fun u hu => by
            rcases lt_or_ge u s with hus | hsu
            · exact h u (ha.trans_le hu.1) hus
            · exact hmin u ⟨hsu, hu.2⟩)
        exact hsx.ne heq
    have hdipR : ∀ η > 0, ∃ y : unitInterval, (t : ℝ) < y ∧ (y : ℝ) < t + η ∧ f y < f s := by
      intro η hη
      by_contra! h
      by_cases ht : t = 1
      · have hs : 0 < s := bot_lt_iff_ne_bot.mpr fun hs => by
          exact hne (by rw [show s = (0 : unitInterval) from hs, ht, boundaryPoint_zero_eq_one])
        have hz : f s = 0 := by rw [hfst, ht, hf1]
        have heq := eq_of_interval_minima hC1
          (a := 0) (b := 1) ⟨hs, hlt.trans_le le_top⟩ ⟨hs.trans hsx, ht ▸ hxt⟩ hfx.symm
          (fun u _ => hz ▸ hpos u)
        exact hsx.ne heq
      · let b : unitInterval := ⟨min 1 ((t : ℝ) + η / 2),
          le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩
        have htb : t < b := by
          change (t : ℝ) < min 1 ((t : ℝ) + η / 2)
          exact lt_min (show t < (1 : unitInterval) from lt_top_iff_ne_top.mpr ht) (by linarith)
        have hb : (b : ℝ) < t + η :=
          (min_le_right _ _).trans_lt (show (t : ℝ) + η / 2 < t + η by linarith)
        have heq := eq_of_interval_minima hC1
          (a := s) (b := b) ⟨hsx, hxt.trans htb⟩ ⟨hlt, htb⟩ (hfx.trans hfst)
          (fun u hu => by
            rw [hfx]
            rcases le_or_gt u t with hut | htu
            · exact hmin u ⟨hu.1, hut⟩
            · exact h u htu ((show (u : ℝ) ≤ b from hu.2).trans_lt hb))
        exact hxt.ne heq
    obtain ⟨y, hy1, hy2, hy3⟩ := hdipL ε hε
    obtain ⟨y', hy'1, hy'2, hy'3⟩ := hdipR ε hε
    obtain ⟨h', hh1, hh2, hhT⟩ := avoid (max (f y) (f y')) (f s) (max_lt hy3 hy'3)
    obtain ⟨c, hyc, hcs, hfc, hc⟩ := exists_last_le hy2.le (le_of_max_le_left hh1.le) hh2
    obtain ⟨d, htd, hdy, hfd, hd⟩ := exists_first_le hy'1.le
      (show h' < f t by rw [← hfst]; exact hh2)
      (le_of_max_le_right hh1.le)
    refine ⟨c, d, ?_, fun hcT => hhT ⟨c, hcT, hfc⟩, ?_, ?_⟩
    · rw [ConditionedDissection.ordered_chord_iff f
        ((hcs.le.trans hlt.le).trans htd.le)]
      refine ⟨hfc.trans hfd.symm, fun u hu => ?_⟩
      rw [hfc]
      rcases eq_or_lt_of_le hu.1 with rfl | hcu
      · exact hfc.ge
      rcases le_or_gt u s with hus | hsu
      · exact (hc u hcu hus).le
      rcases le_or_gt u t with hut | htu
      · exact hh2.le.trans (hmin u ⟨hsu.le, hut⟩)
      rcases eq_or_lt_of_le hu.2 with rfl | hud
      · exact hfd.ge
      · exact (hd u htu.le hud).le
    · have h1 : (y : ℝ) ≤ c := hyc
      have h2 : (c : ℝ) < s := hcs
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have h1 : (t : ℝ) < d := htd
      have h2 : (d : ℝ) ≤ y' := hdy
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · push Not at hZ
    have habove : ∀ x : unitInterval, s < x → x < t → f s < f x := fun x h1 h2 =>
      lt_of_le_of_ne (hmin x ⟨h1.le, h2.le⟩) (hZ x h1 h2).symm
    set δ₀ := min (ε / 2) (((t : ℝ) - s) / 3) with hδ₀
    have hδpos : 0 < δ₀ := lt_min (half_pos hε) (by linarith)
    have hδ1 : δ₀ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ₀ ≤ ((t : ℝ) - s) / 3 := min_le_right _ _
    let w : unitInterval := ⟨(s : ℝ) + δ₀, by constructor <;> linarith [s.2.1, t.2.2]⟩
    let w' : unitInterval := ⟨(t : ℝ) - δ₀, by constructor <;> linarith [s.2.1, t.2.2]⟩
    have hsw : s < w := show (s : ℝ) < s + δ₀ by linarith
    have hww' : w ≤ w' := show (s : ℝ) + δ₀ ≤ t - δ₀ by linarith
    have hw't : w' < t := show (t : ℝ) - δ₀ < t by linarith
    obtain ⟨xm, hxm, hxmin⟩ := (isCompact_Icc (a := w) (b := w')).exists_isMinOn
      ⟨w, le_rfl, hww'⟩ f.continuous.continuousOn
    have hfxm : f s < f xm := habove xm (hsw.trans_le hxm.1) (hxm.2.trans_lt hw't)
    obtain ⟨h', hh1, hh2, hhT⟩ := avoid (f s) (f xm) hfxm
    have hfw : h' < f w := hh2.trans_le (hxmin ⟨le_rfl, hww'⟩)
    obtain ⟨c, hsc, hcw, hfc, hc⟩ := exists_last_le hsw.le hh1.le hfw
    obtain ⟨d, hwd, hdt, hfd, hd⟩ := exists_first_le (hww'.trans hw't.le) hfw
      (show f t ≤ h' by rw [← hfst]; exact hh1.le)
    have hdw' : w' < d := by
      by_contra hle
      push Not at hle
      have : f xm ≤ f d := hxmin ⟨hwd.le, hle⟩
      rw [hfd] at this
      exact absurd (hh2.trans_le this) (lt_irrefl _)
    refine ⟨c, d, ?_, fun hcT => hhT ⟨c, hcT, hfc⟩, ?_, ?_⟩
    · rw [ConditionedDissection.ordered_chord_iff f (hcw.le.trans hwd.le)]
      refine ⟨hfc.trans hfd.symm, fun u hu => ?_⟩
      rw [hfc]
      rcases eq_or_lt_of_le hu.1 with rfl | hcu
      · exact hfc.ge
      rcases le_or_gt u w with huw | hwu
      · exact (hc u hcu huw).le
      rcases eq_or_lt_of_le hu.2 with rfl | hud
      · exact hfd.ge
      · exact (hd u hwu.le hud).le
    · have h1 : (s : ℝ) ≤ c := hsc
      have h2 : (c : ℝ) < s + δ₀ := hcw
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have h1 : (t : ℝ) - δ₀ < d := hdw'
      have h2 : (d : ℝ) ≤ t := hdt
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Equal boundary points have equal or alternative times. -/
private theorem eq_or_eq_alt_of_bp_eq {s t : unitInterval} (h : boundaryPoint s = boundaryPoint t) :
    s = t ∨ s = alt t := by
  have inj := ConditionedDissection.boundaryPoint_injOn_lt_one
  have h0 : ((0 : unitInterval) : ℝ) < 1 := by norm_num
  by_cases hs : (s : ℝ) < 1
  · by_cases ht : (t : ℝ) < 1
    · exact Or.inl (inj hs ht h)
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      rw [ht1, ← boundaryPoint_zero_eq_one] at h
      right
      rw [inj hs h0 h, ht1]
      simp [alt]
  · have hs1 : s = 1 := Subtype.ext (le_antisymm s.2.2 (not_lt.mp hs))
    by_cases ht : (t : ℝ) < 1
    · rw [hs1, ← boundaryPoint_zero_eq_one] at h
      right
      rw [← inj h0 ht h, hs1]
      simp [alt]
    · left
      have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      rw [hs1, ht1]

private theorem exists_reps_of_bp_eq {r p : unitInterval × unitInterval}
    (h1 : boundaryPoint p.1 = boundaryPoint r.1) (h2 : boundaryPoint p.2 = boundaryPoint r.2) :
    ∃ k, p = reps r k := by
  rcases eq_or_eq_alt_of_bp_eq h1 with e1 | e1 <;> rcases eq_or_eq_alt_of_bp_eq h2 with e2 | e2
  · exact ⟨0, Prod.ext (by simp [reps, e1]) (by simp [reps, e2])⟩
  · exact ⟨2, Prod.ext (by simp [reps, e1]) (by simp [reps, e2])⟩
  · exact ⟨1, Prod.ext (by simp [reps, e1]) (by simp [reps, e2])⟩
  · exact ⟨3, Prod.ext (by simp [reps, e1]) (by simp [reps, e2])⟩

private theorem norm_lt_one_of_mem_openChord {p : unitInterval × unitInterval}
    (hp : boundaryPoint p.1 ≠ boundaryPoint p.2) {w : ClosedDisk}
    (hw : w ∈ openChord p.1 p.2) : ‖(w : ℂ)‖ < 1 := by
  obtain ⟨a, b, ha, hb, hab, hw⟩ := hw
  rw [← hw]
  exact norm_combo_lt_of_ne (le_of_eq (BrownianAux.norm_boundaryPoint _))
    (le_of_eq (BrownianAux.norm_boundaryPoint _)) (fun h => hp (Subtype.ext h)) ha hb hab

/-- A point of a chord in the open disk is an interior point of a nondegenerate chord. -/
private theorem openChord_of_mem_chord {p : unitInterval × unitInterval} {w : ClosedDisk}
    (hw : w ∈ chord p.1 p.2) (hn : ‖(w : ℂ)‖ < 1) :
    w ∈ openChord p.1 p.2 ∧ boundaryPoint p.1 ≠ boundaryPoint p.2 := by
  change (w : ℂ) ∈ segment ℝ _ _ at hw
  have hne : boundaryPoint p.1 ≠ boundaryPoint p.2 := by
    intro h
    rw [h, segment_same] at hw
    rw [Set.mem_singleton_iff.mp hw, BrownianAux.norm_boundaryPoint] at hn
    exact lt_irrefl _ hn
  refine ⟨?_, hne⟩
  change (w : ℂ) ∈ openSegment ℝ _ _
  rw [← insert_endpoints_openSegment] at hw
  rcases hw with h | h | h
  · rw [h, BrownianAux.norm_boundaryPoint] at hn
    exact absurd hn (lt_irrefl _)
  · rw [Set.mem_singleton_iff.mp h, BrownianAux.norm_boundaryPoint] at hn
    exact absurd hn (lt_irrefl _)
  · exact h

/-- The zero chord consists of a boundary point. -/
private theorem norm_eq_one_of_mem_chord_zero {w : ClosedDisk} (hw : w ∈ chord 0 0) :
    ‖(w : ℂ)‖ = 1 := by
  have : (w : ℂ) = boundaryPoint 0 := by simpa [chord] using hw
  rw [this, BrownianAux.norm_boundaryPoint]

/-- A point on the line through two distinct unit vectors is a unit vector only at them. -/
private theorem param_eq_zero_or_one {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : A ≠ B)
    {τ : ℝ} (h : ‖A + (τ : ℂ) * (B - A)‖ = 1) : τ = 0 ∨ τ = 1 := by
  have sq (z : ℂ) (hz : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at this
    exact this.symm
  have e1 := sq A hA
  have e2 := sq B hB
  have e3 := sq _ h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero] at e3
  have hS : 0 < (B.re - A.re) ^ 2 + (B.im - A.im) ^ 2 := by
    by_contra hle
    push Not at hle
    apply hAB
    have h1 : B.re - A.re = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
    have h2 : B.im - A.im = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
    exact Complex.ext (by linarith) (by linarith)
  have key : τ * (τ - 1) * ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) = 0 := by
    linear_combination e3 - (1 - τ) * e1 - τ * e2
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · exact absurd h hS.ne'

/-- Two segments between unit vectors sharing two distinct points have the same endpoints. -/
private theorem endpoints_eq_of_two_mem {A B C D y₁ y₂ : ℂ} (nA : ‖A‖ = 1) (nB : ‖B‖ = 1)
    (nC : ‖C‖ = 1) (nD : ‖D‖ = 1) (hAB : A ≠ B) (hne : y₁ ≠ y₂) (h₁ : y₁ ∈ segment ℝ A B)
    (h₂ : y₂ ∈ segment ℝ A B) (h₃ : y₁ ∈ segment ℝ C D) (h₄ : y₂ ∈ segment ℝ C D) :
    (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by
  have par {X Y y : ℂ} (hy : y ∈ segment ℝ X Y) : ∃ θ : ℝ, y = X + (θ : ℂ) * (Y - X) := by
    rw [segment_eq_image'] at hy
    obtain ⟨θ, -, hθ⟩ := hy
    beta_reduce at hθ
    exact ⟨θ, by rw [← hθ, Complex.real_smul]⟩
  obtain ⟨s₁, hs₁⟩ := par h₁
  obtain ⟨s₂, hs₂⟩ := par h₂
  obtain ⟨t₁, ht₁⟩ := par h₃
  obtain ⟨t₂, ht₂⟩ := par h₄
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hs : s₁ ≠ s₂ := by
    intro h
    apply hne
    rw [hs₁, hs₂, h]
  have key : ((s₂ : ℂ) - s₁) * (B - A) = ((t₂ : ℂ) - t₁) * (D - C) := by
    linear_combination -hs₂ + hs₁ + ht₂ - ht₁
  have hsc : ((s₂ : ℂ) - s₁) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hs.symm
  have htc : ((t₂ : ℂ) - t₁) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at key
    exact (mul_ne_zero hsc hBA) key
  set κ : ℝ := (s₂ - s₁) / (t₂ - t₁) with hκ
  have hκc : (κ : ℂ) = ((s₂ : ℂ) - s₁) / ((t₂ : ℂ) - t₁) := by
    rw [hκ]
    push_cast
    rfl
  have hDC : D - C = (κ : ℂ) * (B - A) := by
    rw [hκc, div_mul_eq_mul_div, eq_div_iff htc]
    linear_combination key.symm
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero, zero_mul, sub_eq_zero] at hDC
    rw [hDC, sub_self, mul_zero] at key
    exact (mul_ne_zero hsc hBA) key
  have hC : C = A + ((s₁ - t₁ * κ : ℝ) : ℂ) * (B - A) := by
    push_cast
    linear_combination hs₁ - ht₁ - (t₁ : ℂ) * hDC
  have hD : D = A + ((s₁ - t₁ * κ + κ : ℝ) : ℂ) * (B - A) := by
    push_cast
    linear_combination hs₁ - ht₁ + (1 - (t₁ : ℂ)) * hDC
  have hτC := param_eq_zero_or_one nA nB hAB (hC ▸ nC)
  have hτD := param_eq_zero_or_one nA nB hAB (hD ▸ nD)
  rcases hτC with h1 | h1 <;> rcases hτD with h2 | h2
  · exact absurd (by linarith : κ = 0) hκ0
  · left
    constructor
    · rw [hC, h1]
      simp
    · rw [hD, h2]
      simp
  · right
    constructor
    · rw [hC, h1]
      simp
    · rw [hD, h2]
      simp
  · exact absurd (by linarith : κ = 0) hκ0

/-- Two chords sharing two distinct points coincide. -/
private theorem chord_eq_of_two_mem {p q : unitInterval × unitInterval}
    (hp : boundaryPoint p.1 ≠ boundaryPoint p.2) {y₁ y₂ : ClosedDisk} (hne : y₁ ≠ y₂)
    (h₁p : y₁ ∈ chord p.1 p.2) (h₂p : y₂ ∈ chord p.1 p.2) (h₁q : y₁ ∈ chord q.1 q.2)
    (h₂q : y₂ ∈ chord q.1 q.2) : chord q.1 q.2 = chord p.1 p.2 := by
  have nb := BrownianAux.norm_boundaryPoint
  rcases endpoints_eq_of_two_mem (nb p.1) (nb p.2) (nb q.1) (nb q.2)
    (fun h => hp (Subtype.ext h)) (fun h => hne (Subtype.ext h)) h₁p h₂p h₁q h₂q with
    ⟨hC, hD⟩ | ⟨hC, hD⟩
  · ext z
    change (z : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) ↔
      (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)
    rw [hC, hD]
  · ext z
    change (z : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) ↔
      (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)
    rw [hC, hD, segment_symm]

private theorem exists_chordPoint_eq {r : unitInterval × unitInterval} {y : ClosedDisk}
    (hy : y ∈ chord r.1 r.2) : ∃ u : unitInterval, BrownianAux.chordPoint (r, u) = y := by
  change (y : ℂ) ∈ segment ℝ _ _ at hy
  rw [segment_eq_image] at hy
  obtain ⟨θ, hθ, hy⟩ := hy
  exact ⟨⟨θ, hθ⟩, Subtype.ext hy⟩

/-- Chords compatible with a nondegenerate chord and passing near one of its interior points are
near one of its representatives. -/
private theorem exists_delta_near {r : unitInterval × unitInterval}
    (hr : boundaryPoint r.1 ≠ boundaryPoint r.2) {m : ClosedDisk} (hm : m ∈ openChord r.1 r.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r' : unitInterval × unitInterval, NonCrossingPair r' r →
      ∀ y ∈ chord r'.1 r'.2, dist y m < δ → ∃ k : Fin 4, Near r' (reps r k) ε := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ j : ℕ, ∃ r' : unitInterval × unitInterval, ∃ u : unitInterval,
      NonCrossingPair r' r ∧ dist (BrownianAux.chordPoint (r', u)) m < 1 / ((j : ℝ) + 1) ∧
        ∀ k, ¬ Near r' (reps r k) ε := fun j => by
    obtain ⟨r', hnc, y, hy, hdy, hk⟩ := hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨u, rfl⟩ := exists_chordPoint_eq hy
    exact ⟨r', u, hnc, hdy, hk⟩
  choose R U hnc hd hk using hseq
  obtain ⟨⟨rs, us⟩, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq (fun j => (R j, U j))
  have hR : Tendsto (fun j => R (φ j)) atTop (𝓝 rs) :=
    (continuous_fst.tendsto _).comp hlim
  have hcp : Tendsto (fun j => BrownianAux.chordPoint (R (φ j), U (φ j))) atTop
      (𝓝 (BrownianAux.chordPoint (rs, us))) :=
    (BrownianAux.continuous_chordPoint.tendsto _).comp hlim
  have hcm : Tendsto (fun j => BrownianAux.chordPoint (R (φ j), U (φ j))) atTop (𝓝 m) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hd (φ j)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hmeq : BrownianAux.chordPoint (rs, us) = m := tendsto_nhds_unique hcp hcm
  have hncs : NonCrossingPair rs r :=
    NonCrossingPair.of_tendsto hR tendsto_const_nhds (fun j => hnc (φ j))
  have hmrs : m ∈ chord rs.1 rs.2 := hmeq ▸ chordPoint_mem_chord rs us
  have hn := norm_lt_one_of_mem_openChord hr hm
  obtain ⟨hmo, hdeg⟩ := openChord_of_mem_chord hmrs hn
  have hceq : chord rs.1 rs.2 = chord r.1 r.2 := by
    rcases hncs with h | h
    · exact h
    · exact absurd hm (Set.disjoint_left.mp h hmo)
  have e1 : boundaryPoint rs.1 ∈ chord r.1 r.2 := hceq ▸ left_mem_segment ℝ _ _
  have e2 : boundaryPoint rs.2 ∈ chord r.1 r.2 := hceq ▸ right_mem_segment ℝ _ _
  have nb := BrownianAux.norm_boundaryPoint
  have hev := hR.eventually (Metric.ball_mem_nhds rs hε)
  obtain ⟨j, hj⟩ := hev.exists
  rcases BrownianAux.endpoint_mem_segment_of_norm_one (nb r.1) (nb r.2) (nb rs.1) e1 with
    a1 | a1 <;>
    rcases BrownianAux.endpoint_mem_segment_of_norm_one (nb r.1) (nb r.2) (nb rs.2) e2 with
      a2 | a2
  · exact hdeg (Subtype.ext (a1.trans a2.symm))
  · obtain ⟨k, hk'⟩ := exists_reps_of_bp_eq (Subtype.ext a1) (Subtype.ext a2)
    exact hk (φ j) k (Or.inl (hk' ▸ hj))
  · obtain ⟨k, hk'⟩ := exists_reps_of_bp_eq (r := r) (p := rs.swap) (Subtype.ext a2)
      (Subtype.ext a1)
    exact hk (φ j) k (Or.inr (by rw [← hk', dist_swap_swap]; exact hj))
  · exact hdeg (Subtype.ext (a1.trans a2.symm))

/-- Near an interior point of one of its chords, a coding-excursion lamination is not covered by
the chords of finitely many pairs, provided every chord of a compatible generating family near
that chord is one of them: its chords accumulate (`exists_chord_near_avoiding`). -/
private theorem false_of_cover {f : C(unitInterval, ℝ)} (hf : CodingConditions f)
    {RA : Set (unitInterval × unitInterval)}
    (hL : (continuousCompacts f : Set ClosedDisk) = codedSet RA)
    (hRA : ∀ p ∈ RA, ∀ q ∈ RA, NonCrossingPair p q) {r : unitInterval × unitInterval}
    (hr : r ∈ RA) (hrn : boundaryPoint r.1 ≠ boundaryPoint r.2) {ε : ℝ} (hε : 0 < ε)
    (hcov : ∀ k : Fin 4, ∃ c₁ c₂ : unitInterval × unitInterval, ∀ r' ∈ RA,
      Near r' (reps r k) ε → r' = c₁ ∨ r' = c₂ ∨ r' = c₁.swap ∨ r' = c₂.swap) : False := by
  choose c₁ c₂ hc using hcov
  let cc : Fin 4 × Bool → unitInterval × unitInterval := fun i => if i.2 then c₁ i.1 else c₂ i.1
  set m := BrownianAux.chordPoint (r, half) with hmdef
  have hm : m ∈ openChord r.1 r.2 := chordPoint_half_mem_openChord r
  have hmn := norm_lt_one_of_mem_openChord hrn hm
  obtain ⟨δ₀, hδ₀, hδ⟩ := exists_delta_near hrn hm hε
  set δ := min δ₀ (1 - ‖(m : ℂ)‖) with hδdef
  have hδpos : 0 < δ := lt_min hδ₀ (by linarith)
  have hcover : ∀ y ∈ (continuousCompacts f : Set ClosedDisk), dist y m < δ →
      ∃ i, y ∈ chord (cc i).1 (cc i).2 := by
    intro y hy hdy
    have hyn : ‖(y : ℂ)‖ < 1 := by
      have h1 := norm_sub_norm_le (y : ℂ) (m : ℂ)
      rw [Subtype.dist_eq, dist_eq_norm] at hdy
      linarith [min_le_right δ₀ (1 - ‖(m : ℂ)‖)]
    rw [hL] at hy
    rcases hy with h0 | hy
    · exact absurd (norm_eq_one_of_mem_chord_zero h0) hyn.ne
    obtain ⟨r', hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hr', hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k, hk⟩ := hδ r' (hRA r' hr' r hr) y hy (lt_of_lt_of_le hdy (min_le_left _ _))
    rcases hc k r' hr' hk with h | h | h | h
    · refine ⟨(k, true), ?_⟩
      show y ∈ chord (c₁ k).1 (c₁ k).2
      rw [← h]
      exact hy
    · refine ⟨(k, false), ?_⟩
      show y ∈ chord (c₂ k).1 (c₂ k).2
      rw [← h]
      exact hy
    · refine ⟨(k, true), ?_⟩
      show y ∈ chord (c₁ k).1 (c₁ k).2
      rw [BrownianAux.chord_comm]
      rw [h] at hy
      exact hy
    · refine ⟨(k, false), ?_⟩
      show y ∈ chord (c₂ k).1 (c₂ k).2
      rw [BrownianAux.chord_comm]
      rw [h] at hy
      exact hy
  have hmL : m ∈ (continuousCompacts f : Set ClosedDisk) := by
    rw [hL]
    exact Or.inr (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr
      ⟨hr, openSegment_subset_segment ℝ _ _ hm⟩⟩)
  rw [coe_continuousCompacts] at hmL
  rcases hmL with h0 | hmL
  · exact absurd (norm_eq_one_of_mem_chord_zero h0) hmn.ne
  obtain ⟨q, hmq⟩ := Set.mem_iUnion.mp hmL
  obtain ⟨hqE, hmq⟩ := Set.mem_iUnion.mp hmq
  obtain ⟨-, hqn⟩ := openChord_of_mem_chord hmq hmn
  obtain ⟨s, t, hst, hlt, hmst, hstn⟩ : ∃ s t : unitInterval,
      (s, t) ∈ continuousChordRelation f ∧ s < t ∧ m ∈ chord s t ∧
        boundaryPoint s ≠ boundaryPoint t := by
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact ⟨q.1, q.2, hqE, h, hmq, hqn⟩
    · exact absurd (congrArg boundaryPoint h) hqn
    · refine ⟨q.2, q.1, (continuousChordRelation_symm f).mp hqE, h, ?_, fun e => hqn e.symm⟩
      rw [BrownianAux.chord_comm]
      exact hmq
  obtain ⟨u₀, hu₀⟩ := exists_chordPoint_eq (r := (s, t)) hmst
  obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.mp BrownianAux.continuous_chordPoint
    ((s, t), u₀) δ hδpos
  have hdpos : 0 < dist (boundaryPoint s) (boundaryPoint t) := dist_pos.mpr hstn
  set η' := min η (dist (boundaryPoint s) (boundaryPoint t) / (8 * Real.pi)) with hη'def
  have hη'pos : 0 < η' := lt_min hη (by positivity)
  let T : Set unitInterval := ⋃ i : Fin 4 × Bool,
    ({(cc i).1, (cc i).2, alt (cc i).1, alt (cc i).2} : Set unitInterval)
  have hT : T.Finite := Set.finite_iUnion fun i => Set.toFinite _
  obtain ⟨s', t', hE', hs'T, hs', ht'⟩ :=
    exists_chord_near_avoiding hf hst hlt hstn hη'pos hT
  have hq'n : boundaryPoint s' ≠ boundaryPoint t' := by
    intro heq
    have h1 := AuxComplement.dist_boundaryPoint_le s s'
    have h2 := AuxComplement.dist_boundaryPoint_le t' t
    have h3 := dist_triangle4 (boundaryPoint s) (boundaryPoint s') (boundaryPoint t')
      (boundaryPoint t)
    have h0 : dist (boundaryPoint s') (boundaryPoint t') = 0 := by rw [heq, dist_self]
    have hle : 2 * Real.pi * η' ≤ dist (boundaryPoint s) (boundaryPoint t) / 4 := by
      calc 2 * Real.pi * η' ≤ 2 * Real.pi *
            (dist (boundaryPoint s) (boundaryPoint t) / (8 * Real.pi)) := by
            gcongr
            exact min_le_right _ _
        _ = dist (boundaryPoint s) (boundaryPoint t) / 4 := by
            field_simp
            ring
    have e1 : |(s : ℝ) - s'| < η' := by rw [abs_sub_comm]; exact hs'
    have hpi := Real.pi_pos
    have k1 : 2 * Real.pi * |(s : ℝ) - s'| ≤ 2 * Real.pi * η' := by gcongr
    have k2 : 2 * Real.pi * |(t' : ℝ) - t| ≤ 2 * Real.pi * η' := by gcongr
    linarith
  let M : Set unitInterval := {μ | |(μ : ℝ) - u₀| < η'}
  have hMinf : M.Infinite := by
    have hlt2 : max 0 ((u₀ : ℝ) - η') < min 1 ((u₀ : ℝ) + η') := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by norm_num, by linarith [u₀.2.1]⟩, by linarith [u₀.2.2], by linarith⟩
    apply Set.Infinite.of_image Subtype.val
    apply (Set.Ioo_infinite hlt2).mono
    intro x hx
    refine ⟨⟨x, ?_, ?_⟩, ?_, rfl⟩
    · linarith [le_max_left 0 ((u₀ : ℝ) - η'), hx.1]
    · linarith [min_le_left 1 ((u₀ : ℝ) + η'), hx.2]
    · show |x - u₀| < η'
      rw [abs_lt]
      constructor <;> linarith [le_max_right 0 ((u₀ : ℝ) - η'),
        min_le_right 1 ((u₀ : ℝ) + η'), hx.1, hx.2]
  have hin : ∀ μ ∈ M, ∃ i, BrownianAux.chordPoint ((s', t'), μ) ∈ chord (cc i).1 (cc i).2 := by
    intro μ hμ
    apply hcover
    · rw [coe_continuousCompacts]
      exact Or.inr (Set.mem_iUnion.mpr ⟨(s', t'), Set.mem_iUnion.mpr
        ⟨hE', chordPoint_mem_chord _ _⟩⟩)
    · rw [← hu₀]
      apply hηc
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq,
        Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact ⟨⟨lt_of_lt_of_le hs' (min_le_left _ _), lt_of_lt_of_le ht' (min_le_left _ _)⟩,
        lt_of_lt_of_le (id hμ : |(μ : ℝ) - u₀| < η') (min_le_left _ _)⟩
  have hcov2 : M ⊆ ⋃ i : Fin 4 × Bool,
      {μ | μ ∈ M ∧ BrownianAux.chordPoint ((s', t'), μ) ∈ chord (cc i).1 (cc i).2} := by
    intro μ hμ
    obtain ⟨i, hi⟩ := hin μ hμ
    exact Set.mem_iUnion.mpr ⟨i, hμ, hi⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 4 × Bool,
      {μ | μ ∈ M ∧ BrownianAux.chordPoint ((s', t'), μ) ∈ chord (cc i).1 (cc i).2}.Infinite := by
    by_contra hcon
    push Not at hcon
    exact hMinf ((Set.finite_iUnion fun i => hcon i).subset hcov2)
  obtain ⟨μ₁, ⟨-, h₁⟩, μ₂, ⟨-, h₂⟩, hμ⟩ := hi.nontrivial
  have hne : BrownianAux.chordPoint ((s', t'), μ₁) ≠ BrownianAux.chordPoint ((s', t'), μ₂) := by
    intro h
    apply hμ
    have hv := congrArg Subtype.val h
    simp only [BrownianAux.chordPoint, Complex.real_smul] at hv
    push_cast at hv
    have hAB : (boundaryPoint t' : ℂ) - boundaryPoint s' ≠ 0 :=
      sub_ne_zero.mpr fun e => hq'n (Subtype.ext e.symm)
    have key : ((μ₁ : ℝ) - (μ₂ : ℝ) : ℂ) * ((boundaryPoint t' : ℂ) - boundaryPoint s') = 0 := by
      linear_combination hv
    rcases mul_eq_zero.mp key with h0 | h0
    · apply Subtype.ext
      exact_mod_cast sub_eq_zero.mp h0
    · exact absurd h0 hAB
  have hceq := chord_eq_of_two_mem (p := (s', t')) (q := cc i) hq'n hne
    (chordPoint_mem_chord _ _) (chordPoint_mem_chord _ _) h₁ h₂
  have hs'mem : boundaryPoint s' ∈ chord (cc i).1 (cc i).2 := by
    rw [hceq]
    exact left_mem_segment ℝ _ _
  have nb := BrownianAux.norm_boundaryPoint
  apply hs'T
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rcases BrownianAux.endpoint_mem_segment_of_norm_one (nb _) (nb _) (nb s') hs'mem with e | e <;>
    rcases eq_or_eq_alt_of_bp_eq (Subtype.ext e) with e' | e' <;> simp [e']

/-- A family compatible with a family coding a coding-excursion lamination codes a subset of
it: interior contact forces a common chord, and otherwise chord-adjoining maximality applies. -/
private theorem codedSet_subset {f : C(unitInterval, ℝ)} (hf : CodingConditions f)
    {RA RB : Set (unitInterval × unitInterval)}
    (hL : (continuousCompacts f : Set ClosedDisk) = codedSet RA)
    (hBA : ∀ p ∈ RB, ∀ q ∈ RA, NonCrossingPair p q) :
    codedSet RB ⊆ continuousCompacts f := by
  obtain ⟨hf0, hf1, hpos, -⟩ := hf
  intro z hz
  rcases hz with h0 | hz
  · have : z = boundaryPoint 0 := Subtype.ext (by simpa [chord] using h0)
    rw [this]
    exact boundaryPoint_mem_continuousCompacts f 0
  obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
  suffices hsub : chord p.1 p.2 ⊆ continuousCompacts f from hsub hz
  by_cases hdeg : boundaryPoint p.1 = boundaryPoint p.2
  · intro y hy
    have hy' : y = boundaryPoint p.1 := by
      apply Subtype.ext
      change (y : ℂ) ∈ segment ℝ _ _ at hy
      rw [hdeg, segment_same] at hy
      rw [Set.mem_singleton_iff.mp hy, hdeg]
    rw [hy']
    exact boundaryPoint_mem_continuousCompacts f _
  by_cases hw : ∃ w ∈ openChord p.1 p.2, w ∈ (continuousCompacts f : Set ClosedDisk)
  · obtain ⟨w, hw, hwL⟩ := hw
    rw [hL] at hwL
    obtain ⟨q, hq, hqp⟩ := AuxChords.exists_chord_eq_of_mem (fun q hq => hBA p hp q hq) hdeg hw hwL
    rw [← hqp, hL]
    intro y hy
    exact Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hy⟩⟩)
  · push Not at hw
    apply continuousCompacts_maximal f (by rw [hf0, hf1]) (fun t => by rw [hf0]; exact hpos t) p
    intro q hq
    apply Or.inr
    rw [Set.disjoint_left]
    intro y hyp hyq
    apply hw y hyp
    rw [coe_continuousCompacts]
    exact Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr
      ⟨hq, openSegment_subset_segment ℝ _ _ hyq⟩⟩)

/-! ### Hausdorff limits of compacts and of finite relations -/

/-- Points of a Hausdorff limit are approached by points of the approximants. -/
private theorem exists_near_of_tendsto {X : Type*} [MetricSpace X] {C : ℕ → NonemptyCompacts X}
    {C₀ : NonemptyCompacts X} (h : Tendsto C atTop (𝓝 C₀)) {x : X} (hx : x ∈ C₀) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j in atTop, ∃ y ∈ C j, dist y x < ε := by
  filter_upwards [(tendsto_iff_dist_tendsto_zero.mp h).eventually (gt_mem_nhds hε)] with j hj
  rw [NonemptyCompacts.dist_eq] at hj
  exact Metric.exists_dist_lt_of_hausdorffDist_lt' hx hj
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C j).nonempty C₀.nonempty
      (C j).isCompact.isBounded C₀.isCompact.isBounded)

/-- A point frequently approached by points of the approximants lies in the Hausdorff limit. -/
private theorem mem_of_frequently_near {X : Type*} [MetricSpace X] {C : ℕ → NonemptyCompacts X}
    {C₀ : NonemptyCompacts X} (h : Tendsto C atTop (𝓝 C₀)) {x : X}
    (hfr : ∀ ε > 0, ∃ᶠ j in atTop, ∃ y ∈ C j, dist y x < ε) : x ∈ C₀ := by
  suffices hx : x ∈ closure (C₀ : Set X) by
    rwa [C₀.isCompact.isClosed.closure_eq] at hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, ⟨y, hy, hyx⟩, hj⟩ := ((hfr (ε / 2) (half_pos hε)).and_eventually
    ((tendsto_iff_dist_tendsto_zero.mp h).eventually (gt_mem_nhds (half_pos hε)))).exists
  rw [NonemptyCompacts.dist_eq] at hj
  obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hj
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C j).nonempty C₀.nonempty
      (C j).isCompact.isBounded C₀.isCompact.isBounded)
  refine ⟨z, hz, ?_⟩
  have := dist_triangle x y z
  rw [dist_comm x y] at this
  linarith

/-- The compact relation of a finite relation, with the zero fallback pair. -/
private def relC (A : Set (unitInterval × unitInterval)) (hA : A.Finite) :
    NonemptyCompacts (unitInterval × unitInterval) :=
  ⟨⟨insert (0, 0) A, (hA.insert _).isCompact⟩, Set.insert_nonempty _ _⟩

/-- Adding the zero pair does not change a coded compact. -/
private theorem codedCompactsOfRelation_insert (A : Set (unitInterval × unitInterval)) :
    codedCompactsOfRelation (insert (0, 0) A) = codedCompactsOfRelation A := by
  apply NonemptyCompacts.ext
  change closure (codedSet (insert (0, 0) A)) = closure (codedSet A)
  congr 1
  ext z
  simp only [codedSet, Set.mem_union, Set.biUnion_insert]
  tauto

/-- Hausdorff convergence of finite relations gives convergence of their coded compacts. -/
private theorem tendsto_coded_of_tendsto_relC {A : ℕ → Set (unitInterval × unitInterval)}
    (hA : ∀ j, (A j).Finite) {R : NonemptyCompacts (unitInterval × unitInterval)}
    (h : Tendsto (fun j => relC (A j) (hA j)) atTop (𝓝 R)) :
    Tendsto (fun j => codedCompactsOfRelation (A j)) atTop
      (𝓝 (codedCompactsOfRelation (R : Set (unitInterval × unitInterval)))) := by
  have h2 := tendsto_codedCompactsOfRelation (fun j => insert (0, 0) (A j)) R ?_ ?_
  · simpa only [codedCompactsOfRelation_insert] using h2
  · intro p hp ε hε
    filter_upwards [exists_near_of_tendsto h hp hε] with j ⟨y, hy, hyp⟩
    exact ⟨y, hy, by rwa [dist_comm]⟩
  · rintro p ⟨φ, hφ, q, hq, hqlim⟩
    apply mem_of_frequently_near h
    intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk1, hk2⟩ := ((hqlim.eventually (Metric.ball_mem_nhds p hε)).and
      (eventually_ge_atTop N)).exists
    exact ⟨φ k, hk2.trans (hφ.id_le k), q k, hq k, hk1⟩

/-- Compatible pairs form a closed set. -/
private theorem isClosed_nonCrossing :
    IsClosed {z : (unitInterval × unitInterval) × (unitInterval × unitInterval) |
      NonCrossingPair z.1 z.2} := by
  apply IsSeqClosed.isClosed
  intro u x hu hux
  exact NonCrossingPair.of_tendsto ((continuous_fst.tendsto _).comp hux)
    ((continuous_snd.tendsto _).comp hux) hu

/-- Compatibility passes to Hausdorff limits of finite relations along the same sequence. -/
private theorem nonCrossing_of_limits {X Y : ℕ → Set (unitInterval × unitInterval)}
    (hX : ∀ j, (X j).Finite) (hY : ∀ j, (Y j).Finite)
    {RX RY : NonemptyCompacts (unitInterval × unitInterval)}
    (hRX : Tendsto (fun j => relC (X j) (hX j)) atTop (𝓝 RX))
    (hRY : Tendsto (fun j => relC (Y j) (hY j)) atTop (𝓝 RY))
    (hnc : ∀ j, ∀ a ∈ insert (0, 0) (X j), ∀ b ∈ insert (0, 0) (Y j), NonCrossingPair a b) :
    ∀ p ∈ RX, ∀ q ∈ RY, NonCrossingPair p q := by
  intro p hp q hq
  suffices hpq : (p, q) ∈ closure {z : (unitInterval × unitInterval) ×
      (unitInterval × unitInterval) | NonCrossingPair z.1 z.2} by
    rw [isClosed_nonCrossing.closure_eq] at hpq
    exact hpq
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, ⟨a, ha, hap⟩, ⟨b, hb, hbq⟩⟩ := ((exists_near_of_tendsto hRX hp hε).and
    (exists_near_of_tendsto hRY hq hε)).exists
  refine ⟨(a, b), hnc j a ha b hb, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_comm p a, dist_comm q b]
  exact ⟨hap, hbq⟩

/-! ### Finite-stage facts -/

/-- The dotted relation is finite. -/
private theorem dottedRel_finite {n : ℕ} (P : NonCrossingPartition n) : (dottedRel P).Finite :=
  (Set.finite_range fun i : Fin n =>
    (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i))).subset
    (by rintro p ⟨i, -, rfl⟩; exact ⟨i, rfl⟩)

/-- The factorization relation is finite. -/
private theorem factRel_finite (n K : ℕ) (g : MinimalFactorization (finRotate n)) :
    (factRel n K g).Finite :=
  (Set.finite_range fun ab : Fin n × Fin n => (labelTime ab.1, labelTime ab.2)).subset
    (by rintro p ⟨a, b, -, -, rfl⟩; exact ⟨(a, b), rfl⟩)

/-- Dotted chords, with the zero pair, are pairwise compatible. -/
private theorem nonCrossing_dotted_dotted {n : ℕ} (P : NonCrossingPartition n) :
    ∀ a ∈ insert (0, 0) (dottedRel P), ∀ b ∈ insert (0, 0) (dottedRel P),
      NonCrossingPair a b := by
  rintro a (rfl | ⟨i, -, rfl⟩) b (rfl | ⟨j, -, rfl⟩)
  · exact nonCrossingPair_diagonal_left 0 _
  · exact nonCrossingPair_diagonal_left 0 _
  · exact NonCrossingPair.symm (nonCrossingPair_diagonal_left 0 _)
  · exact nonCrossingFamily_finiteChordRelation P _ ⟨i, rfl⟩ _ ⟨j, rfl⟩

/-- Factorization chords and dotted chords, with the zero pair, are compatible. -/
private theorem nonCrossing_fact_dotted {n K : ℕ} (g : MinimalFactorization (finRotate n)) :
    ∀ b ∈ insert (0, 0) (factRel n K g),
      ∀ a ∈ insert (0, 0) (dottedRel (prefixPartition n K g)), NonCrossingPair b a := by
  rintro b (rfl | ⟨x, y, hxy, hsw, rfl⟩) a (rfl | ⟨i, hi, rfl⟩)
  · exact nonCrossingPair_diagonal_left 0 _
  · exact nonCrossingPair_diagonal_left 0 _
  · exact NonCrossingPair.symm (nonCrossingPair_diagonal_left 0 _)
  · apply NonCrossingPair.symm
    rcases dChord_of_dotted _ i hi with h | h
    · exact nonCrossing_dotted_fact g h hxy hsw
    · exact BrownianAux.nonCrossingPair_swap_left (nonCrossing_dotted_fact g h hxy hsw)

/-- A boundary point of a factorization chord lies in the factorization compact. -/
private theorem bp_mem_factC {n K : ℕ} (g : MinimalFactorization (finRotate n)) {i y : Fin n}
    (hiy : i ≠ y) (hsw : Equiv.swap i y ∈ g.1.1.take K) :
    boundaryPoint (labelTime i) ∈ factC n K g :=
  subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨(labelTime i, labelTime y),
    Set.mem_iUnion.mpr ⟨⟨i, y, hiy, hsw, rfl⟩, left_mem_segment ℝ _ _⟩⟩))

/-- Time distance is bounded by the distance of pairs. -/
private theorem abs_fst_le_dist' {x y : unitInterval} (r : unitInterval × unitInterval) :
    |(x : ℝ) - r.1| ≤ dist (x, y) r := by
  rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
  exact le_max_left _ _

/-- Time distance is bounded by the distance of pairs. -/
private theorem abs_snd_le_dist' {x y : unitInterval} (r : unitInterval × unitInterval) :
    |(y : ℝ) - r.2| ≤ dist (x, y) r := by
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  exact le_max_right _ _

/-- Time distance is bounded by the distance of pairs. -/
private theorem abs_fst_le_dist (a r : unitInterval × unitInterval) :
    |(a.1 : ℝ) - r.1| ≤ dist a r := by
  rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] at *
  exact le_max_left _ _

/-- Time distance is bounded by the distance of pairs. -/
private theorem abs_snd_le_dist (a r : unitInterval × unitInterval) :
    |(a.2 : ℝ) - r.2| ≤ dist a r := by
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  exact le_max_right _ _

/-- The endpoints of a limit dotted chord lie in the limit factorization compact. -/
private theorem endpoints_mem (N K : ℕ → ℕ) (g : ∀ j, MinimalFactorization (finRotate (N j)))
    {RA : NonemptyCompacts (unitInterval × unitInterval)} {C : NonemptyCompacts ClosedDisk}
    (hRA : Tendsto (fun j => relC (dottedRel (prefixPartition (N j) (K j) (g j)))
      (dottedRel_finite _)) atTop (𝓝 RA))
    (hFB : Tendsto (fun j => factC (N j) (K j) (g j)) atTop (𝓝 C))
    {r : unitInterval × unitInterval} (hr : r ∈ RA) :
    boundaryPoint r.1 ∈ C ∧ boundaryPoint r.2 ∈ C := by
  have hpi := Real.pi_pos
  have key : ∀ ε > 0, ∀ᶠ j in atTop, ∃ a ∈ insert (0, 0)
      (dottedRel (prefixPartition (N j) (K j) (g j))), dist a r < ε / (2 * Real.pi + 1) :=
    fun ε hε => exists_near_of_tendsto hRA hr (by positivity)
  have hbound (ε : ℝ) (hε : 0 < ε) (x y : unitInterval)
      (h : |(x : ℝ) - y| < ε / (2 * Real.pi + 1)) :
      dist (boundaryPoint x) (boundaryPoint y) < ε := by
    calc dist (boundaryPoint x) (boundaryPoint y) ≤ 2 * Real.pi * |(x : ℝ) - y| :=
          AuxComplement.dist_boundaryPoint_le x y
      _ ≤ 2 * Real.pi * (ε / (2 * Real.pi + 1)) := by gcongr
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  constructor
  · apply mem_of_frequently_near hFB
    intro ε hε
    apply Filter.Eventually.frequently
    filter_upwards [key ε hε] with j ⟨a, ha, har⟩
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · refine ⟨boundaryPoint 0, subset_closure (Or.inl (left_mem_segment ℝ _ _)), ?_⟩
      exact hbound ε hε _ _ (lt_of_le_of_lt (abs_fst_le_dist' r) har)
    · obtain ⟨y, hiy, hsw⟩ := exists_swap_of_two_le (g j) hi
      exact ⟨_, bp_mem_factC (g j) hiy hsw,
        hbound ε hε _ _ (lt_of_le_of_lt (abs_fst_le_dist' r) har)⟩
  · apply mem_of_frequently_near hFB
    intro ε hε
    apply Filter.Eventually.frequently
    filter_upwards [key ε hε] with j ⟨a, ha, har⟩
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · refine ⟨boundaryPoint 0, subset_closure (Or.inl (left_mem_segment ℝ _ _)), ?_⟩
      exact hbound ε hε _ _ (lt_of_le_of_lt (abs_snd_le_dist' r) har)
    · have hc := (dotted_cases _ i hi).1
      have hci : 2 ≤ ((prefixPartition (N j) (K j) (g j)).1.part
          (cyclicSuccessor ((prefixPartition (N j) (K j) (g j)).1.part i) i)).card := by
        rw [part_eq_of_mem_part hc]
        exact hi
      obtain ⟨y, hiy, hsw⟩ := exists_swap_of_two_le (g j) hci
      exact ⟨_, bp_mem_factC (g j) hiy hsw,
        hbound ε hε _ _ (lt_of_le_of_lt (abs_snd_le_dist' r) har)⟩

/-- Three pairwise distinct elements outside any two-element cover. -/
private theorem exists_three_of_not_cover {S : Set (unitInterval × unitInterval)}
    (h : ¬ ∃ c₁ c₂ : unitInterval × unitInterval, ∀ x ∈ S,
      x = c₁ ∨ x = c₂ ∨ x = c₁.swap ∨ x = c₂.swap) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ x₃ ∈ S, (x₁ ≠ x₂ ∧ x₁ ≠ x₂.swap) ∧ (x₁ ≠ x₃ ∧ x₁ ≠ x₃.swap) ∧
      (x₂ ≠ x₃ ∧ x₂ ≠ x₃.swap) := by
  push Not at h
  obtain ⟨x₁, h₁, -⟩ := h (0, 0) (0, 0)
  obtain ⟨x₂, h₂, a1, -, a2, -⟩ := h x₁ x₁
  obtain ⟨x₃, h₃, b1, b2, b3, b4⟩ := h x₁ x₂
  have sw {u v : unitInterval × unitInterval} (huv : u ≠ v.swap) : v ≠ u.swap := fun e => huv (by
    rw [e, Prod.swap_swap])
  exact ⟨x₁, h₁, x₂, h₂, x₃, h₃, ⟨a1.symm, sw a2⟩, ⟨b1.symm, sw b3⟩, ⟨b2.symm, sw b4⟩⟩

/-- Closeness transfers nearness, with the sum of the radii. -/
private theorem near_of_near {x y r : unitInterval × unitInterval} {ε₁ ε₂ : ℝ} (hn : Near x r ε₁)
    (hd : dist y x < ε₂) : Near y r (ε₂ + ε₁) := by
  rcases hn with hn | hn
  · exact Or.inl (lt_of_le_of_lt (dist_triangle y x r) (add_lt_add hd hn))
  · refine Or.inr (lt_of_le_of_lt (dist_triangle y.swap x.swap r) (add_lt_add ?_ hn))
    rwa [AuxChords.dist_swap_swap]

/-- Nearness does not depend on the orientation of the reference pair. -/
private theorem near_swap {x r : unitInterval × unitInterval} {ε : ℝ} (hn : Near x r ε) :
    Near x r.swap ε := by
  have h1 : dist x r.swap = dist x.swap r := by
    rw [← AuxChords.dist_swap_swap x.swap r, Prod.swap_swap]
  have h2 : dist x.swap r.swap = dist x r := AuxChords.dist_swap_swap x r
  rcases hn with hn | hn
  · exact Or.inr (h2 ▸ hn)
  · exact Or.inl (h1 ▸ hn)

/-- The midpoint of a chord depends only on its boundary points, up to orientation. -/
private theorem dist_mid_le (q r : unitInterval × unitInterval) :
    dist (BrownianAux.chordPoint (q, AuxChords.half)) (BrownianAux.chordPoint (r, AuxChords.half))
      ≤ (dist (boundaryPoint q.1) (boundaryPoint r.1) +
        dist (boundaryPoint q.2) (boundaryPoint r.2)) / 2 := by
  rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq,
    dist_eq_norm]
  simp only [BrownianAux.chordPoint, AuxChords.half]
  have e : (1 - (1 / 2 : ℝ)) • (boundaryPoint q.1 : ℂ) + (1 / 2 : ℝ) • (boundaryPoint q.2 : ℂ) -
      ((1 - (1 / 2 : ℝ)) • (boundaryPoint r.1 : ℂ) + (1 / 2 : ℝ) • (boundaryPoint r.2 : ℂ)) =
      (1 / 2 : ℝ) • ((boundaryPoint q.1 : ℂ) - boundaryPoint r.1) +
        (1 / 2 : ℝ) • ((boundaryPoint q.2 : ℂ) - boundaryPoint r.2) := by
    module
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

/-- The midpoint of a chord does not depend on the orientation or on the representative. -/
private theorem chordPoint_half_eq {q r : unitInterval × unitInterval}
    (h : (boundaryPoint q.1 = boundaryPoint r.1 ∧ boundaryPoint q.2 = boundaryPoint r.2) ∨
      (boundaryPoint q.1 = boundaryPoint r.2 ∧ boundaryPoint q.2 = boundaryPoint r.1)) :
    BrownianAux.chordPoint (q, AuxChords.half) = BrownianAux.chordPoint (r, AuxChords.half) := by
  apply Subtype.ext
  simp only [BrownianAux.chordPoint, AuxChords.half]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    module

/-- Lower inclusion, by contradiction: a limit dotted chord whose interior misses the limit
factorization compact would leave at most two limit chords near each of its representatives,
which `false_of_cover` excludes. -/
private theorem count_false {f : C(unitInterval, ℝ)} (hf : CodingConditions f)
    (N K : ℕ → ℕ) (g : ∀ j, MinimalFactorization (finRotate (N j)))
    {RA RB : NonemptyCompacts (unitInterval × unitInterval)}
    (hRA : Tendsto (fun j => relC (dottedRel (prefixPartition (N j) (K j) (g j)))
      (dottedRel_finite _)) atTop (𝓝 RA))
    (hFB : Tendsto (fun j => factC (N j) (K j) (g j)) atTop
      (𝓝 (codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)))))
    (hLset : (continuousCompacts f : Set ClosedDisk) = codedSet RA)
    (ncAA : ∀ p ∈ RA, ∀ q ∈ RA, NonCrossingPair p q)
    {r : unitInterval × unitInterval} (hr : r ∈ RA)
    (hdeg : boundaryPoint r.1 ≠ boundaryPoint r.2)
    (hw : ∀ w ∈ openChord r.1 r.2, w ∉ codedSet (RB : Set (unitInterval × unitInterval))) :
    False := by
  set C := codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)) with hCdef
  have hCset : (C : Set ClosedDisk) = codedSet RB :=
    (isCompact_codedSet_of_isClosed RB.isCompact.isClosed).isClosed.closure_eq
  set m := BrownianAux.chordPoint (r, AuxChords.half) with hmdef
  have hm := AuxChords.chordPoint_half_mem_openChord r
  have hmC : m ∉ (C : Set ClosedDisk) := by
    rw [hCset]
    exact hw m hm
  have hρ : 0 < Metric.infDist m (C : Set ClosedDisk) :=
    (C.isCompact.isClosed.notMem_iff_infDist_pos C.nonempty).mp hmC
  set ρ := Metric.infDist m (C : Set ClosedDisk) with hρdef
  have hfar : ∀ᶠ j in atTop, ∀ y ∈ factC (N j) (K j) (g j), ρ / 2 < dist y m := by
    filter_upwards [(tendsto_iff_dist_tendsto_zero.mp hFB).eventually
      (gt_mem_nhds (half_pos hρ))] with j hj y hy
    rw [NonemptyCompacts.dist_eq] at hj
    have h1 := Metric.infDist_le_hausdorffDist_of_mem hy
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (factC (N j) (K j) (g j)).nonempty
        C.nonempty (factC (N j) (K j) (g j)).isCompact.isBounded C.isCompact.isBounded)
    have h2 := Metric.infDist_le_infDist_add_dist (x := m) (y := y) (s := (C : Set ClosedDisk))
    rw [dist_comm] at h2
    linarith
  let d : Fin 4 → ℝ := fun k => |((AuxChords.reps r k).1 : ℝ) - (AuxChords.reps r k).2|
  have hd : ∀ k, 0 < d k := fun k => by
    have hb := AuxChords.bp_reps r k
    have hne : ((AuxChords.reps r k).1 : ℝ) ≠ (AuxChords.reps r k).2 := fun e => hdeg (by
      rw [← hb.1, ← hb.2, Subtype.ext e])
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpi := Real.pi_pos
  set ε := min (min (min (d 0) (d 1)) (min (d 2) (d 3)) / 4) (ρ / (8 * Real.pi)) with hεdef
  have hεpos : 0 < ε := lt_min (div_pos (lt_min (lt_min (hd 0) (hd 1)) (lt_min (hd 2) (hd 3)))
    (by norm_num)) (by positivity)
  have hmin_le : ∀ k, min (min (d 0) (d 1)) (min (d 2) (d 3)) ≤ d k := by
    intro k
    fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hεd : ∀ k, 4 * ε ≤ d k := fun k => by
    have h1 : ε ≤ min (min (d 0) (d 1)) (min (d 2) (d 3)) / 4 := min_le_left _ _
    have := hmin_le k
    linarith
  have hερ : 4 * Real.pi * ε ≤ ρ / 2 := by
    have h1 : ε ≤ ρ / (8 * Real.pi) := min_le_right _ _
    calc 4 * Real.pi * ε ≤ 4 * Real.pi * (ρ / (8 * Real.pi)) := by gcongr
      _ = ρ / 2 := by field_simp; ring
  apply false_of_cover hf hLset ncAA hr hdeg (half_pos hεpos)
  intro k
  by_contra hno
  obtain ⟨r₁, ⟨hr₁, n₁⟩, r₂, ⟨hr₂, n₂⟩, r₃, ⟨hr₃, n₃⟩, d₁₂, d₁₃, d₂₃⟩ :=
    exists_three_of_not_cover (S := {r' | r' ∈ RA ∧ Near r' (AuxChords.reps r k) (ε / 2)})
      (by
        rintro ⟨c₁, c₂, hc⟩
        exact hno ⟨c₁, c₂, fun r' hr' hn => hc r' ⟨hr', hn⟩⟩)
  have pos2 {x y : unitInterval × unitInterval} (h : x ≠ y ∧ x ≠ y.swap) :
      0 < min (dist x y) (dist x y.swap) :=
    lt_min (dist_pos.mpr h.1) (dist_pos.mpr h.2)
  set ε₀ := min (ε / 2) (min (min (min (dist r₁ r₂) (dist r₁ r₂.swap))
    (min (dist r₁ r₃) (dist r₁ r₃.swap))) (min (dist r₂ r₃) (dist r₂ r₃.swap)) / 2)
    with hε₀def
  have hε₀pos : 0 < ε₀ := lt_min (half_pos hεpos)
    (div_pos (lt_min (lt_min (pos2 d₁₂) (pos2 d₁₃)) (pos2 d₂₃)) two_pos)
  have hε₀1 : ε₀ ≤ ε / 2 := min_le_left _ _
  have hε₀2 : 2 * ε₀ ≤ min (min (min (dist r₁ r₂) (dist r₁ r₂.swap))
      (min (dist r₁ r₃) (dist r₁ r₃.swap))) (min (dist r₂ r₃) (dist r₂ r₃.swap)) := by
    have := min_le_right (ε / 2) (min (min (min (dist r₁ r₂) (dist r₁ r₂.swap))
      (min (dist r₁ r₃) (dist r₁ r₃.swap))) (min (dist r₂ r₃) (dist r₂ r₃.swap)) / 2)
    linarith
  obtain ⟨j, ⟨⟨⟨a₁, ha₁, e₁⟩, ⟨a₂, ha₂, e₂⟩⟩, ⟨a₃, ha₃, e₃⟩⟩, hfj⟩ :=
    ((((exists_near_of_tendsto hRA hr₁ hε₀pos).and (exists_near_of_tendsto hRA hr₂ hε₀pos)).and
      (exists_near_of_tendsto hRA hr₃ hε₀pos)).and hfar).exists
  have hn {a x : unitInterval × unitInterval} (hx : Near x (AuxChords.reps r k) (ε / 2))
      (ha : dist a x < ε₀) : Near a (AuxChords.reps r k) ε := by
    have := near_of_near hx ha
    rcases this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hnz {a : unitInterval × unitInterval} (hna : Near a (AuxChords.reps r k) ε) :
      a ≠ (0, 0) := by
    rintro rfl
    have h0 : dist ((0 : unitInterval), (0 : unitInterval)) (AuxChords.reps r k) < ε := by
      rcases hna with h | h
      · exact h
      · exact h
    have h1 := lt_of_le_of_lt (abs_fst_le_dist _ _) h0
    have h2 := lt_of_le_of_lt (abs_snd_le_dist _ _) h0
    have h3 := hεd k
    simp only [Set.Icc.coe_zero, zero_sub, abs_neg] at h1 h2
    have : d k ≤ |((AuxChords.reps r k).1 : ℝ)| + |((AuxChords.reps r k).2 : ℝ)| := by
      simp only [d]
      exact abs_sub _ _
    linarith
  have hdot {a : unitInterval × unitInterval}
      (ha : a ∈ insert (0, 0) (dottedRel (prefixPartition (N j) (K j) (g j))))
      (hna : Near a (AuxChords.reps r k) ε) :
      a ∈ dottedRel (prefixPartition (N j) (K j) (g j)) := by
    rcases ha with ha | ha
    · exact absurd ha (hnz hna)
    · exact ha
  have hdist {a b x y : unitInterval × unitInterval} (hax : dist a x < ε₀) (hby : dist b y < ε₀)
      (hxy : 2 * ε₀ ≤ min (dist x y) (dist x y.swap)) : a ≠ b ∧ a ≠ b.swap := by
    constructor
    · intro hab
      rw [← hab] at hby
      have := dist_triangle x a y
      rw [dist_comm x a] at this
      linarith [min_le_left (dist x y) (dist x y.swap)]
    · intro hab
      rw [hab] at hax
      have := dist_triangle x b.swap y.swap
      rw [dist_comm x b.swap, AuxChords.dist_swap_swap] at this
      linarith [min_le_right (dist x y) (dist x y.swap)]
  have m12 : 2 * ε₀ ≤ min (dist r₁ r₂) (dist r₁ r₂.swap) :=
    hε₀2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have m13 : 2 * ε₀ ≤ min (dist r₁ r₃) (dist r₁ r₃.swap) :=
    hε₀2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have m23 : 2 * ε₀ ≤ min (dist r₂ r₃) (dist r₂ r₃.swap) := hε₀2.trans (min_le_right _ _)
  have na₁ := hn n₁ e₁
  have na₂ := hn n₂ e₂
  have na₃ := hn n₃ e₃
  have hmid : ∀ q : unitInterval × unitInterval, ∀ x₀ y₀ : unitInterval,
      ((x₀, y₀) = AuxChords.reps r k ∨ (x₀, y₀) = (AuxChords.reps r k).swap) →
      dist q (x₀, y₀) < ε → dist (BrownianAux.chordPoint (q, AuxChords.half)) m ≤ ρ / 2 := by
    intro q x₀ y₀ hrep hq
    have hb := AuxChords.bp_reps r k
    have hmeq : BrownianAux.chordPoint ((x₀, y₀), AuxChords.half) = m := by
      apply chordPoint_half_eq
      rcases hrep with h | h
      · rw [h]
        exact Or.inl hb
      · rw [h]
        exact Or.inr ⟨hb.2, hb.1⟩
    rw [← hmeq]
    refine (dist_mid_le _ _).trans ?_
    have k1 := AuxComplement.dist_boundaryPoint_le q.1 x₀
    have k2 := AuxComplement.dist_boundaryPoint_le q.2 y₀
    have k3 := abs_fst_le_dist q (x₀, y₀)
    have k4 := abs_snd_le_dist q (x₀, y₀)
    simp only at k3 k4
    have : 2 * Real.pi * |(q.1 : ℝ) - x₀| ≤ 2 * Real.pi * ε := by gcongr; linarith
    have : 2 * Real.pi * |(q.2 : ℝ) - y₀| ≤ 2 * Real.pi * ε := by gcongr; linarith
    simp only
    linarith
  rcases lt_or_gt_of_ne (show ((AuxChords.reps r k).1 : ℝ) ≠ (AuxChords.reps r k).2 from
      sub_ne_zero.mp (abs_pos.mp (hd k))) with hlt | hgt
  · have hsep : ((AuxChords.reps r k).1 : ℝ) + 3 * ε ≤ (AuxChords.reps r k).2 := by
      have := hεd k
      have e : d k = ((AuxChords.reps r k).2 : ℝ) - (AuxChords.reps r k).1 := by
        simp only [d]
        rw [abs_of_neg (sub_neg.mpr hlt)]
        ring
      linarith
    obtain ⟨q, hq, hqd⟩ := exists_fact_near_of_three (g j) hsep
      (hdot ha₁ na₁) (hdot ha₂ na₂) (hdot ha₃ na₃) na₁ na₂ na₃
      (hdist e₁ e₂ m12) (hdist e₁ e₃ m13) (hdist e₂ e₃ m23)
    obtain ⟨x, y, hxy, hsw, rfl⟩ := hq
    have h1 := hmid _ _ _ (Or.inl rfl) hqd
    have h2 := hfj (BrownianAux.chordPoint ((labelTime x, labelTime y), AuxChords.half))
      (subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨(labelTime x, labelTime y),
        Set.mem_iUnion.mpr ⟨⟨x, y, hxy, hsw, rfl⟩,
          AuxChords.chordPoint_mem_chord (labelTime x, labelTime y) AuxChords.half⟩⟩)))
    linarith
  · have hsep : ((AuxChords.reps r k).2 : ℝ) + 3 * ε ≤ (AuxChords.reps r k).1 := by
      have := hεd k
      simp only [d, abs_of_pos (sub_pos.mpr hgt)] at this
      linarith
    obtain ⟨q, hq, hqd⟩ := exists_fact_near_of_three (g j)
      (x₀ := (AuxChords.reps r k).2) (y₀ := (AuxChords.reps r k).1) hsep
      (hdot ha₁ na₁) (hdot ha₂ na₂) (hdot ha₃ na₃) (near_swap na₁) (near_swap na₂)
      (near_swap na₃) (hdist e₁ e₂ m12) (hdist e₁ e₃ m13) (hdist e₂ e₃ m23)
    obtain ⟨x, y, hxy, hsw, rfl⟩ := hq
    have h1 := hmid _ _ _ (Or.inr rfl) hqd
    have h2 := hfj (BrownianAux.chordPoint ((labelTime x, labelTime y), AuxChords.half))
      (subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨(labelTime x, labelTime y),
        Set.mem_iUnion.mpr ⟨⟨x, y, hxy, hsw, rfl⟩,
          AuxChords.chordPoint_mem_chord (labelTime x, labelTime y) AuxChords.half⟩⟩)))
    linarith

/-- The lamination is contained in the limit factorization compact. -/
private theorem lower_inclusion {f : C(unitInterval, ℝ)} (hf : CodingConditions f)
    (N K : ℕ → ℕ) (g : ∀ j, MinimalFactorization (finRotate (N j)))
    {RA RB : NonemptyCompacts (unitInterval × unitInterval)}
    (hRA : Tendsto (fun j => relC (dottedRel (prefixPartition (N j) (K j) (g j)))
      (dottedRel_finite _)) atTop (𝓝 RA))
    (hFB : Tendsto (fun j => factC (N j) (K j) (g j)) atTop
      (𝓝 (codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)))))
    (hLset : (continuousCompacts f : Set ClosedDisk) = codedSet RA)
    (ncAA : ∀ p ∈ RA, ∀ q ∈ RA, NonCrossingPair p q)
    (ncBA : ∀ p ∈ RB, ∀ q ∈ RA, NonCrossingPair p q) :
    codedSet (RA : Set (unitInterval × unitInterval)) ⊆ codedSet RB := by
  have hCset : (codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)) :
      Set ClosedDisk) = codedSet RB :=
    (isCompact_codedSet_of_isClosed RB.isCompact.isClosed).isClosed.closure_eq
  intro z hz
  rcases hz with h0 | hz
  · exact Or.inl h0
  obtain ⟨r, hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hr, hz⟩ := Set.mem_iUnion.mp hz
  have hend := endpoints_mem N K g hRA hFB hr
  by_cases hdeg : boundaryPoint r.1 = boundaryPoint r.2
  · have hz' : z = boundaryPoint r.1 := by
      apply Subtype.ext
      change (z : ℂ) ∈ segment ℝ _ _ at hz
      rw [hdeg, segment_same] at hz
      rw [Set.mem_singleton_iff.mp hz, hdeg]
    rw [← hCset, hz']
    exact hend.1
  by_cases hw : ∃ w ∈ openChord r.1 r.2, w ∈ codedSet (RB : Set (unitInterval × unitInterval))
  · obtain ⟨w, hw, hwB⟩ := hw
    obtain ⟨q, hq, hqr⟩ := AuxChords.exists_chord_eq_of_mem
      (fun q hq => NonCrossingPair.symm (ncBA q hq r hr)) hdeg hw hwB
    rw [← hqr] at hz
    exact Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hz⟩⟩)
  · push Not at hw
    exact (count_false hf N K g hRA hFB hLset ncAA hr hdeg hw).elim

/-- Along a subsequence, the factorization compacts converge to the lamination. -/
private theorem exists_subseq_tendsto {f : C(unitInterval, ℝ)} (hf : CodingConditions f)
    (N K : ℕ → ℕ) (g : ∀ j, MinimalFactorization (finRotate (N j)))
    (h : Tendsto (fun j => dottedC (N j) (K j) (g j)) atTop (𝓝 (continuousCompacts f))) :
    ∃ ψ : ℕ → ℕ, Tendsto (fun j => factC (N (ψ j)) (K (ψ j)) (g (ψ j))) atTop
      (𝓝 (continuousCompacts f)) := by
  obtain ⟨⟨RA, RB⟩, ψ, hψ, hlim⟩ := SeqCompactSpace.tendsto_subseq (fun j =>
    (relC (dottedRel (prefixPartition (N j) (K j) (g j))) (dottedRel_finite _),
      relC (factRel (N j) (K j) (g j)) (factRel_finite _ _ _)))
  have hRA : Tendsto (fun j => relC (dottedRel (prefixPartition (N (ψ j)) (K (ψ j)) (g (ψ j))))
      (dottedRel_finite _)) atTop (𝓝 RA) := (continuous_fst.tendsto _).comp hlim
  have hRB : Tendsto (fun j => relC (factRel (N (ψ j)) (K (ψ j)) (g (ψ j)))
      (factRel_finite _ _ _)) atTop (𝓝 RB) := (continuous_snd.tendsto _).comp hlim
  refine ⟨ψ, ?_⟩
  have hDA := tendsto_coded_of_tendsto_relC (fun j => dottedRel_finite _) hRA
  have hFB := tendsto_coded_of_tendsto_relC (fun j => factRel_finite _ _ _) hRB
  have hLA : continuousCompacts f = codedCompactsOfRelation (RA : Set _) :=
    tendsto_nhds_unique (h.comp hψ.tendsto_atTop) hDA
  have hLset : (continuousCompacts f : Set ClosedDisk) = codedSet RA := by
    rw [hLA]
    exact (isCompact_codedSet_of_isClosed RA.isCompact.isClosed).isClosed.closure_eq
  have hCset : (codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)) :
      Set ClosedDisk) = codedSet RB :=
    (isCompact_codedSet_of_isClosed RB.isCompact.isClosed).isClosed.closure_eq
  have ncAA := nonCrossing_of_limits (fun j => dottedRel_finite _) (fun j => dottedRel_finite _)
    hRA hRA (fun j => nonCrossing_dotted_dotted _)
  have ncBA := nonCrossing_of_limits (fun j => factRel_finite _ _ _)
    (fun j => dottedRel_finite _) hRB hRA (fun j => nonCrossing_fact_dotted (g (ψ j)))
  suffices hKL : codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)) =
      continuousCompacts f by
    rw [hKL] at hFB
    exact hFB
  apply NonemptyCompacts.ext
  rw [hCset]
  apply subset_antisymm (codedSet_subset hf hLset ncBA)
  rw [hLset]
  exact lower_inclusion hf (fun j => N (ψ j)) (fun j => K (ψ j)) (fun j => g (ψ j)) hRA hFB
    hLset ncAA ncBA

/-- Sequential form of Lemma 4.9 for compacts that include the fallback point. -/
private theorem tendsto_fact_of_tendsto_dotted {f : C(unitInterval, ℝ)}
    (hf : CodingConditions f) (N K : ℕ → ℕ)
    (g : ∀ j, MinimalFactorization (finRotate (N j)))
    (h : Tendsto (fun j => dottedC (N j) (K j) (g j)) atTop (𝓝 (continuousCompacts f))) :
    Tendsto (fun j => factC (N j) (K j) (g j)) atTop (𝓝 (continuousCompacts f)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  exact exists_subseq_tendsto hf (fun j => N (ns j)) (fun j => K (ns j)) (fun j => g (ns j))
    (h.comp hns)

private theorem codedCompactsOfRelation_eq_sup
    (R : Set (unitInterval × unitInterval)) (hR : R.Finite) :
    codedCompactsOfRelation R =
      ({boundaryPoint 0} : NonemptyCompacts ClosedDisk) ⊔ finiteChordCompact R hR := by
  classical
  apply NonemptyCompacts.ext
  change closure (codedSet R) = _
  have hclosed : IsClosed (codedSet R) :=
    ((isCompact_chord 0 0).union
      (hR.isCompact_biUnion (fun p _ => isCompact_chord p.1 p.2))).isClosed
  rw [hclosed.closure_eq, NonemptyCompacts.coe_sup]
  have hzero : chord 0 0 = {boundaryPoint 0} := by
    ext x
    simp [chord, Subtype.ext_iff]
  change chord 0 0 ∪ paperChordUnion R = _
  rw [hzero]
  unfold finiteChordCompact
  split
  · rfl
  · have hEmpty : R = ∅ := Set.not_nonempty_iff_eq_empty.mp (by assumption)
    simp [hEmpty, paperChordUnion]

private theorem boundaryPoint_zero_mem_closure_diff (Z : C(unitInterval, ℝ)) :
    boundaryPoint 0 ∈ closure ((continuousCompacts Z : Set ClosedDisk) \ {boundaryPoint 0}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 2) (ε / (4 * Real.pi))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  let u : unitInterval := ⟨t, ht0.le, ht1.trans (by norm_num)⟩
  refine ⟨boundaryPoint u, ⟨boundaryPoint_mem_continuousCompacts Z u, ?_⟩, ?_⟩
  · intro hu
    have hu0 := ConditionedDissection.boundaryPoint_injOn_lt_one
      (show (u : ℝ) < 1 by linarith) (show ((0 : unitInterval) : ℝ) < 1 by norm_num) hu
    exact ht0.ne' (congrArg Subtype.val hu0)
  · rw [dist_comm]
    refine (AuxComplement.dist_boundaryPoint_le u 0).trans_lt ?_
    change 2 * Real.pi * |t - 0| < ε
    rw [sub_zero, abs_of_pos ht0]
    calc
      2 * Real.pi * t ≤ 2 * Real.pi * (ε / (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 2 := by
        field_simp
        norm_num
      _ < ε := by linarith

private theorem tendsto_of_tendsto_singleton_sup
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {p : X} {A : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hp : p ∈ closure ((L : Set X) \ {p}))
    (h : Tendsto (fun n => ({p} : NonemptyCompacts X) ⊔ A n) atTop (𝓝 L)) :
    Tendsto A atTop (𝓝 L) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨B, ψ, hψ, hB⟩ := SeqCompactSpace.tendsto_subseq (A ∘ ns)
  have hsup := NonemptyCompacts.lipschitz_sup.continuous.tendsto
    (({p} : NonemptyCompacts X), B)
  have heq : ({p} : NonemptyCompacts X) ⊔ B = L :=
    tendsto_nhds_unique (hsup.comp (tendsto_const_nhds.prodMk_nhds hB))
      ((h.comp hns).comp hψ.tendsto_atTop)
  have hset : {p} ∪ (B : Set X) = (L : Set X) := by
    rw [← heq, NonemptyCompacts.coe_sup]
    rfl
  have hsub : (L : Set X) \ {p} ⊆ B := by
    rw [← hset]
    exact fun _ hx => hx.1.resolve_left hx.2
  have hpB : p ∈ B := closure_minimal hsub B.isCompact.isClosed hp
  have hBL : B = L := by
    apply NonemptyCompacts.ext
    rw [← hset, union_eq_right.mpr (singleton_subset_iff.mpr hpB)]
  exact ⟨ψ, hBL ▸ hB⟩

/-- Lemma 4.9. Convergence of dotted prefix partitions to the continuous coding implies
convergence of the corresponding forests. -/
theorem lemma4_9 (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (f : (n : ℕ) → MinimalFactorization (finRotate n))
    (Z : C(unitInterval, ℝ)) (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZnonneg : ∀ t, 0 ≤ Z t) (hC1 : C1 Z)
    (hpart : Tendsto
      (fun n => partitionCompact (prefixPartition n (K n) (f n))) atTop
      (𝓝 (paperContinuousCompacts Z))) :
    Tendsto (fun n => forestCompact n (K n) (f n)) atTop (𝓝 (paperContinuousCompacts Z)) := by
  -- The sequential reduction works also for saturated and empty prefixes.
  have _ := hK
  change Tendsto _ atTop (𝓝 (continuousCompacts Z)) at hpart ⊢
  have hpoint : boundaryPoint 0 ∈ continuousCompacts Z := boundaryPoint_mem_continuousCompacts Z 0
  have hsup (n : ℕ) : dottedC n (K n) (f n) =
      ({boundaryPoint 0} : NonemptyCompacts ClosedDisk) ⊔
        partitionCompact (prefixPartition n (K n) (f n)) :=
    codedCompactsOfRelation_eq_sup _ _
  have hlim : ({boundaryPoint 0} : NonemptyCompacts ClosedDisk) ⊔
      continuousCompacts Z = continuousCompacts Z :=
    sup_eq_right.mpr (singleton_subset_iff.mpr hpoint)
  have hpart' : Tendsto (fun n => dottedC n (K n) (f n)) atTop (𝓝 (continuousCompacts Z)) := by
    rw [← hlim]
    exact ((NonemptyCompacts.lipschitz_sup.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds hpart)).congr (fun n => (hsup n).symm)
  have hforest := tendsto_fact_of_tendsto_dotted ⟨hZ0, hZ1, hZnonneg, hC1⟩
    (fun n => n) K f hpart'
  apply tendsto_of_tendsto_singleton_sup (boundaryPoint_zero_mem_closure_diff Z)
  refine hforest.congr fun n => ?_
  exact codedCompactsOfRelation_eq_sup _ _

end

end ContinuousCoding

end MinimalFactorizationsLongCycle.Proofs
