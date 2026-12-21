/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees

import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Laws on disjoint blocks of the grouped walk
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BGW.Multitype.TwoType
open scoped ENNReal

namespace MinimalFactorizationsLongCycle.Proofs.N7

private theorem paperPairSequenceLaw_iid (n k : ℕ) :
    ∃ Q : ProbabilityMeasure (ℕ × ℕ),
      (paperPairSequenceLaw n k : Measure (ℕ → ℕ × ℕ)) =
        Measure.infinitePi (fun _ : ℕ => (Q : Measure (ℕ × ℕ))) := by
  obtain ⟨P, hP⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi
    (fun _ => paperOffspring n k .even) (fun _ => paperOffspring n k .odd) n
  exact ⟨⟨P, inferInstance⟩, hP.2⟩

private theorem map_block {E : Type*} [MeasurableSpace E]
    (Q : ProbabilityMeasure E) (a m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => (Q : Measure E))).map
      (fun x (i : Fin m) => x (a + i.val)) = Measure.pi (fun _ : Fin m => (Q : Measure E)) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj
    (f := fun i : Fin m => a + i.val) (by
      intro i j h
      exact Fin.ext (Nat.add_left_cancel h)), Measure.infinitePi_eq_pi]

/-- Joint signed sums on disjoint blocks have the product of their endpoint laws. -/
theorem map_grouped_blocks (n k : ℕ) {l : ℕ} (a m : Fin l → ℕ)
    (hdisj : ∀ i j, i < j → a i + m i ≤ a j) :
    (paperPairSequenceLaw n k).map (fun x i =>
      paperWalkCode (m i) (fun j => x (a i + j))) =
      ProbabilityMeasure.pi (fun i => (paperPairSequenceLaw n k).map (paperWalkCode (m i))) := by
  obtain ⟨Q, hQ⟩ := paperPairSequenceLaw_iid n k
  let V (i : Fin l) (x : ℕ → ℕ × ℕ) (j : Fin (m i)) := x (a i + j.val)
  let F (i : Fin l) (z : Fin (m i) → ℕ × ℕ) : ℤ × ℤ :=
    (∑ j, (z j).1, ∑ j, (((z j).2 : ℤ) - 1))
  have hFV (i : Fin l) (x : ℕ → ℕ × ℕ) :
      F i (V i x) = paperWalkCode (m i) (fun j => x (a i + j)) := by
    simp only [F, V, paperWalkCode, rawEndpoint, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  have hFm (i : Fin l) : Measurable (F i) := by unfold F; fun_prop
  have hVm (i : Fin l) : Measurable (V i) := by unfold V; fun_prop
  let g (p : Σ i : Fin l, Fin (m i)) := a p.1 + p.2.val
  have hg : Function.Injective g := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain (hii | rfl | hii) := lt_trichotomy i i'
    · have hlt : g ⟨i, j⟩ < g ⟨i', j'⟩ :=
        (Nat.add_lt_add_left j.isLt _).trans_le ((hdisj i i' hii).trans (Nat.le_add_right _ _))
      exact (hlt.ne h).elim
    · have heq : j = j' := Fin.ext (Nat.add_left_cancel h)
      subst j'
      rfl
    · have hlt : g ⟨i', j'⟩ < g ⟨i, j⟩ :=
        (Nat.add_lt_add_left j'.isLt _).trans_le ((hdisj i' i hii).trans (Nat.le_add_right _ _))
      exact (hlt.ne h.symm).elim
  have hV : (paperPairSequenceLaw n k : Measure (ℕ → ℕ × ℕ)).map
      (fun x i => V i x) = Measure.pi (fun i => Measure.pi (fun _ : Fin (m i) =>
        (Q : Measure (ℕ × ℕ)))) := by
    let curry := MeasurableEquiv.piCurry (fun i : Fin l => fun _ : Fin (m i) => ℕ × ℕ)
    rw [hQ, show (fun x i => V i x) = curry ∘ (fun x p => x (g p)) from rfl,
      ← Measure.map_map curry.measurable (by fun_prop),
      Measure.map_infinitePi_infinitePi_of_inj hg]
    simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_piCurry
      (fun (i : Fin l) (_ : Fin (m i)) => (Q : Measure (ℕ × ℕ)))
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi, ← hFV]
  have hmap : Measurable (fun (z : ∀ i, Fin (m i) → ℕ × ℕ) i => F i (z i)) := by
    fun_prop (disch := exact hFm _)
  have hv : Measurable (fun x i => V i x) := Measurable.of_eval hVm
  rw [show (fun x i => F i (V i x)) =
      (fun z i => F i (z i)) ∘ (fun x i => V i x) from rfl,
    ← Measure.map_map hmap hv,
    hV, Measure.pi_map_pi (fun i => (hFm i).aemeasurable)]
  congr 1
  funext i
  rw [← map_block Q 0 (m i), Measure.map_map (hFm i) (by fun_prop), hQ]
  congr 1
  funext x
  simp only [Function.comp_apply, Nat.zero_add, F, paperWalkCode, rawEndpoint,
    ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]

end MinimalFactorizationsLongCycle.Proofs.N7
