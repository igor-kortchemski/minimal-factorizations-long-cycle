/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import MinimalFactorizationsLongCycle.StatementDefs.Trees
import BGW.Tree.Fringe

@[expose] public section

open BGW BGW.Multitype.TwoType
open scoped NNReal

namespace MinimalFactorizationsLongCycle.Proofs.N7

private theorem sum_modify_add {α : Type*} {L : List α} {i : ℕ} {a : α}
    (hi : L[i]? = some a) (f : α → α) (h : α → ℕ) {d e : ℕ}
    (hde : h (f a) + d = h a + e) :
    ((L.modify i f).map h).sum + d = (L.map h).sum + e := by
  induction L generalizing i with
  | nil => simp at hi
  | cons b L ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst b
          simp
          omega
      | succ i =>
          have he := ih (by simpa using hi)
          simpa [Nat.add_assoc] using
            congrArg (h b + ·) he

private theorem prod_modify_mul {α : Type*} {L : List α} {i : ℕ} {a : α}
    (hi : L[i]? = some a) (f : α → α) (h : α → ℝ≥0) {d e : ℝ≥0}
    (hde : h (f a) * d = h a * e) :
    ((L.modify i f).map h).prod * d = (L.map h).prod * e := by
  induction L generalizing i with
  | nil => simp at hi
  | cons b L ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst b
          simp
          rw [mul_right_comm, hde, mul_right_comm (h a)]
      | succ i =>
          have he := ih (by simpa using hi)
          simpa [mul_assoc] using
            congrArg (h b * ·) he

private def flipColor : VertexType → VertexType
  | .even => .odd
  | .odd => .even

private def colorAt (root : VertexType) (u : List ℕ) : VertexType :=
  if u.length % 2 = 0 then root else flipColor root

private theorem colorAt_cons (root : VertexType) (i : ℕ) (u : List ℕ) :
    colorAt root (i :: u) = colorAt (flipColor root) u := by
  unfold colorAt
  simp only [List.length_cons]
  by_cases hu : u.length % 2 = 0
  · have hv : (u.length + 1) % 2 ≠ 0 := by omega
    simp only [hv, hu, ite_false, ite_true]
  · have hv : (u.length + 1) % 2 = 0 := by omega
    simp only [hv, hu, ite_false, ite_true]
    cases root <;> rfl

private theorem count_node (root col : VertexType) (L : List PlaneTree) :
    count ⟨PlaneTree.node L, root⟩ col = (if root = col then 1 else 0) +
      (L.map fun t => count (⟨t, flipColor root⟩ : TwoTypeTree) col).sum := by
  cases root <;> cases col <;>
    simp [count, parityDegrees_node, flipColor, List.length_flatten, List.map_map,
      Function.comp_def, Nat.one_add]

private theorem weight_node (w : VertexType → ℕ → ℝ≥0) (root : VertexType)
    (L : List PlaneTree) :
    twoTypeWeight w ⟨PlaneTree.node L, root⟩ = w root L.length *
      (L.map fun t => twoTypeWeight w ⟨t, flipColor root⟩).prod := by
  cases root
  · exact parityWeights_even_node _ _ _
  · exact parityWeights_odd_node _ _ _

private theorem count_graft_add {t r : PlaneTree} {u : List ℕ} (h : t.fringe? u = some r)
    (s : PlaneTree) (root col : VertexType) :
    count ⟨t.graft u s, root⟩ col + count ⟨r, colorAt root u⟩ col =
      count ⟨t, root⟩ col + count ⟨s, colorAt root u⟩ col := by
  induction u generalizing t root with
  | nil =>
      have he : t = r := Option.some.inj h
      subst r
      simp [colorAt, add_comm]
  | cons i u ih =>
      cases t with
      | node L =>
        cases hi : L[i]? with
        | none => simp [hi] at h
        | some a =>
          have hf : a.fringe? u = some r := by simpa [hi] using h
          have he := sum_modify_add hi (fun a => a.graft u s)
            (fun t => count (⟨t, flipColor root⟩ : TwoTypeTree) col) (ih hf (flipColor root))
          simp only [PlaneTree.graft_cons, PlaneTree.children_node, colorAt_cons, count_node]
          omega

private theorem weight_graft_mul (w : VertexType → ℕ → ℝ≥0)
    {t r : PlaneTree} {u : List ℕ} (h : t.fringe? u = some r)
    (s : PlaneTree) (root : VertexType) :
    twoTypeWeight w ⟨t.graft u s, root⟩ * twoTypeWeight w ⟨r, colorAt root u⟩ =
      twoTypeWeight w ⟨t, root⟩ * twoTypeWeight w ⟨s, colorAt root u⟩ := by
  induction u generalizing t root with
  | nil =>
      have he : t = r := Option.some.inj h
      subst r
      simp [colorAt, mul_comm]
  | cons i u ih =>
      cases t with
      | node L =>
        cases hi : L[i]? with
        | none => simp [hi] at h
        | some a =>
          have hf : a.fringe? u = some r := by simpa [hi] using h
          have he := prod_modify_mul hi (fun a => a.graft u s)
            (fun t => twoTypeWeight w ⟨t, flipColor root⟩) (ih hf (flipColor root))
          simp only [PlaneTree.graft_cons, PlaneTree.children_node, colorAt_cons, weight_node,
            List.length_modify, mul_assoc]
          rw [he]

/-- Replacing a marked black leaf by a binary node separates its alternating
weight into the remainder and its two white-rooted subtrees. -/
theorem binary_graft_weight (w : VertexType → ℕ → ℝ≥0)
    {t : PlaneTree} {u : List ℕ} (ht : t.IsLeaf u) (hu : u.length % 2 = 0)
    (s₁ s₂ : PlaneTree) :
    w .even 0 * twoTypeWeight w ⟨t.graft u (.node [s₁, s₂]), .even⟩ =
      w .even 2 * twoTypeWeight w ⟨t, .even⟩ *
        twoTypeWeight w ⟨s₁, .odd⟩ * twoTypeWeight w ⟨s₂, .odd⟩ := by
  have hh := weight_graft_mul w ht (.node [s₁, s₂]) .even
  simp only [colorAt, hu, ite_true] at hh
  have hleaf : twoTypeWeight w ⟨PlaneTree.leaf, .even⟩ = w .even 0 := by
    change twoTypeWeight w ⟨PlaneTree.node [], .even⟩ = _
    simp [weight_node]
  rw [hleaf] at hh
  rw [mul_comm, hh, weight_node]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, flipColor]
  ac_rfl

/-- At the same graft the color counts are additive with the two
white-rooted subtrees. -/
theorem binary_graft_counts {t : PlaneTree} {u : List ℕ} (ht : t.IsLeaf u)
    (hu : u.length % 2 = 0) (s₁ s₂ : PlaneTree) (r : VertexType) :
    count ⟨t.graft u (.node [s₁, s₂]), .even⟩ r =
      count ⟨t, .even⟩ r + count ⟨s₁, .odd⟩ r + count ⟨s₂, .odd⟩ r := by
  have hh := count_graft_add ht (.node [s₁, s₂]) .even r
  simp only [colorAt, hu, ite_true] at hh
  change _ + count ⟨PlaneTree.node [], .even⟩ r = _ at hh
  simp only [count_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    flipColor] at hh
  omega

end MinimalFactorizationsLongCycle.Proofs.N7
