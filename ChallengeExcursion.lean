module

public import Mathlib

/-!
# Theorem 3.6 of *The geometry of random minimal factorizations of a long cycle*

This file restates, importing only Mathlib, a result of the Lean formalization of V. Féray and
I. Kortchemski, *The geometry of random minimal factorizations of a long cycle via biconditioned
bitype random trees* (Ann. H. Lebesgue, 2018) and of its corrigendum, together with every
definition it reaches, from the formalization and from the library random-trees-lean (namespace
`BGW`). It is the second entry of the formalization: the first one compares Theorem 1.3 and
Corollary 4.14; this one compares Theorem 3.6, the scaling limit of the conditioned tree paths.
A checker compares this text mechanically with the formalization, and readers can read it as the
statement of what is proved.

Theorem 3.6. Let `𝒯_n` be the random alternating two-type tree with a black root, `n - K_n`
black and `K_n + 1` white vertices, with probability proportional to the product of the offspring
weights `μ•_n(k_v)` over its black vertices `v` and `μ°_n(k_v)` over its white vertices (`k_v` is
the number of children of `v`), and let `𝒯̃_n` be defined in the same way, except that the root,
with `k` children, has weight `μ•_n(k - 1)`. List the black vertices in depth-first order, and let
`B̄_i` be the sum, over the first `i` of them, of their numbers of grandchildren minus one. Then,
for both trees, the path `t ↦ c B̄_{⌊(n - K_n) t⌋} / n` on `[0,1]`, padded by zero, converges in
law to the padded excursion `X^exc` of the inverse-Gaussian Lévy process of parameter `c`.

Conventions.
* Paths live in the Skorokhod space `D` of càdlàg functions on `[0,T]`, with the J1 metric, and
  laws on `D` are Borel probability measures; convergence in law refers to the J1 topology.
* A path `f` on `[0,1]` is padded by zero to the time interval `[-1,1]`, which is translated to
  `[0,2]`: the padded path is `0` on `[0,1)` and `f(t - 1)` at `t ∈ [1,2]`.
* The sequence `K_n` satisfies `1 ≤ K_n ≤ n - 1` for `n ≥ 2`, and `K_n/√n → c` with `0 < c < ∞`.
* Black vertices are the vertices at even depth (type `.even`), white vertices those at odd depth
  (type `.odd`). Vertex addresses are lists of child indices starting at `0`; the root is `[]`.
* The inverse-Gaussian Lévy process of parameter `c > 0` has `E exp(-λX_t) = exp(-tΦ(λ))` with
  `Φ(λ) = -(c²(1 - √(1 + 2λ/c)) + λc)`; its bridge is defined by its absolutely continuous
  restrictions to `[0,u]`, `u < 1`, and the excursion `X^exc` is the Vervaat transform of the
  bridge, rotated at the last time of minimum. The limit is stated for every bridge law;
  `exists_unique_igBridgeLaw` says that there is exactly one. In Mathlib, the image
  `Measure.map f μ` of a nonzero measure by a map `f` that is not almost everywhere measurable is a
  Dirac mass at an arbitrary point; `aemeasurable_paperVervaat` and `measurable_zeroPad` show that
  the law of `X^exc` and the padded laws are genuine images.
* Outside the range of parameters where an object makes sense, its definition gives a default
  value, such as the tree reduced to its root. The hypotheses of the theorem exclude these cases.

Holes. A `sorry` stands for a proof that is omitted in this statement-only file. It occurs for
* the theorem and its companions `exists_unique_igLevyLaw`, `exists_unique_igBridgeLaw`,
  `aemeasurable_paperVervaat`, `measurable_zeroPad`;
* well-definedness facts used inside definitions or statements: the construction holes
  `..._proof_N`, the named lemmas `isCadlag_zeroPadFun` (the padded path is càdlàg),
  `borelCountNormalizer_pos` and `rootCountNormalizer_pos` (the normalizing constants of the laws
  of `𝒯_n` and `𝒯̃_n` are positive), and the Borel instance `instBorelSpace`;
* the existence theorem from which a definition chooses its value: `finite_size_eq`, the
  finiteness of the set of plane trees with `n` vertices, from which their enumeration is chosen;
* one definition, the metric structure `BGW.Skorokhod.instMetricSpace` on `D` (its axioms), and the
  theorem `dist_eq_j1Dist`, which pins its distance to the J1 distance. This determines the hole:
  by Mathlib's `MetricSpace.ext`, two metric structures with the same distance are equal, so the
  whole metric structure, the J1 topology and the compared Borel σ-algebra are fixed.

Spelling. Explicit instance arguments, local or erased instances, local notations (`≤ᵣ`,
`twoReal[...]`, `infR`, `valIcc`), the option `bootstrap.genMatcherCode`, the attribute
`@[no_expose]` and the written-out case analysis `parameter.match_1` only fix which of several
equal instance paths, which auxiliary name, or which recorded definitional height is used; they
change no value.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal Topology Classical

-- Local spellings of order and numerals on `ℝ` through explicit instance paths.
-- They are only spellings: they change no value.
local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))
local notation "infR" => @Lattice.toSemilatticeInf ℝ (@DistribLattice.toLattice ℝ (@instDistribLatticeOfLinearOrder ℝ Real.linearOrder))
-- As in the first entry, the library's definitions below are elaborated without the instance
-- `CommCStarAlgebra.toNormedCommRing`, which the library's modules do not import, and suprema of
-- σ-algebras are taken through the conditionally complete structure. Only spellings.
attribute [-instance] CommCStarAlgebra.toNormedCommRing
attribute [-instance] CompletePartialOrder.toSupSet
namespace BGW.Skorokhod
end BGW.Skorokhod
open BGW BGW.Skorokhod

/-! ## Skorokhod space -/

namespace BGW.Skorokhod
/-- The space `D([0,T], E)` of càdlàg functions. -/
structure D (T : ℝ) (E : Type*) [TopologicalSpace E] where
    toFun : Set.Icc (0 : ℝ) T → E
    isCadlag' : IsCadlag toFun
theorem instFunLikeDElemRealIccOfNat._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E]
    (f g : D T E), f.toFun = g.toFun → f = g := by sorry
variable {T : ℝ} {E : Type*}
instance instFunLikeDElemRealIccOfNat [TopologicalSpace E] : FunLike (D T E) (Set.Icc (0 : ℝ) T) E where
  coe := D.toFun
  coe_injective f g h := BGW.Skorokhod.instFunLikeDElemRealIccOfNat._proof_1 f g h
end BGW.Skorokhod
/-- The time changes: increasing bijections of `[0,T]`. -/
abbrev BGW.Skorokhod.TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T
/-- The J1 distance: the infimum, over the time changes `σ`, of the larger of `sup |σ(t) - t|` and
`sup d(f(t), g(σ(t)))`. -/
noncomputable def BGW.Skorokhod.j1Dist.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : PseudoMetricSpace E] (f : D T E) (g : D T E) : ℝ :=
  ⨅ σ : TimeChange T, max (⨆ t : Icc (0 : ℝ) T, |(σ t : ℝ) - (t : ℝ)|) (⨆ t : Icc (0 : ℝ) T, dist (f t) (g (σ t)))
/-- The metric space `D([0,T], E)`: a definition hole, pinned to the J1 distance by `dist_eq_j1Dist`. -/
noncomputable def BGW.Skorokhod.instMetricSpace.{u_1} : {T : ℝ} → {E : Type u_1} → [inst : MetricSpace E] → MetricSpace (D T E) :=
  fun {T} {E} [inst : MetricSpace E] => { dist := j1Dist, dist_self := by sorry, dist_comm := by sorry, dist_triangle := by sorry, eq_of_dist_eq_zero := by sorry }
attribute [instance, instance_reducible] BGW.Skorokhod.instMetricSpace
theorem BGW.Skorokhod.dist_eq_j1Dist {T : ℝ} {E : Type*} [MetricSpace E] (f g : D T E) : dist f g = j1Dist f g := by sorry -- Pins the metric of `instMetricSpace`, a definition hole, to the J1 distance.
/-- The Borel σ-algebra of the J1 topology. -/
noncomputable def BGW.Skorokhod.instMeasurableSpace.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : MetricSpace E] : MeasurableSpace (D T E) :=
  borel (D T E)
attribute [instance, instance_reducible] BGW.Skorokhod.instMeasurableSpace
/-- The σ-algebra of `D` is the Borel σ-algebra of the J1 topology. -/
theorem BGW.Skorokhod.instBorelSpace.{u_1} {T : ℝ} {E : Type u_1} [MetricSpace E] : BorelSpace (D T E) := by sorry
attribute [instance] BGW.Skorokhod.instBorelSpace
/-- The càdlàg functions on `[0,∞)`. -/
noncomputable def BGW.Skorokhod.DLoc : Type := { f : ℝ≥0 → ℝ // IsCadlag f }
attribute [reducible] BGW.Skorokhod.DLoc
noncomputable def BGW.Skorokhod.DLoc.eval (t : ℝ≥0) (f : DLoc) : ℝ := (↑f : ℝ≥0 → ℝ) t
/-- The σ-algebra generated by the evaluations `f ↦ f(t)`. -/
noncomputable def BGW.Skorokhod.DLoc.instMeasurableSpace : MeasurableSpace DLoc :=
  ⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance
attribute [instance, instance_reducible] BGW.Skorokhod.DLoc.instMeasurableSpace
theorem BGW.Skorokhod.restrict._proof_2 : ∀ {T a : ℝ}, a ≤ T → ∀ (t : (↑(Icc (0 : ℝ) a) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T := by sorry
theorem BGW.Skorokhod.restrict._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
    (f : (↑(Icc (0 : ℝ) T) : Type) → E)
      (⟨(↑t : ℝ), (⟨t.property.left, LE.le.trans t.property.right haT⟩ : (0 : ℝ) ≤ᵣ (↑t : ℝ) ∧ (↑t : ℝ) ≤ᵣ T)⟩ :
        { x : ℝ // x ∈ Icc (0 : ℝ) T }) := by sorry
/-- The restriction to `[0,a]` of a path on `[0,T]`. -/
noncomputable def BGW.Skorokhod.restrict.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] {a : ℝ} (haT : a ≤ T) (f : D T E) : D a E :=
  {
    toFun := fun (t : (↑(Icc (0 : ℝ) a) : Type)) =>
      (f : (↑(Icc (0 : ℝ) T) : Type) → E) (⟨(↑t : ℝ), restrict._proof_2 haT t⟩ : { x : ℝ // x ∈ Icc (0 : ℝ) T }),
    isCadlag' := restrict._proof_1 haT f : D a E }
theorem BGW.Skorokhod.DLoc.restrict._proof_2 : ∀ (T : ℝ≥0) (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)), (0 : ℝ) ≤ᵣ (↑t : ℝ) := by sorry
theorem BGW.Skorokhod.DLoc.restrict._proof_1 : ∀ (T : ℝ≥0) (f : DLoc),
  IsCadlag fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
    (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), t.property.left⟩ : { r : ℝ // (0 : ℝ) ≤ r }) := by sorry
/-- The restriction to `[0,T]` of a path on `[0,∞)`. -/
noncomputable def BGW.Skorokhod.DLoc.restrict (T : ℝ≥0) (f : DLoc) : D (↑T : ℝ) ℝ :=
  {
    toFun := fun (t : (↑(Icc (0 : ℝ) (↑T : ℝ)) : Type)) =>
      (↑f : ℝ≥0 → ℝ) (⟨(↑t : ℝ), DLoc.restrict._proof_2 T t⟩ : { r : ℝ // (0 : ℝ) ≤ r }),
    isCadlag' := DLoc.restrict._proof_1 T f : D (↑T : ℝ) ℝ }
theorem BGW.Skorokhod.stepPath._proof_1 : ∀ (x : List ℤ) (B : ℝ),
    IsCadlag fun t : Set.Icc (0 : ℝ) 1 => ((x.take ⌊(x.length : ℝ) * t⌋₊).sum : ℝ) / B := by sorry
/-- The step path `t ↦ (x_1 + ⋯ + x_{⌊kt⌋}) / B` on `[0,1]` of a word `x = x_1 ⋯ x_k` of integers;
its value at `1` is `(x_1 + ⋯ + x_k) / B`. -/
noncomputable def BGW.Skorokhod.stepPath (x : List ℤ) (B : ℝ) : D 1 ℝ where
  toFun t := ((x.take ⌊(x.length : ℝ) * t⌋₊).sum : ℝ) / B
  isCadlag' := BGW.Skorokhod.stepPath._proof_1 x B

/-! ## Zero padding to the translated time interval `[0,2]` -/

namespace BGW.Multitype.TwoType
theorem zeroPadTime._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem zeroPadTime._proof_2 : @LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ
    (@SemilatticeInf.toPartialOrder ℝ infR))) 0 1 := by sorry
/-- The source time `t - 1` of a translated time `t ∈ [0,2]`, projected onto `[0,1]`. -/
noncomputable def zeroPadTime : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 1 :=
  fun t : Set.Icc (0 : ℝ) twoReal[zeroPadTime._proof_1] =>
    Set.projIcc 0 1 zeroPadTime._proof_2 ((t : ℝ) - 1)
/-- The path `f` padded by zero: `0` at the times `t < 1`, and `f(t - 1)` at the times `t ≥ 1`. -/
noncomputable def zeroPadFun : D 1 ℝ → Set.Icc (0 : ℝ) 2 → ℝ :=
  fun (f : D 1 ℝ) (t : Set.Icc (0 : ℝ) twoReal[zeroPadTime._proof_1]) =>
    if (t : ℝ) < 1 then 0 else f (zeroPadTime t)
/-- The padded path is càdlàg. -/
theorem isCadlag_zeroPadFun (f : D 1 ℝ) : IsCadlag (zeroPadFun f) := by sorry
-- As in the library, the body of `zeroPad` is not exposed to the definitions that use it. This
-- only fixes the definitional height that Lean records for them; it changes no value.
/-- The path `f` on `[0,1]` padded by zero, as a path on `[0,2]`. -/
@[no_expose] noncomputable def zeroPad : D 1 ℝ → D 2 ℝ :=
  fun f : D 1 ℝ => @D.mk twoReal[zeroPadTime._proof_1] ℝ _ (zeroPadFun f) (isCadlag_zeroPadFun f)
/-- Zero padding is measurable for the Borel σ-algebras of the J1 topologies. -/
theorem measurable_zeroPad : Measurable zeroPad := by sorry
end BGW.Multitype.TwoType

/-! ## The inverse-Gaussian Lévy process, its bridge and its excursion -/

namespace MinimalFactorizationsLongCycle
-- In this namespace, the instance erased at the top is restored, as in the formalization's own
-- modules, which import it. Only a spelling.
attribute [local instance] CommCStarAlgebra.toNormedCommRing
-- Membership in `[0,1]` written with `Set.Icc` rather than with its name `unitInterval`. Only a
-- spelling.
local notation "valIcc" => @Subtype.val ℝ (fun x => x ∈ Set.Icc (0 : ℝ) 1)
theorem igDensity._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The density at `x` of `X_t`, shifted by its drift: `q_t(x + ct)` for the density `q_t` of
Section 3.1, and `0` outside the support. -/
noncomputable def igDensity (c t x : ℝ) : ℝ :=
  if 0 < x + c * t then
    Real.sqrt (c ^ 3 * t ^ 2 / (twoReal[igDensity._proof_1] * Real.pi * (x + c * t) ^ 3)) *
      Real.exp (-(c * x ^ 2 / (twoReal[igDensity._proof_1] * (x + c * t))))
  else 0
/-- The Laplace exponent `Φ(λ) = -(c²(1 - √(1 + 2λ/c)) + λc)`, with `E exp(-λX_t) = exp(-tΦ(λ))`. -/
noncomputable def igLaplaceExponent (c l : ℝ) : ℝ :=
  -(c ^ 2 * (1 - Real.sqrt (1 + twoReal[igDensity._proof_1] * l / c)) + l * c)
/-- `μ` is the law on `D([0,∞))` of the Lévy process of Section 3.1 with Laplace exponent
`igLaplaceExponent c`: it starts from `0` and has independent and stationary increments. -/
def IsIGLevyLaw (c : ℝ) (μ : ProbabilityMeasure DLoc) : Prop :=
  0 < c ∧
  μ.toMeasure.map (DLoc.eval 0) = Measure.dirac 0 ∧
  HasIndepIncrements (fun t (f : DLoc) => DLoc.eval t f) μ.toMeasure ∧
  (∀ s t : ℝ≥0, s ≤ t →
    μ.toMeasure.map (fun f => DLoc.eval t f - DLoc.eval s f) =
      μ.toMeasure.map (DLoc.eval (t - s))) ∧
  ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
    (∫ f, Real.exp (-l * DLoc.eval t f) ∂μ.toMeasure) =
      Real.exp (-(t : ℝ) * igLaplaceExponent c l)
theorem IsIGBridgeLaw._proof_1 : OuterMeasureClass (Measure (D 1 ℝ)) (D 1 ℝ) := by sorry
theorem IsIGBridgeLaw._proof_2 : ∀ u < (1 : ℝ), u ≤ᵣ 1 := by sorry
theorem IsIGBridgeLaw._proof_3 : ∀ (u : ℝ), 0 < u → 0 ≤ᵣ u := by sorry
attribute [local instance high] IsIGBridgeLaw._proof_1 in
/-- `ν` is the law on `D([0,1])` of the bridge of the Lévy process of `IsIGLevyLaw c` from `0` to
`0`: `f(0) = f(1-) = f(1) = 0` almost surely, and for `0 < u < 1` the restriction to `[0,u]` has
the law of the process on `[0,u]` with density `igDensity c (1-u) (-X_u) / igDensity c 1 0`. -/
def IsIGBridgeLaw (c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) : Prop :=
  0 < c ∧
  (∀ᵐ f : D 1 ℝ ∂ν.toMeasure, f 0 = 0 ∧ Function.leftLim f 1 = 0 ∧ f 1 = 0) ∧
  ∀ (μ : ProbabilityMeasure DLoc), IsIGLevyLaw c μ →
    ∀ (u : ℝ) (hu : 0 < u) (hu1 : u < 1) (F : D u ℝ → ℝ),
      Continuous F → (∃ C : ℝ, ∀ g, |F g| ≤ C) →
      (∫ f, F (restrict (IsIGBridgeLaw._proof_2 u hu1) f) ∂ν.toMeasure) =
        ∫ f, F (DLoc.restrict ⟨u, IsIGBridgeLaw._proof_3 u hu⟩ f) *
          igDensity c (1 - u) (-DLoc.eval ⟨u, IsIGBridgeLaw._proof_3 u hu⟩ f) / igDensity c 1 0 ∂μ.toMeasure
theorem paperVervaatTime._proof_1 : @LE.le ℝ (@Preorder.toLE ℝ (@PartialOrder.toPreorder ℝ
    (@SemilatticeInf.toPartialOrder ℝ infR))) 0 1 := by sorry
/-- The last time at which `f` or its left limit attains the infimum of `f`. -/
noncomputable def paperVervaatTime (f : D 1 ℝ) : unitInterval :=
  projIcc 0 1 paperVervaatTime._proof_1 (sSup {t : ℝ | ∃ h : t ∈ Icc (0 : ℝ) 1,
    min (Function.leftLim f ⟨t, h⟩) (f ⟨t, h⟩) = ⨅ s, f s})
theorem paperVervaatRotation._proof_1 : (0 : ℝ) ≤ᵣ 1 ∧ (1 : ℝ) ≤ᵣ 1 := by sorry
theorem paperVervaatRotation._proof_2 : (0 : ℝ) ≤ᵣ 0 ∧ (0 : ℝ) ≤ᵣ 1 := by sorry
theorem paperVervaatRotation._proof_3 : ∀ (f : D 1 ℝ), IsCadlag fun (t : ↑(Set.Icc (0 : ℝ) 1)) =>
    if valIcc (paperVervaatTime f) + valIcc t ≤ (1 : ℝ) then
      f (projIcc 0 1 paperVervaatTime._proof_1 (valIcc (paperVervaatTime f) + valIcc t)) - ⨅ s, f s
    else
      f (projIcc 0 1 paperVervaatTime._proof_1 (valIcc (paperVervaatTime f) + valIcc t - 1)) +
        f ⟨1, paperVervaatRotation._proof_1⟩ - (⨅ s, f s) - f ⟨0, paperVervaatRotation._proof_2⟩ := by sorry
/-- The path `f` seen from the time `g = paperVervaatTime f`: `t ↦ f(g + t) - inf f` for
`g + t ≤ 1`, and `t ↦ f(g + t - 1) + f(1) - inf f - f(0)` otherwise. -/
noncomputable def paperVervaatRotation (f : D 1 ℝ) : D 1 ℝ where
  toFun t :=
    let g : ℝ := paperVervaatTime f
    let m : ℝ := ⨅ s, f s
    if g + t ≤ 1 then f (projIcc 0 1 paperVervaatTime._proof_1 (g + t)) - m
    else f (projIcc 0 1 paperVervaatTime._proof_1 (g + t - 1)) + f 1 - m - f 0
  isCadlag' := paperVervaatRotation._proof_3 f
theorem paperVervaat._proof_1 : ∀ (f : D 1 ℝ), @IsCadlag (Set.Icc (0 : ℝ) 1) ℝ _ _ _
    (@Function.update unitInterval (fun _ => ℝ) _
      (⇑(paperVervaatRotation f)) 1 (Function.leftLim (⇑(paperVervaatRotation f)) 1)) := by sorry
/-- The Vervaat transform of Section 3.1: for a path with `f(0) = f(1-) = f(1)`, the rotation
`paperVervaatRotation f`, with value at `1` its left limit at `1`; the identity on other paths. -/
noncomputable def paperVervaat (f : D 1 ℝ) : D 1 ℝ :=
  if hf : f 0 = Function.leftLim f 1 ∧ Function.leftLim f 1 = f 1 then
    let r := paperVervaatRotation f
    let g : unitInterval → ℝ := Function.update r 1 (Function.leftLim r 1)
    ⟨g, paperVervaat._proof_1 f⟩
  else f
/-- The law of the excursion `X^exc`: the image of the bridge law `ν` by the Vervaat transform. -/
noncomputable def igExcursionLaw (_c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ) :=
  ν.toMeasure.map paperVervaat
/-- The zero padding of Theorem 3.6: the path `f` on `[0,1]`, seen at the source times `[-1,1]`
and padded by zero on `[-1,0)`, as a path on the translated time interval `[0,2]`. -/
noncomputable def paperZeroPad (f : D 1 ℝ) : D 2 ℝ :=
  BGW.Multitype.TwoType.zeroPad f
/-- The law of the padded excursion: the image of the law of `X^exc` by `paperZeroPad`. -/
noncomputable def igPaddedExcursionLaw (c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) : Measure (D 2 ℝ) :=
  @Measure.map (D 1 ℝ) (D twoReal[igDensity._proof_1] ℝ) _ _ paperZeroPad (igExcursionLaw c ν)

/-! ## Companions: existence of the laws, measurability of the Vervaat transform -/

/-- For every `c > 0`, there is exactly one law `μ` on `D([0,∞))` with `IsIGLevyLaw c μ`. -/
theorem exists_unique_igLevyLaw (c : ℝ) (hc : 0 < c) :
    ∃! μ : ProbabilityMeasure DLoc, IsIGLevyLaw c μ := by sorry
/-- For every `c > 0`, there is exactly one law `ν` on `D([0,1])` with `IsIGBridgeLaw c ν`. -/
theorem exists_unique_igBridgeLaw (c : ℝ) (hc : 0 < c) :
    ∃! ν : ProbabilityMeasure (D 1 ℝ), IsIGBridgeLaw c ν := by sorry
/-- The Vervaat transform is almost everywhere measurable under the bridge law, so that
`igExcursionLaw c ν` is the genuine law of `X^exc`. -/
theorem aemeasurable_paperVervaat {c : ℝ} (hc : 0 < c) {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    AEMeasurable paperVervaat (ν : Measure (D 1 ℝ)) := by sorry
end MinimalFactorizationsLongCycle

/-! ## Plane trees -/

namespace BGW
/-- The finite rooted plane trees: a vertex with `n` children orders them by `Fin n`. -/
def PlaneTree : Type := WType (fun n : ℕ => Fin n)
namespace PlaneTree
/-- A plane tree is the list, in order, of the subtrees attached to its root. -/
def equivChildren : PlaneTree ≃ List PlaneTree :=
  (WType.equivSigma (fun n : ℕ => Fin n)).trans List.equivSigmaTuple.symm
/-- The tree whose root carries the subtrees `ts`, in this order. -/
def node (ts : List PlaneTree) : PlaneTree := equivChildren.symm ts
/-- The subtrees attached to the root, in order. -/
def children (t : PlaneTree) : List PlaneTree := equivChildren t
/-- Bottom-up recursion: `fold g` applies `g` to the list of its values at the children of the root. -/
def fold {β : Type*} (g : List β → β) : PlaneTree → β :=
  WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)
/-- The tree reduced to its root. -/
def leaf : PlaneTree := node []
/-- The number of children of the root. -/
def rootDegree (t : PlaneTree) : ℕ := t.children.length
-- The zero of `ℕ` in the sum is taken through `AddMonoid ℕ`, as in the library. Only a spelling.
/-- The number of vertices, root included. -/
def size : PlaneTree → ℕ := fold fun ns => 1 + @List.sum ℕ instAddNat
  (@AddZero.toZero ℕ (@AddZeroClass.toAddZero ℕ (@AddMonoid.toAddZeroClass ℕ Nat.instAddMonoid))) ns
/-- The subtree of the descendants of the vertex with address `u`, or `none` if there is no such
vertex. The address of a vertex lists the indices, from `0`, of the children followed from the root. -/
def fringe? : PlaneTree → List ℕ → Option PlaneTree
  | t, [] => some t
  | t, i :: u => t.children[i]?.bind (fun s => s.fringe? u)
/-- The addresses of the vertices, in depth-first order, root first. -/
def vertices : PlaneTree → List (List ℕ) :=
  fold fun vs => [] :: (vs.mapIdx (fun i v => v.map (fun u => i :: u))).flatten
/-- There are finitely many plane trees with `n` vertices. -/
theorem finite_size_eq (n : ℕ) : {t : PlaneTree | t.size = n}.Finite := by sorry
/-- An enumeration of the plane trees with `m` vertices, chosen from `finite_size_eq`. -/
noncomputable instance fintypeSizeEq (m : ℕ) : Fintype {t : PlaneTree // t.size = m} :=
  (finite_size_eq m).fintype
end PlaneTree
end BGW

/-! ## Alternating two-type trees and their conditioned laws -/

namespace BGW.Multitype.TwoType
/-- The two vertex types: black (`even`) and white (`odd`). -/
inductive VertexType where
  | even
  | odd
  deriving DecidableEq
/-- A plane tree with the type of its root; the types alternate along the generations. -/
structure TwoTypeTree where
  /-- The underlying plane tree. -/
  tree : BGW.PlaneTree
  /-- The type of the root. -/
  rootType : VertexType
/-- The number of vertices. -/
def size (t : TwoTypeTree) : ℕ := t.tree.size
/-- The two-type trees with root type `root` and `n` vertices. -/
abbrev SizeCell (root : VertexType) (n : ℕ) :=
  {t : TwoTypeTree // t.rootType = root ∧ size t = n}
theorem fintypeSizeCell._proof_1 : ∀ (root : VertexType) (n : ℕ) (t : SizeCell root n), size t.1 = n := by sorry
theorem fintypeSizeCell._proof_2 : ∀ (root : VertexType) (n : ℕ) ⦃s t : SizeCell root n⦄,
    (⟨s.1.tree, fintypeSizeCell._proof_1 root n s⟩ : {t : BGW.PlaneTree // t.size = n}) =
      ⟨t.1.tree, fintypeSizeCell._proof_1 root n t⟩ → s = t := by sorry
/-- There are finitely many of them, through their underlying plane trees. -/
noncomputable instance fintypeSizeCell (root : VertexType) (n : ℕ) : Fintype (SizeCell root n) :=
  Fintype.ofInjective (fun t : SizeCell root n =>
    (⟨t.1.tree, fintypeSizeCell._proof_1 root n t⟩ : {t : BGW.PlaneTree // t.size = n}))
    (fintypeSizeCell._proof_2 root n)
/-- The pair of weights `(∏ w₀(k_v) ∏ w₁(k_v), ∏ w₁(k_v) ∏ w₀(k_v))` of a plane tree, where `k_v`
is the number of children of `v`, and in each coordinate the first product is over the vertices at
even depth and the second over the vertices at odd depth. -/
def parityWeights (w₀ w₁ : ℕ → ℝ≥0) : BGW.PlaneTree → ℝ≥0 × ℝ≥0 :=
  BGW.PlaneTree.fold fun rs =>
    (w₀ rs.length * (rs.map Prod.snd).prod,
      w₁ rs.length * (rs.map Prod.fst).prod)
/-- The weight `∏_v w(type(v), k_v)` of a two-type tree, where `k_v` is the number of children of
`v` and the types alternate from the root type. -/
def twoTypeWeight (w : VertexType → ℕ → ℝ≥0) (t : TwoTypeTree) : ℝ≥0 :=
  match t.rootType with
  | .even => (parityWeights (w .even) (w .odd) t.tree).1
  | .odd => (parityWeights (w .even) (w .odd) t.tree).2
/-- The numbers of children of the vertices at even depth (root first) and at odd depth, each in
depth-first order. -/
def parityDegrees : BGW.PlaneTree → List ℕ × List ℕ :=
  BGW.PlaneTree.fold fun rs =>
    (rs.length :: (rs.map Prod.snd).flatten, (rs.map Prod.fst).flatten)
/-- The number of vertices of type `c`. -/
def count (t : TwoTypeTree) (c : VertexType) : ℕ :=
  match t.rootType, c with
  | .even, .even => (parityDegrees t.tree).1.length
  | .even, .odd => (parityDegrees t.tree).2.length
  | .odd, .even => (parityDegrees t.tree).2.length
  | .odd, .odd => (parityDegrees t.tree).1.length
/-- The two-type trees with root type `root`, `a` vertices of type `even` and `b` of type `odd`. -/
abbrev CountCell (root : VertexType) (a b : ℕ) :=
  {t : TwoTypeTree // t.rootType = root ∧ count t .even = a ∧ count t .odd = b}
theorem fintypeCountCell._proof_1 : ∀ (root : VertexType) (a b : ℕ) (t : CountCell root a b),
    t.1.rootType = root ∧ size t.1 = a + b := by sorry
theorem fintypeCountCell._proof_2 : ∀ (root : VertexType) (a b : ℕ) ⦃s t : CountCell root a b⦄,
    (⟨s.1, fintypeCountCell._proof_1 root a b s⟩ : {t : TwoTypeTree // t.rootType = root ∧ size t = a + b}) =
      ⟨t.1, fintypeCountCell._proof_1 root a b t⟩ →
      @Eq {x : TwoTypeTree // x.rootType = root ∧ count x .even = a ∧ count x .odd = b} s t := by sorry
/-- There are finitely many of them, through their embedding into the trees with `a + b` vertices. -/
noncomputable instance fintypeCountCell (root : VertexType) (a b : ℕ) : Fintype (CountCell root a b) :=
  Fintype.ofInjective (fun t : CountCell root a b =>
    (⟨t.1, fintypeCountCell._proof_1 root a b t⟩ : SizeCell root (a + b)))
    (fintypeCountCell._proof_2 root a b)
-- Gives `rootTwoTypeWeight` its own auxiliary matcher, as in the library, instead of the one of
-- `twoTypeWeight`. It only aligns an auxiliary name.
set_option bootstrap.genMatcherCode false in
/-- The weight of a two-type tree where the root, of type `r` with `k` children, has weight
`rootW r k`, and every other vertex `v` has weight `w(type(v), k_v)`. -/
def rootTwoTypeWeight (rootW w : VertexType → ℕ → ℝ≥0) (t : TwoTypeTree) : ℝ≥0 :=
  rootW t.rootType t.tree.rootDegree *
    match t.rootType with
    | .even =>
        ((parityDegrees t.tree).1.tail.map (w .even)).prod *
          ((parityDegrees t.tree).2.map (w .odd)).prod
    | .odd =>
        ((parityDegrees t.tree).1.tail.map (w .odd)).prod *
          ((parityDegrees t.tree).2.map (w .even)).prod
/-- The total weight of the trees of `CountCell root a b`. -/
noncomputable def countNormalizer (w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) : ℝ≥0 :=
  ∑ t : CountCell root a b, twoTypeWeight w t
/-- The total root-biased weight of the trees of `CountCell root a b`. -/
noncomputable def rootCountNormalizer (rootW w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) : ℝ≥0 :=
  ∑ t : CountCell root a b, rootTwoTypeWeight rootW w t
end BGW.Multitype.TwoType

namespace BGW.Probability
theorem weightedFinitePMF._proof_1.{u_1} : ∀ {X : Type u_1} [inst : Fintype X] (W : X → ℝ≥0∞), ∑ x : X, W x ≠ 0 → tsum W ≠ 0 := by sorry
theorem weightedFinitePMF._proof_2.{u_1} : ∀ {X : Type u_1} [inst : Fintype X] (W : X → ℝ≥0∞), ∑ x : X, W x ≠ ⊤ → tsum W ≠ ⊤ := by sorry
/-- The law `x ↦ W x / ∑ y, W y` on a finite type. -/
noncomputable def weightedFinitePMF.{u_1} {X : Type u_1} [Fintype X] (W : X → ℝ≥0∞) (h0 : ∑ x, W x ≠ 0)
    (htop : ∑ x, W x ≠ ∞) : PMF X :=
  PMF.normalize W (weightedFinitePMF._proof_1 W h0) (weightedFinitePMF._proof_2 W htop)
theorem weightedFinitePMFNNReal._proof_1.{u_1} : ∀ {X : Type u_1} [inst : Fintype X] (W : X → ℝ≥0),
    0 < ∑ x : X, W x → ∑ x : X, (W x : ℝ≥0∞) ≠ 0 := by sorry
theorem weightedFinitePMFNNReal._proof_2.{u_1} : ∀ {X : Type u_1} [inst : Fintype X] (W : X → ℝ≥0),
    ∑ x : X, (W x : ℝ≥0∞) ≠ ⊤ := by sorry
/-- The law `x ↦ W x / ∑ y, W y` for weights in `ℝ≥0` with a positive total. -/
noncomputable def weightedFinitePMFNNReal.{u_1} {X : Type u_1} [Fintype X] (W : X → ℝ≥0) (h : 0 < ∑ x, W x) : PMF X :=
  weightedFinitePMF (fun x => (W x : ℝ≥0∞)) (weightedFinitePMFNNReal._proof_1 W h) (weightedFinitePMFNNReal._proof_2 W)
end BGW.Probability

namespace BGW.Multitype.TwoType
/-- The law on `CountCell root a b` proportional to `twoTypeWeight w`. -/
noncomputable def countPMF (w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) (h : 0 < countNormalizer w root a b) :
    PMF (CountCell root a b) :=
  BGW.Probability.weightedFinitePMFNNReal _ h
/-- The law on `CountCell root a b` proportional to `rootTwoTypeWeight rootW w`. -/
noncomputable def rootCountPMF (rootW w : VertexType → ℕ → ℝ≥0)
    (root : VertexType) (a b : ℕ) (h : 0 < rootCountNormalizer rootW w root a b) :
    PMF (CountCell root a b) :=
  BGW.Probability.weightedFinitePMFNNReal _ h
/-- The shifted weights `k ↦ φ(k - 1)`, with value `0` at `k = 0`. -/
def degreeShift {M : Type*} [Zero M] (φ : ℕ → M) : ℕ → M
  | 0 => 0
  | k + 1 => φ k
/-- The law on `CountCell .even N A` where the black root, with `k` children, has weight
`w .even (k - 1)` (and `0` if `k = 0`), and the other vertices have their weights `w`. -/
noncomputable abbrev shiftedRootCountLaw (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) :
    PMF (CountCell .even N A) :=
  rootCountPMF (Function.update w .even (degreeShift (w .even))) w .even N A h

/-! ## The offspring weights of Theorem 3.6 -/

namespace LongCycleFactorization
/-- The weight `e^{-p} (p e^{-p})^k (k+1)^k / (k+1)!` of `k` children, for a parameter `p`. -/
noncomputable def row (p : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal (Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ k *
    (((k : ℝ) + 1) ^ k / (k + 1).factorial))
-- `parameter` is a case analysis on the vertex type. In one file, Lean gives a single auxiliary
-- function to the identical case analyses of `twoTypeWeight`, `rootTwoTypeWeight` and `parameter`,
-- while the library has one for each; the one of `parameter` is therefore written out under the
-- library's name, with the library's term. It only aligns an auxiliary name.
/-- The case analysis on a vertex type: `h_1 ()` for `.even`, `h_2 ()` for `.odd`. -/
abbrev parameter.match_1.{u_1} : (motive : VertexType → Sort u_1) → (x : VertexType) →
    (Unit → motive .even) → (Unit → motive .odd) → motive x :=
  fun motive x h_1 h_2 => @VertexType.casesOn (fun x => motive x) x (h_1 ()) (h_2 ())
/-- The parameters `A/(N+A)` (black) and `N/(N+A)` (white) for `N` black and `A` white vertices. -/
noncomputable def parameter (N A : ℕ) : VertexType → ℝ≥0 :=
  fun x => BGW.Multitype.TwoType.LongCycleFactorization.parameter.match_1 (fun _ => ℝ≥0) x
    (fun _ => (A : ℝ≥0) / (N + A : ℕ)) (fun _ => (N : ℝ≥0) / (N + A : ℕ))
/-- The offspring rows for `N` black and `A` white vertices. -/
noncomputable def rows (N A : ℕ) (c : VertexType) : ℕ → ℝ≥0 :=
  row (parameter N A c)
/-- For `K < m`, the total weight of the trees with a black root, `m - K` black and `K + 1` white
vertices is positive. -/
theorem borelCountNormalizer_pos {m K : ℕ} (hKm : K < m) :
    0 < BGW.Multitype.TwoType.countNormalizer
      (rows (m - K) (K + 1)) .even (m - K) (K + 1) := by sorry
/-- For `K < m`, the same holds for the weights with a shifted root. -/
theorem rootCountNormalizer_pos {m K : ℕ} (hKm : K < m) :
    0 < BGW.Multitype.TwoType.rootCountNormalizer
      (Function.update (rows (m - K) (K + 1)) .even
        (degreeShift (rows (m - K) (K + 1) .even)))
      (rows (m - K) (K + 1)) .even (m - K) (K + 1) := by sorry
/-- The law with a shifted black root on the trees with `m - K` black and `K + 1` white vertices. -/
noncomputable def shiftedRootCountLaw (m K : ℕ) (hKm : K < m) :
    PMF (CountCell .even (m - K) (K + 1)) :=
  BGW.Multitype.TwoType.shiftedRootCountLaw
    (rows (m - K) (K + 1)) (m - K) (K + 1) (rootCountNormalizer_pos hKm)
end LongCycleFactorization

/-! ## The coding path of the black vertices -/

/-- The addresses of the black vertices (at even depth), in depth-first order. -/
def evenDepthAddresses (t : BGW.PlaneTree) : List (List ℕ) :=
  t.vertices.filter fun u => u.length % 2 = 0
/-- The number of grandchildren of the vertex at address `u`; `0` if there is no such vertex. -/
def grandchildDegreeAt (t : BGW.PlaneTree) (u : List ℕ) : ℕ :=
  match t.fringe? u with
  | some s => (s.children.map fun v => v.children.length).sum
  | none => 0
/-- The numbers of grandchildren minus one of the black vertices, in depth-first order. -/
def blackIncrements (t : BGW.PlaneTree) : List ℤ :=
  (evenDepthAddresses t).map fun u => (grandchildDegreeAt t u : ℤ) - 1
/-- The path `t ↦ B̄_{⌊N t⌋} / B` on `[0,1]`, where `N` is the number of black vertices and `B̄_i`
is the sum of the first `i` terms of `blackIncrements`. -/
noncomputable def blackResidualPath (t : BGW.PlaneTree) (B : ℝ) : BGW.Skorokhod.D 1 ℝ :=
  BGW.Skorokhod.stepPath (blackIncrements t) B
end BGW.Multitype.TwoType

/-! ## Theorem 3.6 -/

namespace MinimalFactorizationsLongCycle
open BGW.Multitype.TwoType
-- As above, the instance erased at the top is restored in this namespace. Only a spelling.
attribute [local instance] CommCStarAlgebra.toNormedCommRing
/-- The offspring weights `μ•_n` (black vertices, `.even`) and `μ°_n` (white vertices, `.odd`):
the rows of parameters `(K+1)/(n+1)` and `(n-K)/(n+1)`. -/
noncomputable def paperOffspringWeights (n K : ℕ) : VertexType → ℕ → ℝ≥0 :=
  LongCycleFactorization.rows (n - K) (K + 1)
/-- The law of the tree `𝒯_n` of Theorem 3.6, as a plane tree: the two-type tree with a black root,
`n - K` black and `K + 1` white vertices, with probability proportional to its weight under
`paperOffspringWeights n K`. The tree reduced to its root if `K ≥ n`. -/
noncomputable def paperTreeLaw (n K : ℕ) : PMF BGW.PlaneTree :=
  if h : K < n then
    (countPMF (paperOffspringWeights n K) .even (n - K) (K + 1)
      (LongCycleFactorization.borelCountNormalizer_pos h)).map (fun t => t.1.tree)
  else PMF.pure BGW.PlaneTree.leaf
/-- The law of the tree `𝒯̃_n` of Theorem 3.6: as `paperTreeLaw n K`, except that the root, with
`k` children, has weight `μ•_n(k - 1)`. The tree reduced to its root if `K ≥ n`. -/
noncomputable def paperShiftedTreeLaw (n K : ℕ) : PMF BGW.PlaneTree :=
  if h : K < n then
    (LongCycleFactorization.shiftedRootCountLaw n K h).map (fun t => t.1.tree)
  else PMF.pure BGW.PlaneTree.leaf
theorem paperTreePathLaw._proof_1 : ∀ (law : PMF BGW.PlaneTree) (scale : ℝ),
    IsProbabilityMeasure (law.map (fun t => blackResidualPath t scale)).toMeasure := by sorry
/-- The law of the path `t ↦ B̄_{⌊N t⌋}(τ) / scale` on `[0,1]` of a random plane tree `τ` with law
`law` (see `blackResidualPath`). -/
noncomputable def paperTreePathLaw (law : PMF BGW.PlaneTree) (scale : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  ⟨(law.map (fun t => blackResidualPath t scale)).toMeasure, paperTreePathLaw._proof_1 law scale⟩
theorem paperPaddedTreePathLaw._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The law of the path `t ↦ c B̄_{⌊N t⌋}(τ) / n`, padded by zero to the time interval `[0,2]`. -/
noncomputable def paperPaddedTreePathLaw (law : PMF BGW.PlaneTree) (n : ℕ) (c : ℝ) :
    ProbabilityMeasure (D 2 ℝ) :=
  @ProbabilityMeasure.map (D 1 ℝ) (D twoReal[paperPaddedTreePathLaw._proof_1] ℝ) _ _
    (paperTreePathLaw law (n / c)) paperZeroPad
theorem theorem3_6._proof_1 : ∀ {c : ℝ} (ν : ProbabilityMeasure (D 1 ℝ)),
    IsProbabilityMeasure (igPaddedExcursionLaw c ν) := by sorry
/-- Theorem 3.6 (`thm:cvXexc`). Both the ordinary and shifted-root conditioned
tree paths, scaled by `c/n` and padded to translated time `[0,2]`, converge
to the padded excursion of every bridge law at parameter `c`. -/
theorem theorem3_6 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop (𝓝 c))
    (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν) :
    let limit : ProbabilityMeasure (D 2 ℝ) :=
      ⟨igPaddedExcursionLaw c ν, theorem3_6._proof_1 ν⟩
    Tendsto (fun n => paperPaddedTreePathLaw (paperTreeLaw n (K n)) n c) atTop (𝓝 limit) ∧
    Tendsto (fun n => paperPaddedTreePathLaw (paperShiftedTreeLaw n (K n)) n c) atTop (𝓝 limit) := by
  sorry
end MinimalFactorizationsLongCycle
