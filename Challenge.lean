module

public import Mathlib

/-!
# Theorem 1.3 and Corollary 4.14 of *The geometry of random minimal factorizations of a long cycle*

This file restates, importing only Mathlib, results of the Lean formalization of V. Féray and
I. Kortchemski, *The geometry of random minimal factorizations of a long cycle via biconditioned
bitype random trees* (Ann. H. Lebesgue, 2018) and of its corrigendum, together with every
definition they reach, from the formalization and from the library random-trees-lean (namespace
`BGW`): the five parts of Theorem 1.3 (limits of the laminations coded by the first
`K_n` transpositions of a uniform minimal factorization of the cycle `(1 2 ⋯ n)`) and Corollary 4.14
in its corrected form. A checker compares this text mechanically with the formalization, and
readers can read it as the statement of what is proved.

Conventions.
* The boundary point of the disk at time `t ∈ [0,1]` is `exp(-2iπt)`; the label `i + 1` of
  `{1, …, n}` (Lean index `i : Fin n`) sits at time `(i+1)/n`.
* A transposition word is read from right to left: a minimal factorization of `(1 2 ⋯ n)` is a list
  `[τ₁, …, τ_{n-1}]` of transpositions whose reversed product `τ_{n-1} ⋯ τ₁`, as permutations, is
  the cycle `finRotate n`. Its first `K` transpositions are the chords `[τ_i]`, `i ≤ K`, and their
  product gives the noncrossing partition into cycles, drawn by joining cyclically consecutive
  elements of each block.
* A compact set coded by a set `R` of pairs of times is the closure of the union of the chords
  `[exp(-2iπs), exp(-2iπt)]`, `(s,t) ∈ R` (the coding of the Brownian triangulation adds the point
  `1`). A finite family with no chord gives the point `1`.
* Random compact sets are laws on the nonempty compact subsets of the closed unit disk, with the
  Hausdorff topology and its Borel σ-algebra; convergence in law refers to this topology.
* Paths live in the Skorokhod space `D` of càdlàg functions on `[0,T]`, with the J1 metric.
* The sequence `K_n` satisfies `1 ≤ K_n ≤ n - 1` for `n ≥ 2`.
* The inverse-Gaussian Lévy process of parameter `c > 0` has `E exp(-λX_t) = exp(-tΦ(λ))` with
  `Φ(λ) = -(c²(1 - √(1 + 2λ/c)) + λc)`; its bridge is defined by its absolutely continuous
  restrictions to `[0,u]`, `u < 1`, and the excursion `X^exc` is the Vervaat transform of the
  bridge, rotated at the last time of minimum. The limits are stated for every bridge law;
  `exists_unique_igBridgeLaw` says that there is exactly one. In Mathlib, `Measure.map` of a
  nonzero measure by a map that is not almost everywhere measurable is a Dirac mass at an arbitrary
  point; `aemeasurable_paperVervaat` and
  `aemeasurable_paperCadlagCompacts` show that the laws of `X^exc` and of `L(X^exc)` are genuine
  images.
* Corollary 4.14 is stated in the corrected form of the corrigendum, where the black walk is
  normalized by `σ•_n √(n-K_n)`: the conditioned residual `B̄`, divided by `D°_n = σ°_n √K_n`,
  converges to `X^br + √(γ/(1-γ)) W^br`, where `X^br` and `W^br` are independent standard Brownian
  bridges, jointly with the clock error `sup_t |H̄_{⌊(n-K_n)t⌋}/K_n - t|`, which converges to `0`.
* Outside the range of parameters where an object makes sense, its definition gives a default
  value, such as a Dirac mass. The hypotheses of the results exclude these cases.

Holes. A `sorry` stands for a proof that is omitted in this statement-only file. It occurs for
* the results and their companions `exists_unique_igLevyLaw`, `exists_unique_igBridgeLaw`,
  `aemeasurable_paperVervaat`, `aemeasurable_paperCadlagCompacts`;
* well-definedness facts used inside definitions or statements: the construction holes
  `..._proof_N`, and named lemmas such as `isCadlag_stepPath`, `step_le` or
  `isNonCrossing_prefixPartitionRaw`, and the Borel instances `instBorelSpace`,
  `instBorelSpaceLaminationCompacts`;
* existence theorems from which a definition chooses its value: `exists_firstMinimum`,
  `exists_continuous_modification`;
* one definition, the metric structure `BGW.Skorokhod.instMetricSpace` on `D` (its axioms), and the
  theorem `dist_eq_j1Dist`, which pins its distance to the J1 distance. This determines the hole:
  by Mathlib's `MetricSpace.ext`, two metric structures with the same distance are equal, so the
  whole metric structure, the J1 topology and the compared Borel σ-algebra are fixed.

Spelling. Explicit instance arguments, local or erased instances and local notations (`≤ᵣ`,
`twoReal[...]`, `minU[...]`, and so on) only fix which of several equal instance paths, or which
auxiliary name, is used; they change no value.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open MeasureTheory ProbabilityTheory Filter Set Topology Complex TopologicalSpace
open scoped ENNReal NNReal Topology Classical

-- Local spellings of order and numerals on `ℝ` through explicit instance paths.
-- They are only spellings: they change no value.
local infix:50 " ≤ᵣ " => @LE.le ℝ (@Preorder.toLE ℝ Real.instPreorder)
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))
local notation "infR" => @Lattice.toSemilatticeInf ℝ (@DistribLattice.toLattice ℝ (@instDistribLatticeOfLinearOrder ℝ Real.linearOrder))
-- Mathlib gives the metric of `ℂ` through its structure of normed field and through its structure of
-- C*-algebra. Both give the same metric. The definitions below use the first one by default;
-- `attribute [local instance] CommCStarAlgebra.toNormedCommRing` marks those that use the second.
attribute [-instance] CommCStarAlgebra.toNormedCommRing
-- In the same way, suprema of σ-algebras are taken through the conditionally complete structure.
attribute [-instance] CompletePartialOrder.toSupSet
local notation "complexPseudoMetricNF" => @SeminormedRing.toPseudoMetricSpace ℂ
  (@SeminormedCommRing.toSeminormedRing ℂ
    (@NormedCommRing.toSeminormedCommRing ℂ
      (@NormedField.toNormedCommRing ℂ Complex.instNormedField)))
macro "twoComplex[" h:term "]" : term =>
  `(@OfNat.ofNat ℂ (nat_lit 2) (@instOfNatAtLeastTwo ℂ (nat_lit 2) Complex.instNatCast $h))
-- `min` and `max` on `unitInterval` through the `Subtype` instances, with the order arguments
-- given by the auxiliary lemmas named at each use. Only a spelling; it changes no value.
macro "minU[" h:term "]" : term =>
  `(@Min.min unitInterval (@Subtype.instMin ℝ Real.instMin $h fun x => x ∈ unitInterval))
macro "maxU[" h:term "]" : term =>
  `(@Max.max unitInterval (@Subtype.instMax ℝ Real.instMax $h fun x => x ∈ unitInterval))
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
theorem BGW.Skorokhod.ofContinuous._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1} [inst : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)),
  IsCadlag (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E) := by sorry
/-- A continuous function, as a càdlàg function. -/
noncomputable def BGW.Skorokhod.ofContinuous.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : TopologicalSpace E] (f : C((↑(Icc (0 : ℝ) T) : Type), E)) : D T E :=
  { toFun := (⇑f : (↑(Icc (0 : ℝ) T) : Type) → E), isCadlag' := ofContinuous._proof_1 f : D T E }
-- The universe levels of the coercion of `g` are written out: they only fix the order of `max`.
theorem BGW.Skorokhod.D.postcomp._proof_1.{u_1, u_2} : ∀ {T : ℝ} {E : Type u_2} {F : Type u_1} [inst : TopologicalSpace E]
    [inst_1 : TopologicalSpace F] (g : C(E, F)) (f : D T E),
    IsCadlag (@DFunLike.coe.{max (u_2+1) (u_1+1), u_2+1, u_1+1} C(E, F) E (fun _ => F) _ g ∘ ⇑f) := by sorry
/-- The path `t ↦ g(f(t))`, for a continuous map `g`. -/
def BGW.Skorokhod.D.postcomp.{u_1, u_2} {T : ℝ} {E : Type u_1} {F : Type u_2} [TopologicalSpace E] [TopologicalSpace F]
    (g : C(E, F)) : D T E → D T F :=
  fun f => ⟨fun t => g (f t), D.postcomp._proof_1 g f⟩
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
/-- The partial sum `ω 0 + ⋯ + ω (m-1)`. -/
def BGW.Probability.RealWalk.partialSum (ω : ℕ → ℝ) (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, ω i
/-- The floor-step path is càdlàg. -/
theorem BGW.Skorokhod.isCadlag_stepPath {T : ℝ} (n : ℕ) (b : ℝ) (ω : ℕ → ℝ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) T => BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / b) := by sorry
/-- The step path `t ↦ (ω 0 + ⋯ + ω (⌊nt⌋ - 1)) / b` on `[0,T]`. -/
noncomputable def BGW.Skorokhod.realStepPath (T : ℝ) (n : ℕ) (b : ℝ) (ω : ℕ → ℝ) : D T ℝ where
  toFun t := BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / b
  isCadlag' := isCadlag_stepPath n b ω

/-! ## Disk geometry and coded compact sets -/

namespace BGW.Laminations
/-- The closed unit disk of `ℂ`. -/
abbrev ClosedDisk := @Metric.closedBall ℂ complexPseudoMetricNF 0 1
attribute [local instance] CommCStarAlgebra.toNormedCommRing in
/-- The Borel σ-algebra of the Hausdorff topology on the nonempty compact subsets of the disk. -/
noncomputable scoped instance instMeasurableSpaceLaminationCompacts :
    MeasurableSpace (NonemptyCompacts ClosedDisk) := borel _
attribute [local instance] CommCStarAlgebra.toNormedCommRing in
/-- The σ-algebra on the compact subsets of the disk is the Borel σ-algebra. -/
theorem instBorelSpaceLaminationCompacts : BorelSpace (NonemptyCompacts ClosedDisk) := by sorry
attribute [scoped instance] instBorelSpaceLaminationCompacts
theorem boundaryPoint._proof_2 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
theorem boundaryPoint._proof_1 : ∀ (t : unitInterval), Complex.exp (-2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) ∈ ClosedDisk := by sorry
/-- The point `exp(-2iπt)`. -/
noncomputable def boundaryPoint (t : unitInterval) : ClosedDisk :=
  ⟨Complex.exp (-twoComplex[boundaryPoint._proof_2] * Real.pi * Complex.I * ((t : ℝ) : ℂ)),
    boundaryPoint._proof_1 t⟩
/-- The chord `[exp(-2iπs), exp(-2iπt)]`. -/
noncomputable def chord (s t : unitInterval) : Set ClosedDisk :=
  {z | (z : ℂ) ∈ segment ℝ (boundaryPoint s : ℂ) (boundaryPoint t : ℂ)}
/-- The union of the chords of a family `E` of pairs of times, and of the point `1`. -/
noncomputable def codedSet (E : Set (unitInterval × unitInterval)) : Set ClosedDisk :=
  chord 0 0 ∪ ⋃ p ∈ E, chord p.1 p.2
theorem codedCompactsOfRelation._proof_1 : ∀ (E : Set (unitInterval × unitInterval)), IsCompact (closure (codedSet E)) := by sorry
theorem codedCompactsOfRelation._proof_2 : ∀ (E : Set (unitInterval × unitInterval)), (closure (codedSet E)).Nonempty := by sorry
/-- The closure of `codedSet E`, as a nonempty compact subset of the disk. -/
noncomputable def codedCompactsOfRelation (E : Set (unitInterval × unitInterval)) : NonemptyCompacts ClosedDisk where
  carrier := closure (codedSet E)
  isCompact' := codedCompactsOfRelation._proof_1 E
  nonempty' := codedCompactsOfRelation._proof_2 E
end BGW.Laminations

/-! ## Brownian motion, the Brownian bridge and the Brownian triangulation -/

namespace MeasureTheory
theorem projectiveLimit._proof_1.{u_1, u_2} : ∀ {ι : Type u_2} {α : ι → Type u_1} [inst : ∀ i, MeasurableSpace (α i)],
    @LE.le (MeasurableSpace.{max u_2 u_1} (∀ i, α i)) (@Preorder.toLE (MeasurableSpace.{max u_2 u_1} (∀ i, α i))
      (@PartialOrder.toPreorder (MeasurableSpace.{max u_2 u_1} (∀ i, α i)) MeasurableSpace.instPartialOrder))
      MeasurableSpace.pi (MeasurableSpace.generateFrom.{max u_2 u_1} (measurableCylinders α)) := by sorry
variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {P : ∀ J : Finset ι, Measure (Π j : J, α j)}
variable [∀ i, TopologicalSpace (α i)] [∀ i, SecondCountableTopology (α i)]
  [∀ i, TopologicalSpace.IsCompletelyPseudoMetrizableSpace (α i)] [∀ i, BorelSpace (α i)] [∀ I, IsFiniteMeasure (P I)]
theorem isSigmaSubadditive_projectiveFamilyContent (hP : IsProjectiveMeasureFamily P) : (projectiveFamilyContent hP).IsSigmaSubadditive := by sorry
/-- The projective limit (Kolmogorov extension) of a projective family of finite measures. -/
noncomputable def projectiveLimit (P : ∀ J : Finset ι, Measure (Π j : J, α j)) [∀ i, IsFiniteMeasure (P i)] (hP : IsProjectiveMeasureFamily P) :
    Measure (Π i, α i) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders projectiveLimit._proof_1 (isSigmaSubadditive_projectiveFamilyContent hP)
end MeasureTheory
namespace ProbabilityTheory
/-- A process with the finite-dimensional laws of Brownian motion has a modification that is locally
Hölder continuous with every exponent less than `1/2`. -/
theorem IsPreBrownianReal.exists_continuous_modification.{u_2} {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (h : IsPreBrownianReal X P) : ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (2 * (n + 2 : ℕ))), ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := by sorry
theorem IsPreBrownianReal.mk._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- A continuous modification of a process with the finite-dimensional laws of Brownian motion. -/
protected noncomputable def IsPreBrownianReal.mk.{u_2} {Ω : Type u_2} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (X : ℝ≥0 → Ω → ℝ)
    (h : IsPreBrownianReal X P) : ℝ≥0 → Ω → ℝ :=
  @Exists.choose (ℝ≥0 → Ω → ℝ) (fun Y => (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β)
      (_ : β < ⨆ n, (((n + 2 : ℕ) : ℝ) - 1) / (twoReal[IsPreBrownianReal.mk._proof_1] * (n + 2 : ℕ))), ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U)
    h.exists_continuous_modification
/-- The covariance matrix `(s ∧ t)` of Brownian motion at finitely many times. -/
def brownianCovMatrix (I : Finset ℝ≥0) : Matrix I I ℝ := Matrix.of fun s t ↦ min s.1 t.1
theorem gaussianProjectiveFamily._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by sorry
/-- The finite-dimensional laws of Brownian motion. -/
noncomputable def gaussianProjectiveFamily (I : Finset ℝ≥0) : Measure (I → ℝ) := multivariateGaussian 0 (brownianCovMatrix I) |>.map
  (MeasurableEquiv.toLp (@OfNat.ofNat ℝ≥0∞ (nat_lit 2) (@instOfNatAtLeastTwo ℝ≥0∞ (nat_lit 2) _ gaussianProjectiveFamily._proof_1)) (I → ℝ)).symm
theorem isProjectiveMeasureFamily_gaussianProjectiveFamily : IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) gaussianProjectiveFamily := by sorry
theorem gaussianLimit._proof_1 : ∀ (i : ℝ≥0), TopologicalSpace.IsCompletelyPseudoMetrizableSpace ℝ := by sorry
theorem gaussianLimit._proof_2 : ∀ (i : Finset ℝ≥0), IsFiniteMeasure (gaussianProjectiveFamily i) := by sorry
/-- The law on the functions from `[0,∞)` to `ℝ` with the finite-dimensional laws of Brownian motion. -/
noncomputable def gaussianLimit : Measure (ℝ≥0 → ℝ) := @projectiveLimit ℝ≥0 (fun _ => ℝ) _ _ _ gaussianLimit._proof_1 _ gaussianProjectiveFamily
  gaussianLimit._proof_2 isProjectiveMeasureFamily_gaussianProjectiveFamily
def preBrownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦ ω t
theorem isPreBrownianReal_preBrownian : IsPreBrownianReal preBrownian gaussianLimit := by sorry
/-- Brownian motion, with continuous paths, on the probability space `(ℝ≥0 → ℝ, gaussianLimit)`. -/
noncomputable def brownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := isPreBrownianReal_preBrownian.mk
end ProbabilityTheory

namespace BGW.ContinuumTrees
noncomputable def BrownianBridge.time (t : unitInterval) : ℝ≥0 := ⟨(t : ℝ), unitInterval.nonneg t⟩
theorem BrownianBridge.path._proof_1 : ∀ (ω : ℝ≥0 → ℝ), Continuous fun t : unitInterval =>
    brownian (BrownianBridge.time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω) := by sorry
/-- The Brownian bridge `B_t - B_0 - t (B_1 - B_0)`, `0 ≤ t ≤ 1`. -/
noncomputable def BrownianBridge.path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) where
  toFun t := brownian (BrownianBridge.time t) ω - brownian 0 ω - (t : ℝ) * (brownian 1 ω - brownian 0 ω)
  continuous_toFun := BrownianBridge.path._proof_1 ω
theorem BrownianBridge.law._proof_1 : IsProbabilityMeasure (Measure.map BrownianBridge.path gaussianLimit) := by sorry
/-- The law of the standard Brownian bridge on `C([0,1], ℝ)`. -/
noncomputable def BrownianBridge.law : ProbabilityMeasure C(unitInterval, ℝ) :=
  ⟨Measure.map BrownianBridge.path gaussianLimit, BrownianBridge.law._proof_1⟩
/-- The minimum of `g` between the times `s` and `t`. -/
noncomputable def Coding.intervalMin (g : C(unitInterval, ℝ)) (s t : unitInterval) : ℝ :=
  sInf (g '' Set.uIcc s t)
theorem Coding.circularShift._proof_1 : ∀ (r t : unitInterval), Int.fract ((r : ℝ) + t) ∈ unitInterval := by sorry
/-- The time `r + t` modulo `1`. -/
noncomputable def Coding.circularShift (r t : unitInterval) : unitInterval :=
  ⟨Int.fract ((r : ℝ) + t), Coding.circularShift._proof_1 r t⟩
namespace Vervaat
/-- A continuous function on `[0,1]` has a first time of minimum. -/
theorem exists_firstMinimum (g : C(unitInterval, ℝ)) : ∃ r, IsLeast {t : unitInterval | g t = Coding.intervalMin g 0 1} r := by sorry
/-- The first time at which `g` attains its minimum. -/
noncomputable def firstMinimum (g : C(unitInterval, ℝ)) : unitInterval :=
  (exists_firstMinimum g).choose
theorem rotate._proof_1 : ∀ (g : C(unitInterval, ℝ)), g 0 = g 1 →
    ∀ (r : unitInterval), Continuous fun t : unitInterval => g (Coding.circularShift r t) := by sorry
/-- The path `t ↦ g(r + t)`, for a loop `g`, times being taken modulo `1`. -/
noncomputable def rotate (g : C(unitInterval, ℝ)) (hloop : g 0 = g 1) (r : unitInterval) : C(unitInterval, ℝ) where
  toFun t := g (Coding.circularShift r t)
  continuous_toFun := rotate._proof_1 g hloop r
theorem vervaat._proof_1 : ∀ (g : {g : C(unitInterval, ℝ) // g 0 = g 1}), g.1 0 = g.1 1 := by sorry
theorem vervaat._proof_2 : ∀ (g : {g : C(unitInterval, ℝ) // g 0 = g 1}),
    Continuous (⇑(rotate g.1 (vervaat._proof_1 g) (firstMinimum g.1)) -
      fun _ : unitInterval => Coding.intervalMin g.1 0 1) := by sorry
/-- The Vervaat transform of a loop `g`: time is shifted to the first time of minimum of `g`, and the
minimum is subtracted. -/
noncomputable def vervaat (g : {g : C(unitInterval, ℝ) // g 0 = g 1}) : C(unitInterval, ℝ) where
  toFun t := rotate g.1 (vervaat._proof_1 g) (firstMinimum g.1) t - Coding.intervalMin g.1 0 1
  continuous_toFun := vervaat._proof_2 g
end Vervaat
theorem VervaatBridge.path._proof_1 : ∀ (ω : ℝ≥0 → ℝ), BrownianBridge.path ω 0 = BrownianBridge.path ω 1 := by sorry
/-- The Vervaat transform of the Brownian bridge: a normalized Brownian excursion. -/
noncomputable def VervaatBridge.path (ω : ℝ≥0 → ℝ) : C(unitInterval, ℝ) :=
  Vervaat.vervaat ⟨BrownianBridge.path ω, VervaatBridge.path._proof_1 ω⟩
end BGW.ContinuumTrees

namespace BGW.Laminations
theorem continuousChordRelation._proof_1 : @Std.MinEqOr ℝ Real.instMin := by sorry
theorem continuousChordRelation._proof_2 : @Std.MaxEqOr ℝ Real.instMax := by sorry
/-- The pairs `(s,t)` such that `f(s) = f(t)` is the minimum of `f` between `s` and `t`. -/
def continuousChordRelation (f : C(unitInterval, ℝ)) : Set (unitInterval × unitInterval) :=
  {p | f (minU[continuousChordRelation._proof_1] p.1 p.2) = f (maxU[continuousChordRelation._proof_2] p.1 p.2) ∧
    f (minU[continuousChordRelation._proof_1] p.1 p.2) = BGW.ContinuumTrees.Coding.intervalMin f p.1 p.2}
/-- The compact set coded by a continuous function `f`. -/
noncomputable def continuousCompacts (f : C(unitInterval, ℝ)) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (continuousChordRelation f)
section
attribute [local instance] CommCStarAlgebra.toNormedCommRing
/-- The Brownian triangulation, coded by the normalized Brownian excursion. -/
noncomputable def brownianTriangulation (ω : ℝ≥0 → ℝ) : NonemptyCompacts ClosedDisk :=
  continuousCompacts (BGW.ContinuumTrees.VervaatBridge.path ω)
theorem brownianTriangulationLaw._proof_1 : IsProbabilityMeasure (Measure.map brownianTriangulation gaussianLimit) := by sorry
/-- The law of the Brownian triangulation. -/
noncomputable def brownianTriangulationLaw : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨Measure.map brownianTriangulation gaussianLimit, brownianTriangulationLaw._proof_1⟩
end
end BGW.Laminations

/-! ## Minimal factorizations and noncrossing partitions -/

namespace BGW.Combinatorics
/-- A partition of `{0, …, n-1}` is noncrossing: no `a < b < c < d` with `a, c` in one block and
`b, d` in another one. -/
def IsNonCrossing {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ B ∈ P.parts, ∀ C ∈ P.parts, ∀ a b c d : Fin n,
    a < b → b < c → c < d → a ∈ B → c ∈ B → b ∈ C → d ∈ C → B = C
/-- The noncrossing partitions of `{0, …, n-1}`. -/
abbrev NonCrossingPartition (n : ℕ) : Type :=
  {P : Finpartition (Finset.univ : Finset (Fin n)) // IsNonCrossing P}
-- Decidable equality and finiteness of the permutations of `Fin n` through
-- `Fintype.decidableEqEquivFintype` and `Equiv.instFintype`. Only spellings; they change no value.
local notation "decEqPerm[" n "]" => fun a b : Equiv.Perm (Fin n) =>
  @Fintype.decidableEqEquivFintype (Fin n) (Fin n) (instDecidableEqFin n) (Fin.fintype n) a b
local notation "fintypePerm[" n "]" =>
  @Equiv.instFintype (Fin n) (Fin n) (instDecidableEqFin n) (instDecidableEqFin n) (Fin.fintype n) (Fin.fintype n)
theorem orderedTranspositionTreeFintype._proof_1 : ∀ (k : ℕ),
    @LawfulBEq (Equiv.Perm (Fin k)) (@instBEqOfDecidableEq _ decEqPerm[k]) := by sorry
namespace NonCrossing
/-- The partition of `{0, …, n-1}` into the cycles of `σ`, fixed points included. -/
noncomputable def cyclePartition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)
/-- The minimal factorizations of `σ`: words of `n - #cycles(σ)` transpositions `[τ₁, τ₂, …]` whose
product `⋯ τ₂ τ₁` is `σ`. -/
abbrev MinimalFactorization {n : ℕ} (σ : Equiv.Perm (Fin n)) : Type :=
  {f : List.Vector (Equiv.Perm (Fin n)) (n - (cyclePartition σ).parts.card) //
    (∀ τ ∈ f.1, τ.IsSwap) ∧ f.1.reverse.prod = σ}
/-- There are finitely many minimal factorizations of `σ`. -/
noncomputable def minimalFactorizationFintype {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fintype (MinimalFactorization σ) :=
  @inferInstance (Fintype (MinimalFactorization σ)) (@Subtype.fintype _ _
    (fun a => @instDecidableAnd _ _
      (@Fintype.decidableForallFintype (Equiv.Perm (Fin n)) _
        (fun τ => @forall_prop_decidable _ _
          (@List.instDecidableMemOfLawfulBEq (Equiv.Perm (Fin n))
            (@instBEqOfDecidableEq (Equiv.Perm (Fin n)) decEqPerm[n])
            (orderedTranspositionTreeFintype._proof_1 n) τ a.1)
          (fun _ => (fun a : Equiv.Perm (Fin n) => Classical.propDecidable a.IsSwap) τ))
        fintypePerm[n])
      (@Fintype.decidableEqEquivFintype (Fin n) (Fin n) (instDecidableEqFin n) (Fin.fintype n) _ σ))
    (@List.Vector.instFintype (Equiv.Perm (Fin n)) fintypePerm[n] _))
attribute [instance] minimalFactorizationFintype
/-- The cycle partition of the product of the first `K` transpositions of `f`. -/
noncomputable def prefixPartitionRaw (n K : ℕ) (f : MinimalFactorization (finRotate n)) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  cyclePartition (f.1.1.take K).reverse.prod
/-- The cycle partition of a prefix of a minimal factorization is noncrossing. -/
theorem isNonCrossing_prefixPartitionRaw (n K : ℕ) (f : MinimalFactorization (finRotate n)) :
    IsNonCrossing (prefixPartitionRaw n K f) := by sorry
/-- The noncrossing partition into the cycles of the product of the first `K` transpositions. -/
noncomputable def prefixPartition (n K : ℕ) (f : MinimalFactorization (finRotate n)) :
    NonCrossingPartition n :=
  ⟨prefixPartitionRaw n K f, isNonCrossing_prefixPartitionRaw n K f⟩
end NonCrossing
end BGW.Combinatorics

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

namespace BGW.Laminations
open BGW.Combinatorics BGW.Combinatorics.NonCrossing
theorem labelTime._proof_1 : ∀ {n : ℕ} (i : Fin n), (((i.1 + 1 : ℕ) : ℝ) / (n : ℝ)) ∈ unitInterval := by sorry
/-- The time `(i+1)/n` of the label `i + 1`. -/
noncomputable def labelTime {n : ℕ} (i : Fin n) : unitInterval :=
  ⟨((i.1 + 1 : ℕ) : ℝ) / (n : ℝ), labelTime._proof_1 i⟩
/-- The element of the block `B` that follows `i` cyclically: the least element of `B` larger than
`i`, or else the least element of `B` (`i` itself if `B` is empty). -/
noncomputable def cyclicSuccessor {n : ℕ} (B : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : (B.filter fun j => i < j).Nonempty then
    (B.filter fun j => i < j).min' h
  else if hB : B.Nonempty then B.min' hB else i
namespace LongCycleFactorization
/-- The chords `[a, b]` of the first `K` transpositions `(a b)` of `f`, as pairs of times. -/
def factorizationChordRelation (n K : ℕ) (f : MinimalFactorization (finRotate n)) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ a b : Fin n, a ≠ b ∧ Equiv.swap a b ∈ f.1.1.take K ∧
    p = (labelTime a, labelTime b)}
/-- The chords joining each element of a block of size at least two to its cyclic successor in the
block. -/
def dottedChordRelation {n : ℕ} (P : NonCrossingPartition n) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ i : Fin n, 2 ≤ (P.1.part i).card ∧
    p = (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i))}
theorem uniformFactorizationPMF._proof_4 : ∀ (n : ℕ),
    (0 : ℝ≥0) < (Fintype.card (MinimalFactorization (finRotate n)) : ℝ≥0) := by sorry
theorem uniformFactorizationPMF._proof_3 : ∀ (n : ℕ),
    (0 : ℝ≥0) < (Fintype.card (MinimalFactorization (finRotate n)) : ℝ≥0) →
      (0 : ℝ≥0) < ∑ _x : MinimalFactorization (finRotate n), (1 : ℝ≥0) := by sorry
/-- The uniform law on the minimal factorizations of the cycle `(1 2 ⋯ n)`. -/
noncomputable def uniformFactorizationPMF (n : ℕ) : PMF (MinimalFactorization (finRotate n)) :=
  have hcard : (0 : ℝ≥0) < (Fintype.card (MinimalFactorization (finRotate n)) : ℝ≥0) :=
    uniformFactorizationPMF._proof_4 n
  BGW.Probability.weightedFinitePMFNNReal (fun _ : MinimalFactorization (finRotate n) => 1)
    (uniformFactorizationPMF._proof_3 n hcard)
end LongCycleFactorization
end BGW.Laminations

/-! ## The inverse-Gaussian Lévy process, its bridge and its excursion -/

namespace MinimalFactorizationsLongCycle
open BGW.Laminations BGW.Combinatorics BGW.Combinatorics.NonCrossing
open BGW.Laminations.LongCycleFactorization
open scoped BGW.Laminations
-- The compact subsets of the disk below carry the metric of `ℂ` given by its C*-algebra structure.
attribute [local instance] CommCStarAlgebra.toNormedCommRing
-- Membership in `[0,1]` written with `Set.Icc` rather than with its name `unitInterval`; the
-- seminormed group structure of `ℂ` from its C*-algebra structure. Only spellings.
local notation "valIcc" => @Subtype.val ℝ (fun x => x ∈ Set.Icc (0 : ℝ) 1)
local notation "seminormedAddGroupCStar" => @SeminormedAddCommGroup.toSeminormedAddGroup ℂ
  (@NonUnitalSeminormedRing.toSeminormedAddCommGroup ℂ (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing ℂ
    (@SeminormedCommRing.toNonUnitalSeminormedCommRing ℂ (@NormedCommRing.toSeminormedCommRing ℂ
      (@CommCStarAlgebra.toNormedCommRing ℂ instCommCStarAlgebraComplex)))))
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

/-! ## Laminations -/

/-- The union of the chords `[exp(-2iπs), exp(-2iπt)]`, `(s,t) ∈ R`. -/
noncomputable def paperChordUnion (R : Set (unitInterval × unitInterval)) : Set ClosedDisk :=
  ⋃ p ∈ R, chord p.1 p.2
theorem finiteChordCompact._proof_1 : ∀ (R : Set (unitInterval × unitInterval)), R.Finite →
    IsCompact (⋃ i ∈ R, chord i.1 i.2) := by sorry
theorem finiteChordCompact._proof_2 : ∀ (R : Set (unitInterval × unitInterval)) (hR : R.Finite), R.Nonempty →
    (Compacts.mk (paperChordUnion R) (finiteChordCompact._proof_1 R hR)).carrier.Nonempty := by sorry
theorem finiteChordCompact._proof_3 : IsCompact {boundaryPoint 0} := by sorry
theorem finiteChordCompact._proof_4 : ({boundaryPoint 0} : Set ClosedDisk).Nonempty := by sorry
/-- The union of the chords of a finite family `R`, or the point `1` if `R` is empty. -/
noncomputable def finiteChordCompact (R : Set (unitInterval × unitInterval)) (hR : R.Finite) :
    NonemptyCompacts ClosedDisk :=
  if h : R.Nonempty then
    ⟨⟨paperChordUnion R, finiteChordCompact._proof_1 R hR⟩, finiteChordCompact._proof_2 R hR h⟩
  else ⟨⟨{boundaryPoint 0}, finiteChordCompact._proof_3⟩, finiteChordCompact._proof_4⟩
theorem forestCompact._proof_1 : ∀ (n K : ℕ) (f : MinimalFactorization (finRotate n)),
    (factorizationChordRelation n K f).Finite := by sorry
/-- The union of the chords of the first `K` transpositions of `f`. -/
noncomputable def forestCompact (n K : ℕ) (f : MinimalFactorization (finRotate n)) :
    NonemptyCompacts ClosedDisk :=
  finiteChordCompact (factorizationChordRelation n K f) (forestCompact._proof_1 n K f)
theorem partitionCompact._proof_1 : ∀ {n : ℕ} (P : NonCrossingPartition n),
    (dottedChordRelation P).Finite := by sorry
/-- The union of the chords joining cyclically consecutive elements of the blocks of `P`. -/
noncomputable def partitionCompact {n : ℕ} (P : NonCrossingPartition n) : NonemptyCompacts ClosedDisk :=
  finiteChordCompact (dottedChordRelation P) (partitionCompact._proof_1 P)
theorem forestPartitionLaw._proof_1 : ∀ (n K : ℕ), IsProbabilityMeasure
    ((uniformFactorizationPMF n).map fun f =>
      (forestCompact n K f, partitionCompact (prefixPartition n K f))).toMeasure := by sorry
/-- The joint law of the two compact sets coded by the first `K` transpositions of a uniform minimal
factorization of `(1 2 ⋯ n)`: the union of their chords, and the partition into the cycles of their
product. -/
noncomputable def forestPartitionLaw (n K : ℕ) :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk × NonemptyCompacts ClosedDisk) :=
  ⟨((uniformFactorizationPMF n).map fun f =>
    (forestCompact n K f, partitionCompact (prefixPartition n K f))).toMeasure, forestPartitionLaw._proof_1 n K⟩
/-- The law of the union of the chords of the first `K` transpositions. -/
noncomputable def forestLaw (n K : ℕ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  (forestPartitionLaw n K).map Prod.fst
/-- The law of the compact set drawn by the partition into the cycles of the first `K`
transpositions. -/
noncomputable def partitionLaw (n K : ℕ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  (forestPartitionLaw n K).map Prod.snd
/-- The left limit of `Z` at `t`, with `Z(0-) = 0`. -/
noncomputable def paperLeftLim (Z : D 1 ℝ) (t : unitInterval) : ℝ :=
  if t = 0 then 0 else Function.leftLim Z t
/-- The relation coding `L(Z)`: `s = t`, or `s < t` and `t = inf {u > s : Z(u) ≤ Z(s-)}`, or the same
with `s` and `t` exchanged. -/
def paperCadlagRel (Z : D 1 ℝ) (s t : unitInterval) : Prop :=
  s = t ∨
    (s < t ∧ (t : ℝ) = sInf {x : ℝ | ∃ u : unitInterval, s < u ∧
      Z u ≤ paperLeftLim Z s ∧ x = (u : ℝ)}) ∨
    (t < s ∧ (s : ℝ) = sInf {x : ℝ | ∃ u : unitInterval, t < u ∧
      Z u ≤ paperLeftLim Z t ∧ x = (u : ℝ)})
theorem paperCadlagCompacts._proof_2 : ∀ (Z : D 1 ℝ),
    IsCompact (closure (paperChordUnion {p : unitInterval × unitInterval | paperCadlagRel Z p.1 p.2})) := by sorry
theorem paperCadlagCompacts._proof_1 : ∀ (Z : D 1 ℝ),
    (closure (paperChordUnion {p : unitInterval × unitInterval | paperCadlagRel Z p.1 p.2})).Nonempty := by sorry
/-- The lamination `L(Z)` coded by a càdlàg path `Z`: the closure of the union of the chords of
`paperCadlagRel Z`. -/
noncomputable def paperCadlagCompacts (Z : D 1 ℝ) : NonemptyCompacts ClosedDisk where
  carrier := closure (paperChordUnion {p | paperCadlagRel Z p.1 p.2})
  isCompact' := paperCadlagCompacts._proof_2 Z
  nonempty' := paperCadlagCompacts._proof_1 Z
theorem unitCircleCompact._proof_2 :
    @IsCompact {x : ℂ // x ∈ ClosedDisk} (@instTopologicalSpaceSubtype ℂ (fun x => x ∈ ClosedDisk)
      (@UniformSpace.toTopologicalSpace ℂ (@PseudoMetricSpace.toUniformSpace ℂ
        (@SeminormedAddGroup.toPseudoMetricSpace ℂ seminormedAddGroupCStar))))
      (Set.ofPred fun y : {x : ℂ // x ∈ ClosedDisk} =>
        ((fun a : ℂ => @Norm.norm ℂ (@SeminormedAddGroup.toNorm ℂ seminormedAddGroupCStar) a) ∘ Subtype.val) y = 1) := by
  sorry
theorem unitCircleCompact._proof_3 : ∃ x : ClosedDisk, x ∈ {z : ClosedDisk | ‖(z : ℂ)‖ = 1} := by sorry
/-- The unit circle. -/
noncomputable def unitCircleCompact : NonemptyCompacts ClosedDisk :=
  ⟨⟨{z | ‖(z : ℂ)‖ = 1}, unitCircleCompact._proof_2⟩, unitCircleCompact._proof_3⟩
theorem L0Law._proof_1 : IsProbabilityMeasure (Measure.dirac unitCircleCompact) := by sorry
/-- The limit for `c = 0`: the Dirac mass at the unit circle. -/
noncomputable def L0Law : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨Measure.dirac unitCircleCompact, L0Law._proof_1⟩
/-- The limit for `0 < c < ∞`: the law of `L(X^exc)`. -/
noncomputable def LcLaw (c : ℝ) (ν : ProbabilityMeasure (D 1 ℝ)) : Measure (NonemptyCompacts ClosedDisk) :=
  (igExcursionLaw c ν).map paperCadlagCompacts
/-- The limit for `c = ∞`: the law of the Brownian triangulation. -/
noncomputable def LinftyLaw : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  brownianTriangulationLaw

/-! ## Theorem 1.3 -/

/-- Theorem 1.3(i) (`thm:cvlam`), at `c = 0`. The joint limit is the law of the
diagonal pair of unit circles. The prefix bounds start at the first size at which
a positive prefix is possible. -/
theorem theorem1_3_i_zero (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hKinf : Tendsto K atTop atTop)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (L0Law.map fun L => (L, L))) := by sorry
theorem theorem1_3_i_pos._proof_1 : ∀ {c : ℝ} (ν : ProbabilityMeasure (D 1 ℝ)),
    IsProbabilityMeasure (LcLaw c ν) := by sorry
/-- Theorem 1.3(i) (`thm:cvlam`), at finite `c > 0`. The same excursion-coded
lamination appears in both coordinates, for every bridge law at parameter `c`. -/
theorem theorem1_3_i_pos (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 < c)
    (hKinf : Tendsto K atTop atTop)
    (hscale : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 c))
    (ν : ProbabilityMeasure (D 1 ℝ)) (hν : IsIGBridgeLaw c ν) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (ProbabilityMeasure.map
        ⟨LcLaw c ν, theorem1_3_i_pos._proof_1 ν⟩
        (fun L => (L, L)))) := by sorry
/-- Theorem 1.3(ii) (`thm:cvlam`). When both ratios diverge, the joint limit
is the diagonal law of the standard Brownian triangulation. -/
theorem theorem1_3_ii (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    (hleft : Tendsto (fun n : ℕ => (K n : ℝ) / Real.sqrt (n : ℝ)) atTop atTop)
    (hright : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop atTop) :
    Tendsto (fun n => forestPartitionLaw n (K n)) atTop
      (𝓝 (LinftyLaw.map fun L => (L, L))) := by sorry
/-- Theorem 1.3(iii) (`thm:cvlam`), forest marginal. A finite limit of the
complementary ratio gives the standard Brownian triangulation. -/
theorem theorem1_3_iii_forest (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 c)) :
    Tendsto (fun n => forestLaw n (K n)) atTop (𝓝 LinftyLaw) := by sorry
/-- Theorem 1.3(iii) (`thm:cvlam`), dotted partition marginal. The limit at
`c = 0` is the unit circle, and at `c > 0` it is the excursion coding for
every bridge law at parameter `c`. -/
theorem theorem1_3_iii_partition (K : ℕ → ℕ)
    (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {c : ℝ} (hc : 0 ≤ c)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) - (K n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 c)) :
    (c = 0 → Tendsto (fun n => partitionLaw n (K n)) atTop (𝓝 L0Law)) ∧
      (0 < c → ∀ (ν : ProbabilityMeasure (D 1 ℝ)), IsIGBridgeLaw c ν →
        Tendsto (fun n => partitionLaw n (K n)) atTop
          (𝓝 (⟨LcLaw c ν, theorem1_3_i_pos._proof_1 ν⟩ :
            ProbabilityMeasure (NonemptyCompacts ClosedDisk)))) := by sorry

/-! ## Companions: existence of the laws, measurability of the codings -/

/-- Existence and uniqueness of the càdlàg Lévy law with exponent `eq:Levyc`. -/
theorem exists_unique_igLevyLaw (c : ℝ) (hc : 0 < c) :
    ∃! μ : ProbabilityMeasure DLoc, IsIGLevyLaw c μ := by sorry
/-- Existence and uniqueness of the pinned unit bridge law characterized by `eq:lawbridge`. -/
theorem exists_unique_igBridgeLaw (c : ℝ) (hc : 0 < c) :
    ∃! ν : ProbabilityMeasure (D 1 ℝ), IsIGBridgeLaw c ν := by sorry
/-- Companion of the construction of `X^exc` (Section 3.2): the paper's Vervaat transform is
almost everywhere measurable under the bridge law, so `igExcursionLaw` is the genuine
pushforward. (In Mathlib, `Measure.map` of a map that is not a.e. measurable is junk.) -/
theorem aemeasurable_paperVervaat {c : ℝ} (hc : 0 < c) {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    AEMeasurable paperVervaat (ν : Measure (D 1 ℝ)) := by sorry
/-- Companion of the definition of `L_c` (Section 4.1): the coding map `Z ↦ L(Z)` is almost
everywhere measurable under the law of `X^exc`, so `LcLaw` is the genuine law of `L(X^exc)`. -/
theorem aemeasurable_paperCadlagCompacts {c : ℝ} (hc : 0 < c) {ν : ProbabilityMeasure (D 1 ℝ)}
    (hν : IsIGBridgeLaw c ν) :
    AEMeasurable paperCadlagCompacts (igExcursionLaw c ν) := by sorry
end MinimalFactorizationsLongCycle

/-! ## Bitype offspring rows and conditioned bridges -/

namespace BGW.Multitype.TwoType
/-- The two vertex types: black (`even`) and white (`odd`). -/
inductive VertexType where
  | even
  | odd
  deriving DecidableEq
namespace LongCycleFactorization
/-- The weight `e^{-p} (p e^{-p})^k (k+1)^k / (k+1)!` of `k` children, for a parameter `p`. -/
noncomputable def row (p : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal (Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ k *
    (((k : ℝ) + 1) ^ k / (k + 1).factorial))
/-- The parameters `A/(N+A)` (black) and `N/(N+A)` (white) for `N` black and `A` white vertices. -/
noncomputable def parameter (N A : ℕ) : VertexType → ℝ≥0
  | .even => (A : ℝ≥0) / (N + A : ℕ)
  | .odd => (N : ℝ≥0) / (N + A : ℕ)
/-- The offspring rows for `N` black and `A` white vertices. -/
noncomputable def rows (N A : ℕ) (c : VertexType) : ℕ → ℝ≥0 :=
  row (parameter N A c)
theorem subcriticalRowPMF._proof_1 : ∀ p < (1 : ℝ≥0), HasSum (fun k : ℕ => (row p k : ℝ≥0∞)) 1 := by sorry
/-- The row of parameter `p < 1`, as a probability distribution. -/
noncomputable def subcriticalRowPMF (p : ℝ≥0) (hp : p < 1) : PMF ℕ :=
  ⟨fun k => (row p k : ℝ≥0∞), subcriticalRowPMF._proof_1 p hp⟩
/-- The row of parameter `p` as a probability distribution; the Dirac mass at `0` for `p ≥ 1`. -/
noncomputable def rowPMF (p : ℝ≥0) : PMF ℕ :=
  if hp : p < 1 then subcriticalRowPMF p hp else PMF.pure 0
end LongCycleFactorization
end BGW.Multitype.TwoType

namespace BGW.Probability.BridgeConvergence
/-- The mean `∑ k μ(k)`. -/
noncomputable def stepMean (μ : PMF ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (μ k).toReal
/-- The second moment `∑ k² μ(k)`. -/
noncomputable def stepSecondMoment (μ : PMF ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ 2 * (μ k).toReal
/-- The variance of `μ`. -/
noncomputable def stepVariance (μ : PMF ℕ) : ℝ :=
  stepSecondMoment μ - stepMean μ ^ 2
end BGW.Probability.BridgeConvergence
namespace BGW.Multitype.TwoType.LongCycleFactorization
open BGW.Probability.BridgeConvergence
/-- The variance of the row of parameter `p`. -/
noncomputable def variance (p : ℝ≥0) : ℝ := stepVariance (rowPMF p)
end BGW.Multitype.TwoType.LongCycleFactorization

namespace MinimalFactorizationsLongCycle
open BGW.Multitype.TwoType
/-- The offspring weights `μ•_n` (black, `.even`) and `μ°_n` (white, `.odd`) of `eq:mubn_mucn`. -/
noncomputable def paperOffspringWeights (n K : ℕ) : VertexType → ℕ → ℝ≥0 :=
  LongCycleFactorization.rows (n - K) (K + 1)
/-- The offspring variances `(σ•_n)²` and `(σ°_n)²` of Lemma 3.5. -/
noncomputable def paperOffspringVariance (n K : ℕ) (color : VertexType) : ℝ :=
  LongCycleFactorization.variance (LongCycleFactorization.parameter (n - K) (K + 1) color)
/-- The white scale `D°_n = σ°_n √K_n` of Lemmas 3.10 and 4.11. -/
noncomputable def paperWhiteScale (n K : ℕ) : ℝ :=
  Real.sqrt (paperOffspringVariance n K .odd * K)
end MinimalFactorizationsLongCycle

namespace BGW.Probability.WeightedBridge
/-- The sequences of `n` nonnegative integers with sum `m`. -/
def Bridge (n m : ℕ) := {x : Fin n → ℕ // ∑ i, x i = m}
/-- Each term is at most the sum. -/
theorem step_le {n m : ℕ} (p : Bridge n m) (i : Fin n) : p.val i ≤ m := by sorry
theorem instFintypeBridge._proof_2 : ∀ (n m : ℕ) (p : Bridge n m) (i : Fin n), p.val i < m.succ := by sorry
theorem instFintypeBridge._proof_1 : ∀ (n m : ℕ), Function.Injective fun (p : Bridge n m) (i : Fin n) =>
    (⟨p.val i, Nat.lt_succ_of_le (step_le p i)⟩ : Fin (m + 1)) := by sorry
/-- There are finitely many such sequences. -/
noncomputable def instFintypeBridge (n m : ℕ) : Fintype (Bridge n m) :=
  Fintype.ofInjective (fun p i => (⟨p.val i, instFintypeBridge._proof_2 n m p i⟩ : Fin (m + 1)))
    (instFintypeBridge._proof_1 n m)
attribute [instance] instFintypeBridge
/-- The weight `∏ w(x_i)`. -/
def weight {n m : ℕ} (w : ℕ → ℝ≥0) (p : Bridge n m) : ℝ≥0 :=
  ∏ i, w (p.val i)
/-- The total weight of the sequences of `n` terms with sum `m`. -/
noncomputable def normalizer (w : ℕ → ℝ≥0) (n m : ℕ) : ℝ≥0 :=
  ∑ p : Bridge n m, weight w p
end BGW.Probability.WeightedBridge

namespace BGW.Multitype.TwoType
/-- The sequences of `n` pairs of nonnegative integers with sums `a` and `b`. -/
def TwoCoordinateBridge (n a b : ℕ) :=
  {x : Fin n → ℕ × ℕ // (∑ i, (x i).1) = a ∧ (∑ i, (x i).2) = b}
theorem fintypeTwoCoordinateBridge._proof_3 : ∀ (n a b : ℕ) (p : TwoCoordinateBridge n a b) (i : Fin n),
    (p.val i).1 < a.succ := by sorry
theorem fintypeTwoCoordinateBridge._proof_4 : ∀ (n a b : ℕ) (p : TwoCoordinateBridge n a b) (i : Fin n),
    (p.val i).2 < b.succ := by sorry
theorem fintypeTwoCoordinateBridge._proof_5 : ∀ (n a b : ℕ) ⦃p q : TwoCoordinateBridge n a b⦄,
    ((fun i : Fin n => ((⟨(p.val i).1, fintypeTwoCoordinateBridge._proof_3 n a b p i⟩ : Fin (a + 1)),
        (⟨(p.val i).2, fintypeTwoCoordinateBridge._proof_4 n a b p i⟩ : Fin (b + 1)))) =
      fun i : Fin n => ((⟨(q.val i).1, fintypeTwoCoordinateBridge._proof_3 n a b q i⟩ : Fin (a + 1)),
        (⟨(q.val i).2, fintypeTwoCoordinateBridge._proof_4 n a b q i⟩ : Fin (b + 1)))) →
      @Eq {x : Fin n → ℕ × ℕ // (∑ i, (x i).1) = a ∧ (∑ i, (x i).2) = b} p q := by sorry
/-- There are finitely many such sequences. -/
noncomputable def fintypeTwoCoordinateBridge (n a b : ℕ) : Fintype (TwoCoordinateBridge n a b) :=
  let e : TwoCoordinateBridge n a b → (Fin n → Fin (a + 1) × Fin (b + 1)) := fun p i =>
    (⟨(p.val i).1, fintypeTwoCoordinateBridge._proof_3 n a b p i⟩,
      ⟨(p.val i).2, fintypeTwoCoordinateBridge._proof_4 n a b p i⟩)
  Fintype.ofInjective e (fintypeTwoCoordinateBridge._proof_5 n a b)
attribute [instance] fintypeTwoCoordinateBridge
/-- The weight `w•(x) Z°(x, y)` of a pair `(x, y)` for a black parent with `x` white
children. The white children have `y` black children in total, so the residual walk uses
the increment `y - 1`. The normalizer `Z°(x, y)` sums the products of white offspring
weights over the ways to distribute the `y` black grandchildren among the `x` white children. -/
noncomputable def twoCoordinateStepWeight (w : VertexType → ℕ → ℝ≥0) (x : ℕ × ℕ) : ℝ≥0 :=
  w .even x.1 * BGW.Probability.WeightedBridge.normalizer (w .odd) x.1 x.2
/-- The weight of a sequence of pairs: the product of the weights of its pairs. -/
noncomputable def twoCoordinateWeight {n a b : ℕ} (w : VertexType → ℕ → ℝ≥0)
    (p : TwoCoordinateBridge n a b) : ℝ≥0 :=
  ∏ i, twoCoordinateStepWeight w (p.val i)
/-- The total weight of the sequences of `n` pairs with sums `a` and `b`. -/
noncomputable def twoCoordinateNormalizer (w : VertexType → ℕ → ℝ≥0) (n a b : ℕ) : ℝ≥0 :=
  ∑ p : TwoCoordinateBridge n a b, twoCoordinateWeight w p
/-- The law on the sequences of `n` pairs with sums `a` and `b` proportional to their weights. -/
noncomputable def twoCoordinateLaw (w : VertexType → ℕ → ℝ≥0) (n a b : ℕ)
    (h : 0 < twoCoordinateNormalizer w n a b) : PMF (TwoCoordinateBridge n a b) :=
  BGW.Probability.weightedFinitePMFNNReal _ h
end BGW.Multitype.TwoType

namespace BGW.Probability.BridgeConvergence
/-- The sequence `x` of length `n`, extended by zeros. -/
def extendIncrements {n : ℕ} (x : Fin n → ℕ) : ℕ → ℕ :=
  fun i => if hi : i < n then x ⟨i, hi⟩ else 0
theorem linearPath._proof_1 : ∀ (c : ℝ), Continuous fun t : Set.Icc (0 : ℝ) 1 => c * (t : ℝ) := by sorry
/-- The path `t ↦ ct` on `[0,1]`. -/
noncomputable def linearPath (c : ℝ) : D 1 ℝ :=
  BGW.Skorokhod.ofContinuous ⟨fun t => c * (t : ℝ), linearPath._proof_1 c⟩
theorem driftPath._proof_1 : ∀ (c : ℝ) (x : D 1 ℝ), IsCadlag (⇑x - ⇑(linearPath c)) := by sorry
/-- The path `t ↦ x(t) - ct`. -/
noncomputable def driftPath (c : ℝ) (x : D 1 ℝ) : D 1 ℝ :=
  ⟨fun t => x t - linearPath c t, driftPath._proof_1 c x⟩
end BGW.Probability.BridgeConvergence

namespace BGW.Multitype.TwoType
open BGW.Probability.BridgeConvergence
/-- A sequence of `N` pairs, extended by `(0,0)`. -/
def extendTwoCoordinateIncrements {N A B : ℕ} (p : TwoCoordinateBridge N A B) :
    ℕ → ℕ × ℕ := fun i =>
  (extendIncrements (fun k => (p.val k).1) i,
    extendIncrements (fun k => (p.val k).2) i)
/-- The residual path `t ↦ B̄_{⌊Nt⌋} / D`, with `B̄_i = ∑_{j < i} (y_j - 1)` for the pairs `(x_j, y_j)`. -/
noncomputable def ordinaryResidualPath (N : ℕ) (Dcirc : ℝ)
    (x : ℕ → ℕ × ℕ) : D 1 ℝ :=
  realStepPath 1 N Dcirc
    (fun i => ((((x i).2 : ℤ) - 1 : ℤ) : ℝ))
/-- The clock path `t ↦ H̄_{⌊Nt⌋} / K - t`, with `H̄_i = ∑_{j < i} x_j`. -/
noncomputable def clockPath (N K : ℕ) (x : ℕ → ℕ × ℕ) : D 1 ℝ :=
  driftPath 1 (realStepPath 1 N K (fun i => ((x i).1 : ℝ)))
/-- The clock error `sup_t |H̄_{⌊Nt⌋} / K - t|`. -/
noncomputable def clockError (N K : ℕ) (x : ℕ → ℕ × ℕ) : ℝ :=
  ⨆ t, |clockPath N K x t|
/-- The pair formed by the residual path and the clock error. -/
noncomputable def ordinaryResidualClockObservation (N K : ℕ) (Dcirc : ℝ)
    (x : ℕ → ℕ × ℕ) : D 1 ℝ × ℝ :=
  (ordinaryResidualPath N Dcirc x, clockError N K x)
theorem ordinaryResidualClockLaw._proof_1 : ∀ (w : ℕ → VertexType → ℕ → ℝ≥0) (N A K : ℕ → ℕ) (Dcirc : ℕ → ℝ)
    (n : ℕ) (hpos : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1)),
    IsProbabilityMeasure (@Measure.map _ _ ⊤ _
      (fun p : TwoCoordinateBridge (N n) (A n) (N n - 1) =>
        ordinaryResidualClockObservation (N n) (K n) (Dcirc n) (extendTwoCoordinateIncrements p))
      (@PMF.toMeasure _ ⊤ (twoCoordinateLaw (w n) (N n) (A n) (N n - 1) hpos))) := by sorry
/-- The joint law of the residual path and of the clock error, for `N` pairs with sums `A` and
`N - 1`, under the law `twoCoordinateLaw`. -/
noncomputable def ordinaryResidualClockLaw (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A K : ℕ → ℕ) (Dcirc : ℕ → ℝ) (n : ℕ)
    (_hN : 0 < N n)
    (hpos : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1)) :
    ProbabilityMeasure (D 1 ℝ × ℝ) :=
  let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
  ⟨(twoCoordinateLaw (w n) (N n) (A n) (N n - 1) hpos).toMeasure.map
    (fun p => ordinaryResidualClockObservation (N n) (K n) (Dcirc n)
      (extendTwoCoordinateIncrements p)), ordinaryResidualClockLaw._proof_1 w N A K Dcirc n hpos⟩
theorem pairedPath._proof_2 : ∀ {T : ℝ} (f g : D T ℝ), IsCadlag fun x : Set.Icc (0 : ℝ) T => (f x, g x) := by sorry
/-- The path `t ↦ (f(t), g(t))`. -/
def pairedPath {T : ℝ} (f g : D T ℝ) : D T (ℝ × ℝ) :=
  ⟨fun t => (f t, g t), pairedPath._proof_2 f g⟩
theorem bridgeAddPath._proof_1 : ∀ (α : ℝ), Continuous fun q : ℝ × ℝ => q.2 + α * q.1 := by sorry
/-- The path `t ↦ g(t) + α f(t)`, for `p = (f, g)`. -/
noncomputable def bridgeAddPath (α : ℝ) (p : D 1 ℝ × D 1 ℝ) : D 1 ℝ :=
  D.postcomp ⟨fun q : ℝ × ℝ => q.2 + α * q.1, bridgeAddPath._proof_1 α⟩ (pairedPath p.1 p.2)
end BGW.Multitype.TwoType

namespace BGW.ContinuumTrees.BrownianD
theorem wienerPathLaw._proof_1 : ContinuousConstSMul ℝ ℝ := by sorry
attribute [local instance high] wienerPathLaw._proof_1 in
theorem bridgeD._proof_1 : ∀ (c : ℝ≥0), IsProbabilityMeasure (Measure.map
    (fun g : C(unitInterval, ℝ) => BGW.Skorokhod.ofContinuous (T := 1) ((c : ℝ) • g))
    (BrownianBridge.law : Measure C(unitInterval, ℝ))) := by sorry
attribute [local instance high] wienerPathLaw._proof_1 in
/-- The law of `c` times the standard Brownian bridge, on `D([0,1], ℝ)`. -/
noncomputable def bridgeD (c : ℝ≥0) : ProbabilityMeasure (D 1 ℝ) :=
  ⟨Measure.map (fun g : C(unitInterval, ℝ) => BGW.Skorokhod.ofContinuous (T := 1) ((c : ℝ) • g))
    (BrownianBridge.law : Measure C(unitInterval, ℝ)), bridgeD._proof_1 c⟩
end BGW.ContinuumTrees.BrownianD

/-! ## Corollary 4.14 -/

namespace MinimalFactorizationsLongCycle
open BGW.Multitype.TwoType BGW.ContinuumTrees.BrownianD
theorem paperBridgePathLaw._proof_1 : ∀ (n K : ℕ), K < n →
    0 < twoCoordinateNormalizer (paperOffspringWeights n K) (n - K) (K + 1) (n - K - 1) := by sorry
theorem paperBridgePathClockLaw._proof_1 :
    IsProbabilityMeasure (Measure.dirac (realStepPath 1 0 1 (fun _ => 0), (0 : ℝ))) := by sorry
/-- The joint law of `B̄/D°_n` and of the clock error `sup_t |H̄_{⌊(n-K)t⌋}/K - t|` for `n - K` pairs
with sums `K + 1` and `n - K - 1`, under the offspring rows `paperOffspringWeights n K`: this is the
conditioning of Corollary 4.14. A point mass if `K ≥ n`. -/
noncomputable def paperBridgePathClockLaw (n K : ℕ) : ProbabilityMeasure (D 1 ℝ × ℝ) :=
  if h : K < n then
    ordinaryResidualClockLaw (fun _ => paperOffspringWeights n K) (fun _ => n - K)
      (fun _ => K + 1) (fun _ => K) (fun _ => paperWhiteScale n K)
      n (Nat.sub_pos_of_lt h) (paperBridgePathLaw._proof_1 n K h)
  else ⟨Measure.dirac (realStepPath 1 0 1 (fun _ => 0), 0), paperBridgePathClockLaw._proof_1⟩
/-- Corrected Corollary 4.14 (`cor:cvjointe`). The conditioned residual
scaled by `D°_n` converges to `X^br + √(γ/(1-γ)) W^br`, jointly with
the clock error converging to zero. The bridge coefficient at `γ = 0` is zero.
The library formulation takes the joint bridge limit as an input.
Proved in `bgw` as `BGW.Multitype.TwoType.ordinaryJointClock_tendsto`. -/
theorem corollary4_14 (K : ℕ → ℕ) (hK : ∀ n ≥ 2, 1 ≤ K n ∧ K n ≤ n - 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ)) :
    Tendsto (fun n => paperBridgePathClockLaw n (K n)) atTop
      (𝓝 ((((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath (Real.sqrt (γ / (1 - γ))))).prod
        (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) := by sorry
end MinimalFactorizationsLongCycle
