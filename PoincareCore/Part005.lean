/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 Archon Horizon. All rights reserved.
Released under Apache 2.0 license. -/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.PartialSups
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Bases
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Sequences
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Sum
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Perfect
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => ContinuousOn
local notation:max "Qe" => ContDiffOn
local notation:max "Qf" => HasDerivAt
local notation:max "Qg" => NontriviallyNormedField
local notation:max "Qh" => IsCompact
local notation:max "Qi" => DifferentiableAt
local notation:max "Qj" => Continuous
local notation:max "Qk" => EuclideanSpace
local notation:max "Ql" => TangentSpace
local notation:max "Qm" => MeasurableSet
local notation:max "Qn" => InnerProductSpace
local notation:max "Qo" => HasFDerivAt
local notation:max "Qp" => OpenPartialHomeomorph
local notation:max "Qq" => MeasurableSpace
local notation:max "Qr" => ContinuousAt
local notation:max "Qs" => ContDiffAt
local notation:max "Qt" => ContDiff
local notation:max "Qu" => SeminormedAddCommGroup
local notation:max "Qv" => TendstoUniformlyOn
local notation:max "Qw" => IntervalIntegrable
local notation:max "Qx" => ChartedSpace
local notation:max "Qy" => PartialDiffeomorph
local notation:max "Qz" => ModelWithCorners
local notation:max "Ja" => CompleteSpace
local notation:max "Jb" => HasCompactSupport
local notation:max "Jc" => UniqueDiffOn
local notation:max "Jd" => DecidableEq
local notation:max "Je" => PseudoMetricSpace
local notation:max "Jf" => OrthonormalBasis
local notation:max "Jg" => ContinuousMultilinearMap
local notation:max "Jh" => HasFDerivWithinAt
local notation:max "Ji" => LocallyCompactSpace
local notation:max "Jj" => BorelSpace
local notation:max "Jk" => MDifferentiableAt
local notation:max "Jl" => LipschitzOnWith
local notation:max "Jm" => ContinuousWithinAt
local notation:max "Jn" => IsManifold
local notation:max "Jo" => StrictMono
local notation:max "Jp" => OpensMeasurableSpace
local notation:max "Jq" => HasDerivWithinAt
local notation:max "Jr" => Measurable
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
open Set
open scoped ContDiff
namespace PoincareMT.M32
variable {𝕜 : Type*} [Qg 𝕜]
  {E F G : Type*}
  [Qa E] [Qc 𝕜 E]
  [Qa F] [Qc 𝕜 F]
  [Qa G] [Qc 𝕜 G]
theorem xXl
    (g : G →ᴬ[𝕜] E) {f : E → F} {s : Set E} {n : ℕ∞ω}
    (hf : Qe 𝕜 n f s) (hs : Jc 𝕜 s)
    (hpre : Jc 𝕜 (g ⁻¹' s)) {x : G} (hx : g x ∈ s)
    {i : ℕ} (hi : i ≤ n) :
    iteratedFDerivWithin 𝕜 i (f ∘ g) (g ⁻¹' s) x =
      (iteratedFDerivWithin 𝕜 i f s (g x)).compContinuousLinearMap
        (fun _ => g.contLinear) :=
  (((hf.of_le hi).ftaylorSeriesWithin hs).comp_continuousAffineMap g
    |>.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hpre hx).symm
theorem flM
    {f : G × E → F} {J : Set G} {U : Set E} {n : ℕ∞ω}
    (hf : Qe 𝕜 n f (J ×ˢ U)) (hJ : Jc 𝕜 J) (hU : IsOpen U)
    {t : G} (ht : t ∈ J) {x : E} (hx : x ∈ U) {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv 𝕜 i (fun y => f (t, y)) x =
      (iteratedFDerivWithin 𝕜 i f (J ×ˢ U) (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr 𝕜 G E) := by
  let g : E →ᴬ[𝕜] G × E :=
    (ContinuousAffineMap.const 𝕜 E t).prod (ContinuousAffineMap.id 𝕜 E)
  have hpre : g ⁻¹' (J ×ˢ U) = U := by
    ext y
    simp [g, ht]
  have aj7 : g.contLinear = ContinuousLinearMap.inr 𝕜 G E := by
    ext v <;> rfl
  have lPR : Jc 𝕜 (g ⁻¹' (J ×ˢ U)) := by
    rw [hpre]
    exact hU.uniqueDiffOn
  have h := xXl g hf (hJ.prod hU.uniqueDiffOn)
    lPR (show g x ∈ J ×ˢ U from ⟨ht, hx⟩) hi
  rw [hpre, iteratedFDerivWithin_of_isOpen i hU hx, aj7] at h
  exact h
end PoincareMT.M32
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe uE uH uM uA
namespace PoincareMT.M32
variable {E : Type uE} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [Qb H]
  {I : Qz ℝ E H} {M : Type uM} [Qb M]
  [T2Space M] [Qx H M] [Jn I ∞ M]
theorem xSO {K : Set M} (hK : Qh K)
    {α : Type uA} (U : α → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∃ (s : Finset K) (c : s → α) (V : Set M), IsOpen V ∧ K ⊆ V ∧
      ∃ ρ : SmoothPartitionOfUnity s I M V,
        (∀ i, Jb (ρ i : M → ℝ)) ∧
        (∀ i, tsupport (ρ i : M → ℝ) ⊆ U (c i)) := by
  classical
  have hex (x : K) : ∃ i, (x : M) ∈ U i := mem_iUnion.mp (hcover x.property)
  choose c hc using hex
  have hb (x : K) : ∃ b : SmoothBumpFunction I (x : M),
      tsupport b ⊆ U (c x) := by
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I)
      (x : M)).mem_iff.mp ((hU (c x)).mem_nhds (hc x))
    exact ⟨b, hb⟩
  choose b hb using hb
  let W : K → Set M := fun x => interior {y | b x y = 1}
  have hW (x : K) : (x : M) ∈ W x :=
    mem_interior_iff_mem_nhds.mpr (b x).eventuallyEq_one
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hW ⟨x, hx⟩⟩)
  let V := ⋃ i : s, W i.val
  have hKV : K ⊆ V := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  let B : BumpCovering s M V :=
    { toFun := fun i => ⟨b i.val, (b i.val).continuous⟩
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun i x => (b i.val).nonneg
      le_one' := fun i x => (b i.val).le_one
      eventuallyEq_one' := by
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact ⟨i, mem_interior_iff_mem_nhds.mp hi⟩ }
  let ρ := B.toSmoothPartitionOfUnity (fun i => (b i.val).contMDiff)
  have hsub (i : s) : tsupport (ρ i : M → ℝ) ⊆ tsupport (b i.val) :=
    closure_mono (B.support_toPartitionOfUnity_subset i)
  refine ⟨s, fun i => c i.val, V, isOpen_iUnion (fun _ => isOpen_interior), hKV,
    ρ, fun i => ?_, fun i => (hsub i).trans (hb i.val)⟩
  exact (b i.val).hasCompactSupport.mono' ((subset_tsupport (ρ i)).trans (hsub i))
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M32
theorem gFy
    {F M : Type*} [Qa F] [Qc ℝ F] [Qb M]
    [Qx F M] [Jn 𝓘(ℝ, F) ∞ M]
    {E : Type*} [Qa E] [Qc ℝ E]
    (q : M) {φ : E → M} {x : E}
    (hφ : Jk 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)
    (hq : φ x ∈ (extChartAt 𝓘(ℝ, F) q).source) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) q).symm
      ((extChartAt 𝓘(ℝ, F) q) (φ x))).comp
        (fderiv ℝ ((extChartAt 𝓘(ℝ, F) q) ∘ φ) x) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x := by
  let c := extChartAt 𝓘(ℝ, F) q
  have hc : Jk 𝓘(ℝ, F) 𝓘(ℝ, F) c (φ x) :=
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, F)) (x := q) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source q).mem_nhds hq)).mdifferentiableAt (by simp)
  have hci : Jk 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c (φ x)) :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) q (c.map_source hq)).contMDiffAt
      (extChartAt_target_mem_nhds' (c.map_source hq))).mdifferentiableAt (by simp)
  have hlocal : c.symm ∘ (c ∘ φ) =ᶠ[𝓝 x] φ := by
    filter_upwards [hφ.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source q).mem_nhds hq)] with y hy
    exact c.left_inv hy
  have hd := mfderiv_comp x hci (hc.comp x hφ)
  rw [mfderiv_eq_fderiv] at hd
  exact hd.symm.trans hlocal.mfderiv_eq
end PoincareMT.M32
end
section
open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace
namespace PoincareMT.M32
private theorem lDh
    {𝕜 E F G : Type*} [Qg 𝕜]
    [Qa E] [Qc 𝕜 E]
    [Qa F] [Qc 𝕜 F]
    [Qa G] [Qc 𝕜 G]
    {f : E × F → G} (hf : Qt 𝕜 ∞ f) (m : ℕ) :
    Qt 𝕜 ∞ (fun z : E × F => iteratedFDeriv 𝕜 m (fun y => f (z.1, y)) z.2) := by
  induction m with
  | zero =>
    let e := (continuousMultilinearCurryFin0 𝕜 F G).symm.toContinuousLinearEquiv
    exact e.toContinuousLinearMap.contDiff.comp hf
  | succ m ih =>
    let e := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => F) G).symm
    have h : Qt 𝕜 ∞ (fun p : E × F =>
        fderiv 𝕜 (fun y : F => iteratedFDeriv 𝕜 m (fun w => f (p.1, w)) y) p.2) :=
      (ih.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv
      (f := fun (p : E × F) (y : F) => iteratedFDeriv 𝕜 m (fun w => f (p.1, w)) y)
      (g := fun p : E × F => p.2) contDiff_snd (by simp)
    convert! e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp h using 1
variable {E : Type*} [Qa E] [Qn ℝ E]
private theorem isM :
    Qt ℝ ∞ (fun z : E × (E × ℝ) => (stereoInvFunAux z.1 z.2.1, z.2.2)) := by
  have hn : Qt ℝ ∞ (fun z : E × (E × ℝ) => ‖z.2.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd.fst
  have hs : Qt ℝ ∞ (fun z : E × (E × ℝ) => stereoInvFunAux z.1 z.2.1) :=
    ((hn.add contDiff_const).inv (fun z => by positivity)).smul
      ((contDiff_const.smul contDiff_snd.fst).add ((hn.sub contDiff_const).smul contDiff_fst))
  exact hs.prodMk contDiff_snd.snd
private theorem lPU [FiniteDimensional ℝ E]
    (R S : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : E) (z : E × ℝ),
      ‖v‖ ≤ 1 → ‖z.1‖ ≤ R → z.2 ∈ Icc (-S) S →
      ‖iteratedFDeriv ℝ m (fun y : E × ℝ => (stereoInvFunAux v y.1, y.2)) z‖ ≤ C := by
  have hc := lDh (isM (E := E)) m
  have hcompact := (isCompact_closedBall (0 : E) 1).prod
    ((isCompact_closedBall (0 : E) R).prod (isCompact_Icc (a := -S) (b := S)))
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hc.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro v z hv hz hs
  apply (hC (v, z) ?_).trans (le_max_left _ _)
  exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hv,
    by simpa only [mem_closedBall, dist_zero_right] using hz, hs⟩
theorem lNu [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (R S : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : sphere (0 : E) 1,
      ∀ x : Qk ℝ (Fin n) × ℝ,
        ‖x.1‖ ≤ R → x.2 ∈ Icc (-S) S →
        ‖iteratedFDeriv ℝ m (fun y : Qk ℝ (Fin n) × ℝ =>
          (((chartAt (Qk ℝ (Fin n)) q).symm y.1 : E), y.2)) x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := lPU (E := E) R S m
  refine ⟨C, hC, ?_⟩
  intro q x hx hs
  let v : sphere (0 : E) 1 := -q
  let U : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] Qk ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  let L : Qk ℝ (Fin n) →ₗᵢ[ℝ] E :=
    (ℝ ∙ (v : E))ᗮ.subtypeₗᵢ.comp U.symm.toLinearIsometry
  let A : (Qk ℝ (Fin n) × ℝ) →L[ℝ] (E × ℝ) :=
    L.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
  have heq : (fun y : Qk ℝ (Fin n) × ℝ =>
      (((chartAt (Qk ℝ (Fin n)) q).symm y.1 : E), y.2)) =
      (fun y : E × ℝ => (stereoInvFunAux (v : E) y.1, y.2)) ∘ A := by
    funext y
    apply Prod.ext _ rfl
    change ((stereographic' n v).symm y.1 : E) = stereoInvFunAux (v : E) (L y.1)
    simpa [stereoInvFunAux, smul_add, L, U] using stereographic'_symm_apply v y.1
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(L y.1, y.2)‖ ≤ 1 * ‖y‖
    simp only [Prod.norm_def, L.norm_map, one_mul, le_refl]
  have hreg : Qt ℝ ∞ (fun y : E × ℝ => (stereoInvFunAux (v : E) y.1, y.2)) :=
    isM.comp (contDiff_const.prodMk contDiff_id)
  rw [heq, A.iteratedFDeriv_comp_right hreg x (by exact_mod_cast le_top)]
  have hcomp :
      ‖(iteratedFDeriv ℝ m (fun y : E × ℝ => (stereoInvFunAux (v : E) y.1, y.2))
        (A x)).compContinuousLinearMap (fun _ : Fin m => A)‖ ≤
      ‖iteratedFDeriv ℝ m (fun y : E × ℝ => (stereoInvFunAux (v : E) y.1, y.2))
        (A x)‖ * ‖A‖ ^ m := by
    simpa using (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ m (fun y : E × ℝ => (stereoInvFunAux (v : E) y.1, y.2))
        (A x)) (fun _ : Fin m => A))
  apply hcomp.trans
  have hbase := hb (v : E) (A x) (norm_eq_of_mem_sphere v).le
    ((L.norm_map x.1).trans_le hx) hs
  exact (mul_le_mul hbase (pow_le_pow_left₀ (norm_nonneg A) hA m)
    (pow_nonneg (norm_nonneg A) _) hC).trans_eq (by rw [one_pow, mul_one])
end PoincareMT.M32
end
section
open Filter Metric Set
open scoped Topology
namespace PoincareMT.M32
variable {X : Type*} [MetricSpace X] [ProperSpace X]
theorem xSb
    {p : X} {B : ℝ} {arc : ℕ → ℝ → X} {radius : ℕ → ℝ}
    (axB : ∀ i, dist (arc i 0) p ≤ B)
    (aao : Tendsto radius atTop atTop)
    (hdist : ∀ i s t, |s| ≤ radius i → |t| ≤ radius i →
      dist (arc i s) (arc i t) = |s - t|) :
    ∃ gamma : ℝ → X, Isometry gamma ∧ dist (gamma 0) p ≤ B ∧
      ∀ t : ℝ, Tendsto (fun i => arc i t)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (gamma t)) := by
  classical
  have hbounded : ∀ t : ℝ, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
      arc i t ∈ closedBall p (B + |t| + 1) := by
    intro t
    have hbound : ∀ᶠ i in atTop, arc i t ∈ closedBall p (B + |t| + 1) := by
      filter_upwards [aao.eventually_ge_atTop |t|,
        aao.eventually_ge_atTop |(0 : ℝ)|] with i ht hzero
      have hlen := hdist i t 0 ht hzero
      simp only [sub_zero] at hlen
      have htri := dist_triangle (arc i t) (arc i 0) p
      change dist (arc i t) p ≤ B + |t| + 1
      linarith [axB i]
    exact hbound.filter_mono Nat.hyperfilter_le_atTop
  have abE : ∀ t : ℝ, ∃ q : X,
      Tendsto (fun i => arc i t) (hyperfilter ℕ : Filter ℕ) (𝓝 q) := by
    intro t
    obtain ⟨q, _, hq⟩ := (isCompact_closedBall p (B + |t| + 1)).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun i => arc i t) (hbounded t)
    rw [Ultrafilter.coe_map] at hq
    exact ⟨q, hq⟩
  choose gamma kN using abE
  refine ⟨gamma, ?_, ?_, kN⟩
  · apply Isometry.of_dist_eq
    intro s t
    have hlim : Tendsto (fun i => dist (arc i s) (arc i t)) atTop (𝓝 |s - t|) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [aao.eventually_ge_atTop |s|,
        aao.eventually_ge_atTop |t|] with i hs ht
      exact (hdist i s t hs ht).symm
    rw [Real.dist_eq]
    exact tendsto_nhds_unique ((kN s).dist (kN t))
      (hlim.mono_left Nat.hyperfilter_le_atTop)
  · exact (isClosed_closedBall : IsClosed (closedBall p B)).mem_of_tendsto
      (kN 0) (Eventually.of_forall axB)
end PoincareMT.M32
end
section
open Set
namespace PoincareMT.M32
theorem pQf
    {X Y : Type*} [Qb X] [Qb Y]
    [T2Space X] [PreconnectedSpace X] (e : Qp X Y)
    (amp : ¬ Qh (univ : Set X))
    {A : Set Y} (hcompact : Qh A) (hopen : IsOpen A) (hne : A.Nonempty) :
    ¬ A ⊆ e.target := by
  intro hA
  have hc : Qh (e.symm '' A) :=
    hcompact.image_of_continuousOn (e.continuousOn_symm.mono hA)
  have ho : IsOpen (e.symm '' A) := e.isOpen_image_symm_of_subset_target hopen hA
  have heq : e.symm '' A = univ := IsClopen.eq_univ ⟨hc.isClosed, ho⟩ (hne.image e.symm)
  exact amp (heq ▸ hc)
end PoincareMT.M32
end
section
open Set
universe u v
namespace PoincareMT.M32
theorem xUk
    {M : Type u} {L : Type v} [Qb M] [Qb L]
    [T2Space M] [T2Space L] (E : Qp L M)
    {K : Set M} (hK : Qh K) (htarget : K ⊆ E.target) :
    Qh (E.symm '' K) ∧ E.symm '' K ⊆ E.source ∧
      interior (E.symm '' K) = E.symm '' interior K ∧
      frontier (E.symm '' K) = E.symm '' frontier K := by
  have hcompact : Qh (E.symm '' K) :=
    hK.image_of_continuousOn (E.symm.continuousOn.mono htarget)
  have hsource : E.symm '' K ⊆ E.source := by
    rintro x ⟨y, hy, rfl⟩
    exact E.map_target (htarget hy)
  have himage : E.IsImage (E.symm '' K) K := by
    intro x hx
    constructor
    · intro h
      exact ⟨E x, h, E.left_inv hx⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [E.right_inv (htarget hy)]
  refine ⟨hcompact, hsource, ?_, ?_⟩
  · have h := himage.interior.symm_image_eq
    rw [inter_eq_right.mpr (interior_subset.trans htarget),
      inter_eq_right.mpr (interior_subset.trans hsource)] at h
    exact h.symm
  · have h := himage.frontier.symm_image_eq
    rw [inter_eq_right.mpr (hK.isClosed.frontier_subset.trans htarget),
      inter_eq_right.mpr (hcompact.isClosed.frontier_subset.trans hsource)] at h
    exact h.symm
end PoincareMT.M32
end
section
open Set Filter
namespace PoincareMT.M32
theorem pPx
    {A B C I : Type*} [UniformSpace B] [UniformSpace C]
    {K : Set A} {l : Filter I} {f : A → B} {F : I → A → B} {g : B → C}
    (hK : Qh (f '' K)) (hg : ∀ y ∈ f '' K, Qr g y)
    (hF : Qv F f l K) :
    Qv (fun i x => g (F i x)) (fun x => g (f x)) l K := by
  intro r hr
  have iJ := hK.uniformContinuousAt_of_continuousAt g hg hr
  filter_upwards [hF _ iJ] with i hi x hx
  exact hi x hx (mem_image_of_mem f hx)
end PoincareMT.M32
end
section
open Set
universe u v
namespace PoincareMT.M32
theorem xU7
    {I : Type u} [Countable I] {Y : I → Type v}
    (D : ∀ i, Set (Y i)) (hD : ∀ i, (D i).Countable)
    (f : ∀ i, ℝ → Y i) (hf : ∀ i, Function.Injective (f i))
    {a b : ℝ} (hab : a < b) :
    ∃ t : ℝ, t ∈ Ioo a b ∧ ∀ i, f i t ∉ D i := by
  have hcount : (⋃ i, (f i) ⁻¹' D i).Countable :=
    countable_iUnion fun i => (hD i).preimage (hf i)
  obtain ⟨t, kO, ht⟩ := (hcount.dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr hab)
  refine ⟨t, ht, ?_⟩
  intro i hi
  exact kO (mem_iUnion.mpr ⟨i, hi⟩)
end PoincareMT.M32
end
section
open Filter
namespace PoincareMT.M32
theorem xVR {P : ℕ → Prop}
    (h : ∀ phi : ℕ → ℕ, Jo phi →
      ∃ psi : ℕ → ℕ, Jo psi ∧ ∀ᶠ k : ℕ in atTop, P (phi (psi k))) :
    ∀ᶠ k : ℕ in atTop, P k := by
  classical
  apply Classical.byContradiction
  intro hnot
  obtain ⟨phi, jw, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  obtain ⟨psi, _, adX⟩ := h phi jw
  obtain ⟨k, hk⟩ := adX.exists
  exact hbad (psi k) hk
end PoincareMT.M32
end
section
open Set
namespace PoincareMT.M32
theorem xYr {a b r : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : Qd f (Icc a b)) (ha : f a ≤ r) (hb : r ≤ f b) :
    ∃ c ∈ Icc a b, f c = r ∧ ∀ t ∈ Icc c b, r ≤ f t := by
  obtain ⟨c₀, hc₀, xZd⟩ := intermediate_value_Icc hab hf ⟨ha, hb⟩
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let K : Set (Icc a b) := {x | f x = r}
  have hK : Qh K := (isClosed_eq hf.domRestrict continuous_const).isCompact
  obtain ⟨c, hc, hmax⟩ := hK.exists_isMaxOn ⟨⟨c₀, hc₀⟩, xZd⟩
    (continuous_subtype_val : Qj (fun x : Icc a b => (x : ℝ))).continuousOn
  refine ⟨c, c.property, hc, ?_⟩
  intro t ht
  by_contra hnot
  have htr : f t < r := lt_of_not_ge hnot
  have hct : (c : ℝ) < t := by
    apply lt_of_le_of_ne ht.1
    intro heq
    have heq' : f t = r := heq ▸ hc
    exact htr.ne heq'
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc (c.property.1.trans ht.1) le_rfl
  obtain ⟨d, hd, hfd⟩ := intermediate_value_Icc ht.2 (hf.mono hsub) ⟨htr.le, hb⟩
  have hdc : d ≤ c := hmax (show (⟨d, hsub hd⟩ : Icc a b) ∈ K from hfd)
  exact (hct.trans_le hd.1).not_ge hdc
end PoincareMT.M32
end
section
namespace PoincareMT.M32
theorem xW5 (Good : ℝ → ℝ → ℝ → Prop)
    (hmono : ∀ {r d r' d' a : ℝ}, 0 < r → 0 < d →
      r ≤ r' → d ≤ d' → Good r d a → Good r' d' a)
    (hlocal : ∀ r d : ℝ, 0 < r → 0 < d →
      ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b → Good r d a) :
    ∃ h : ℝ → ℝ → ℝ,
      (∀ r d, 0 < r → 0 < d → 0 < h r d) ∧
      (∀ d, Monotone (fun r => h r d)) ∧
      (∀ r, Monotone (h r)) ∧
      (∀ r d a, 0 < r → 0 < d → 0 < a → a ≤ h r d → Good r d a) := by
  classical
  let dyadic (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have jWg (n : ℕ) : 0 < dyadic n := pow_pos (by norm_num) n
  choose b hb adX using fun n =>
    hlocal (dyadic n) (dyadic n) (jWg n) (jWg n)
  let c (n : ℕ) : ℝ := partialSups (α := ℝᵒᵈ) b n
  have hc (n : ℕ) : 0 < c n := by
    apply (partialSups_iff_forall (α := ℝᵒᵈ) (fun x : ℝ => 0 < x)
      (fun {_ _} => lt_min_iff)).2
    exact fun j _ => hb j
  have hcb (n : ℕ) : c n ≤ b n := le_partialSups (α := ℝᵒᵈ) b n
  have xZc : Antitone c := (partialSups (α := ℝᵒᵈ) b).monotone
  have eligible {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
      ∃ n : ℕ, dyadic n ≤ r ∧ dyadic n ≤ d := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hr hd)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, (hn.trans_le (min_le_left _ _)).le,
      (hn.trans_le (min_le_right _ _)).le⟩
  let index (r d : ℝ) (hp : 0 < r ∧ 0 < d) : ℕ :=
    Nat.find (eligible hp.1 hp.2)
  let h (r d : ℝ) : ℝ := if hp : 0 < r ∧ 0 < d then c (index r d hp) else 0
  have hnonneg (r d : ℝ) : 0 ≤ h r d := by
    dsimp only [h]
    split_ifs with hp
    · exact (hc _).le
    · exact le_rfl
  have dpv {r d r' d' : ℝ} (hrr : r ≤ r') (hdd : d ≤ d') :
      h r d ≤ h r' d' := by
    by_cases hp : 0 < r ∧ 0 < d
    · have hp' : 0 < r' ∧ 0 < d' := ⟨hp.1.trans_le hrr, hp.2.trans_le hdd⟩
      dsimp only [h]
      rw [dif_pos hp, dif_pos hp']
      apply xZc
      exact Nat.find_mono (fun n hn => ⟨hn.1.trans hrr, hn.2.trans hdd⟩)
    · simpa only [h, dif_neg hp] using hnonneg r' d'
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro r d hr hd
    have hp : 0 < r ∧ 0 < d := ⟨hr, hd⟩
    simpa only [h, dif_pos hp] using hc (index r d hp)
  · intro d r r' hrr
    exact dpv hrr le_rfl
  · intro r d d' hdd
    exact dpv le_rfl hdd
  · intro r d a hr hd ha hle
    let n := index r d ⟨hr, hd⟩
    have hn : dyadic n ≤ r ∧ dyadic n ≤ d := Nat.find_spec (eligible hr hd)
    have hp : 0 < r ∧ 0 < d := ⟨hr, hd⟩
    have hac : a ≤ c n := by simpa only [h, dif_pos hp] using hle
    exact hmono (jWg n) (jWg n) hn.1 hn.2
      (adX n a ha (hac.trans (hcb n)))
end PoincareMT.M32
end
section
open Set
namespace PoincareMT.M32
theorem gI1
    {X : Type*} [Qb X] [LocallyConnectedSpace X]
    {A : Set X} (hA : IsOpen A) (x : X) :
    frontier (connectedComponentIn A x) ⊆ frontier A := by
  by_cases hx : x ∈ A
  · have hC : IsOpen (connectedComponentIn A x) := hA.connectedComponentIn
    rw [hC.frontier_eq, hA.frontier_eq]
    intro y hy
    refine ⟨closure_mono (connectedComponentIn_subset A x) hy.1, ?_⟩
    intro hyA
    apply hy.2
    have cl5 : y ∈ closure
        (Subtype.val '' connectedComponent (⟨x, hx⟩ : A)) := by
      simpa only [connectedComponentIn_eq_image hx] using hy.1
    have fnY : (⟨y, hyA⟩ : A) ∈ closure (connectedComponent (⟨x, hx⟩ : A)) :=
      closure_subtype.mpr cl5
    rw [isClosed_connectedComponent.closure_eq] at fnY
    rw [connectedComponentIn_eq_image hx]
    exact ⟨⟨y, hyA⟩, fnY, rfl⟩
  · rw [connectedComponentIn_eq_empty hx]
    simp only [frontier_empty, empty_subset]
theorem pPq
    {X : Type*} [Qb X] [LocallyConnectedSpace X] [T2Space X]
    {S U K : Set X} (hS : IsClosed S)
    (aAc : ∀ K₀ : Set X, K₀ ⊆ U → (interior K₀).Nonempty →
      frontier K₀ ⊆ S → ¬ Qh K₀)
    (hK : Qh K) (hKU : K ⊆ U) {x : X} (hx : x ∉ S) :
    ∃ y ∈ connectedComponentIn Sᶜ x, y ∉ K := by
  classical
  by_contra hnone
  let C := connectedComponentIn Sᶜ x
  have hCK : C ⊆ K := by
    intro y hy
    by_contra hyK
    exact hnone ⟨y, hy, hyK⟩
  have hclosure : closure C ⊆ K := closure_minimal hCK hK.isClosed
  have hcompact : Qh (closure C) :=
    hK.of_isClosed_subset isClosed_closure hclosure
  have hC : IsOpen C := hS.isOpen_compl.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hinterior : (interior (closure C)).Nonempty :=
    ⟨x, interior_maximal subset_closure hC hxC⟩
  have afW : frontier C ⊆ S := by
    have h := gI1 hS.isOpen_compl x
    rw [frontier_compl] at h
    exact h.trans hS.frontier_subset
  exact aAc (closure C) (hclosure.trans hKU) hinterior
    (frontier_closure_subset.trans afW) hcompact
end PoincareMT.M32
end
section
open Set Filter Topology
universe u v
namespace PoincareMT.M32
theorem xTi
    {S : Type u} {X : Type v} [Qb S] [Qb X]
    [CompactSpace S] [ConnectedSpace S] [T2Space X] [ConnectedSpace X]
    (p : S → X) (hp : IsLocalHomeomorph p)
    (h : S → ℝ) (hh : Qj h)
    (hinj : Function.Injective (fun s => (p s, h s))) : Function.Bijective p := by
  classical
  let A : Set S := {s | ∀ t, p t = p s → h s ≤ h t}
  have bz7 : A.Nonempty := by
    obtain ⟨s, _, hmin⟩ := isCompact_univ.exists_isMinOn
      (univ_nonempty : (univ : Set S).Nonempty) hh.continuousOn
    exact ⟨s, fun t _ => hmin (mem_univ t)⟩
  have cy4 : IsClosed A := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    change ¬ ∀ t, p t = p s → h s ≤ h t at hs
    push Not at hs
    obtain ⟨t, hpt, hlt⟩ := hs
    obtain ⟨e, ht, he⟩ := hp t
    have htarget : p s ∈ e.target := by
      rw [← hpt, he]
      exact e.map_source ht
    have yQ : e.symm (p s) = t := by
      rw [← hpt, he]
      exact e.left_inv ht
    have hj : Qr (fun y => h (e.symm (p y))) s :=
      hh.continuousAt.comp ((e.continuousAt_symm htarget).comp hp.continuous.continuousAt)
    have hlt' := hj.eventually_lt hh.continuousAt (by simpa [yQ] using hlt)
    have dAB := hp.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds htarget)
    filter_upwards [dAB, hlt'] with y hy hly
    change ¬ ∀ t, p t = p y → h y ≤ h t
    intro hmin
    apply (not_le_of_gt hly) (hmin (e.symm (p y)) ?_)
    rw [he]
    exact e.right_inv (by simpa only [mem_preimage, he] using hy)
  have hAopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    obtain ⟨e, hes, he⟩ := hp s
    let F : Set S := e.sourceᶜ ∩ p ⁻¹' {p s}
    have hFc : Qh F :=
      (e.open_source.isClosed_compl.inter
        (isClosed_singleton.preimage hp.continuous)).isCompact
    have hstrict : ∀ t ∈ F, h s < h t := by
      intro t ht
      have hpt : p t = p s := ht.2
      refine lt_of_le_of_ne (hs t hpt) ?_
      intro ju
      have hts : t = s := hinj (Prod.ext hpt ju.symm)
      exact ht.1 (hts.symm ▸ hes)
    obtain ⟨m, hsm, hm⟩ := hFc.exists_forall_le' hh.continuousOn hstrict
    let b := (h s + m) / 2
    have hsb : h s < b := by dsimp only [b]; linarith
    have hbm : b < m := by dsimp only [b]; linarith
    let B : Set S := e.sourceᶜ ∩ {t | h t ≤ b}
    have hBc : Qh B :=
      (e.open_source.isClosed_compl.inter (isClosed_le hh continuous_const)).isCompact
    have xW1 : IsClosed (p '' B) := (hBc.image hp.continuous).isClosed
    have hsB : p s ∉ p '' B := by
      rintro ⟨t, ht, hpt⟩
      have hmt := hm t ⟨ht.1, hpt⟩
      exact (not_le_of_gt hbm) (hmt.trans ht.2)
    have hsource := e.open_source.mem_nhds hes
    have abY := hp.continuous.continuousAt.preimage_mem_nhds
      (xW1.isOpen_compl.mem_nhds hsB)
    have ju := (isOpen_lt hh continuous_const).mem_nhds hsb
    filter_upwards [hsource, abY, ju] with y hy hyB hyh
    intro t hpt
    by_cases ht : t ∈ e.source
    · have hty : t = y := e.injOn ht hy (by simpa only [← he] using hpt)
      exact le_of_eq (congrArg h hty.symm)
    · have hbt : b < h t := by
        by_contra hnot
        exact hyB ⟨t, ⟨ht, le_of_not_gt hnot⟩, hpt⟩
      exact hyh.le.trans hbt.le
  have liX : A = univ := (show IsClopen A from ⟨cy4, hAopen⟩).eq_univ bz7
  have hmin (s : S) : ∀ t, p t = p s → h s ≤ h t := by
    have : s ∈ A := liX.symm ▸ mem_univ s
    exact this
  have bMK : Function.Injective p := by
    intro s t hst
    exact hinj (Prod.ext hst (le_antisymm (hmin s t hst.symm) (hmin t s hst)))
  have hrange : range p = univ := by
    apply (show IsClopen (range p) from ⟨(isCompact_range hp.continuous).isClosed,
      by simpa only [image_univ] using hp.isOpenMap univ isOpen_univ⟩).eq_univ
    exact range_nonempty p
  exact ⟨bMK, range_eq_univ.mp hrange⟩
end PoincareMT.M32
end
section
open Set
open scoped Topology
universe u v
namespace PoincareMT.M32
theorem xWY
    {X : Type u} [Qb X] {K : Set (X × ℝ)} (hK : Qh K)
    {a : ℝ} (cW : frontier K ⊆ {z | z.2 = a}) : K ⊆ {z | z.2 = a} := by
  intro z hz
  obtain ⟨lo, hlo, hmin⟩ := hK.exists_isMinOn ⟨z, hz⟩ continuous_snd.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩ continuous_snd.continuousOn
  have xWZ : lo ∈ frontier K := by
    refine ⟨subset_closure hlo, ?_⟩
    intro hint
    have hnh : (fun r : ℝ => (lo.1, r)) ⁻¹' interior K ∈ 𝓝 lo.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hint)
    obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hnh
    have hmem : (lo.1, lo.2 - delta / 2) ∈ K := interior_subset (hball (by
      change |lo.2 - delta / 2 - lo.2| < delta
      exact abs_lt.mpr ⟨by linarith, by linarith⟩))
    have hle := hmin hmem
    change lo.2 ≤ lo.2 - delta / 2 at hle
    linarith
  have xW0 : hi ∈ frontier K := by
    refine ⟨subset_closure hhi, ?_⟩
    intro hint
    have hnh : (fun r : ℝ => (hi.1, r)) ⁻¹' interior K ∈ 𝓝 hi.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hint)
    obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hnh
    have hmem : (hi.1, hi.2 + delta / 2) ∈ K := interior_subset (hball (by
      change |hi.2 + delta / 2 - hi.2| < delta
      exact abs_lt.mpr ⟨by linarith, by linarith⟩))
    have hle := hmax hmem
    change hi.2 + delta / 2 ≤ hi.2 at hle
    linarith
  have hloe : lo.2 = a := cW xWZ
  have hhie : hi.2 = a := cW xW0
  have nW := hmin hz
  have apz := hmax hz
  change lo.2 ≤ z.2 at nW
  change z.2 ≤ hi.2 at apz
  change z.2 = a
  linarith
theorem pO3
    {M : Type u} {X : Type v} [Qb M] [Qb X]
    {U K : Set M} (hU : IsOpen U) (hKU : K ⊆ U) (e : U ≃ₜ X × ℝ)
    {a : ℝ} (hint : (interior K).Nonempty)
    (cW : e '' ((Subtype.val : U → M) ⁻¹' frontier K) ⊆ {z | z.2 = a}) :
    ¬ Qh K := by
  intro hK
  have hrange : K ⊆ range (Subtype.val : U → M) := by
    intro x hx
    exact ⟨⟨x, hKU hx⟩, rfl⟩
  have hcompact := Topology.IsInducing.subtypeVal.isCompact_preimage' hK hrange
  have arA : frontier (e '' ((Subtype.val : U → M) ⁻¹' K)) ⊆
      {z | z.2 = a} := by
    rw [← e.image_frontier,
      ← hU.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
        continuous_subtype_val K]
    exact cW
  have hsub := xWY
    (hcompact.image e.continuous) arA
  obtain ⟨x, hx⟩ := hint
  let xU : U := ⟨x, hKU (interior_subset hx)⟩
  have hopen : IsOpen (e '' ((Subtype.val : U → M) ⁻¹' interior K)) :=
    e.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val)
  have hpoint : e xU ∈ e '' ((Subtype.val : U → M) ⁻¹' interior K) :=
    ⟨xU, hx, rfl⟩
  have hnh : (fun r : ℝ => ((e xU).1, r)) ⁻¹'
      (e '' ((Subtype.val : U → M) ⁻¹' interior K)) ∈ 𝓝 (e xU).2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hpoint)
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hnh
  have hmem : ((e xU).1, (e xU).2 + delta / 2) ∈
      e '' ((Subtype.val : U → M) ⁻¹' interior K) := hball (by
    change |(e xU).2 + delta / 2 - (e xU).2| < delta
    exact abs_lt.mpr ⟨by linarith, by linarith⟩)
  have heq : (e xU).2 = a := hsub
    (show e xU ∈ e '' ((Subtype.val : U → M) ⁻¹' K) from
      ⟨xU, show x ∈ K from interior_subset hx, rfl⟩)
  have heq' := hsub (image_mono (preimage_mono interior_subset) hmem)
  change (e xU).2 + delta / 2 = a at heq'
  linarith
end PoincareMT.M32
end
section
open Set
universe u v
namespace PoincareMT.M32
theorem xWX
    {X : Type u} {M : Type v} [Qb X] [Qb M]
    [PathConnectedSpace X] (e : (X × ℝ) ≃ₜ M) (gamma : ℝ → M)
    (ju : ∀ t : ℝ, (e.symm (gamma t)).2 = t)
    {K : Set M} (hK : Qh K) {R₀ : ℝ}
    (hsep : ∀ T : ℝ, R₀ < T → ¬ JoinedIn Kᶜ (gamma (-T)) (gamma T)) :
    Qh (univ : Set X) := by
  classical
  by_contra amp
  let J := e.symm '' K
  have hJ : Qh J := hK.image e.symm.continuous
  obtain ⟨q, hq⟩ : ∃ q : X, q ∉ Prod.fst '' J := by
    by_contra h
    push Not at h
    have heq : Prod.fst '' J = univ := eq_univ_of_forall h
    exact amp (heq ▸ hJ.image continuous_fst)
  obtain ⟨a, ha⟩ := hJ.bddAbove_image (continuous_snd.abs.continuousOn)
  let A := max a 0
  have hA (z : X × ℝ) (hz : z ∈ J) : |z.2| ≤ A :=
    (ha (mem_image_of_mem (fun z : X × ℝ => |z.2|) hz)).trans (le_max_left _ _)
  let T := max R₀ A + 1
  have hTR : R₀ < T := by dsimp [T]; linarith [le_max_left R₀ A]
  have hTA : A < T := by dsimp [T]; linarith [le_max_right R₀ A]
  have aIi : 0 < T := by dsimp [A] at hTA; linarith [le_max_right a 0]
  have aPC (t : ℝ) (ht : A < |t|) (p q' : X) :
      JoinedIn Jᶜ (p, t) (q', t) := by
    have abf := (isPathConnected_univ.joinedIn p (mem_univ _) q' (mem_univ _)).map
      (continuous_id.prodMk (continuous_const : Qj (fun _ : X => t)))
    apply abf.mono
    rintro _ ⟨x, _, rfl⟩ hx
    exact not_le_of_gt ht (hA (x, t) hx)
  have aJ1 : JoinedIn Jᶜ (q, -T) (q, T) := by
    have abf := (isPathConnected_univ.joinedIn (-T) (mem_univ _) T (mem_univ _)).map
      ((continuous_const : Qj (fun _ : ℝ => q)).prodMk continuous_id)
    apply abf.mono
    rintro _ ⟨t, _, rfl⟩ ht
    exact hq (mem_image_of_mem Prod.fst ht)
  have hpair (t : ℝ) : ((e.symm (gamma t)).1, t) = e.symm (gamma t) := by
    apply Prod.ext
    · rfl
    · exact (ju t).symm
  have hleft := aPC (-T) (by simpa only [abs_neg, abs_of_pos aIi] using hTA)
    (e.symm (gamma (-T))).1 q
  have hright := aPC T (by simpa only [abs_of_pos aIi] using hTA)
    q (e.symm (gamma T)).1
  have c21 := (hleft.trans aJ1).trans hright
  rw [hpair, hpair] at c21
  have hmap := c21.map e.continuous
  have abY : e '' Jᶜ ⊆ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    exact hz ⟨e z, hmem, e.symm_apply_apply z⟩
  apply hsep T hTR
  simpa only [e.apply_symm_apply] using hmap.mono abY
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ENNReal
namespace PoincareMT.aho
theorem x3e
    {X : Type*} [Qb X] (d : X → ℝ≥0∞) (f : X → ℝ)
    (hd : Qj d) (hf : Qj f) (x₀ : X) (hx₀ : d x₀ = 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcompact : Qh {x | d x ≤ ENNReal.ofReal R})
    (hclosure : {x | d x ≤ ENNReal.ofReal r} ⊆ closure {x | d x < ENNReal.ofReal r}) :
    Qr (fun s : ℝ => sSup (f '' {x | d x < ENNReal.ofReal s})) r := by
  let K := {x | d x ≤ ENNReal.ofReal R}
  let S := fun s : ℝ => {x | d x < ENNReal.ofReal s}
  have hbdd (s : ℝ) (hs : s ≤ R) : BddAbove (f '' S s) := by
    apply (hcompact.image hf).bddAbove.mono
    apply image_mono
    intro x hx
    exact hx.le.trans (ENNReal.ofReal_le_ofReal hs)
  have hne (s : ℝ) (hs : 0 < s) : (f '' S s).Nonempty := by
    refine ⟨f x₀, ⟨x₀, ?_, rfl⟩⟩
    change d x₀ < ENNReal.ofReal s
    rw [hx₀]
    exact ENNReal.ofReal_pos.mpr hs
  change Tendsto (fun s => sSup (f '' S s)) (𝓝 r) (𝓝 (sSup (f '' S r)))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := exists_lt_of_lt_csSup (hne r hr) ha
    have iJ : ∀ᶠ s in 𝓝 r, d x < ENNReal.ofReal s :=
      (ENNReal.continuous_ofReal.tendsto r).eventually (Ioi_mem_nhds hx)
    filter_upwards [Ioo_mem_nhds hr hrR, iJ] with s hs hxs
    exact lt_csSup_of_lt (hbdd s hs.2.le) ⟨x, hxs, rfl⟩ hax
  · intro b hb
    obtain ⟨c, hrc, hcb⟩ := exists_between hb
    have hclosed : ∀ x, d x ≤ ENNReal.ofReal r → f x ≤ sSup (f '' S r) := by
      have hbound : closure (S r) ⊆ {x | f x ≤ sSup (f '' S r)} := by
        apply closure_minimal ?_ (isClosed_le hf continuous_const)
        intro x hx
        exact le_csSup (hbdd r hrR.le) ⟨x, hx, rfl⟩
      exact fun x hx => hbound (hclosure hx)
    let B := K ∩ {x | c ≤ f x}
    have hB : Qh B := hcompact.inter_right (isClosed_le continuous_const hf)
    have kO : ∀ᶠ s in 𝓝 r, ∀ x ∈ S s, f x < c := by
      by_cases bu2 : B.Nonempty
      · obtain ⟨y, hy, x3g⟩ := hB.exists_isMinOn bu2 hd.continuousOn
        have hry : ENNReal.ofReal r < d y := by
          apply lt_of_not_ge
          intro hdy
          exact not_le_of_gt (hrc.trans_le hy.2) (hclosed y hdy)
        have iJ : ∀ᶠ s in 𝓝 r, ENNReal.ofReal s < d y :=
          (ENNReal.continuous_ofReal.tendsto r).eventually (Iio_mem_nhds hry)
        filter_upwards [Ioo_mem_nhds hr hrR, iJ] with s hs hsy
        intro x hx
        apply lt_of_not_ge
        intro hfx
        have hxB : x ∈ B := ⟨hx.le.trans (ENNReal.ofReal_le_ofReal hs.2.le), hfx⟩
        exact (x3g hxB).not_gt (hx.trans hsy)
      · filter_upwards [Ioo_mem_nhds hr hrR] with s hs
        intro x hx
        apply lt_of_not_ge
        intro hfx
        exact bu2 ⟨x, hx.le.trans (ENNReal.ofReal_le_ofReal hs.2.le), hfx⟩
    filter_upwards [Ioo_mem_nhds hr hrR, kO] with s hs hsc
    apply lt_of_le_of_lt (csSup_le (hne s hs.1) ?_) hcb
    rintro _ ⟨x, hx, rfl⟩
    exact (hsc x hx).le
end PoincareMT.aho
end
section
namespace PoincareMT.aho
theorem x2K {c L : ℝ} (hc : 1 < c) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ L →
      r⁻¹ ^ 2 + δ ≤ (r / c)⁻¹ ^ 2 ∧ (c * r)⁻¹ ^ 2 ≤ r⁻¹ ^ 2 - δ := by
  have hcpos : 0 < c := zero_lt_one.trans hc
  have a6y : 0 < c⁻¹ := inv_pos.mpr hcpos
  have afkM : c⁻¹ < 1 := (inv_lt_one₀ hcpos).mpr hc
  have hleft : 0 < c ^ 2 - 1 := by nlinarith
  have hright : 0 < 1 - c⁻¹ ^ 2 := by nlinarith
  have hqL : 0 < L⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hL)
  let δ := min ((c ^ 2 - 1) * L⁻¹ ^ 2) ((1 - c⁻¹ ^ 2) * L⁻¹ ^ 2) / 2
  have hδ : 0 < δ := half_pos (lt_min (mul_pos hleft hqL) (mul_pos hright hqL))
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrL
  have hInv : L⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hL hr).mpr hrL
  have hq : L⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := by
    nlinarith [inv_pos.mpr hL, inv_pos.mpr hr]
  have cX6 : δ ≤ min ((c ^ 2 - 1) * L⁻¹ ^ 2) ((1 - c⁻¹ ^ 2) * L⁻¹ ^ 2) := by
    exact half_le_self (le_of_lt (lt_min (mul_pos hleft hqL) (mul_pos hright hqL)))
  have gJf := ((cX6.trans (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_left hq hleft.le))
  have gJg := ((cX6.trans (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left hq hright.le))
  have cQ : (r / c)⁻¹ ^ 2 = c ^ 2 * r⁻¹ ^ 2 := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_pow]
  have abo : (c * r)⁻¹ ^ 2 = c⁻¹ ^ 2 * r⁻¹ ^ 2 := by
    rw [mul_inv_rev, mul_pow, mul_comm]
  rw [cQ, abo]
  constructor <;> nlinarith
end PoincareMT.aho
end
section
open Set Topology TopologicalSpace
universe u v
namespace PoincareMT.aho
theorem x5m
    {X : Type u} {Y : Type v} [Qb X] [Qb Y]
    {f : X → Y} {ex0 : X → ℝ} {foe : Y → ℝ}
    (hsource : Qj ex0) (htarget : Qj foe)
    (htime : ∀ x, foe (f x) = ex0 x)
    {a b : ℝ} (hab : a < b)
    (aBW : IsEmbedding (fun x : {x : X | ex0 x < b} => f x))
    (aIB : IsEmbedding (fun x : {x : X | a < ex0 x} => f x)) :
    IsEmbedding f := by
  have x5n : IsOpen {x : X | ex0 x < b} :=
    isOpen_lt hsource continuous_const
  have x5o : IsOpen {x : X | a < ex0 x} :=
    isOpen_lt continuous_const hsource
  have afe : Qj f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : ex0 x < b
    · exact (continuousOn_iff_continuous_domRestrict.mpr aBW.continuous).continuousAt
        (x5n.mem_nhds hx)
    · exact (continuousOn_iff_continuous_domRestrict.mpr aIB.continuous).continuousAt
        (x5o.mem_nhds (hab.trans_le (le_of_not_gt hx)))
  let U : Bool → Opens Y := Bool.rec
    ⟨{y | foe y < b}, isOpen_lt htarget continuous_const⟩
    ⟨{y | a < foe y}, isOpen_lt continuous_const htarget⟩
  let D : Bool → Set X := Bool.rec {x | ex0 x < b} {x | a < ex0 x}
  let V : Bool → Type u := fun i => ↥(D i)
  let inclusion (i : Bool) : V i → X := Subtype.val
  apply isEmbedding_of_iSup_eq_top_of_preimage_subset_range f afe U ?_ V
    inclusion ?_ ?_ ?_
  · rintro y ⟨x, rfl⟩
    change f x ∈ iSup U
    apply Opens.mem_iSup.mpr
    by_cases hx : ex0 x < b
    · refine ⟨false, ?_⟩
      change foe (f x) < b
      rwa [htime]
    · refine ⟨true, ?_⟩
      change a < foe (f x)
      rw [htime]
      exact hab.trans_le (le_of_not_gt hx)
  · intro i
    cases i <;> exact continuous_subtype_val
  · intro i x hx
    cases i
    · exact ⟨⟨x, by change foe (f x) < b at hx; rwa [htime] at hx⟩, rfl⟩
    · exact ⟨⟨x, by change a < foe (f x) at hx; rwa [htime] at hx⟩, rfl⟩
  · intro i
    cases i
    · exact aBW
    · exact aIB
end PoincareMT.aho
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aho
variable {E V : Type*} [Qa E] [Qc ℝ E]
  [Qa V] [Qc ℝ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
theorem x1m {f : E → V} {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hf : Qe ℝ ∞ f U)
    (hbound : ∀ m : ℕ, ∃ B : ℝ, ∀ x ∈ U, ‖iteratedFDeriv ℝ m f x‖ ≤ B) :
    ∃ g : E → V, Qe ℝ ∞ g (closure U) ∧ EqOn f g U := by
  classical
  have hfd (m : ℕ) : FiniteDimensional ℝ (E [×m]→L[ℝ] V) := by
    induction m with
    | zero =>
      exact FiniteDimensional.of_injective
        (continuousMultilinearCurryFin0 ℝ E V).toLinearMap
        (continuousMultilinearCurryFin0 ℝ E V).injective
    | succ m ih =>
      let := ih
      exact FiniteDimensional.of_injective
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) V).toLinearMap
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) V).injective
  have hsmooth (m : ℕ) (x : E) (hx : x ∈ U) :
      Qs ℝ ∞ (iteratedFDeriv ℝ m f) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right (by exact_mod_cast le_top)
  have hext (m : ℕ) : ∃ J : E → E [×m]→L[ℝ] V,
      Qj J ∧ EqOn (iteratedFDeriv ℝ m f) J U := by
    let := hfd m
    obtain ⟨B, hB⟩ := hbound (m + 1)
    have hlip : Jl ⟨max B 0, le_max_right _ _⟩
        (iteratedFDeriv ℝ m f) U := by
      apply hconv.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun x hx => (hsmooth m x hx).differentiableAt (by simp))
      intro x hx
      change ‖fderiv ℝ (iteratedFDeriv ℝ m f) x‖ ≤ max B 0
      rw [norm_fderiv_iteratedFDeriv]
      exact (hB x hx).trans (le_max_left _ _)
    obtain ⟨J, hJ, heq⟩ := hlip.extend_finite_dimension
    exact ⟨J, hJ.continuous, heq⟩
  choose J hJ bi1 using hext
  have hderiv (m : ℕ) (x : E) (hx : x ∈ U) :
      Qo (J m) (J (m + 1) x).curryLeft x := by
    have heq : J m =ᶠ[𝓝 x] iteratedFDeriv ℝ m f :=
      (bi1 m).symm.eventuallyEq_of_mem (hU.mem_nhds hx)
    rw [← bi1 (m + 1) hx]
    have hd := ((hsmooth m x hx).differentiableAt (by simp)).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at hd
    exact hd.congr_of_eventuallyEq heq
  let g : E → V := fun x => (J 0 x).curry0
  have d5G : HasFTaylorSeriesUpToOn (∞ : ℕ∞ω) g (fun x m => J m x) (closure U) := by
    refine ⟨fun _ _ => rfl, ?_, fun m _ => (hJ m).continuousOn⟩
    intro m _ x _hx
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hderiv m y hy).differentiableAt.differentiableWithinAt)
      hconv hU (fun y _ => (hJ m).continuousAt.continuousWithinAt)
    have hc : Qj (fun y => (J (m + 1) y).curryLeft) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) V).continuous.comp
        (hJ (m + 1))
    apply hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hderiv m y hy).fderiv.symm
  refine ⟨g, d5G.contDiffOn, ?_⟩
  intro x hx
  change f x = (J 0 x).curry0
  rw [← bi1 0 hx]
  rfl
theorem x1n
    {f : ℝ × E → V} {fT : E → V} {s T : ℝ} {U : Set E}
    (hsT : s < T) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hf : Qe ℝ ∞ f (Ioo s T ×ˢ U))
    (hbound : ∀ m : ℕ, ∃ B : ℝ,
      ∀ p ∈ Ioo s T ×ˢ U, ‖iteratedFDeriv ℝ m f p‖ ≤ B)
    (abE : ∀ x ∈ U, Tendsto (fun t => f (t, x)) (𝓝[<] T) (𝓝 (fT x))) :
    Qe ℝ ∞ (fun p : ℝ × E => if p.1 = T then fT p.2 else f p)
      (Ioc s T ×ˢ U) := by
  classical
  obtain ⟨g, hg, heq⟩ := x1m
    (isOpen_Ioo.prod hU) ((convex_Ioo s T).prod hconv) hf hbound
  have hsub : Ioc s T ×ˢ U ⊆ closure (Ioo s T ×ˢ U) := by
    rw [closure_prod_eq, closure_Ioo hsT.ne]
    exact fun _ hp => ⟨⟨hp.1.1.le, hp.1.2⟩, subset_closure hp.2⟩
  have yP (x : E) (hx : x ∈ U) : g (T, x) = fT x := by
    have htail : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo s T :=
      Ioo_mem_nhdsLT hsT
    have hp : Tendsto (fun t : ℝ => (t, x)) (𝓝[<] T)
        (𝓝[closure (Ioo s T ×ˢ U)] (T, x)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
      filter_upwards [htail] with t ht
      exact subset_closure ⟨ht, hx⟩
    have x1o : Tendsto (fun t => g (t, x)) (𝓝[<] T) (𝓝 (g (T, x))) :=
      (hg.continuousOn (T, x) (hsub ⟨⟨hsT, le_rfl⟩, hx⟩)).tendsto.comp hp
    have hfeq : (fun t => g (t, x)) =ᶠ[𝓝[<] T] (fun t => f (t, x)) := by
      filter_upwards [htail] with t ht
      exact (heq ⟨ht, hx⟩).symm
    exact tendsto_nhds_unique x1o ((abE x hx).congr' hfeq.symm)
  apply (hg.mono hsub).congr
  intro p hp
  split_ifs with ht
  · subst ht
    exact (yP p.2 hp.2).symm
  · exact heq ⟨⟨hp.1.1, lt_of_le_of_ne hp.1.2 ht⟩, hp.2⟩
end PoincareMT.aho
end
section
open Set
namespace PoincareMT.aho
private theorem xZO {f : ℝ → ℝ} {a b H : ℝ} (hab : a ≤ b)
    (hf : Qd f (Icc a b)) (ha : f a < H) (hb : H ≤ f b) :
    ∃ c ∈ Ioc a b, f c = H ∧ ∀ t ∈ Ico a c, f t < H := by
  let S := Icc a b ∩ f ⁻¹' {H}
  have hS : Qh S :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf ⟨ha.le, hb⟩
  obtain ⟨c, hc, hmin⟩ := hS.exists_isMinOn ⟨x, hx, hfx⟩ continuousOn_id
  have hcH : f c = H := hc.2
  have hac : a < c := lt_of_le_of_ne hc.1.1 (by
    intro h
    subst c
    exact ha.ne hcH)
  refine ⟨c, ⟨hac, hc.1.2⟩, hcH, ?_⟩
  intro t ht
  by_contra h
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc ht.1
    (hf.mono (Icc_subset_Icc le_rfl (ht.2.le.trans hc.1.2)))
    ⟨ha.le, le_of_not_gt h⟩
  have hcu : c ≤ u := hmin ⟨⟨hu.1, hu.2.trans (ht.2.le.trans hc.1.2)⟩, hfu⟩
  exact (not_lt_of_ge (hcu.trans hu.2)) ht.2
private theorem xZP {f : ℝ → ℝ} {a b H : ℝ} (hab : a ≤ b)
    (hf : Qd f (Icc a b)) (ha : H ≤ f a) (hb : f b < H) :
    ∃ c ∈ Ico a b, f c = H ∧ ∀ t ∈ Ioc c b, f t < H := by
  let S := Icc a b ∩ f ⁻¹' {H}
  have hS : Qh S :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf ⟨hb.le, ha⟩
  obtain ⟨c, hc, hmax⟩ := hS.exists_isMaxOn ⟨x, hx, hfx⟩ continuousOn_id
  have hcH : f c = H := hc.2
  have hcb : c < b := lt_of_le_of_ne hc.1.2 (by
    intro h
    subst c
    exact hb.ne hcH)
  refine ⟨c, ⟨hc.1.1, hcb⟩, hcH, ?_⟩
  intro t ht
  by_contra h
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' ht.2
    (hf.mono (Icc_subset_Icc (hc.1.1.trans ht.1.le) le_rfl))
    ⟨hb.le, le_of_not_gt h⟩
  have huc : u ≤ c := hmax ⟨⟨(hc.1.1.trans ht.1.le).trans hu.1, hu.2⟩, hfu⟩
  exact (not_lt_of_ge (hu.1.trans huc)) ht.1
private theorem xZQ {f : ℝ → ℝ} {a b H : ℝ} (hab : a ≤ b)
    (hf : Qd f (Icc a b)) (ha : f a ≤ H) (hb : H < f b) :
    ∃ c ∈ Ico a b, f c = H ∧ ∀ t ∈ Ioc c b, H < f t := by
  obtain ⟨c, hc, he, aw7⟩ := xZP hab hf.neg
    (neg_le_neg ha) (neg_lt_neg hb)
  exact ⟨c, hc, neg_injective he, fun t ht => neg_lt_neg_iff.mp (aw7 t ht)⟩
theorem pRR {f : ℝ → ℝ} {s T C rho K : ℝ}
    (hC : 0 ≤ C) (jD : 0 < rho) (bS6 : rho ≤ K)
    (hf : Qd f (Icc s T)) (hs : f s < K)
    (hd : ∀ t ∈ Ioo s T, rho ≤ f t →
      ∃ d, Qf f d t ∧ |d| ≤ C * f t ^ 2)
    (tO : T - s < 1 / (4 * (C + 1) * K)) :
    ∀ t ∈ Icc s T, f t < 2 * K := by
  have hK : 0 < K := jD.trans_le bS6
  intro t ht
  by_contra hbad
  have hst : Qd f (Icc s t) := hf.mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨v, hv, hfv, aeP⟩ := xZO ht.1 hst
    (by linarith : f s < 2 * K) (le_of_not_gt hbad)
  have hsv : Qd f (Icc s v) := hst.mono (Icc_subset_Icc le_rfl hv.2)
  obtain ⟨u, hu, hfu, aw7⟩ := xZQ hv.1.le hsv
    hs.le (by rw [hfv]; linarith)
  have huv : Qd f (Icc u v) := hsv.mono (Icc_subset_Icc hu.1 le_rfl)
  have hder : ∀ z ∈ Ioo u v, ∃ d, Qf f d z ∧ |d| ≤ 4 * C * K ^ 2 := by
    intro z hz
    have hlo := aw7 z ⟨hz.1, hz.2.le⟩
    have hhi := aeP z ⟨hu.1.trans hz.1.le, hz.2⟩
    obtain ⟨d, hdz, hbound⟩ := hd z
      ⟨hu.1.trans_lt hz.1, hz.2.trans_le (hv.2.trans ht.2)⟩
      (bS6.trans hlo.le)
    refine ⟨d, hdz, hbound.trans ?_⟩
    have hsq : f z ^ 2 ≤ 4 * K ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hC]
  have hdiff : DifferentiableOn ℝ f (Ioo u v) := by
    intro z hz
    obtain ⟨d, hdz, _⟩ := hder z hz
    exact hdz.differentiableAt.differentiableWithinAt
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hu.2 huv hdiff
  obtain ⟨d, hdz, hbound⟩ := hder z hz
  rw [hdz.deriv, hfv, hfu] at he
  have hslope : K ≤ (4 * C * K ^ 2) * (v - u) := by
    have hb : (2 * K - K) / (v - u) ≤ 4 * C * K ^ 2 :=
      he ▸ (le_abs_self d).trans hbound
    have := (div_le_iff₀ (sub_pos.mpr hu.2)).mp hb
    linarith
  have htime : (v - u) * (4 * (C + 1) * K) < 1 := by
    apply (lt_div_iff₀ (by positivity : 0 < 4 * (C + 1) * K)).mp
    exact lt_of_le_of_lt (sub_le_sub (hv.2.trans ht.2) hu.1) tO
  have hmul := mul_lt_mul_of_pos_right htime hK
  have hnonneg : 0 ≤ K ^ 2 * (v - u) :=
    mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hu.2.le)
  nlinarith
theorem l4A {f : ℝ → ℝ} {s T C rho K : ℝ}
    (hC : 0 ≤ C) (jD : 0 < rho) (bS6 : rho ≤ K)
    (hf : Qd f (Ico s T)) (hs : f s < K)
    (hd : ∀ t ∈ Ioo s T, rho ≤ f t →
      ∃ d, Qf f d t ∧ |d| ≤ C * f t ^ 2)
    (tO : T - s < 1 / (4 * (C + 1) * K)) :
    ∀ t ∈ Ico s T, f t < 2 * K := by
  intro t ht
  exact pRR hC jD bS6
    (hf.mono (fun z hz => ⟨hz.1, hz.2.trans_lt ht.2⟩)) hs
    (fun z hz => hd z ⟨hz.1, hz.2.trans ht.2⟩)
    ((sub_le_sub_right ht.2.le s).trans_lt tO) t ⟨ht.1, le_rfl⟩
theorem pRS {f : ℝ → ℝ} {s T C rho K : ℝ}
    (hC : 0 ≤ C) (jD : 0 < rho) (bS6 : rho ≤ K)
    (hf : Qd f (Icc s T)) (hT : f T < K)
    (hd : ∀ t ∈ Ioo s T, rho ≤ f t →
      ∃ d, Qf f d t ∧ |d| ≤ C * f t ^ 2)
    (tO : T - s < 1 / (4 * (C + 1) * K)) :
    ∀ t ∈ Icc s T, f t < 2 * K := by
  have hc : Qd (fun t => f (-t)) (Icc (-T) (-s)) :=
    hf.comp continuous_neg.continuousOn (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hd' : ∀ t ∈ Ioo (-T) (-s), rho ≤ f (-t) →
      ∃ d, Qf (fun z => f (-z)) d t ∧ |d| ≤ C * f (-t) ^ 2 := by
    intro t ht hR
    obtain ⟨d, hdf, hbound⟩ := hd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hR
    refine ⟨-d, ?_, by simpa only [abs_neg] using hbound⟩
    simpa only [Function.comp_def, neg_mul, mul_one, mul_neg, id_eq] using
      hdf.comp t (hasDerivAt_id t).neg
  intro t ht
  have h := pRR hC jD bS6 hc
    (by simpa only [neg_neg] using hT) hd' (by linarith) (-t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [neg_neg] using h
end PoincareMT.aho
end
section
open Set Function TopologicalSpace Topology
universe u v w z
namespace PoincareMT.aho.fZr
variable {X : Type u} {Y : Type v} {Z : Type w}
  [Qb X] [Qb Y]
  (f : X → Z) (g : Y → Z)
@[instance_reducible] def topology : TopologicalSpace Z :=
  TopologicalSpace.coinduced (Sum.elim f g) inferInstance
theorem isOpen_iff (U : Set Z) :
    @IsOpen Z (topology f g) U ↔ IsOpen (f ⁻¹' U) ∧ IsOpen (g ⁻¹' U) := Iff.rfl
theorem continuous_left : @Continuous X Z _ (topology f g) f :=
  continuous_def.mpr fun U hU => ((isOpen_iff f g U).mp hU).1
theorem continuous_right : @Continuous Y Z _ (topology f g) g :=
  continuous_def.mpr fun U hU => ((isOpen_iff f g U).mp hU).2
theorem l6b (hf : Injective f)
    (hgf : ∀ U : Set X, IsOpen U → IsOpen (g ⁻¹' (f '' U))) :
    @IsOpenEmbedding X Z _ (topology f g) f := by
  let _ := topology f g
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_left f g) hf
  intro U hU
  apply (isOpen_iff f g (f '' U)).mpr
  exact ⟨by simpa only [preimage_image_eq U hf] using hU, hgf U hU⟩
theorem l6d (hg : Injective g)
    (hfg : ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' (g '' V))) :
    @IsOpenEmbedding Y Z _ (topology f g) g := by
  let _ := topology f g
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_right f g) hg
  intro V hV
  apply (isOpen_iff f g (g '' V)).mpr
  exact ⟨hfg V hV, by simpa only [preimage_image_eq V hg] using hV⟩
theorem continuous_iff {W : Type z} [Qb W] (h : Z → W) :
    @Continuous Z W (topology f g) _ h ↔
      Qj (h ∘ f) ∧ Qj (h ∘ g) := by
  let _ := topology f g
  constructor
  · intro hh
    exact ⟨hh.comp (continuous_left f g), hh.comp (continuous_right f g)⟩
  · rintro ⟨hf, hg⟩
    apply continuous_def.mpr
    intro U hU
    exact (isOpen_iff f g (h ⁻¹' U)).mpr ⟨hU.preimage hf, hU.preimage hg⟩
theorem secondCountableTopology [SecondCountableTopology X] [SecondCountableTopology Y]
    (hf : Injective f) (hg : Injective g)
    (hfg : ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' (g '' V)))
    (hgf : ∀ U : Set X, IsOpen U → IsOpen (g ⁻¹' (f '' U)))
    (hcover : ∀ z : Z, z ∈ range f ∨ z ∈ range g) :
    @SecondCountableTopology Z (topology f g) := by
  let _ := topology f g
  have hsurj : Surjective (Sum.elim f g) := by
    intro z
    rcases hcover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  have hquot : IsQuotientMap (Sum.elim f g) := ⟨⟨rfl⟩, hsurj⟩
  exact hquot.secondCountableTopology
    ((l6b f g hf hgf).isOpenMap.sumElim
      (l6d f g hg hfg).isOpenMap)
theorem t2Space [T2Space X] [T2Space Y]
    (hf : Injective f) (hg : Injective g)
    (hfg : ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' (g '' V)))
    (hgf : ∀ U : Set X, IsOpen U → IsOpen (g ⁻¹' (f '' U)))
    {W : Type z} [Qb W] [T2Space W] (τ : Z → W)
    (hτf : Qj (τ ∘ f)) (hτg : Qj (τ ∘ g))
    (hsep : ∀ z w : Z, ¬ (z ∈ range f ∧ w ∈ range f) →
      ¬ (z ∈ range g ∧ w ∈ range g) → τ z ≠ τ w) :
    @T2Space Z (topology f g) := by
  let _ := topology f g
  have hfopen := l6b f g hf hgf
  have edc := l6d f g hg hfg
  have hτ : Qj τ := (continuous_iff f g τ).mpr ⟨hτf, hτg⟩
  constructor
  intro z w hne
  by_cases hleft : z ∈ range f ∧ w ∈ range f
  · rcases hleft with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    obtain ⟨U, V, hU, hV, hx, hy, hdisj⟩ := t2_separation (fun hxy => hne (congrArg f hxy))
    exact ⟨f '' U, f '' V, hfopen.isOpenMap U hU, hfopen.isOpenMap V hV,
      mem_image_of_mem f hx, mem_image_of_mem f hy, disjoint_image_of_injective hf hdisj⟩
  · by_cases hright : z ∈ range g ∧ w ∈ range g
    · rcases hright with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      obtain ⟨U, V, hU, hV, hx, hy, hdisj⟩ := t2_separation (fun hxy => hne (congrArg g hxy))
      exact ⟨g '' U, g '' V, edc.isOpenMap U hU, edc.isOpenMap V hV,
        mem_image_of_mem g hx, mem_image_of_mem g hy, disjoint_image_of_injective hg hdisj⟩
    · obtain ⟨U, V, hU, hV, hz, hw, hdisj⟩ := t2_separation (hsep z w hleft hright)
      exact ⟨τ ⁻¹' U, τ ⁻¹' V, hU.preimage hτ, hV.preimage hτ, hz, hw,
        hdisj.preimage τ⟩
end PoincareMT.aho.fZr
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
variable {𝕜 : Type*} [Qg 𝕜]
  {E : Type*} [Qa E] [Qc 𝕜 E]
noncomputable def eT2 (x : E) (m : ℕ∞ω := ∞) :
    Diffeomorph (𝓘(𝕜, E)) (𝓘(𝕜, E)) E E m where
  toEquiv := (Homeomorph.addLeft x).toEquiv
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff
set_option backward.isDefEq.respectTransparency false in
theorem lOY (x z : E) (m : ℕ∞ω := ∞) :
    mfderiv (𝓘(𝕜, E)) (𝓘(𝕜, E)) (eT2 (𝕜 := 𝕜) x m) z =
      ContinuousLinearMap.id 𝕜 E := by
  have hd : Qo (fun y : E => x + y) (ContinuousLinearMap.id 𝕜 E) z :=
    (hasFDerivAt_id z).const_add x
  apply ContinuousLinearMap.ext
  intro v
  change mfderiv (𝓘(𝕜, E)) (𝓘(𝕜, E)) (fun y => x + y) z v = v
  rw [mfderiv_eq_fderiv]
  convert! congrArg (fun L : E →L[𝕜] E => L v) hd.fderiv using 1
variable {E' : Type*} [Qa E'] [Qc 𝕜 E']
  {H : Type*} [Qb H] {I : Qz 𝕜 E' H}
  {M : Type*} [Qb M] [Qx H M] {m : ℕ∞ω}
noncomputable def fVL (e : Qy (𝓘(𝕜, E)) I E M m)
    (x : E) : Qy (𝓘(𝕜, E)) I E M m :=
  (eT2 (𝕜 := 𝕜) x m).toPartialDiffeomorph.trans e
theorem lPL (e : Qy (𝓘(𝕜, E)) I E M m)
    (x z : E) : z ∈ (fVL e x).source ↔ x + z ∈ e.source := by
  change z ∈ (univ : Set E) ∩ (fun y => x + y) ⁻¹' e.source ↔ _
  simp
end PoincareMT.nD
end
section
open Set
theorem lPO
    {E : Type*} [Qa E] [Qc ℝ E]
    {f : ℝ → E} {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hf : Qd f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qi ℝ f t)
    (hb : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ C)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖f t - f s‖ ≤ C * |t - s| := by
  have hl : Jl ⟨C, hC⟩ f (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnnorm_deriv_le hd (fun t ht => hb t ht)
  have hc : ContinuousOn f (closure (Ioo a b)) := by rwa [closure_Ioo hab.ne]
  have hclosed : Jl ⟨C, hC⟩ f (Icc a b) := by
    simpa only [closure_Ioo hab.ne] using LipschitzOnWith.closure hc hl
  convert! hclosed.dist_le_mul t ht s hs using 1
  simp only [dist_eq_norm]
end
section
open Set Filter
open scoped Topology
theorem pwa
    {E V : Type*} [Qa E] [Qc ℝ E]
    [Qa V] [Qc ℝ V]
    {f : ℝ × E → V} {D : ℝ × E → ℝ × E →L[ℝ] V} {a b : ℝ}
    (hab : a < b) (hf : Qd f (Icc a b ×ˢ univ))
    (hD : Qd D (Icc a b ×ˢ univ))
    (hd : ∀ p ∈ Ioo a b ×ˢ univ, Qo f (D p) p)
    {p : ℝ × E} (hp : p ∈ Icc a b ×ˢ univ) :
    Jh f (D p) (Icc a b ×ˢ univ) p := by
  have hsub : Ioo a b ×ˢ (univ : Set E) ⊆ Icc a b ×ˢ univ :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have hclosure : closure (Ioo a b ×ˢ (univ : Set E)) = Icc a b ×ˢ univ := by
    simp only [closure_prod_eq, closure_Ioo hab.ne, closure_univ]
  have hlim : Tendsto (fderiv ℝ f) (𝓝[Ioo a b ×ˢ univ] p) (𝓝 (D p)) := by
    apply ((hD p hp).mono hsub).congr'
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hd q hq).fderiv.symm
  rw [← hclosure]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun q hq => (hd q hq).differentiableAt.differentiableWithinAt)
    ((convex_Ioo a b).prod convex_univ) (isOpen_Ioo.prod isOpen_univ) _ hlim
  intro q hq
  rw [hclosure] at hq
  exact (hf q hq).mono hsub
theorem wQ9
    {E V : Type*} [Qa E] [Qc ℝ E]
    [Qa V] [Qc ℝ V]
    {f : ℝ × E → V} {D : ℝ × E → ℝ × E →L[ℝ] V} {a b c : ℝ}
    (hf : Qd f (Ioo a b ×ˢ univ))
    (hD : Qd D (Ioo a b ×ˢ univ))
    (hd : ∀ p ∈ Ioo a b ×ˢ univ, p.1 ≠ c → Qo f (D p) p)
    {p : ℝ × E} (hp : p ∈ Ioo a b ×ˢ univ) : Qo f (D p) p := by
  by_cases hc : p.1 = c
  · have hac : a < c := by simpa only [hc] using hp.1.1
    have hcb : c < b := by simpa only [hc] using hp.1.2
    let l := (a + c) / 2
    let r := (c + b) / 2
    have hl : a < l ∧ l < c := by dsimp [l]; constructor <;> linarith
    have hr : c < r ∧ r < b := by dsimp [r]; constructor <;> linarith
    have hleft : Icc l c ×ˢ (univ : Set E) ⊆ Ioo a b ×ˢ univ := by
      intro q hq
      exact ⟨⟨hl.1.trans_le hq.1.1, hq.1.2.trans_lt hcb⟩, hq.2⟩
    have hright : Icc c r ×ˢ (univ : Set E) ⊆ Ioo a b ×ˢ univ := by
      intro q hq
      exact ⟨⟨hac.trans_le hq.1.1, hq.1.2.trans_lt hr.2⟩, hq.2⟩
    have hdl : Jh f (D p) (Icc l c ×ˢ univ) p := by
      apply pwa hl.2
        (hf.mono hleft) (hD.mono hleft) _
        ⟨by simpa only [hc] using (show c ∈ Icc l c from ⟨hl.2.le, le_rfl⟩), hp.2⟩
      intro q hq
      exact hd q (hleft ⟨Ioo_subset_Icc_self hq.1, hq.2⟩) hq.1.2.ne
    have hdr : Jh f (D p) (Icc c r ×ˢ univ) p := by
      apply pwa hr.1
        (hf.mono hright) (hD.mono hright) _
        ⟨by simpa only [hc] using (show c ∈ Icc c r from ⟨le_rfl, hr.1.le⟩), hp.2⟩
      intro q hq
      exact hd q (hright ⟨Ioo_subset_Icc_self hq.1, hq.2⟩) hq.1.1.ne'
    apply (hdl.union hdr).hasFDerivAt
    have iJ : Ioo l r ×ˢ (univ : Set E) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨by simpa only [hc] using (show c ∈ Ioo l r from ⟨hl.2, hr.1⟩), hp.2⟩
    filter_upwards [iJ] with q hq
    by_cases hqc : q.1 ≤ c
    · exact Or.inl ⟨⟨hq.1.1.le, hqc⟩, hq.2⟩
    · exact Or.inr ⟨⟨(not_le.mp hqc).le, hq.1.2.le⟩, hq.2⟩
  · exact hd p hp hc
end
section
open Set
namespace PoincareMT.nD
theorem wOA
    {X T : Type*} [Preorder T] (time : X → T) (value : X → ℝ) (Good : X → Prop)
    (p0 : X) (hbad : ¬ Good p0) (mo : 0 < value p0)
    (hbound : BddAbove (value '' {p | time p ≤ time p0 ∧ ¬ Good p})) :
    ∃ p : X, time p ≤ time p0 ∧ ¬ Good p ∧ value p0 / 2 < value p ∧
      ∀ q : X, time q ≤ time p → 2 * value p ≤ value q → Good q := by
  classical
  let V := value '' {p | time p ≤ time p0 ∧ ¬ Good p}
  have aqD : value p0 ∈ V := ⟨p0, ⟨le_rfl, hbad⟩, rfl⟩
  have hsup : value p0 ≤ sSup V := le_csSup hbound aqD
  have kF : sSup V / 2 < sSup V := by linarith
  obtain ⟨a, ⟨p, ⟨ht, hp⟩, rfl⟩, ha⟩ := exists_lt_of_lt_csSup ⟨value p0, aqD⟩ kF
  refine ⟨p, ht, hp, by linarith, ?_⟩
  intro q hq hv
  by_contra wYi
  have bj8 : value q ≤ sSup V :=
    le_csSup hbound ⟨q, ⟨hq.trans ht, wYi⟩, rfl⟩
  linarith
end PoincareMT.nD
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.nD
theorem wYo
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {U K : Set E} (hU : IsOpen U) (hK : IsPreconnected K)
    (hKU : K ⊆ U) {a : E} (ha : a ∈ K) (hna : -a ∈ K)
    (hf : Qe ℝ 1 f U) (hdim : Odd (Module.finrank ℝ E))
    (heven : (fun x => f (-x)) =ᶠ[𝓝 a] f) :
    ∃ x ∈ K, ¬ Function.Injective (fderiv ℝ f x) := by
  classical
  have hdf : Qi ℝ f (-a) :=
    (hf.contDiffAt (hU.mem_nhds (hKU hna))).differentiableAt (by norm_num)
  have hcomp := fderiv_comp a hdf (differentiableAt_id.neg : Qi ℝ (fun x : E => -x) a)
  have aap := heven.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (f ∘ fun x : E => -x) a = fderiv ℝ f a at aap
  rw [hcomp] at aap
  have hneg : fderiv ℝ (fun x : E => -x) a = -ContinuousLinearMap.id ℝ E :=
    (hasFDerivAt_id a).neg.fderiv
  have hderiv : fderiv ℝ f (-a) = -fderiv ℝ f a := by
    ext v
    have h := congrArg (fun L : E →L[ℝ] E => L v) aap
    simp only [ContinuousLinearMap.comp_apply, hneg, neg_apply,
      ContinuousLinearMap.id_apply, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  let D : E → ℝ := fun x => (fderiv ℝ f x).det
  have hdet : D (-a) = -D a := by
    dsimp [D]
    rw [hderiv]
    change LinearMap.det (-(fderiv ℝ f a).toLinearMap) = _
    rw [← neg_one_smul ℝ (fderiv ℝ f a).toLinearMap, LinearMap.det_smul,
      hdim.neg_one_pow, neg_one_mul]
  have afe : Qd D K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hU (by norm_num))).mono hKU
  by_contra! eMr
  have hnonzero (x : E) (hx : x ∈ K) : D x ≠ 0 := by
    intro hz
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
      (LinearMap.ker_eq_bot.mpr (eMr x hx))
  by_cases hsign : 0 ≤ D a
  · obtain ⟨x, hx, hz⟩ := hK.intermediate_value hna ha afe
      (show (0 : ℝ) ∈ Icc (D (-a)) (D a) from ⟨by rw [hdet]; linarith, hsign⟩)
    exact hnonzero x hx hz
  · obtain ⟨x, hx, hz⟩ := hK.intermediate_value ha hna afe
      (show (0 : ℝ) ∈ Icc (D a) (D (-a)) from
        ⟨(lt_of_not_ge hsign).le, by rw [hdet]; linarith⟩)
    exact hnonzero x hx hz
end PoincareMT.nD
end
section
open Set
theorem ContinuousOn.pt9
    {α β : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
    [Qb α] [OrderTopology α]
    [LinearOrder β] [Qb β] [OrderClosedTopology β]
    {f : α → β} {a b : α} (hf : Qd f (Icc a b))
    (hab : a ≤ b) {c : β} (ha : f a ≤ c) (hb : c ≤ f b) :
    ∃ t ∈ Icc a b, f t = c ∧ ∀ s ∈ Ico a t, f s < c := by
  have hne : (Icc a b ∩ f ⁻¹' {c}).Nonempty := by
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hf ⟨ha, hb⟩
    exact ⟨t, ht, hft⟩
  have hcompact : Qh (Icc a b ∩ f ⁻¹' {c}) :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht⟩ := hcompact.exists_isLeast hne
  refine ⟨t, ht.1.1, ht.1.2, ?_⟩
  intro s hs
  by_contra hsc
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hs.1
    (hf.mono (Icc_subset_Icc_right (hs.2.le.trans ht.1.1.2))) ⟨ha, le_of_not_gt hsc⟩
  have htr := ht.2 ⟨⟨hr.1, hr.2.trans (hs.2.le.trans ht.1.1.2)⟩, hfr⟩
  exact (not_lt_of_ge htr) (hr.2.trans_lt hs.2)
end
section
open Set
theorem ContinuousOn.ir4
    {A X : Type*} [ConditionallyCompleteLinearOrder A] [DenselyOrdered A]
    [Qb A] [OrderTopology A] [Qb X]
    {γ : A → X} {a b : A} {U : Set X}
    (hγ : Qd γ (Icc a b)) (hab : a ≤ b) (hU : IsOpen U)
    (ha : γ a ∈ U) (hb : γ b ∉ U) :
    ∃ t ∈ Ioc a b, γ t ∈ frontier U ∧ ∀ s ∈ Ico a t, γ s ∈ U := by
  let S := Icc a b ∩ γ ⁻¹' Uᶜ
  have hS : Qh S := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl) inter_subset_left
  have hSne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨t, ht⟩ := hS.exists_isLeast hSne
  have hat : a < t := by
    have hne : a ≠ t := by
      intro h
      exact ht.1.2 (h ▸ ha)
    exact lt_of_le_of_ne ht.1.1.1 hne
  have aeP : ∀ s ∈ Ico a t, γ s ∈ U := by
    intro s hs
    by_contra hnot
    have hts := ht.2 ⟨⟨hs.1, hs.2.le.trans ht.1.1.2⟩, hnot⟩
    exact (not_lt_of_ge hts) hs.2
  have hcont : Jm γ (Ico a t) t :=
    (hγ t ht.1.1).mono (fun s hs => ⟨hs.1, hs.2.le.trans ht.1.1.2⟩)
  have htcl : t ∈ closure (Ico a t) := by
    rw [closure_Ico hat.ne]
    exact ⟨hat.le, le_rfl⟩
  have hcl : γ t ∈ closure U :=
    closure_mono (image_subset_iff.mpr aeP) (hcont.mem_closure_image htcl)
  exact ⟨t, ⟨hat, ht.1.1.2⟩, ⟨hcl, fun h => ht.1.2 (interior_subset h)⟩, aeP⟩
theorem IsPreconnected.wSw
    {X : Type*} [Qb X] {S Y : Set X}
    (hS : IsPreconnected S) (hY : IsClosed Y)
    {x y : X} (hxS : x ∈ S) (hxY : x ∈ Y) (hyS : y ∈ S) (hyY : y ∉ Y) :
    ∃ z ∈ S, z ∈ frontier Y := by
  by_contra hnot
  have kO : ∀ z ∈ S, z ∉ frontier Y := by simpa only [not_exists, not_and] using hnot
  have hout : S ⊆ Yᶜ := hS.subset_of_closure_inter_subset hY.isOpen_compl
    ⟨y, hyS, hyY⟩ (by
      intro z hz
      by_contra hzY
      have hf : z ∈ frontier Yᶜ :=
        ⟨hz.1, by simpa only [hY.isOpen_compl.interior_eq] using hzY⟩
      rw [frontier_compl] at hf
      exact kO z hz.2 hf)
  exact hout hxS hxY
end
section
open Set MeasureTheory
namespace PoincareMT.nD
theorem wYp {X Y : Type*}
    [Qb X] [Qb Y] [Qq Y]
    {f : X → Y} {S : Set X} (hS : IsOpen S) (hf : Qd f S)
    (mu : Measure Y) (kL : mu (f '' S)ᶜ = 0)
    {B : Set Y} (hB : IsOpen B) :
    ∃ W : Set X, IsOpen W ∧ W ⊆ S ∧ f '' W ⊆ B ∧ mu (f '' W) = mu B := by
  refine ⟨S ∩ f ⁻¹' B, hf.isOpen_inter_preimage hS hB, inter_subset_left, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · rw [image_inter_preimage]
    exact Measure.measure_inter_eq_of_ae (ae_iff.mpr kL)
end PoincareMT.nD
end
section
open Set Filter
open scoped Topology
theorem wUp
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    {f : ℝ × E → F} {D : ℝ × E → ℝ × E →L[ℝ] F} {T : ℝ}
    (hf : Qd f (Ico 0 T ×ˢ univ))
    (hD : Qd D (Ico 0 T ×ˢ univ))
    (hd : ∀ p ∈ Ioo 0 T ×ˢ univ, Qo f (D p) p)
    {p : ℝ × E} (hp : p ∈ Ico 0 T ×ˢ univ) :
    Jh f (D p) (Ico 0 T ×ˢ univ) p := by
  rcases p with ⟨t, x⟩
  by_cases ht : t = 0
  · subst t
    have hT : 0 < T := hp.1.2
    have hb : 0 < T / 2 := half_pos hT
    have hbT : T / 2 < T := half_lt_self hT
    let U : Set (ℝ × E) := Ioo 0 (T / 2) ×ˢ univ
    have hsub : U ⊆ Ico 0 T ×ˢ univ := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      exact ⟨⟨hs.1.le, hs.2.trans hbT⟩, hy⟩
    have lU : U ⊆ Ioo 0 T ×ˢ univ := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      exact ⟨⟨hs.1, hs.2.trans hbT⟩, hy⟩
    have hclosure : closure U = Icc 0 (T / 2) ×ˢ (univ : Set E) := by
      simp only [U, closure_prod_eq, closure_Ioo hb.ne, closure_univ]
    have wYw : closure U ⊆ Ico 0 T ×ˢ univ := by
      rw [hclosure]
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      exact ⟨⟨hs.1, hs.2.trans_lt hbT⟩, hy⟩
    have hlim : Tendsto (fderiv ℝ f) (𝓝[U] (0, x)) (𝓝 (D (0, x))) := by
      apply ((hD (0, x) hp).mono hsub).congr'
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (hd q (lU hq)).fderiv.symm
    have hderiv : Jh f (D (0, x)) (closure U) (0, x) :=
      hasFDerivWithinAt_closure_of_tendsto_fderiv
        (fun q hq => (hd q (lU hq)).differentiableAt.differentiableWithinAt)
        ((convex_Ioo 0 (T / 2)).prod convex_univ) (isOpen_Ioo.prod isOpen_univ)
        (fun q hq => (hf q (wYw hq)).mono hsub) hlim
    apply hderiv.mono_of_mem_nhdsWithin
    rw [hclosure]
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        ((isOpen_Iio.preimage continuous_fst).mem_nhds hb)] with q hq hqb
    exact ⟨⟨hq.1.1, hqb.le⟩, mem_univ q.2⟩
  · exact (hd (t, x) ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm ht), hp.1.2⟩,
      hp.2⟩).hasFDerivWithinAt
end
section
open Set Filter
open scoped Topology
theorem lPN
    {X F : Type*} [Qb X] [Qa F]
    {f : ℝ × X → F} {g : X → F} {T C : ℝ} {x : X} {K : Set X}
    (hK : K ∈ 𝓝 x) (hg : Qr g x) (hzero : f (0, x) = g x)
    (hbound : ∀ t ∈ Ico 0 T, ∀ y ∈ K, ‖f (t, y) - g y‖ ≤ C * t) :
    Jm f (Ico 0 T ×ˢ univ) (0, x) := by
  have oD : Tendsto (fun p : ℝ × X => p.2)
      (𝓝[Ico 0 T ×ˢ univ] (0, x)) (𝓝 x) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htime : Tendsto (fun p : ℝ × X => C * p.1)
      (𝓝[Ico 0 T ×ˢ univ] (0, x)) (𝓝 0) := by
    have hc : ContinuousAt (fun p : ℝ × X => C * p.1) (0, x) := by fun_prop
    simpa only [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have cQ : Tendsto (fun p : ℝ × X => f p - g p.2)
      (𝓝[Ico 0 T ×ˢ univ] (0, x)) (𝓝 0) := by
    apply squeeze_zero_norm' _ htime
    filter_upwards [self_mem_nhdsWithin, oD.eventually hK] with p hp hpK
    exact hbound p.1 hp.1 p.2 hpK
  have hbase := hg.tendsto.comp oD
  change Tendsto f (𝓝[Ico 0 T ×ˢ univ] (0, x)) (𝓝 (f (0, x)))
  rw [hzero]
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using cQ.add hbase
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {E F : Type*} [Qa E] [Qc ℝ E] [Ja E]
  [Qa F] [Qc ℝ F] [Ja F]
  {H H' : Type*} [Qb H] [Qb H']
  {I : Qz ℝ E H} {J : Qz ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [Qb M] [Qb N]
  [Qx H M] [Qx H' N]
set_option backward.isDefEq.respectTransparency false in
theorem bVy {f : M → N} {x : M}
    (hf : ContMDiffAt I J ∞ f x)
    (hbij : Function.Bijective (mfderiv I J f x)) :
    map f (𝓝 x) = 𝓝 (f x) := by
  let c := extChartAt I x
  let d := extChartAt J (f x)
  let f' := writtenInExtChartAt I J x f
  have hF : Qs ℝ 1 f' (c x) := by
    simpa [f', c, writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).2
  have hderiv : mfderiv I J f x = fderiv ℝ f' (c x) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [f', c, I.range_eq_univ]
  have bnS : Function.Bijective (fderiv ℝ f' (c x)) := by
    rwa [hderiv] at hbij
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ f' (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hstrict : HasStrictFDerivAt f' (e : E →L[ℝ] F) (c x) :=
    hF.hasStrictFDerivAt' (hF.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  have cxT : map c.symm (𝓝 (c x)) = 𝓝 x := by
    simpa [c, I.range_eq_univ] using map_extChartAt_symm_nhdsWithin_range (I := I) x
  have cFU : map d.symm (𝓝 (d (f x))) = 𝓝 (f x) := by
    simpa [d, J.range_eq_univ] using map_extChartAt_symm_nhdsWithin_range (I := J) (f x)
  have hfc : Tendsto (f ∘ c.symm) (𝓝 (c x)) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.comp cxT.le
  have heq : d.symm ∘ f' =ᶠ[𝓝 (c x)] f ∘ c.symm := by
    filter_upwards [hfc.eventually
      ((isOpen_extChartAt_source (I := J) (f x)).mem_nhds
        (mem_extChartAt_source (I := J) (f x)))] with y hy
    exact d.left_inv hy
  have hFx : f' (c x) = d (f x) := by simp [f', c, d, writtenInExtChartAt]
  calc
    map f (𝓝 x) = map (f ∘ c.symm) (𝓝 (c x)) := by rw [← map_map, cxT]
    _ = map (d.symm ∘ f') (𝓝 (c x)) := map_congr heq.symm
    _ = map d.symm (map f' (𝓝 (c x))) := (map_map ..).symm
    _ = map d.symm (𝓝 (f' (c x))) := by rw [hstrict.map_nhds_eq_of_equiv]
    _ = 𝓝 (f x) := by rw [hFx, cFU]
theorem lNd {f : M → N} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I J ∞ f U)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv I J f x)) :
    IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [← bVy
    (hf.contMDiffAt (hU.mem_nhds hx)) (hbij x hx)]
  exact image_mem_map (hU.mem_nhds hx)
end PoincareMT.nD
end
section
open Set
open scoped ContDiff BigOperators
variable {𝕜 E ι : Type*} [Qg 𝕜]
  [Qa E] [Qc 𝕜 E] [Fintype ι] [Jd ι]
  {n : ℕ∞ω} {S : Set E} {A : E → Matrix ι ι 𝕜}
theorem ContDiffOn.matrix_det (hA : ∀ a b, Qe 𝕜 n (fun x => A x a b) S) :
    Qe 𝕜 n (fun x => (A x).det) S := by
  classical
  have heq : (fun x => (A x).det) = fun x =>
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : 𝕜) * ∏ i, A x (σ i) i := by
    funext x
    simp [Matrix.det_apply, Units.smul_def]
  rw [heq]
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun i _ => hA (σ i) i)
theorem ContDiffOn.psX (hA : ∀ a b, Qe 𝕜 n (fun x => A x a b) S)
    (hdet : ∀ x ∈ S, (A x).det ≠ 0) (a b : ι) :
    Qe 𝕜 n (fun x => (A x)⁻¹ a b) S := by
  classical
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  apply ((ContDiffOn.matrix_det hA).inv hdet).mul
  apply ContDiffOn.matrix_det
  intro i j
  by_cases hi : i = b
  · subst i
    simpa only [Matrix.updateRow_self] using
      (contDiffOn_const (c := (Pi.single a (1 : 𝕜) : ι → 𝕜) j) :
        Qe 𝕜 n (fun _ : E => (Pi.single a (1 : 𝕜) : ι → 𝕜) j) S)
  · simpa only [Matrix.updateRow_ne hi] using hA i j
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem pt0
    {𝕜 E H : Type*} [Qg 𝕜]
    [Qa E] [Qc 𝕜 E] [Qb H]
    (I : Qz 𝕜 E H) (m : ℕ∞ω) :
    ContMDiff (I.prod 𝓘(𝕜, E)) I.tangent m
      (fun p : H × E => (⟨p.1, p.2⟩ : TangentBundle I H)) := by
  convert! (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I) (n := m)) using 1
  rw [chartedSpaceSelf_prod]
  rfl
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
theorem eT1
    {𝕜 : Type*} [Qg 𝕜]
    {E : Type*} [Qa E] [Qc 𝕜 E]
    {U : Set E} (hU : IsOpen U) [Nonempty U] (x : U) :
    let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (Subtype.val : U → E) x =
      ContinuousLinearMap.id 𝕜 E := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
  change mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) x) x = _
  exact mfderiv_extChartAt_self
end
section
open Set Topology
universe u
namespace OpenPartialHomeomorph
variable {X : Type u} [Qb X] (e : Qp X X)
  {U : Set X} (hU : IsOpen U) [Nonempty U]
noncomputable def dEy : Qp U U :=
  let j := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  (j.trans e).trans j.symm
theorem pv9 (htarget : e.target ⊆ U) :
    (e.dEy hU).source = (Subtype.val : U → X) ⁻¹' e.source := by
  ext x
  simp only [dEy, trans_source, mem_inter_iff, mem_preimage,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, mem_univ, true_and,
    trans_apply, IsOpenEmbedding.toOpenPartialHomeomorph_apply, symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe]
  exact and_iff_left_of_imp (fun hx => htarget (e.map_source hx))
theorem wYe (x : U) (hx : e (x : X) ∈ U) :
    ((e.dEy hU x : U) : X) = e (x : X) := by
  simp only [dEy, trans_apply, IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  exact IsOpenEmbedding.toOpenPartialHomeomorph_right_inv Subtype.val
    hU.isOpenEmbedding_subtypeVal (by simpa only [Subtype.range_coe] using hx)
theorem wYf : (e.dEy hU).symm = e.symm.dEy hU := by
  simp only [dEy, trans_symm_eq_symm_trans_symm, symm_symm, trans_assoc]
theorem wYg (he : e.symm = e) :
    (e.dEy hU).symm = e.dEy hU := by
  rw [wYf, he]
end OpenPartialHomeomorph
end
section
open Set Filter
open scoped ContDiff Topology
variable {𝕜 : Type*} [Qg 𝕜]
  {E F G : Type*} [Qa E] [Qc 𝕜 E]
  [Qa F] [Qc 𝕜 F] [Qa G] [Qc 𝕜 G]
theorem ContDiffOn.pvt {f : E × F → G} {S : Set E} {U : Set F}
    (hf : Qe 𝕜 ∞ f (S ×ˢ U)) (hU : IsOpen U) :
    Qe 𝕜 ∞ (fun z : E × F => fderiv 𝕜 (fun y => f (z.1, y)) z.2)
      (S ×ˢ U) := by
  intro z hz
  have hmap : MapsTo (fun p : (E × F) × F => (p.1.1, p.2))
      ((S ×ˢ U) ×ˢ U) (S ×ˢ U) := fun _ hp => ⟨hp.1.1, hp.2⟩
  have hh : ContDiffWithinAt 𝕜 ∞
      (fun p : (E × F) × F => f (p.1.1, p.2)) ((S ×ˢ U) ×ˢ U) (z, z.2) :=
    (hf z hz).comp (z, z.2)
      (contDiffWithinAt_fst.fst.prodMk contDiffWithinAt_snd) hmap
  have hd : ContDiffWithinAt 𝕜 ∞
      (fun p : E × F => fderivWithin 𝕜 (fun y : F => f (p.1, y)) U p.2)
      (S ×ˢ U) z := hh.fderivWithin (f := fun (p : E × F) (y : F) => f (p.1, y))
    (g := fun p : E × F => p.2) contDiffWithinAt_snd hU.uniqueDiffOn (by simp) hz
    (fun _ hp => hp.2)
  apply hd.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (fderivWithin_of_isOpen hU hp.2).symm
theorem ContDiffOn.c2C {f : E × F → G} {S : Set E} {U : Set F}
    (hf : Qe 𝕜 ∞ f (S ×ˢ U)) (hU : IsOpen U) (m : ℕ) :
    Qe 𝕜 ∞
      (fun z : E × F => iteratedFDeriv 𝕜 m (fun y => f (z.1, y)) z.2) (S ×ˢ U) := by
  induction m with
  | zero =>
      let e := (continuousMultilinearCurryFin0 𝕜 F G).symm.toContinuousLinearEquiv
      exact e.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  | succ m ih =>
      let e := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => F) G).symm
      convert! e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
        (ih.pvt hU) using 1
end
section
namespace Poincare
variable {E : Type*} [Qa E] [Qn ℝ E]
theorem wYu {x : E} (hx : x ≠ 0) :
    Qo (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert! h using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, two_smul]
  change ‖x‖⁻¹ * inner ℝ x v = 1 / (2 * ‖x‖) * (inner ℝ x v + inner ℝ x v)
  field_simp
  ring
theorem isJ {f : ℝ → ℝ} {f' : ℝ} {x : E} (hx : x ≠ 0)
    (hf : Qf f f' ‖x‖) :
    Qo (fun y : E => f ‖y‖) ((f' / ‖x‖) • innerSL ℝ x) x := by
  convert! hf.comp_hasFDerivAt x (wYu hx) using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring
theorem pv2 {c b : ℝ → ℝ} {c' b' : ℝ} {x : E}
    (hx : x ≠ 0) (hc : Qf c c' ‖x‖) (hb : Qf b b' ‖x‖)
    (u v w : E) :
    fderiv ℝ (fun y : E => c ‖y‖ * inner ℝ u v +
      b ‖y‖ * (inner ℝ y u * inner ℝ y v)) x w =
      c' / ‖x‖ * inner ℝ x w * inner ℝ u v +
      b' / ‖x‖ * inner ℝ x w * (inner ℝ x u * inner ℝ x v) +
      b ‖x‖ * (inner ℝ w u * inner ℝ x v + inner ℝ x u * inner ℝ w v) := by
  have hu := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_const u x)
  have hv := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_const v x)
  have h := ((isJ hx hc).mul_const (inner ℝ u v)).add
    ((isJ hx hb).mul (hu.mul hv))
  change Qo (fun y : E => c ‖y‖ * inner ℝ u v +
    b ‖y‖ * (inner ℝ y u * inner ℝ y v)) _ x at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply,
    fderivInnerCLM_apply, inner_zero_right, zero_add, innerSL_apply_apply, smul_eq_mul,
    Pi.mul_apply, id_eq]
  ring
end Poincare
end
section
open scoped ContDiff
namespace Poincare
variable {E : Type*} [Qa E]
noncomputable def cuU (e : ℝ) (x : E) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + e ^ 2)
theorem wXo {e : ℝ} (he : 0 < e) (x : E) :
    0 < cuU e x := by
  unfold cuU
  positivity
theorem wXx (e : ℝ) (x : E) :
    ‖x‖ ≤ cuU e x := by
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ cuU e x := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg e))
theorem wXw {e : ℝ} (he : 0 ≤ e) :
    cuU e (0 : E) = e := by
  simp only [cuU, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq he]
variable [Qn ℝ E]
theorem wXs {e : ℝ} (he : 0 < e) :
    Qt ℝ ∞ (cuU e : E → ℝ) := by
  exact ((contDiff_norm_sq ℝ).add contDiff_const).sqrt (fun _ => by positivity)
theorem wXt {e : ℝ} (he : 0 < e) (x : E) :
    Qo (cuU e)
      ((cuU e x)⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ ^ 2 + e ^ 2 := by positivity
  convert! ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (e ^ 2)).sqrt
    hpos.ne' using 1
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, cuU, two_smul]
  change (Real.sqrt (‖x‖ ^ 2 + e ^ 2))⁻¹ * inner ℝ x v =
    1 / (2 * Real.sqrt (‖x‖ ^ 2 + e ^ 2)) * (inner ℝ x v + inner ℝ x v)
  field_simp
  ring
end Poincare
end
section
open scoped ENNReal
namespace ENNReal
theorem wR6 (V : ℝ≥0∞) (n : ℕ)
    {a q c d : ℝ} (ha : 0 < a) (hq : 0 < q) (hc : 0 ≤ c) (hd : 0 < d) :
    (ENNReal.ofReal (c / q) ^ n * V) / ENNReal.ofReal (a / q) ^ n =
      ENNReal.ofReal (c * d) ^ n * (V / ENNReal.ofReal (d * a) ^ n) := by
  have hreal : (c / q) ^ n / (a / q) ^ n = (c * d) ^ n / (d * a) ^ n := by
    rw [← div_pow, ← div_pow]
    congr 1
    field_simp
  have hcoeff : ENNReal.ofReal (c / q) ^ n / ENNReal.ofReal (a / q) ^ n =
      ENNReal.ofReal (c * d) ^ n / ENNReal.ofReal (d * a) ^ n := by
    calc
      _ = ENNReal.ofReal ((c / q) ^ n / (a / q) ^ n) := by
        rw [ENNReal.ofReal_div_of_pos (pow_pos (div_pos ha hq) n),
          ENNReal.ofReal_pow (div_nonneg hc hq.le),
          ENNReal.ofReal_pow (div_nonneg ha.le hq.le)]
      _ = ENNReal.ofReal ((c * d) ^ n / (d * a) ^ n) := congrArg ENNReal.ofReal hreal
      _ = _ := by
        rw [ENNReal.ofReal_div_of_pos (pow_pos (_root_.mul_pos hd ha) n),
          ENNReal.ofReal_pow (_root_.mul_nonneg hc hd.le),
          ENNReal.ofReal_pow (_root_.mul_nonneg hd.le ha.le)]
  rw [ENNReal.mul_div_right_comm, hcoeff]
  simp only [div_eq_mul_inv]
  ac_rfl
end ENNReal
end
section
open Set Filter
open scoped Topology ContDiff
namespace Real.smoothTransition
theorem wYv : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ,
    |deriv Real.smoothTransition x| ≤ C := by
  have hcont : Qj (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 2
  · exact (hC x hx).trans (le_max_right _ _)
  have hzero : deriv Real.smoothTransition x = 0 := by
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · apply HasDerivAt.deriv
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show x < 0 by linarith)] with y hy
      exact zero_of_nonpos hy.le
    · apply HasDerivAt.deriv
      apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds (show 1 < x by linarith)] with y hy
      exact one_of_one_le hy.le
  rw [hzero, abs_zero]
  exact zero_le_one.trans (le_max_left _ _)
end Real.smoothTransition
end
section
open Set Metric
open scoped Manifold ContDiff Topology InnerProductSpace
variable {E : Type*} [Qa E] [Qn ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
  {F : Type*} [Qa F] [Qc ℝ F]
  {H : Type*} [Qb H] {I : Qz ℝ F H}
  {M : Type*} [Qb M] [Qx H M]
  {m : WithTop ℕ∞} {f : M → sphere (0 : E) 1} {x : M}
theorem ContMDiffAt.wXg
    (hf : ContMDiffAt I 𝓘(ℝ, E) m (fun y => (f y : E)) x) :
    ContMDiffAt I (𝓡 n) m f x := by
  rw [contMDiffAt_iff_target]
  refine ⟨tendsto_subtype_rng.mpr hf.continuousAt, ?_⟩
  let v := -(f x)
  let U : _ ≃ₗᵢ[ℝ] _ := (OrthonormalBasis.fromOrthogonalSpanSingleton n
    (ne_zero_of_mem_unit_sphere v)).repr
  have hv : innerSL ℝ (v : E) (f x : E) ≠ 1 := by
    have hnorm : ‖(f x : E)‖ = 1 := norm_eq_of_mem_sphere (f x)
    simp only [v, coe_neg_sphere, innerSL_apply_apply, inner_neg_left,
      real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have hs : Qs ℝ m (stereoToFun (v : E)) (f x : E) :=
    contDiffOn_stereoToFun.contDiffAt
      ((isOpen_ne.preimage (innerSL ℝ (v : E)).continuous).mem_nhds hv)
  have h := (U.contDiff.contDiffAt.comp (f x : E) hs).contMDiffAt.comp x hf
  convert! h using 1
end
section
open scoped RealInnerProductSpace ContDiff
variable {E : Type*} [Qa E] [Qn ℝ E]
theorem e9e (v w a : E) :
    fderiv ℝ (stereoInvFunAux v) w a =
      (4 / (‖w‖ ^ 2 + 4)) • a -
        (8 * inner ℝ w a / (‖w‖ ^ 2 + 4) ^ 2) • w +
        (16 * inner ℝ w a / (‖w‖ ^ 2 + 4) ^ 2) • v := by
  have hne : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have hn := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hi := (hasDerivAt_inv hne).comp_hasFDerivAt w (hn.add_const 4)
  have h := hi.smul (((hasFDerivAt_id w).const_smul (4 : ℝ)).add
    ((hn.sub_const 4).smul_const v))
  change Qo (stereoInvFunAux v) _ w at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul,
    Function.comp_apply, Pi.add_apply, Pi.smul_apply, id_eq]
  match_scalars <;> field_simp <;> ring
theorem g7G (v w a b : E) (hv : ‖v‖ = 1)
    (hw : inner ℝ v w = 0) (ha : inner ℝ v a = 0) (hb : inner ℝ v b = 0) :
    inner ℝ (fderiv ℝ (stereoInvFunAux v) w a)
      (fderiv ℝ (stereoInvFunAux v) w b) =
        16 / (‖w‖ ^ 2 + 4) ^ 2 * inner ℝ a b := by
  have hne : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have hwv : inner ℝ w v = 0 := (real_inner_comm v w).trans hw
  have hav : inner ℝ a v = 0 := (real_inner_comm v a).trans ha
  rw [e9e, e9e]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, conj_trivial, hw, hb, hwv, hav,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_zero, sub_zero, zero_add,
    add_zero, real_inner_comm a w]
  field_simp
  ring
theorem wYr
    {F : Type*} [Qa F] [Qn ℝ F]
    (L : F →ₗᵢ[ℝ] E) (v : E) (hv : ‖v‖ = 1)
    (hL : ∀ a : F, inner ℝ v (L a) = 0) (x a b : F) :
    inner ℝ (fderiv ℝ (fun y => stereoInvFunAux v (L y)) x a)
      (fderiv ℝ (fun y => stereoInvFunAux v (L y)) x b) =
        16 / (‖x‖ ^ 2 + 4) ^ 2 * inner ℝ a b := by
  have h := (((contDiff_stereoInvFunAux (m := ∞) (v := v)).differentiable
    (by simp) (L x)).hasFDerivAt).comp x L.toContinuousLinearMap.hasFDerivAt
  change Qo (fun y => stereoInvFunAux v (L y)) _ x at h
  rw [h.fderiv]
  change inner ℝ (fderiv ℝ (stereoInvFunAux v) (L x) (L a))
    (fderiv ℝ (stereoInvFunAux v) (L x) (L b)) = _
  simpa only [L.norm_map, L.inner_map_map] using
    g7G v (L x) (L a) (L b) hv (hL x) (hL a) (hL b)
end
section
open scoped BigOperators
theorem wYx
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : ι → ℝ) (e : κ → ℝ) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (A : ι → κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) :
    (∑ i, ∑ j, A i j * v i * w j) ^ 2 ≤
      (∑ i, ∑ j, (d i)⁻¹ * (e j)⁻¹ * A i j ^ 2) *
        (∑ i, d i * v i ^ 2) * (∑ j, e j * w j ^ 2) := by
  classical
  let f (p : ι × κ) := A p.1 p.2 / Real.sqrt (d p.1 * e p.2)
  let g (p : ι × κ) := Real.sqrt (d p.1 * e p.2) * v p.1 * w p.2
  have hpair (i : ι) (j : κ) : f (i, j) * g (i, j) = A i j * v i * w j := by
    dsimp [f, g]
    have hs : Real.sqrt (d i * e j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos (hd i) (he j)))
    field_simp
  have hf (i : ι) (j : κ) : f (i, j) ^ 2 = (d i)⁻¹ * (e j)⁻¹ * A i j ^ 2 := by
    dsimp [f]
    rw [div_pow, Real.sq_sqrt (mul_pos (hd i) (he j)).le]
    field_simp
  have hg (i : ι) (j : κ) : g (i, j) ^ 2 = (d i * v i ^ 2) * (e j * w j ^ 2) := by
    dsimp [g]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos (hd i) (he j)).le]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp only [Fintype.sum_prod_type, hpair, hf, hg] at h
  rw [← Finset.sum_mul_sum] at h
  simpa only [mul_assoc] using h
theorem puG
    {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (A : ι → ι → ℝ) (v : ι → ℝ) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hA : (∑ i, ∑ j, (d i)⁻¹ * (d j)⁻¹ * A i j ^ 2) ≤ epsilon ^ 2) :
    |∑ i, ∑ j, A i j * v i * v j| ≤ epsilon * ∑ i, d i * v i ^ 2 := by
  have hQ : 0 ≤ ∑ i, d i * v i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hd i).le (sq_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hepsilon hQ)).mp
  rw [sq_abs]
  calc
    _ ≤ (∑ i, ∑ j, (d i)⁻¹ * (d j)⁻¹ * A i j ^ 2) *
        (∑ i, d i * v i ^ 2) ^ 2 := by
      simpa only [pow_two, mul_assoc] using wYx d d hd hd A v v
    _ ≤ epsilon ^ 2 * (∑ i, d i * v i ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hA (sq_nonneg _)
    _ = (epsilon * ∑ i, d i * v i ^ 2) ^ 2 := by ring
end
section
open Set Filter
open scoped Topology ContDiff Interval
namespace Real
private theorem wYB {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hC : 0 < C) (hd : ∀ x, C ≤ deriv f x) :
    Function.Surjective f := by
  apply hf.continuous.surjective
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (max 0 ((b - f 0) / C))] with x hx
    have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
    have hb : b - f 0 ≤ x * C := (div_le_iff₀ hC).mp ((le_max_right _ _).trans hx)
    have hg := mul_sub_le_image_sub_of_le_deriv hf hd hx0
    nlinarith
  · refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_le_atBot (min 0 ((b - f 0) / C))] with x hx
    have hx0 : x ≤ 0 := hx.trans (min_le_left _ _)
    have hb : x * C ≤ b - f 0 := (le_div_iff₀ hC).mp (hx.trans (min_le_right _ _))
    have hg := mul_sub_le_image_sub_of_le_deriv hf hd hx0
    nlinarith
theorem psO {c b A : ℝ} (hcb : c < b) (hbA : b < A) :
    ∃ e : ℝ ≃o ℝ, Qt ℝ ∞ (e : ℝ → ℝ) ∧
      Qt ℝ ∞ (e.symm : ℝ → ℝ) ∧ e A = b ∧
      (∀ x ≤ c, e x = x) ∧ ∀ x, 0 < deriv (e : ℝ → ℝ) x ∧
        deriv (e : ℝ → ℝ) x ≤ 1 := by
  let d := (c + b) / 2
  have hcd : c < d := by dsimp [d]; linarith
  have hdb : d < b := by dsimp [d]; linarith
  have hdA : d < A := hdb.trans hbA
  have hcA : c < A := hcb.trans hbA
  let χ : ℝ → ℝ := fun x => 1 - smoothTransition ((x - c) / (d - c))
  have hχ : Qt ℝ ∞ χ :=
    contDiff_const.sub ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      ((contDiff_id.sub contDiff_const).div_const (d - c)))
  have hχ0 (x : ℝ) : 0 ≤ χ x := sub_nonneg.mpr (smoothTransition.le_one _)
  have hχ1 (x : ℝ) : χ x ≤ 1 := sub_le_self _ (smoothTransition.nonneg _)
  have wYC {x : ℝ} (hx : x ≤ c) : χ x = 1 := by
    dsimp [χ]
    rw [smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hcd).le)]
    ring
  have wYD {x : ℝ} (hx : d ≤ x) : χ x = 0 := by
    dsimp [χ]
    rw [smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hcd)).mpr (by linarith))]
    ring
  let I : ℝ := ∫ x in c..A, χ x
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall hcA.le hχ0
  have hId : I ≤ d - c := by
    have hz : (∫ x in d..A, χ x) = 0 := by
      calc
        (∫ x in d..A, χ x) = ∫ _ in d..A, (0 : ℝ) :=
          intervalIntegral.integral_congr fun x hx =>
            wYD ((uIcc_of_le hdA.le ▸ hx).1)
        _ = 0 := by simp
    have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hcd.le
      (hχ.continuous.intervalIntegrable c d) (continuous_const.intervalIntegrable c d)
      (fun x _ => hχ1 x)
    have hs := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hχ.continuous.intervalIntegrable c d) (hχ.continuous.intervalIntegrable d A)
    dsimp [I]
    rw [← hs, hz, add_zero]
    simpa using hm
  have hIb : I < b - c := by linarith
  have hden : 0 < A - c - I := by linarith
  let l := (b - c - I) / (A - c - I)
  have hl : 0 < l := div_pos (by linarith) hden
  have hl1 : l < 1 := (div_lt_one hden).mpr (by linarith)
  have hleq : l * (A - c - I) = b - c - I := div_mul_cancel₀ _ hden.ne'
  let P : ℝ → ℝ := fun x => ∫ y in c..x, χ y
  have cQ9 (x : ℝ) : Qf P (χ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hχ.continuous.intervalIntegrable c x)
      hχ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hχ.continuous.continuousAt
  have hP : Qt ℝ ∞ P := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (cQ9 x).differentiableAt, ?_⟩
    have heq : deriv P = χ := funext fun x => (cQ9 x).deriv
    rw [heq]
    exact hχ
  let f : ℝ → ℝ := fun x => c + (l * (x - c) + (1 - l) * P x)
  have hf : Qt ℝ ∞ f :=
    contDiff_const.add ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add
      (contDiff_const.mul hP))
  have hfderiv (x : ℝ) : Qf f (l + (1 - l) * χ x) x := by
    convert! ((((hasDerivAt_id x).sub_const c).const_mul l).add
      ((cQ9 x).const_mul (1 - l))).const_add c using 1
    simp only [mul_one]
  have hd0 (x : ℝ) : l ≤ deriv f x := by
    rw [(hfderiv x).deriv]
    exact le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hl1).le (hχ0 x))
  have hd1 (x : ℝ) : deriv f x ≤ 1 := by
    rw [(hfderiv x).deriv]
    nlinarith [mul_le_mul_of_nonneg_left (hχ1 x) (sub_pos.mpr hl1).le]
  have hm : Jo f := strictMono_of_deriv_pos fun x => hl.trans_le (hd0 x)
  have hs : Function.Surjective f := wYB
    (fun x => (hfderiv x).differentiableAt) hl hd0
  let e : ℝ ≃o ℝ := hm.orderIsoOfSurjective f hs
  have he : (e : ℝ → ℝ) = f := rfl
  refine ⟨e, he ▸ hf, ?_, ?_, ?_, ?_⟩
  · exact e.toHomeomorph.contDiff_symm_deriv (fun x => (hl.trans_le (hd0 x)).ne')
      (fun x => (hfderiv x).congr_deriv (hfderiv x).deriv.symm) (he ▸ hf)
  · change f A = b
    change c + (l * (A - c) + (1 - l) * I) = b
    nlinarith [hleq]
  · intro x hx
    have hPx : P x = x - c := by
      calc
        P x = ∫ _ in c..x, (1 : ℝ) := intervalIntegral.integral_congr fun y hy =>
          wYC ((uIcc_of_ge hx ▸ hy).2)
        _ = x - c := by simp
    change f x = x
    dsimp [f]
    rw [hPx]
    ring
  · intro x
    rw [he]
    exact ⟨hl.trans_le (hd0 x), hd1 x⟩
end Real
end
section
open Set Metric
namespace Metric
variable {X : Type*} [Je X] {x : X}
theorem wYA
    (aAt : ∀ R r ε : ℝ, 0 ≤ r → r ≤ R → 0 < ε →
      closedBall x R ⊆ thickening (R - r + ε) (closedBall x r))
    {r : ℝ} (hr : 0 < r) : closure (ball x r) = closedBall x r := by
  apply Subset.antisymm closure_ball_subset_closedBall
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let s := max 0 (r - ε / 2)
  have hs : 0 ≤ s := le_max_left _ _
  have hsr : s < r := max_lt hr (by linarith)
  obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp
    (aAt r s (ε / 2) hs hsr.le (half_pos hε) hy)
  refine ⟨z, hz.trans_lt hsr, hyz.trans_le ?_⟩
  have o8 : r - ε / 2 ≤ s := le_max_right _ _
  linarith
variable [ProperSpace X]
theorem wYy
    (aAt : ∀ R r ε : ℝ, 0 ≤ r → r ≤ R → 0 < ε →
      closedBall x R ⊆ thickening (R - r + ε) (closedBall x r))
    {f : X → ℝ} (hf : Qj f) :
    Qd (fun r : ℝ => sSup (f '' closedBall x r)) (Ici 0) := by
  let S := fun r : ℝ => sSup (f '' closedBall x r)
  have hb (r : ℝ) : BddAbove (f '' closedBall x r) :=
    (isCompact_closedBall x r).bddAbove_image hf.continuousOn
  intro r hr
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall x (r + 1)).uniformContinuousOn_of_continuous
      hf.continuousOn) (ε / 2) (half_pos hε)
  have acM (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
      (hsR : s ≤ r + 1) (htR : t ≤ r + 1) (hst : |t - s| < δ / 4) :
      S t < S s + ε / 2 := by
    obtain ⟨y, hy, hSy⟩ := (isCompact_closedBall x t).exists_sSup_image_eq
      ⟨x, mem_closedBall_self ht⟩ hf.continuousOn
    have hyR : y ∈ closedBall x (r + 1) := closedBall_subset_closedBall htR hy
    by_cases hts : t ≤ s
    · have hys : y ∈ closedBall x s := closedBall_subset_closedBall hts hy
      have hle : f y ≤ S s := le_csSup (hb s) (mem_image_of_mem f hys)
      dsimp [S]
      rw [hSy]
      dsimp [S] at hle
      linarith
    · have hst' : s ≤ t := le_of_lt (lt_of_not_ge hts)
      obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp
        (aAt t s (δ / 4) hs hst' (by positivity) hy)
      have hzR : z ∈ closedBall x (r + 1) := closedBall_subset_closedBall hsR hz
      have hd : dist y z < δ := by
        have hd' := (abs_lt.mp hst).2
        linarith
      have hv := hδf y hyR z hzR hd
      rw [Real.dist_eq] at hv
      have hle : f z ≤ S s := le_csSup (hb s) (mem_image_of_mem f hz)
      change sSup (f '' closedBall x t) < S s + ε / 2
      rw [hSy]
      have cQ := (abs_lt.mp hv).2
      linarith
  refine ⟨min (1 / 2) (δ / 4), by positivity, ?_⟩
  intro s hs hsr
  rw [Real.dist_eq] at hsr
  have cQ := lt_of_lt_of_le hsr (min_le_right _ _)
  have hsR : s ≤ r + 1 := by
    have kF := (abs_lt.mp (lt_of_lt_of_le hsr (min_le_left _ _))).2
    linarith
  have h1 := acM r s hr hs (by linarith) hsR cQ
  have h2 := acM s r hs hr hsR (by linarith) (by simpa only [abs_sub_comm] using cQ)
  rw [Real.dist_eq]
  apply abs_lt.mpr
  change -ε < S s - S r ∧ S s - S r < ε
  constructor <;> linarith
theorem wYz
    (aAt : ∀ R r ε : ℝ, 0 ≤ r → r ≤ R → 0 < ε →
      closedBall x R ⊆ thickening (R - r + ε) (closedBall x r))
    {f : X → ℝ} (hf : Qj f) {r : ℝ} (hr : 0 < r) :
    sSup (f '' ball x r) = sSup (f '' closedBall x r) := by
  have hb : BddAbove (f '' closedBall x r) :=
    (isCompact_closedBall x r).bddAbove_image hf.continuousOn
  have hbo : BddAbove (f '' ball x r) := hb.mono (image_mono ball_subset_closedBall)
  have hlo : ∀ y ∈ ball x r, f y ≤ sSup (f '' ball x r) :=
    fun y hy => le_csSup hbo (mem_image_of_mem f hy)
  have hcl : closedBall x r ⊆ {y | f y ≤ sSup (f '' ball x r)} := by
    rw [← wYA aAt hr]
    exact closure_minimal hlo (isClosed_le hf continuous_const)
  apply le_antisymm
  · exact csSup_le ⟨f x, mem_image_of_mem f (mem_ball_self hr)⟩ (by
      rintro _ ⟨y, hy, rfl⟩
      exact le_csSup hb (mem_image_of_mem f (ball_subset_closedBall hy)))
  · exact csSup_le ⟨f x, mem_image_of_mem f (mem_closedBall_self hr.le)⟩ (by
      rintro _ ⟨y, hy, rfl⟩
      exact hcl hy)
end Metric
end
section
open scoped BigOperators
namespace PoincareMT.nD
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Jd ι] [Jd κ]
variable {R : Type*}
theorem flK [CommSemiring R] (d : κ → R) (T : (ι → κ) → R) :
    (∑ a : ι → κ, ∑ b : ι → κ,
      (∏ i, Matrix.diagonal d (a i) (b i)) * T a * T b) =
    ∑ a : ι → κ, (∏ i, d (a i)) * T a ^ 2 := by
  classical
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.diagonal_apply_eq]
    ring
  · intro b _ hba
    have hab : ∃ i, a i ≠ b i := by
      by_contra h
      apply hba
      funext i
      exact (not_exists_not.mp h i).symm
    obtain ⟨i, hi⟩ := hab
    have hzero : (∏ j, Matrix.diagonal d (a j) (b j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Matrix.diagonal_apply_ne d hi
    rw [hzero, zero_mul, zero_mul]
  · simp
theorem wPS [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (d : κ → R) (hd : ∀ i, 0 ≤ d i) (T : (ι → κ) → R) :
    0 ≤ ∑ a : ι → κ, ∑ b : ι → κ,
      (∏ i, Matrix.diagonal d (a i) (b i)) * T a * T b := by
  rw [flK]
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hd (a i)) (sq_nonneg _)
theorem wPU [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (d : κ → R) (hd : ∀ i, 0 ≤ d i) (T S : (ι → κ) → R) :
    (∑ a : ι → κ, ∑ b : ι → κ,
      (∏ i, Matrix.diagonal d (a i) (b i)) * T a * T b) ≤
      2 * (∑ a : ι → κ, ∑ b : ι → κ,
        (∏ i, Matrix.diagonal d (a i) (b i)) * S a * S b) +
      2 * (∑ a : ι → κ, ∑ b : ι → κ,
        (∏ i, Matrix.diagonal d (a i) (b i)) * (T a - S a) * (T b - S b)) := by
  simp only [flK, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have hw : 0 ≤ ∏ i, d (a i) := Finset.prod_nonneg fun i _ => hd (a i)
  have hsq : T a ^ 2 ≤ 2 * S a ^ 2 + 2 * (T a - S a) ^ 2 := by
    nlinarith [sq_nonneg (T a - 2 * S a)]
  nlinarith [mul_le_mul_of_nonneg_left hsq hw]
end PoincareMT.nD
end
section
open Set
open scoped ContDiff
variable {𝕜 : Type*} [Qg 𝕜]
  {E F G : Type*}
  [Qa E] [Qc 𝕜 E]
  [Qa F] [Qc 𝕜 F]
  [Qa G] [Qc 𝕜 G]
theorem ContinuousAffineMap.iteratedFDerivWithin_comp_right
    (g : G →ᴬ[𝕜] E) {f : E → F} {s : Set E} {n : ℕ∞ω}
    (hf : Qe 𝕜 n f s) (hs : Jc 𝕜 s)
    (hpre : Jc 𝕜 (g ⁻¹' s)) {x : G} (hx : g x ∈ s)
    {i : ℕ} (hi : i ≤ n) :
    iteratedFDerivWithin 𝕜 i (f ∘ g) (g ⁻¹' s) x =
      (iteratedFDerivWithin 𝕜 i f s (g x)).compContinuousLinearMap
        (fun _ => g.contLinear) :=
  (((hf.of_le hi).ftaylorSeriesWithin hs).comp_continuousAffineMap g
    |>.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hpre hx).symm
theorem flM
    {f : G × E → F} {J : Set G} {U : Set E} {n : ℕ∞ω}
    (hf : Qe 𝕜 n f (J ×ˢ U)) (hJ : Jc 𝕜 J) (hU : IsOpen U)
    {t : G} (ht : t ∈ J) {x : E} (hx : x ∈ U) {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv 𝕜 i (fun y => f (t, y)) x =
      (iteratedFDerivWithin 𝕜 i f (J ×ˢ U) (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr 𝕜 G E) := by
  let g : E →ᴬ[𝕜] G × E :=
    (ContinuousAffineMap.const 𝕜 E t).prod (ContinuousAffineMap.id 𝕜 E)
  have hpre : g ⁻¹' (J ×ˢ U) = U := by
    ext y
    simp [g, ht]
  have aj7 : g.contLinear = ContinuousLinearMap.inr 𝕜 G E := by
    ext v <;> rfl
  have lPR : Jc 𝕜 (g ⁻¹' (J ×ˢ U)) := by
    rw [hpre]
    exact hU.uniqueDiffOn
  have h := g.iteratedFDerivWithin_comp_right hf (hJ.prod hU.uniqueDiffOn)
    lPR (show g x ∈ J ×ˢ U from ⟨ht, hx⟩) hi
  rw [hpre, iteratedFDerivWithin_of_isOpen i hU hx, aj7] at h
  exact h
end
section
open Set Filter
open scoped ContDiff Topology
theorem wYV
    {𝕜 : Type*} [Qg 𝕜] [IsRCLikeNormedField 𝕜]
    {ι E F : Type*} [Qa E] [Qc 𝕜 E] [ProperSpace E]
    [Qa F] [Qc 𝕜 F]
    {l : Filter ι} [NeBot l] {f : ι → E → F}
    {p : E → FormalMultilinearSeries 𝕜 E F}
    (hf : ∀ i, Qt 𝕜 ∞ (f i))
    (hconv : ∀ m K, Qh K → Qv
      (fun i => iteratedFDeriv 𝕜 m (f i)) (fun x => p x m) l K) :
    HasFTaylorSeriesUpTo ∞ (fun x => (p x 0).curry0) p := by
  apply (hasFTaylorSeriesUpTo_top_iff' le_rfl).mpr
  refine ⟨fun _ => rfl, ?_⟩
  intro m x
  let e := continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => E) F
  have hnext := e.isometry.uniformContinuous.comp_tendstoUniformlyOn
    (hconv (m + 1) (Metric.closedBall x 1) (isCompact_closedBall x 1))
  apply hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball
    (hnext.mono Metric.ball_subset_closedBall)
  · intro i y _hy
    have hd := ((hf i).differentiable_iteratedFDeriv (m := m)
      (by exact_mod_cast ENat.natCast_lt_top m) y).hasFDerivAt
    convert! hd using 1
  · intro y _hy
    exact (hconv m {y} isCompact_singleton).tendsto_at (mem_singleton y)
  · exact Metric.mem_ball_self zero_lt_one
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Bundle
open scoped Manifold ContDiff Bundle
theorem lPQ {H M : Type*} [Qb H] [Qb M]
    [Qx H M] (lC : ∀ x y : M, chartAt H x = chartAt H y)
    (p : M) : (chartAt H p).source = univ := by
  apply eq_univ_of_forall
  intro x
  rw [lC p x]
  exact mem_chart_source _ x
section wYK
variable {𝕜 : Type*} [Qg 𝕜]
    {E : Type*} [Qa E] [Qc 𝕜 E]
    {H M : Type*} [Qb H] [Qb M]
    (I : Qz 𝕜 E H) [Qx H M] [Jn I 1 M]
    (lC : ∀ x y : M, chartAt H x = chartAt H y)
include lC
theorem fVu (p : M) :
    (trivializationAt E (Ql I) p).baseSet = univ := by
  rw [TangentBundle.trivializationAt_baseSet, lPQ lC]
theorem fVt (p x : M) :
    (trivializationAt E (Ql I) p).symmL 𝕜 x =
      ContinuousLinearMap.id 𝕜 E := by
  have hx : x ∈ (chartAt H p).source := by
    rw [lPQ lC]
    trivial
  rw [TangentBundle.symmL_trivializationAt_eq_core hx]
  have hc : achart H p = achart H x := Subtype.ext (lC p x)
  rw [hc]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangentBundleCore I M).coordChange_self
    (achart H x) x (mem_chart_source _ x) v
theorem ptS (p x : M) :
    (trivializationAt E (Ql I) p).continuousLinearMapAt 𝕜 x =
      ContinuousLinearMap.id 𝕜 E := by
  have hx : x ∈ (chartAt H p).source := by
    rw [lPQ lC]
    trivial
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  have hc : achart H p = achart H x := Subtype.ext (lC p x)
  rw [hc]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangentBundleCore I M).coordChange_self
    (achart H x) x (mem_chart_source _ x) v
theorem puD (p x : M) (v : Ql I x) :
    (trivializationAt E (Ql I) p) (TotalSpace.mk' E x v) = (x, v) := by
  have hx : x ∈ (trivializationAt E (Ql I) p).baseSet := by
    rw [fVu I lC]
    trivial
  have hh := (trivializationAt E (Ql I) p).apply_mk_symm hx v
  rw [← Trivialization.symmL_apply (R := 𝕜) _ hx,
    fVt I lC] at hh
  exact hh
theorem lNQ (p x : M) (B : E →L[𝕜] E →L[𝕜] 𝕜) :
    (trivializationAt (E →L[𝕜] E →L[𝕜] 𝕜)
      (fun y : M => Ql I y →L[𝕜] Ql I y →L[𝕜] 𝕜) p)
      (TotalSpace.mk' (E →L[𝕜] E →L[𝕜] 𝕜) x B) = (x, B) := by
  have hx : x ∈ (trivializationAt (E →L[𝕜] 𝕜)
      (fun y : M => Ql I y →L[𝕜] 𝕜) p).baseSet := by
    rw [hom_trivializationAt_baseSet, fVu I lC]
    exact ⟨mem_univ _, by simp⟩
  rw [hom_trivializationAt_apply]
  congr 1
  ext v w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    Function.comp_apply, fVt I lC]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hx]
  simp +instances [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    fVt I lC]
  rfl
theorem wYL (p x : M) (B : E →L[𝕜] E) :
    ContinuousLinearMap.inCoordinates E (Ql I)
      E (Ql I) p x p x B = B := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    fVt I lC, ptS I lC]
  rfl
theorem pwi (p x : M) (B : E →L[𝕜] E →L[𝕜] E) :
    ContinuousLinearMap.inCoordinates E (Ql I) (E →L[𝕜] E)
      (fun y : M => Ql I y →L[𝕜] Ql I y)
      p x p x B = B := by
  have hx : x ∈ (trivializationAt (E →L[𝕜] E)
      (fun y : M => Ql I y →L[𝕜] Ql I y) p).baseSet := by
    rw [hom_trivializationAt_baseSet, fVu I lC]
    exact ⟨mem_univ _, mem_univ _⟩
  ext v w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    Function.comp_apply, fVt I lC]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hx]
  rw [hom_trivializationAt_apply, wYL I lC]
  rfl
theorem ptT (p x : M) (B : E →L[𝕜] E →L[𝕜] E) :
    (trivializationAt (E →L[𝕜] E →L[𝕜] E) (fun y : M => Ql I y →L[𝕜]
      Ql I y →L[𝕜] Ql I y) p)
      (TotalSpace.mk' (E →L[𝕜] E →L[𝕜] E) x B) = (x, B) := by
  rw [hom_trivializationAt_apply, pwi I lC]
theorem lNR (p x : M)
    (B : E →L[𝕜] E →L[𝕜] E →L[𝕜] E) :
    (trivializationAt (E →L[𝕜] E →L[𝕜] E →L[𝕜] E)
      (fun y : M => Ql I y →L[𝕜] Ql I y →L[𝕜]
        Ql I y →L[𝕜] Ql I y) p)
          (TotalSpace.mk' (E →L[𝕜] E →L[𝕜] E →L[𝕜] E) x B) = (x, B) := by
  have hx : x ∈ (trivializationAt (E →L[𝕜] E →L[𝕜] E)
      (fun y : M => Ql I y →L[𝕜]
        Ql I y →L[𝕜] Ql I y) p).baseSet := by
    simp only [hom_trivializationAt_baseSet, fVu I lC,
      mem_inter_iff, mem_univ, and_self]
  rw [hom_trivializationAt_apply]
  congr 1
  ext u v w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    Function.comp_apply, fVt I lC]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 _ hx]
  rw [hom_trivializationAt_apply, pwi I lC]
  rfl
end wYK
theorem gFK
    {𝕜 : Type*} [Qg 𝕜]
    {E : Type*} [Qa E] [Qc 𝕜 E]
    {H M : Type*} [Qb H] [Qb M]
    (I : Qz 𝕜 E H) [Qx H M] [Jn I ∞ M]
    (lC : ∀ x y : M, chartAt H x = chartAt H y) (v : E) :
    ContMDiff I (I.prod 𝓘(𝕜, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := Ql I) x v) := by
  intro x
  rw [Bundle.contMDiffAt_section]
  simp only [puD I lC]
  exact contMDiffAt_const
end
section
open scoped BigOperators
theorem ContinuousLinearMap.lOz
    {E ι : Type*} [Qu E] [Qc ℝ E] [Fintype ι]
    (L : E →L[ℝ] Qk ℝ ι) {v : E} {b : ℝ} (hv : ‖v‖ ≤ b) :
    (∑ i, (L v i) ^ 2) ≤ (‖L‖ * b) ^ 2 := by
  apply (EuclideanSpace.real_norm_sq_eq (L v)).symm.trans_le
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
end
section
open scoped BigOperators
theorem ContinuousLinearMap.wYM
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {𝕜 I J F : Type*} [Qg 𝕜]
    [Fintype I] [Jd I] [Fintype J] [Jd J]
    [Qu F] [Qc 𝕜 F]
    (L : (PiLp p fun _ : I => 𝕜) →L[𝕜] (PiLp q fun _ : J => 𝕜) →L[𝕜] F) :
    L = ∑ i : I, ∑ j : J,
      (PiLp.proj p (fun _ : I => 𝕜) i).smulRight
        ((PiLp.proj q (fun _ : J => 𝕜) j).smulRight
          (L (PiLp.single p i 1) (PiLp.single q j 1))) := by
  let e : I → PiLp p (fun _ : I => 𝕜) := fun i => PiLp.single p i 1
  let f : J → PiLp q (fun _ : J => 𝕜) := fun j => PiLp.single q j 1
  have hu (u : PiLp p fun _ : I => 𝕜) : u = ∑ i : I, u i • e i := by
    simpa [e, PiLp.basisFun_repr, PiLp.basisFun_apply] using
      ((PiLp.basisFun p 𝕜 I).sum_repr u).symm
  have hv (v : PiLp q fun _ : J => 𝕜) : v = ∑ j : J, v j • f j := by
    simpa [f, PiLp.basisFun_repr, PiLp.basisFun_apply] using
      ((PiLp.basisFun q 𝕜 J).sum_repr v).symm
  ext u v
  conv_lhs => rw [hu u, hv v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change v j • (u i • L (e i) (f j)) = u i • (v j • L (e i) (f j))
  exact smul_comm _ _ _
noncomputable def ContinuousLinearMap.a77
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {𝕜 I J F : Type*} [Qg 𝕜]
    [Fintype I] [Fintype J] [Qu F] [Qc 𝕜 F] :
    (I → J → F) →L[𝕜]
      (PiLp p fun _ : I => 𝕜) →L[𝕜] (PiLp q fun _ : J => 𝕜) →L[𝕜] F :=
  ∑ i : I, ∑ j : J,
    ((ContinuousLinearMap.smulRightL 𝕜 (PiLp p fun _ : I => 𝕜)
      ((PiLp q fun _ : J => 𝕜) →L[𝕜] F) (PiLp.proj p (fun _ : I => 𝕜) i)).comp
      (ContinuousLinearMap.smulRightL 𝕜 (PiLp q fun _ : J => 𝕜) F
        (PiLp.proj q (fun _ : J => 𝕜) j))).comp
      ((ContinuousLinearMap.proj j : (J → F) →L[𝕜] F).comp
        (ContinuousLinearMap.proj i : (I → J → F) →L[𝕜] (J → F)))
theorem ContinuousLinearMap.pwj
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {𝕜 I J F : Type*} [Qg 𝕜]
    [Fintype I] [Fintype J] [Qu F] [Qc 𝕜 F]
    (a : I → J → F) :
    ContinuousLinearMap.a77 (p := p) (q := q) (𝕜 := 𝕜) a =
      ∑ i : I, ∑ j : J, (PiLp.proj p (fun _ : I => 𝕜) i).smulRight
        ((PiLp.proj q (fun _ : J => 𝕜) j).smulRight (a i j)) := by
  simp only [ContinuousLinearMap.a77, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl
theorem ContinuousLinearMap.fU2
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {𝕜 I J F : Type*} [Qg 𝕜]
    [Fintype I] [Jd I] [Fintype J] [Jd J]
    [Qu F] [Qc 𝕜 F]
    (L : (PiLp p fun _ : I => 𝕜) →L[𝕜] (PiLp q fun _ : J => 𝕜) →L[𝕜] F) :
    ContinuousLinearMap.a77
      (fun i j => L (PiLp.single p i 1) (PiLp.single q j 1)) = L := by
  rw [ContinuousLinearMap.pwj]
  exact L.wYM.symm
end
section
open scoped BigOperators
theorem PiLp.ptY
    {p : ENNReal} [Fact (1 ≤ p)] {𝕜 I : Type*} [Qg 𝕜]
    [Fintype I] (v : PiLp p fun _ : I => 𝕜) {C : ℝ}
    (hC : ∀ i, ‖v i‖ ≤ C) : ‖v‖ ≤ Fintype.card I * C := by
  classical
  let b := PiLp.basisFun p 𝕜 I
  let e : I → PiLp p (fun _ : I => 𝕜) := fun i => PiLp.single p i 1
  have hv : v = ∑ i : I, v i • e i := by
    simpa [b, e, PiLp.basisFun_repr, PiLp.basisFun_apply] using (b.sum_repr v).symm
  calc
    ‖v‖ = ‖∑ i : I, v i • e i‖ := congrArg norm hv
    _ ≤ ∑ i : I, ‖v i • e i‖ := norm_sum_le _ _
    _ = ∑ i : I, ‖v i‖ := by simp only [e, norm_smul, PiLp.norm_single, norm_one, mul_one]
    _ ≤ ∑ _i : I, C := Finset.sum_le_sum (fun i _ => hC i)
    _ = Fintype.card I * C := by simp
theorem ContinuousLinearMap.eTX
    {p : ENNReal} [Fact (1 ≤ p)] {𝕜 I F : Type*} [Qg 𝕜]
    [Fintype I] [Jd I] [Qu F] [Qc 𝕜 F]
    (L : (PiLp p fun _ : I => 𝕜) →L[𝕜] F) {C : ℝ}
    (hC : ∀ i, ‖L (PiLp.single p i (1 : 𝕜))‖ ≤ C) :
    ‖L‖ ≤ Fintype.card I * C := by
  have hsum : (∑ i : I, ‖L (PiLp.single p i (1 : 𝕜))‖) ≤ Fintype.card I * C := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hC i)
  apply L.opNorm_le_bound ((Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hsum)
  intro v
  let b := PiLp.basisFun p 𝕜 I
  have hv : v = ∑ i : I, v i • PiLp.single p i (1 : 𝕜) := by
    simpa [b, PiLp.basisFun_repr, PiLp.basisFun_apply] using (b.sum_repr v).symm
  calc
    ‖L v‖ = ‖∑ i : I, v i • L (PiLp.single p i (1 : 𝕜))‖ := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i : I, ‖v i • L (PiLp.single p i (1 : 𝕜))‖ := norm_sum_le _ _
    _ = ∑ i : I, ‖v i‖ * ‖L (PiLp.single p i (1 : 𝕜))‖ := by simp only [norm_smul]
    _ ≤ ∑ i : I, ‖v‖ * ‖L (PiLp.single p i (1 : 𝕜))‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = ‖v‖ * ∑ i : I, ‖L (PiLp.single p i (1 : 𝕜))‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖v‖ * (Fintype.card I * C) := mul_le_mul_of_nonneg_left hsum (norm_nonneg v)
    _ = (Fintype.card I * C) * ‖v‖ := mul_comm _ _
end
section
open scoped ContDiff BigOperators
namespace Poincare.Analysis.Calculus
variable {𝕜 E F : Type*} [Qg 𝕜]
  [Qa E] [Qc 𝕜 E]
  [Qa F] [Qc 𝕜 F]
theorem pvh {f : E → F} {x : E} (m : ℕ)
    (hf : Qs 𝕜 (m + 1) f x) (v : E) :
    ‖iteratedFDeriv 𝕜 m (fun y => fderiv 𝕜 f y v) x‖ ≤
      ‖ContinuousLinearMap.apply 𝕜 F v‖ * ‖iteratedFDeriv 𝕜 (m + 1) f x‖ := by
  simpa only [norm_iteratedFDeriv_fderiv, Function.comp_def,
    ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply 𝕜 F v).norm_iteratedFDeriv_comp_left
      (hf.fderiv_right (m := (m : ℕ∞ω)) (by simp)) (le_refl _)
theorem jPY {f g : E → F} {x : E} (m : ℕ)
    (hf : Qs 𝕜 m f x) (hg : Qs 𝕜 m g x) :
    ‖iteratedFDeriv 𝕜 m (fun y => f y - g y) x‖ ≤
      ‖iteratedFDeriv 𝕜 m f x‖ + ‖iteratedFDeriv 𝕜 m g x‖ := by
  change ‖iteratedFDeriv 𝕜 m (f - g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply hf hg]
  exact norm_sub_le _ _
theorem fl1 {ι : Type*} (s : Finset ι)
    {f : ι → E → F} {x : E} (m : ℕ)
    (hf : ∀ i ∈ s, Qs 𝕜 m (f i) x) :
    ‖iteratedFDeriv 𝕜 m (fun y => ∑ i ∈ s, f i y) x‖ ≤
      ∑ i ∈ s, ‖iteratedFDeriv 𝕜 m (f i) x‖ := by
  have hfun : (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by
    funext y
    simp only [Finset.sum_apply]
  rw [hfun, iteratedFDeriv_sum_apply hf]
  exact norm_sum_le _ _
end Poincare.Analysis.Calculus
end
section
open scoped BigOperators
namespace ContinuousLinearMap
theorem wYS
    {E : Type*} [Qu E] [Qn ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (hG : G.IsInvertible)
    {a B : ℝ} (ha : 0 ≤ a) (hB : 0 < B) (hGB : ‖G‖ ≤ B)
    (fKn : ∀ v, a * ‖v‖ ^ 2 ≤ G v v) (z : E) :
    (a / B ^ 2) * ‖z‖ ^ 2 ≤ (innerSL ℝ z) (G.inverse (innerSL ℝ z)) := by
  let v := G.inverse (innerSL ℝ z)
  have hv : G v = innerSL ℝ z := hG.self_apply_inverse _
  have hn : ‖z‖ ≤ B * ‖v‖ := by
    calc
      ‖z‖ = ‖G v‖ := by rw [hv, innerSL_apply_norm]
      _ ≤ ‖G‖ * ‖v‖ := G.le_opNorm v
      _ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right hGB (norm_nonneg v)
  have hs : ‖z‖ ^ 2 ≤ B ^ 2 * ‖v‖ ^ 2 := by
    nlinarith only [mul_self_le_mul_self (norm_nonneg z) hn]
  have hc : a * ‖v‖ ^ 2 ≤ (innerSL ℝ z) v := by
    simpa only [hv] using fKn v
  have hh := (mul_le_mul_of_nonneg_left hs ha).trans
    (show a * (B ^ 2 * ‖v‖ ^ 2) ≤ B ^ 2 * (innerSL ℝ z) v by
      nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg B)])
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hB)]
  nlinarith only [hh]
theorem wYT
    {I : Type*} [Fintype I]
    (G : Qk ℝ I →L[ℝ] Qk ℝ I →L[ℝ] ℝ)
    (z : Qk ℝ I) :
    (innerSL ℝ z) (G.inverse (innerSL ℝ z)) =
      ∑ i : I, ∑ j : I, (G.inverse (EuclideanSpace.proj j)) i * z i * z j := by
  have hz : innerSL ℝ z = ∑ j : I, z j • EuclideanSpace.proj j := by
    ext w
    simp [PiLp.inner_apply, mul_comm]
  rw [hz]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change z j * (z i * (G.inverse (EuclideanSpace.proj j)) i) = _
  ring
theorem wSF
    {I : Type*} [Fintype I]
    (G : Qk ℝ I →L[ℝ] Qk ℝ I →L[ℝ] ℝ) (hG : G.IsInvertible)
    {a B : ℝ} (ha : 0 ≤ a) (hB : 0 < B) (hGB : ‖G‖ ≤ B)
    (fKn : ∀ v, a * ‖v‖ ^ 2 ≤ G v v) (z : Qk ℝ I) :
    (a / B ^ 2) * (∑ i : I, z i ^ 2) ≤
      ∑ i : I, ∑ j : I, (G.inverse (EuclideanSpace.proj j)) i * z i * z j := by
  have hh := wYS G hG ha hB hGB fKn z
  rwa [wYT, EuclideanSpace.real_norm_sq_eq] at hh
end ContinuousLinearMap
end
section
namespace ContinuousLinearMap
theorem IsInvertible.ptA
    {𝕜 E ι : Type*} [Qg 𝕜]
    [Qa E] [Qc 𝕜 E] [Fintype ι] [Jd ι]
    {A : E →L[𝕜] E →L[𝕜] 𝕜} (hA : A.IsInvertible) (b : Module.Basis ι 𝕜 E) :
    (Matrix.of (fun i j => A (b i) (b j))).det ≠ 0 := by
  let : FiniteDimensional 𝕜 E := Module.Finite.of_basis b
  have hsep : A.toBilinForm.SeparatingLeft := by
    intro x hx
    apply hA.injective
    rw [map_zero]
    ext y
    exact hx y
  have hnd := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hsep
  have h := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hnd
  convert! h using 1
  congr 1
  ext i j
  simp only [Matrix.of_apply, LinearMap.BilinForm.toMatrix_apply,
    ContinuousLinearMap.toBilinForm_apply]
end ContinuousLinearMap
end
section
open Filter
open scoped ContDiff Topology
namespace Poincare.Analysis.Calculus
theorem wVK
    {𝕜 E F G : Type*} [Qg 𝕜]
    [Qa E] [Qc 𝕜 E]
    [Qa F] [Qc 𝕜 F]
    [Qa G] [Qc 𝕜 G]
    (L : F →L[𝕜] G) {f : E → F} {g : E → G} {x : E}
    (hf : Qs 𝕜 ∞ f x) (heq : g =ᶠ[𝓝 x] L ∘ f)
    (m : ℕ) {C A : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C)
    (nQ : ∀ j ≤ m, ‖iteratedFDeriv 𝕜 j f x‖ ≤ A) :
    Qs 𝕜 ∞ g x ∧ ∀ j ≤ m, ‖iteratedFDeriv 𝕜 j g x‖ ≤ C * A := by
  refine ⟨(L.contDiff.contDiffAt.comp x hf).congr_of_eventuallyEq heq, ?_⟩
  intro j hj
  rw [(heq.iteratedFDeriv 𝕜 j).self_of_nhds]
  exact (L.norm_iteratedFDeriv_comp_left hf (by exact_mod_cast le_top)).trans
    (mul_le_mul hL (nQ j hj) (norm_nonneg _) hC)
end Poincare.Analysis.Calculus
end
section
open Set Filter
open scoped ContDiff Topology
variable {𝕜 E F G : Type*} [Qg 𝕜]
  [Qa E] [Qc 𝕜 E]
  [Qa F] [Qc 𝕜 F]
  [Qa G] [Qc 𝕜 G]
theorem ContinuousLinearMap.fVg
    (L : E →L[𝕜] F) {f : F → G} {x : E} {m : ℕ}
    (hf : Qs 𝕜 (m : ℕ∞ω) f (L x)) :
    ‖iteratedFDeriv 𝕜 m (f ∘ L) x‖ ≤
      ‖iteratedFDeriv 𝕜 m f (L x)‖ * ‖L‖ ^ m := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (m : ℕ∞ω)) le_rfl (by simp)
  obtain ⟨U, hUs, hU, hx⟩ := mem_nhds_iff.mp hs
  have hV : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (hfs.mono hUs)
    hU.uniqueDiffOn hV.uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen m hV hx,
    iteratedFDerivWithin_of_isOpen m hU hx] at h
  rw [h]
  simpa using (iteratedFDeriv 𝕜 m f (L x)).norm_compContinuousLinearMap_le
    (fun _ : Fin m => L)
end
section
open Set
open scoped ContDiff BigOperators
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem pwh
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} {g : E → F}
    (hf : Qe ℝ ∞ f U) (hg : Qe ℝ ∞ g U)
    {x : E} (hx : x ∈ U) (m : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (aDS : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (aUM : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => f y • g y) x‖ ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A * B := by
  have hfi (j : ℕ) : iteratedFDerivWithin ℝ j f U x = iteratedFDeriv ℝ j f x :=
    iteratedFDerivWithin_eq_iteratedFDeriv (n := j) hU.uniqueDiffOn
      ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)) hx
  have hgi (j : ℕ) : iteratedFDerivWithin ℝ j g U x = iteratedFDeriv ℝ j g x :=
    iteratedFDerivWithin_eq_iteratedFDeriv (n := j) hU.uniqueDiffOn
      ((hg.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)) hx
  have hfg : iteratedFDerivWithin ℝ m (fun y => f y • g y) U x =
      iteratedFDeriv ℝ m (fun y => f y • g y) x :=
    iteratedFDerivWithin_eq_iteratedFDeriv (n := m) hU.uniqueDiffOn
      (((hf.smul hg).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)) hx
  have hb := norm_iteratedFDerivWithin_smul_le hf hg hU.uniqueDiffOn hx
    (n := m) (by exact_mod_cast le_top)
  simp only [hfg, hfi, hgi] at hb
  apply hb.trans
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (aDS i (by simpa using Finset.mem_range.mp hi))
      (Nat.cast_nonneg _))
    (aUM (m - i) (Nat.sub_le _ _)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hA)
theorem wYH
    {U : Set E} (hU : IsOpen U) {θ : E → ℝ} {f g : E → F}
    (hθ : Qe ℝ ∞ θ U) (hf : Qe ℝ ∞ f U) (hg : Qe ℝ ∞ g U)
    {x : E} (hx : x ∈ U) (m : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (lPP : ∀ j ≤ m, ‖iteratedFDeriv ℝ j θ x‖ ≤ A)
    (wYI : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => 1 - θ y) x‖ ≤ A)
    (aDS : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (aUM : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => (1 - θ y) • f y + θ y • g y) x‖ ≤
      2 * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A * B := by
  have hcomp : Qe ℝ ∞ (fun y => 1 - θ y) U := contDiffOn_const.sub hθ
  have hl := pwh hU hcomp hf hx m hA
    wYI aDS
  have hr := pwh hU hθ hg hx m hA lPP aUM
  change ‖iteratedFDeriv ℝ m (((fun y => 1 - θ y) • f) + θ • g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (i := m)
    (((hcomp.smul hf).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top))
    (((hθ.smul hg).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top))]
  apply (norm_add_le _ _).trans
  change ‖iteratedFDeriv ℝ m (fun y => (1 - θ y) • f y) x‖ +
    ‖iteratedFDeriv ℝ m (fun y => θ y • g y) x‖ ≤ _
  linarith
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
theorem gFy
    {F M : Type*} [Qa F] [Qc ℝ F] [Qb M]
    [Qx F M] [Jn 𝓘(ℝ, F) ∞ M]
    {E : Type*} [Qa E] [Qc ℝ E]
    (q : M) {φ : E → M} {x : E}
    (hφ : Jk 𝓘(ℝ, E) 𝓘(ℝ, F) φ x)
    (hq : φ x ∈ (extChartAt 𝓘(ℝ, F) q).source) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (extChartAt 𝓘(ℝ, F) q).symm
      ((extChartAt 𝓘(ℝ, F) q) (φ x))).comp
        (fderiv ℝ ((extChartAt 𝓘(ℝ, F) q) ∘ φ) x) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) φ x := by
  let c := extChartAt 𝓘(ℝ, F) q
  have hc : Jk 𝓘(ℝ, F) 𝓘(ℝ, F) c (φ x) :=
    ((contMDiffOn_extChartAt (I := 𝓘(ℝ, F)) (x := q) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source q).mem_nhds hq)).mdifferentiableAt (by simp)
  have hci : Jk 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c (φ x)) :=
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) q (c.map_source hq)).contMDiffAt
      (extChartAt_target_mem_nhds' (c.map_source hq))).mdifferentiableAt (by simp)
  have hlocal : c.symm ∘ (c ∘ φ) =ᶠ[𝓝 x] φ := by
    filter_upwards [hφ.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_source q).mem_nhds hq)] with y hy
    exact c.left_inv hy
  have hd := mfderiv_comp x hci (hc.comp x hφ)
  rw [mfderiv_eq_fderiv] at hd
  exact hd.symm.trans hlocal.mfderiv_eq
end
section
namespace Poincare
variable {E : Type*} [Qa E] [Qn ℝ E]
theorem lPx (x u v : E) :
    ‖inner ℝ x u • v - inner ℝ x v • u‖ ^ 2 =
      inner ℝ x u ^ 2 * inner ℝ v v + inner ℝ x v ^ 2 * inner ℝ u u -
        2 * inner ℝ x u * inner ℝ x v * inner ℝ u v := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u v]
  ring
theorem wWT {x : E} (hx : x ≠ 0) (u v : E) :
    0 ≤ inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 -
      ‖inner ℝ x u • v - inner ℝ x v • u‖ ^ 2 / ‖x‖ ^ 2 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let U := u - (inner ℝ x u / ‖x‖ ^ 2) • x
  let V := v - (inner ℝ x v / ‖x‖ ^ 2) • x
  have hi : inner ℝ U U * inner ℝ V V - inner ℝ U V ^ 2 =
      inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 -
        ‖inner ℝ x u • v - inner ℝ x v • u‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [lPx]
    dsimp only [U, V]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq x]
    rw [real_inner_comm x u, real_inner_comm x v]
    field_simp
    ring
  rw [← hi]
  nlinarith only [real_inner_mul_inner_self_le U V]
theorem wWW (c b : ℝ) (x u v : E) :
    (c * inner ℝ u u + b * (inner ℝ x u * inner ℝ x u)) *
        (c * inner ℝ v v + b * (inner ℝ x v * inner ℝ x v)) -
      (c * inner ℝ u v + b * (inner ℝ x u * inner ℝ x v)) ^ 2 =
      c ^ 2 * (inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2) +
        c * b * ‖inner ℝ x u • v - inner ℝ x v • u‖ ^ 2 := by
  rw [lPx]
  ring
end Poincare
end
section
namespace MultilinearMap
variable {E : Type*} [Qa E] [Qn ℝ E]
theorem icj
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d])
    (hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c])
    (p q : E) (r d s : ℝ) :
    A ![r • p, d • p + s • q, r • p, d • p + s • q] =
      r ^ 2 * s ^ 2 * A ![p, q, p, q] := by
  have hs0 (a b c f : E) (z : ℝ) :
      A ![z • a, b, c, f] = z * A ![a, b, c, f] := by
    simpa only [Matrix.vecCons, smul_eq_mul] using A.cons_smul ![b, c, f] z a
  have hs1 (a b c f : E) (z : ℝ) :
      A ![a, z • b, c, f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      (A.curryLeft a).cons_smul ![c, f] z b
  have hs2 (a b c f : E) (z : ℝ) :
      A ![a, b, z • c, f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      ((A.curryLeft a).curryLeft b).cons_smul ![f] z c
  have hs3 (a b c f : E) (z : ℝ) :
      A ![a, b, c, z • f] = z * A ![a, b, c, f] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons, smul_eq_mul] using
      (((A.curryLeft a).curryLeft b).curryLeft c).cons_smul ![] z f
  have ha1 (a b c f z : E) :
      A ![a, b + c, f, z] = A ![a, b, f, z] + A ![a, c, f, z] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
      (A.curryLeft a).cons_add ![f, z] b c
  have ha3 (a b c f z : E) :
      A ![a, b, c, f + z] = A ![a, b, c, f] + A ![a, b, c, z] := by
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
      (((A.curryLeft a).curryLeft b).curryLeft c).cons_add ![] f z
  have hf (a b c : E) : A ![a, a, b, c] = 0 := by
    linarith only [fO a a b c]
  have hl (a b c : E) : A ![a, b, c, c] = 0 := by
    linarith only [hlast a b c c]
  simp only [hs0, hs2, ha1, ha3, hs1, hs3, hf, hl]
  ring
theorem wRK
    (A : MultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (fO : ∀ a b c d, A ![a, b, c, d] = -A ![b, a, c, d])
    (hlast : ∀ a b c d, A ![a, b, c, d] = -A ![a, b, d, c])
    (hunit : ∀ p q : E, ‖p‖ = 1 → ‖q‖ = 1 → inner ℝ p q = 0 →
      0 ≤ A ![p, q, p, q]) (u v : E) : 0 ≤ A ![u, v, u, v] := by
  by_cases hu : u = 0
  · subst u
    rw [A.map_coord_zero (0 : Fin 4) rfl]
  let r := ‖u‖
  let p := r⁻¹ • u
  have hp : ‖p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
  have hup : u = r • p := by
    simp [p, r, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let d := inner ℝ p v
  let w := v - d • p
  have hvw : v = d • p + w := by dsimp only [w]; abel
  have hpw : inner ℝ p w = 0 := by
    simp [w, d, inner_sub_right, inner_smul_right, hp]
  by_cases hw : w = 0
  · have hv0 : v = d • p + (0 : ℝ) • (0 : E) := by simpa [hw] using hvw
    rw [congrArg₂ (fun a b => A ![a, b, a, b]) hup hv0,
      icj A fO hlast p 0 r d 0]
    simp
  let s := ‖w‖
  let q := s⁻¹ • w
  have hq : ‖q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw
  have hpq : inner ℝ p q = 0 := by simp [q, inner_smul_right, hpw]
  have hwq : w = s • q := by
    simp [q, s, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hvq : v = d • p + s • q := by rw [← hwq]; exact hvw
  rw [congrArg₂ (fun a b => A ![a, b, a, b]) hup hvq,
    icj A fO hlast p q r d s]
  exact mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg s)) (hunit p q hp hq hpq)
end MultilinearMap
end
section
set_option maxSynthPendingDepth 8
namespace ContinuousLinearMap
variable {𝕜 : Type*} [Qg 𝕜]
  {E F G H : Type*} [Qu E] [Qc 𝕜 E]
  [Qu F] [Qc 𝕜 F]
  [Qu G] [Qc 𝕜 G]
  [Qu H] [Qc 𝕜 H]
theorem puP (L : E →L[𝕜] F) (K : G →L[𝕜] H)
    (A : E →L[𝕜] E →L[𝕜] H) (B : F →L[𝕜] F →L[𝕜] G)
    (h : ∀ u v, A u v = K (B (L u) (L v))) :
    ‖A‖ ≤ ‖K‖ * ‖B‖ * ‖L‖ ^ 2 := by
  apply A.opNorm_le_bound₂ (by positivity)
  intro u v
  rw [h]
  calc
    _ ≤ ‖K‖ * ‖B (L u) (L v)‖ := K.le_opNorm _
    _ ≤ ‖K‖ * (‖B‖ * ‖L u‖ * ‖L v‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm₂ _ _) (norm_nonneg _)
    _ ≤ ‖K‖ * (‖B‖ * (‖L‖ * ‖u‖) * (‖L‖ * ‖v‖)) := by
      gcongr
      · exact L.le_opNorm u
      · exact L.le_opNorm v
    _ = (‖K‖ * ‖B‖ * ‖L‖ ^ 2) * ‖u‖ * ‖v‖ := by ring
theorem wUm (L : E →L[𝕜] F) (K : G →L[𝕜] H)
    (A : E →L[𝕜] E →L[𝕜] E →L[𝕜] H)
    (B : F →L[𝕜] F →L[𝕜] F →L[𝕜] G)
    (h : ∀ u v w, A u v w = K (B (L u) (L v) (L w))) :
    ‖A‖ ≤ ‖K‖ * ‖B‖ * ‖L‖ ^ 3 := by
  apply A.opNorm_le_bound (by positivity)
  intro u
  apply (A u).opNorm_le_bound₂ (by positivity)
  intro v w
  rw [h]
  calc
    _ ≤ ‖K‖ * ‖B (L u) (L v) (L w)‖ := K.le_opNorm _
    _ ≤ ‖K‖ * (‖B‖ * ‖L u‖ * ‖L v‖ * ‖L w‖) :=
      mul_le_mul_of_nonneg_left
        ((B (L u) (L v)).le_of_opNorm_le (B.le_opNorm₂ (L u) (L v)) (L w))
        (norm_nonneg _)
    _ ≤ ‖K‖ * (‖B‖ * (‖L‖ * ‖u‖) * (‖L‖ * ‖v‖) * (‖L‖ * ‖w‖)) := by
      gcongr
      · exact L.le_opNorm u
      · exact L.le_opNorm v
      · exact L.le_opNorm w
    _ = (‖K‖ * ‖B‖ * ‖L‖ ^ 3) * ‖u‖ * ‖v‖ * ‖w‖ := by ring
end ContinuousLinearMap
end
section
open Set MeasureTheory
open scoped BigOperators
namespace MeasureTheory
variable {X : Type*} [Qb X] [Qq X] [Jp X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
  {U : Set X} {w f : X → ℝ}
theorem ewo (hU : IsOpen U) (hw : Qd w U)
    (hwc : Jb w) (hwU : tsupport w ⊆ U) (hf : Qd f U) :
    Integrable (fun x => w x * f x) μ := by
  have hc : Qj (fun x => w x * f x) :=
    (hw.mul hf).continuous_of_tsupport_subset hU
      (tsupport_mul_subset_left.trans hwU)
  exact hc.integrable_of_hasCompactSupport (hwc.mul_right (f' := f))
theorem pta {I : Type*} (s : Finset I)
    (hU : IsOpen U) (hw : Qd w U) (hwc : Jb w)
    (hwU : tsupport w ⊆ U) (hw0 : ∀ x ∈ tsupport w, 0 ≤ w x)
    {q : I → X → ℝ} {g : X → ℝ}
    (hq : ∀ i ∈ s, Qd (q i) U) (hg : Qd g U)
    (hpoint : ∀ x ∈ tsupport w, (∑ i ∈ s, q i x) ≤ g x) :
    (∑ i ∈ s, ∫ x, w x * q i x ∂μ) ≤ ∫ x, w x * g x ∂μ := by
  have hqi (i : I) (hi : i ∈ s) : Integrable (fun x => w x * q i x) μ :=
    ewo hU hw hwc hwU (hq i hi)
  rw [← integral_finsetSum _ hqi]
  apply integral_mono (integrable_finsetSum _ hqi)
    (ewo hU hw hwc hwU hg)
  intro x
  by_cases hx : x ∈ tsupport w
  · simpa only [Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (hpoint x hx) (hw0 x hx)
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, Finset.sum_const_zero, le_refl]
end MeasureTheory
end
section
open Set MeasureTheory
open scoped BigOperators
namespace MeasureTheory
theorem pv8
    {X I : Type*} [Qq X] {μ : Measure X} (s : Finset I)
    {K : Set X} {Q : I → Set X} {f : X → ℝ}
    (hK : Qm K) (hQ : ∀ i ∈ s, Qm (Q i))
    (hfK : IntegrableOn f K μ) (hfQ : ∀ i ∈ s, IntegrableOn f (Q i) μ)
    (hf0 : ∀ x, 0 ≤ f x) (hcover : K ⊆ ⋃ i ∈ s, Q i) :
    (∫ x in K, f x ∂μ) ≤ ∑ i ∈ s, ∫ x in Q i, f x ∂μ := by
  classical
  have hi (i : I) (hi : i ∈ s) : Integrable ((Q i).indicator f) μ :=
    (hfQ i hi).integrable_indicator (hQ i hi)
  have h0 (i : I) (x : X) : 0 ≤ (Q i).indicator f x := by
    by_cases hx : x ∈ Q i <;> simp [hx, hf0 x]
  calc
    (∫ x in K, f x ∂μ) = ∫ x, K.indicator f x ∂μ := (integral_indicator hK).symm
    _ ≤ ∫ x, ∑ i ∈ s, (Q i).indicator f x ∂μ := by
      apply integral_mono (hfK.integrable_indicator hK) (integrable_finsetSum _ hi)
      intro x
      by_cases hx : x ∈ K
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
        obtain ⟨his, hxi⟩ := mem_iUnion.mp hxi
        rw [indicator_of_mem hx]
        calc
          f x = (Q i).indicator f x := (indicator_of_mem hxi f).symm
          _ ≤ ∑ j ∈ s, (Q j).indicator f x := Finset.single_le_sum (fun j _ => h0 j x) his
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg (fun i _ => h0 i x)
    _ = ∑ i ∈ s, ∫ x, (Q i).indicator f x ∂μ := integral_finsetSum s hi
    _ = ∑ i ∈ s, ∫ x in Q i, f x ∂μ :=
      Finset.sum_congr rfl (fun i hi => integral_indicator (hQ i hi))
theorem lPJ
    {X : Type*} [Qq X] {μ : Measure X}
    {Q : Set X} (hQ : Qm Q) {φ f : X → ℝ}
    (hi : Integrable (fun x => φ x ^ 2 * f x) μ)
    (hf0 : ∀ x, 0 ≤ f x) (hφ : ∀ x ∈ Q, φ x = 1) :
    (∫ x in Q, f x ∂μ) ≤ ∫ x, φ x ^ 2 * f x ∂μ := by
  calc
    (∫ x in Q, f x ∂μ) = ∫ x in Q, φ x ^ 2 * f x ∂μ := by
      apply setIntegral_congr_fun hQ
      intro x hx
      change f x = φ x ^ 2 * f x
      rw [hφ x hx, one_pow, one_mul]
    _ ≤ ∫ x, φ x ^ 2 * f x ∂μ :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall (fun x =>
        mul_nonneg (sq_nonneg _) (hf0 x)))
end MeasureTheory
end
section
open scoped BigOperators
theorem pv5 {a b : ℕ → ℝ} {C q r : ℝ}
    (hzero : b 0 ≤ C * (a 0 + r * a 1 + r ^ 2 * a 2))
    (hone : b 1 ≤ C * (q * a 0 + a 1 + r * a 2))
    (htail : ∀ n, b (n + 2) ≤ C * (q * a (n + 1) + a (n + 2) + r * a (n + 3)))
    (k : ℕ) :
    (∑ i ∈ Finset.range (k + 3), b i) ≤ C *
      ((q + 1 + r) * (∑ i ∈ Finset.range (k + 3), a i) - r * a 0 + r ^ 2 * a 2 -
        q * a (k + 2) + r * a (k + 3)) := by
  induction k with
  | zero =>
    have hh := add_le_add (add_le_add hzero hone) (htail 0)
    norm_num only [Nat.zero_add] at hh ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    convert hh using 1
    · rfl
    · ring
  | succ k ih =>
    have hrow : b (k + 3) ≤ C * (q * a (k + 2) + a (k + 3) + r * a (k + 4)) := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using htail (k + 1)
    have enF : (∑ i ∈ Finset.range (k + 1 + 3), b i) =
        (∑ i ∈ Finset.range (k + 3), b i) + b (k + 3) := by
      rw [show k + 1 + 3 = k + 3 + 1 by omega, Finset.sum_range_succ]
    have gmF : (∑ i ∈ Finset.range (k + 1 + 3), a i) =
        (∑ i ∈ Finset.range (k + 3), a i) + a (k + 3) := by
      rw [show k + 1 + 3 = k + 3 + 1 by omega, Finset.sum_range_succ]
    rw [enF, gmF]
    convert add_le_add ih hrow using 1
    · rfl
    · simp only [Nat.add_assoc, Nat.reduceAdd]
      ring
theorem wXX {E R : ℕ → ℝ} {C : ℝ}
    (hn : ∀ i, 0 ≤ E i) (hC : 0 ≤ C)
    (hzero : R 0 ≤ C * (E 0 + E 1 + E 2))
    (hone : R 1 ≤ C * (E 0 + E 1 + E 2))
    (htail : ∀ n, R (n + 2) ≤ C * (E (n + 1) + E (n + 2) + E (n + 3)))
    (k : ℕ) :
    (∑ i ∈ Finset.range (k + 3), (1 / 2 : ℝ) ^ i * R i) ≤
      8 * C * (∑ i ∈ Finset.range (k + 3), (1 / 2 : ℝ) ^ i * E i) +
        2 * C * ((1 / 2 : ℝ) ^ (k + 3) * E (k + 3)) := by
  let a := fun i => (1 / 2 : ℝ) ^ i * E i
  let b := fun i => (1 / 2 : ℝ) ^ i * R i
  have ha (i) : 0 ≤ a i := mul_nonneg (pow_nonneg (by norm_num) _) (hn i)
  have h0 : b 0 ≤ C * (a 0 + 2 * a 1 + 2 ^ 2 * a 2) := by
    calc
      b 0 = R 0 := by simp [b]
      _ ≤ C * (E 0 + E 1 + E 2) := hzero
      _ = C * (a 0 + 2 * a 1 + 2 ^ 2 * a 2) := by dsimp [a]; ring
  have h1 : b 1 ≤ C * ((1 / 2) * a 0 + a 1 + 2 * a 2) := by
    calc
      b 1 = (1 / 2) * R 1 := by simp [b]
      _ ≤ (1 / 2) * (C * (E 0 + E 1 + E 2)) :=
        mul_le_mul_of_nonneg_left hone (by norm_num)
      _ = C * ((1 / 2) * a 0 + a 1 + 2 * a 2) := by dsimp [a]; ring
  have ht (n : ℕ) : b (n + 2) ≤ C * ((1 / 2) * a (n + 1) + a (n + 2) + 2 * a (n + 3)) := by
    calc
      b (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 2) *
          (C * (E (n + 1) + E (n + 2) + E (n + 3))) :=
        mul_le_mul_of_nonneg_left (htail n) (pow_nonneg (by norm_num) _)
      _ = _ := by dsimp [a]; simp only [pow_add]; ring
  have hh := pv5 h0 h1 ht k
  let A := ∑ i ∈ Finset.range (k + 3), a i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => ha i)
  have htwo : a 2 ≤ A := Finset.single_le_sum (fun i _ => ha i)
    (Finset.mem_range.mpr (by omega))
  have hinter : ((1 / 2 : ℝ) + 1 + 2) * A - 2 * a 0 + 2 ^ 2 * a 2 -
      (1 / 2) * a (k + 2) + 2 * a (k + 3) ≤ 8 * A + 2 * a (k + 3) := by
    nlinarith [ha 0, ha (k + 2)]
  exact hh.trans ((mul_le_mul_of_nonneg_left hinter hC).trans_eq (by ring))
end
section
open Set
theorem pv6
    {f : ℝ → ℝ} {a b C ε δ : ℝ} (hf : Qd f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qi ℝ f t)
    (hfa : f a ≤ δ)
    (hr : ∀ t ∈ Ioo a b, deriv f t ≤ C * f t + ε) :
    ∀ t ∈ Icc a b, f t ≤ gronwallBound δ C ε (t - a) := by
  let g : ℝ → ℝ := fun t => gronwallBound δ C ε (t - a)
  have hgd (t : ℝ) : Qf g (C * g t + ε) t :=
    hasDerivAt_gronwallBound_shift δ C ε t a
  have hg : Qj g := continuous_iff_continuousAt.mpr (fun t => (hgd t).continuousAt)
  let H : ℝ → ℝ := fun t => Real.exp (-C * (t - a)) * (f t - g t)
  have hH : Qd H (Icc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      (hf.sub hg.continuousOn)
  have hHd (t : ℝ) (ht : t ∈ Ioo a b) :
      Qf H (Real.exp (-C * (t - a)) * (deriv f t - C * f t - ε)) t := by
    convert! (((hasDerivAt_id t).sub_const a).const_mul (-C)).exp.mul
      ((hd t ht).hasDerivAt.sub (hgd t)) using 1
    simp only [id_eq, Pi.sub_apply]
    ring
  have hanti : AntitoneOn H (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hH
    · intro t ht
      rw [interior_Icc] at ht
      exact (hHd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hHd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hr t ht])
  intro t ht
  have hle := hanti (show a ∈ Icc a b from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  have hHa : H a ≤ 0 := by
    simpa only [H, g, sub_self, gronwallBound_x0, mul_zero, Real.exp_zero, one_mul]
      using sub_nonpos.mpr hfa
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hle.trans hHa) (Real.exp_pos _))
end
section
open Set
namespace OpenPartialHomeomorph
variable {X Y : Type*} [Qb X] [Qb Y]
  (e : Qp X Y) {S : Set X}
namespace brh
theorem dUd (hS : S ⊆ e.source) : e.IsImage S (e '' S) := by
  intro x hx
  constructor
  · rintro ⟨y, hy, he⟩
    exact e.injOn (hS hy) hx he ▸ hy
  · exact mem_image_of_mem e
end brh
export brh (dUd)
theorem pwn [T2Space Y]
    (hK : Qh (closure S)) (hsource : closure S ⊆ e.source) :
    e '' closure S = closure (e '' S) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ((e.continuousOn x (hsource hx)).mono (subset_closure.trans hsource)).mem_closure_image hx
  · apply closure_minimal (image_mono subset_closure)
    exact (hK.image_of_continuousOn (e.continuousOn.mono hsource)).isClosed
theorem puk [T2Space Y]
    (hK : Qh (closure S)) (hsource : closure S ⊆ e.source) :
    closure (e '' S) ⊆ e.target := by
  rw [← e.pwn hK hsource]
  rintro _ ⟨x, hx, rfl⟩
  exact e.map_source (hsource hx)
theorem lOu [T2Space Y]
    (hK : Qh (closure S)) (hsource : closure S ⊆ e.source) :
    e '' frontier S = frontier (e '' S) := by
  have himage := e.dUd (subset_closure.trans hsource)
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (himage.frontier.apply_mem_iff (hsource (frontier_subset_closure hx))).mpr hx
  · intro y hy
    have htarget := e.puk hK hsource
      (frontier_subset_closure hy)
    exact ⟨e.symm y, (himage.frontier.symm_apply_mem_iff htarget).mpr hy,
      e.right_inv htarget⟩
end OpenPartialHomeomorph
end
section
open Set Filter
open scoped ContDiff Topology
theorem pwm
    {𝕜 : Type*} [Qg 𝕜]
    {ι E F : Type*} [Qa E] [Qc 𝕜 E]
    [Qa F] [Qc 𝕜 F]
    {Ω : Set E} {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hsub : ∀ i, U i ⊆ Ω) (hcover : ∀ x ∈ Ω, ∃ i, x ∈ U i)
    (hcompact : ∀ K, Qh K → K ⊆ Ω → ∃ i, K ⊆ U i)
    {f : ℕ → E → F} {g : ι → E → F}
    (hg : ∀ i, Qe 𝕜 ∞ (g i) (U i))
    (hconv : ∀ i m K, Qh K → K ⊆ U i →
      Qv (fun k => iteratedFDeriv 𝕜 m (f k))
        (iteratedFDeriv 𝕜 m (g i)) atTop K) :
    ∃ G : E → F, Qe 𝕜 ∞ G Ω ∧
      ∀ m K, Qh K → K ⊆ Ω →
        Qv (fun k => iteratedFDeriv 𝕜 m (f k))
          (iteratedFDeriv 𝕜 m G) atTop K := by
  classical
  have hpoint (i : ι) {x : E} (hx : x ∈ U i) :
      Tendsto (fun k => f k x) atTop (𝓝 (g i x)) := by
    have hev := ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := 𝕜) (F := F) (0 : Fin 0 → E)
    have h := hev.comp_tendstoUniformlyOn
      (hconv i 0 {x} isCompact_singleton (singleton_subset_iff.mpr hx))
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      h.tendsto_at (mem_singleton x)
  have lV (i j : ι) {x : E} (hi : x ∈ U i) (hj : x ∈ U j) : g i x = g j x :=
    tendsto_nhds_unique (hpoint i hi) (hpoint j hj)
  let G : E → F := fun x => if hx : x ∈ Ω then g (hcover x hx).choose x else 0
  have heq (i : ι) : EqOn G (g i) (U i) := by
    intro x hx
    have hxΩ := hsub i hx
    simp only [G, dif_pos hxΩ]
    exact lV _ i (hcover x hxΩ).choose_spec hx
  have acP (i : ι) {x : E} (hx : x ∈ U i) : G =ᶠ[𝓝 x] g i := by
    filter_upwards [(hU i).mem_nhds hx] with y hy
    exact heq i hy
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    exact (((hg i).contDiffAt ((hU i).mem_nhds hi)).congr_of_eventuallyEq
      (acP i hi)).contDiffWithinAt
  · intro m K hK hKΩ
    obtain ⟨i, hKi⟩ := hcompact K hK hKΩ
    apply (hconv i m K hK hKi).congr_right
    intro x hx
    exact ((acP i (hKi hx)).iteratedFDeriv (𝕜 := 𝕜) m).eq_of_nhds.symm
end
section
open Filter
open scoped Topology
theorem ContinuousMultilinearMap.wUN
    {𝕜 ι : Type*} [Qg 𝕜] [Ja 𝕜] [Finite ι]
    {E : ι → Type*} [∀ i, Qu (E i)] [∀ i, Qc 𝕜 (E i)]
    {F : Type*} [Qa F] [Qc 𝕜 F] [FiniteDimensional 𝕜 F]
    {κ : ι → Type*} [∀ i, Finite (κ i)] (b : ∀ i, Module.Basis (κ i) 𝕜 (E i))
    {α : Type*} {l : Filter α} {f : α → Jg 𝕜 E F}
    {g : Jg 𝕜 E F}
    (h : ∀ v : (i : ι) → κ i,
      Tendsto (fun a => f a (fun i => b i (v i))) l (𝓝 (g (fun i => b i (v i))))) :
    Tendsto f l (𝓝 g) := by
  let ev : Jg 𝕜 E F →ₗ[𝕜] (((i : ι) → κ i) → F) :=
    { toFun := fun A v => A (fun i => b i (v i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro A B hAB
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    exact Module.Basis.ext_multilinear b (fun v => congrFun hAB v)
  let : FiniteDimensional 𝕜 (Jg 𝕜 E F) :=
    FiniteDimensional.of_injective ev hinj
  have he := ev.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  apply he.isInducing.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr h
end
section
open Bundle
open scoped ContDiff
namespace Bundle.ContMDiffRiemannianMetric
variable {EB : Type*} [Qa EB] [Qc ℝ EB]
  {HB : Type*} [Qb HB] {IB : Qz ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [Qb B] [Qx HB B]
  {F : Type*} [Qa F] [Qc ℝ F]
  {E : B → Type*} [Qb (TotalSpace F E)]
  [∀ b, Qb (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
theorem fVP {g g' : ContMDiffRiemannianMetric IB n F E}
    (h : ∀ x, g.inner x = g'.inner x) : g = g' := by
  cases g
  cases g'
  cases funext h
  rfl
end Bundle.ContMDiffRiemannianMetric
end
section
open Set MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT.nD
noncomputable def c2F (s : ℝ) : ℝ := 1 - Real.smoothTransition (2 * s)
theorem lPI (s : ℝ) : 0 ≤ c2F s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)
theorem wXH (s : ℝ) : c2F s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)
theorem wXI {s : ℝ} (hs : s ≤ 0) : c2F s = 1 := by
  rw [c2F, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
theorem wXJ {s : ℝ} (hs : 1 / 2 ≤ s) : c2F s = 0 := by
  rw [c2F, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
theorem wXK : Antitone c2F := by
  intro s t hst
  exact sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) 1
noncomputable def a5Q (a r : ℝ) : ℝ := Real.cos (r / 2) * c2F (r - a)
theorem wXL : Qt ℝ ∞ (fun p : ℝ × ℝ => a5Q p.1 p.2) := by
  unfold a5Q c2F
  fun_prop
theorem ebI (a : ℝ) : Qt ℝ ∞ (a5Q a) := by
  unfold a5Q c2F
  fun_prop
theorem lPE {a r : ℝ} (hr : a + 1 / 2 ≤ r) : a5Q a r = 0 := by
  rw [a5Q, wXJ (by linarith), mul_zero]
theorem isG {a r : ℝ} (hr : r ≤ a) : a5Q a r = Real.cos (r / 2) := by
  rw [a5Q, wXI (sub_nonpos.mpr hr), mul_one]
theorem jQe {a r : ℝ} (ha : a ≤ Real.pi / 2) (hr : 0 ≤ r) :
    0 ≤ a5Q a r := by
  by_cases h : a + 1 / 2 ≤ r
  · rw [lPE h]
  · have fMg : r < Real.pi := by linarith [Real.pi_gt_three]
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith [Real.pi_pos]))
      (lPI _)
theorem lPw (a r : ℝ) : a5Q a r ≤ 1 := by
  calc
    a5Q a r ≤ 1 * c2F (r - a) :=
      mul_le_mul_of_nonneg_right (Real.cos_le_one _) (lPI _)
    _ ≤ 1 := by simpa only [one_mul] using wXH (r - a)
theorem wXD {a : ℝ} (ha : a ≤ Real.pi / 2) :
    AntitoneOn (a5Q a) (Ici 0) := by
  intro r hr s hs hrs
  change 0 ≤ r at hr
  change 0 ≤ s at hs
  by_cases h : a + 1 / 2 ≤ s
  · rw [lPE h]
    exact jQe ha hr
  · have hspi : s < Real.pi := by linarith [Real.pi_gt_three]
    apply mul_le_mul
    · exact Real.antitoneOn_cos (by constructor <;> linarith)
        (by constructor <;> linarith) (by linarith)
    · exact wXK (sub_le_sub_right hrs _)
    · exact lPI _
    · exact Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith [Real.pi_pos])
noncomputable def aSj (a r : ℝ) : ℝ := ∫ s in 0..r, a5Q a s
theorem isC (a r : ℝ) : Qf (aSj a) (a5Q a r) r := by
  have hc := (ebI a).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt
theorem wXM (a : ℝ) : deriv (aSj a) = a5Q a := by
  funext r
  exact (isC a r).deriv
theorem lPB (a : ℝ) : Qt ℝ ∞ (aSj a) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun r => (isC a r).differentiableAt, ?_⟩
  rw [wXM]
  exact ebI a
theorem wXb (r : ℝ) : Qj (fun a => aSj a r) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    wXL.continuous 0 r
end PoincareMT.nD
end
section
open FormalMultilinearSeries
open scoped ENNReal Topology
namespace PoincareMT.nD
noncomputable def eT8 : ℝ → ℝ :=
  ofScalarsSum (fun n : ℕ => 2 * (-1 : ℝ) ^ n / (2 * n + 2).factorial)
noncomputable def fVQ : ℝ → ℝ :=
  ofScalarsSum (fun n : ℕ => 2 * (-1 : ℝ) ^ n / (2 * n + 4).factorial)
theorem wWH : eT8 0 = 1 := by
  norm_num [eT8, ofScalarsSum_zero]
theorem wWI : fVQ 0 = 1 / 12 := by
  norm_num [fVQ, ofScalarsSum_zero]
theorem wWJ : (1 : ℝ≥0∞) ≤
    (ofScalars ℝ (fun n : ℕ => 2 * (-1 : ℝ) ^ n / (2 * n + 2).factorial)).radius := by
  apply le_radius_of_bound _ 2 (r := 1)
  intro n
  have hd : (1 : ℝ) ≤ (2 * n + 2).factorial := by
    exact_mod_cast Nat.factorial_pos (2 * n + 2)
  simp only [ofScalars_norm, NNReal.coe_one, one_pow, mul_one, norm_div, norm_mul,
    norm_pow, norm_neg, norm_one, norm_natCast]
  norm_num
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)
theorem wWK : (1 : ℝ≥0∞) ≤
    (ofScalars ℝ (fun n : ℕ => 2 * (-1 : ℝ) ^ n / (2 * n + 4).factorial)).radius := by
  apply le_radius_of_bound _ 2 (r := 1)
  intro n
  have hd : (1 : ℝ) ≤ (2 * n + 4).factorial := by
    exact_mod_cast Nat.factorial_pos (2 * n + 4)
  simp only [ofScalars_norm, NNReal.coe_one, one_pow, mul_one, norm_div, norm_mul,
    norm_pow, norm_neg, norm_one, norm_natCast]
  norm_num
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)
theorem wWL : AnalyticAt ℝ eT8 0 :=
  (FormalMultilinearSeries.hasFPowerSeriesOnBall _
    (lt_of_lt_of_le (by norm_num) wWJ)).analyticAt
theorem wWM : AnalyticAt ℝ fVQ 0 :=
  (FormalMultilinearSeries.hasFPowerSeriesOnBall _
    (lt_of_lt_of_le (by norm_num) wWK)).analyticAt
theorem pvN {r : ℝ} (hr : r ≠ 0) :
    HasSum (fun n : ℕ =>
      2 * (-1 : ℝ) ^ n / (2 * n + 2).factorial * (r ^ 2) ^ n)
      (2 * (1 - Real.cos r) / r ^ 2) := by
  have ht : HasSum (fun n : ℕ =>
      (-1 : ℝ) ^ (n + 1) * r ^ (2 * (n + 1)) / (2 * (n + 1)).factorial)
      (Real.cos r - 1) := by
    simpa only [Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one] using
      (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos r)
  convert! ht.mul_left (-2 / r ^ 2) using 1
  · ext n
    rw [show 2 * (n + 1) = 2 * n + 2 by omega,
      pow_add r (2 * n) 2, pow_succ (-1 : ℝ) n, ← pow_mul r 2 n]
    field_simp
  · ring
theorem pvO {r : ℝ} (hr : r ≠ 0) :
    eT8 (r ^ 2) = 2 * (1 - Real.cos r) / r ^ 2 := by
  simpa only [eT8, ofScalars_sum_eq, smul_eq_mul] using
    (pvN hr).tsum_eq
theorem wWN {r : ℝ} (hr : r ≠ 0) :
    HasSum (fun n : ℕ =>
      2 * (-1 : ℝ) ^ n / (2 * n + 4).factorial * (r ^ 2) ^ n)
      ((1 - eT8 (r ^ 2)) / r ^ 2) := by
  have ht : HasSum (fun n : ℕ =>
      2 * (-1 : ℝ) ^ (n + 1) / (2 * (n + 1) + 2).factorial * (r ^ 2) ^ (n + 1))
      (2 * (1 - Real.cos r) / r ^ 2 - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (pvN hr)
  rw [pvO hr]
  convert! ht.mul_left (-1 / r ^ 2) using 1
  · ext n
    rw [show 2 * (n + 1) + 2 = 2 * n + 4 by omega]
    simp only [pow_succ]
    field_simp
  · ring
theorem wWO {r : ℝ} (hr : r ≠ 0) :
    fVQ (r ^ 2) = (1 - eT8 (r ^ 2)) / r ^ 2 := by
  simpa only [fVQ, ofScalars_sum_eq, smul_eq_mul] using
    (wWN hr).tsum_eq
end PoincareMT.nD
end
section
open Set
open scoped ContDiff Topology
namespace PoincareMT.rH
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem po6 {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : Qe ℝ 1 f (Icc a b)) {B : ℝ → ℝ} (hB : Qd B (Icc a b))
    (hbound : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ B t) :
    ∀ t ∈ Icc a b, ‖derivWithin f (Icc a b) t‖ ≤ B t := by
  have hc := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
  have hi : ∀ t ∈ Ioo a b, ‖derivWithin f (Icc a b) t‖ ≤ B t := by
    intro t ht
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hbound t ht
  simpa only [closure_Ioo hab.ne] using
    le_on_closure hi (by simpa only [closure_Ioo hab.ne] using hc)
      (by simpa only [closure_Ioo hab.ne] using hB)
theorem wGO {f : ℝ → E} {a b : ℝ}
    (hf : DifferentiableOn ℝ f (Icc a b)) {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (oC : ‖f a‖ ≤ D)
    (hbound : ∀ t ∈ Icc a b, ‖derivWithin f (Icc a b) t‖ ≤ C * (1 + ‖f t‖)) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ D * Real.exp ((2 * C) * (t - a)) := by
  let q : ℝ → E × ℝ := fun t => (f t, 1)
  let d : ℝ → E × ℝ := fun t => (derivWithin f (Icc a b) t, 0)
  have hd (t : ℝ) (ht : t ∈ Ico a b) : Jq q (d t) (Ici t) t := by
    have hq : Jq q (d t) (Icc a b) t :=
      (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt.prodMk
        (hasDerivWithinAt_const t (Icc a b) (1 : ℝ))
    exact hq.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have apU (t : ℝ) (ht : t ∈ Ico a b) : ‖d t‖ ≤ (2 * C) * ‖q t‖ + 0 := by
    have cbd : ‖f t‖ ≤ max ‖f t‖ 1 := le_max_left _ _
    have ig9 : 1 ≤ max ‖f t‖ 1 := le_max_right _ _
    have hh := hbound t (Ico_subset_Icc_self ht)
    simp only [q, d, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_one]
    nlinarith [mul_nonneg hC (sub_nonneg.mpr cbd),
      mul_nonneg hC (sub_nonneg.mpr ig9)]
  have hq : Qd q (Icc a b) := hf.continuousOn.prodMk continuousOn_const
  have hqa : ‖q a‖ ≤ D := by
    simpa only [q, Prod.norm_def, norm_one] using max_le oC hD
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hq hd hqa apU t ht
  rw [gronwallBound_ε0] at h
  exact (norm_fst_le (q t)).trans h
theorem po7 {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : Qe ℝ 1 f (Icc a b)) {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (oC : ‖f a‖ ≤ D)
    (hbound : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ C * (1 + ‖f t‖)) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ D * Real.exp ((2 * C) * (b - a)) := by
  have hclosed := po6 hab hf
    (continuousOn_const.mul (continuousOn_const.add hf.continuousOn.norm)) hbound
  intro t ht
  apply (wGO (hf.differentiableOn (by norm_num))
    hC hD oC hclosed t ht).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ D)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a)
    (by positivity))
theorem lLn {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : Qe ℝ 1 f (Icc a b)) {C : ℝ}
    (hbound : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ C) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖f t - f s‖ ≤ C * |t - s| := by
  have hclosed := po6 hab hf continuousOn_const hbound
  intro s hs t ht
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le
    (hf.differentiableOn (by norm_num)) hclosed hs ht
end PoincareMT.rH
end
section
open Set Filter Metric
open scoped Topology
namespace Poincare
variable {X Y : Type*} [MetricSpace X] [Je Y]
theorem po8
    [ProperSpace X]
    {f : ℝ × X → Y} {U : Set X} {T : ℝ} (hU : IsOpen U)
    (sO : Qd (fun x => f (T, x)) U)
    (hlim : ∀ K : Set X, Qh K → K ⊆ U → ∀ eta : ℝ, 0 < eta →
      ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, T - d < t → t < T →
        ∀ x ∈ K, dist (f (t, x)) (f (T, x)) < eta)
    {x : X} (hx : x ∈ U) :
    Jm f (Iic T ×ˢ U) (T, x) := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have kF : 0 < r / 2 := half_pos hr
  have hK : closedBall x (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hg0 : Qr (fun y : X => f (T, y)) x :=
    sO.continuousAt (hU.mem_nhds hx)
  have hg : Qr (fun p : ℝ × X => f (T, p.2)) (T, x) :=
    ContinuousAt.comp (f := fun p : ℝ × X => p.2)
      (g := fun y : X => f (T, y)) (x := (T, x)) hg0 continuous_snd.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro eta jh
  obtain ⟨d, hd, hbound⟩ := hlim (closedBall x (r / 2)) (isCompact_closedBall _ _) hK
    (eta / 2) (half_pos jh)
  have dyQ : {p : ℝ × X | T - d < p.1} ∈ 𝓝 (T, x) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (sub_lt_self T hd))
  have iqC : {p : ℝ × X | p.2 ∈ ball x (r / 2)} ∈ 𝓝 (T, x) :=
    continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds x kF)
  have gnT : ∀ᶠ p in 𝓝 (T, x), dist (f (T, p.2)) (f (T, x)) < eta / 2 :=
    Metric.tendsto_nhds.mp hg (eta / 2) (half_pos jh)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds dyQ,
    mem_nhdsWithin_of_mem_nhds iqC, gnT.filter_mono nhdsWithin_le_nhds]
      with p hp htp hxp hgp
  rcases lt_or_eq_of_le (show p.1 ≤ T from hp.1) with hlt | heq
  · exact (dist_triangle (f p) (f (T, p.2)) (f (T, x))).trans_lt
      (by
        have h := hbound p.1 htp hlt p.2 (ball_subset_closedBall hxp)
        linarith)
  · calc
      dist (f p) (f (T, x)) = dist (f (T, p.2)) (f (T, x)) :=
        congrArg (fun z => dist (f z) (f (T, x))) (Prod.ext heq rfl)
      _ < eta := hgp.trans (half_lt_self jh)
theorem wGP
    {f : ℝ × X → Y} {U : Set X} {T : ℝ} {x : X}
    (hU : IsOpen U) (hx : x ∈ U)
    (hleft : Jm f (Iic T ×ˢ U) (T, x))
    (hright : Jm f (Ici T ×ˢ U) (T, x)) :
    Qr f (T, x) := by
  have h := hleft.union hright
  rw [← union_prod, Iic_union_Ici] at h
  exact h.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩)
theorem wGL
    [ProperSpace X] {f : ℝ × X → Y} {U : Set X} {a T b : ℝ}
    (hU : IsOpen U) (hTb : T < b)
    (hleft : Qd f (Ioo a T ×ˢ U))
    (hright : Qd f (Ico T b ×ˢ U))
    (hlim : ∀ K : Set X, Qh K → K ⊆ U → ∀ eta : ℝ, 0 < eta →
      ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, T - d < t → t < T →
        ∀ x ∈ K, dist (f (t, x)) (f (T, x)) < eta) :
    Qd f (Ioo a b ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy t T with hlt | heq | hgt
  · exact hleft.continuousAt ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨ht.1, hlt⟩, hx⟩)
  · subst t
    apply wGP hU hx
    · apply po8 hU _ hlim hx
      exact hright.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y hy => ⟨⟨le_rfl, hTb⟩, hy⟩)
    · apply (hright ⟨T, x⟩ ⟨⟨le_rfl, hTb⟩, hx⟩).mono_of_mem_nhdsWithin
      have iJ : {p : ℝ × X | p.1 < b} ∈ 𝓝 (T, x) :=
        continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hTb)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds iJ]
        with p hp hpb
      exact ⟨⟨hp.1, hpb⟩, hp.2⟩
  · apply (hright.mono (prod_mono Ioo_subset_Ico_self Subset.rfl)).continuousAt
    exact (isOpen_Ioo.prod hU).mem_nhds ⟨⟨hgt, ht.2⟩, hx⟩
end Poincare
end
section
open Set
theorem ContinuousOn.iqB
    {X Y : Type*} [Je X] [Je Y]
    {I : Set ℝ} {K : Set X} {f : ℝ × X → Y}
    (hf : Qd f (I ×ˢ K)) (hI : Qh I) (hK : Qh K)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ I, ∀ t ∈ I, |s - t| < delta →
      ∀ x ∈ K, dist (f (s, x)) (f (t, x)) < epsilon := by
  obtain ⟨delta, hdelta, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((hI.prod hK).uniformContinuousOn_of_continuous hf) epsilon hepsilon
  refine ⟨delta, hdelta, ?_⟩
  intro s hs t ht hst x hx
  apply hmod (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩
  simpa only [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg (s - t))]
    using hst
end
section
open Set
namespace Poincare
theorem wEW {α : Type*} [LinearOrder α]
    (S : Finset α) {a b : α} (hS : (S : Set α) ⊆ Ioc a b)
    (Q : α → Prop) (oC : Q a)
    (l7 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
      Disjoint (S : Set α) (Ioc s t) → Q s → Q t)
    (ae3 : ∀ t ∈ S, (∀ s ∈ Ico a t, Q s) → Q t) :
    ∀ t ∈ Icc a b, Q t := by
  classical
  induction S using Finset.induction_on_min generalizing a b with
  | empty =>
      intro t ht
      rcases ht.1.eq_or_lt with heq | hlt
      · simpa only [← heq] using oC
      · exact l7 a ⟨le_rfl, ht.1.trans ht.2⟩ t ht hlt (by simp) oC
  | insert z S hmin ih =>
      have hz : z ∈ Ioc a b := hS (by simp)
      have aeP : ∀ t ∈ Ico a z, Q t := by
        intro t ht
        rcases ht.1.eq_or_lt with heq | hlt
        · simpa only [← heq] using oC
        · apply l7 a ⟨le_rfl, hz.1.le.trans hz.2⟩ t
            ⟨ht.1, ht.2.le.trans hz.2⟩ hlt _ oC
          apply Set.disjoint_left.mpr
          intro x hx hxt
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (not_le_of_gt ht.2) hxt.2
          · exact (not_lt_of_ge (hxt.2.trans ht.2.le)) (hmin x hx)
      have hQz : Q z := ae3 z (by simp) aeP
      have hS' : (S : Set α) ⊆ Ioc z b := by
        intro x hx
        exact ⟨hmin x hx, (hS (Finset.mem_insert_of_mem hx)).2⟩
      have h91 : ∀ s ∈ Icc z b, ∀ t ∈ Icc z b, s < t →
          Disjoint (S : Set α) (Ioc s t) → Q s → Q t := by
        intro s hs t ht hst hfree hQs
        apply l7 s ⟨hz.1.le.trans hs.1, hs.2⟩ t
          ⟨hz.1.le.trans ht.1, ht.2⟩ hst _ hQs
        apply Set.disjoint_left.mpr
        intro x hx hxt
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (not_lt_of_ge hs.1) hxt.1
        · exact Set.disjoint_left.mp hfree hx hxt
      have wG1 : ∀ t ∈ S, (∀ s ∈ Ico z t, Q s) → Q t := by
        intro t ht aeH
        apply ae3 t (Finset.mem_insert_of_mem ht)
        intro s hs
        by_cases hsz : s < z
        · exact aeP s ⟨hs.1, hsz⟩
        · exact aeH s ⟨le_of_not_gt hsz, hs.2⟩
      intro t ht
      by_cases htz : t < z
      · exact aeP t ⟨ht.1, htz⟩
      · exact ih hS' hQz h91 wG1 t ⟨le_of_not_gt htz, ht.2⟩
end Poincare
end
section
open Set
theorem ContinuousOn.fll
    {X : Type*} [Qb X] {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hγ : Qd γ (Icc a b))
    {U : Set X} (hU : IsOpen U) (ha : γ a ∈ U) (hb : γ b ∉ U) :
    ∃ c ∈ Ioc a b, γ c ∈ frontier U ∧
      MapsTo γ (Ico a c) U ∧ MapsTo γ (Icc a c) (closure U) := by
  let S : Set ℝ := Icc a b ∩ γ ⁻¹' Uᶜ
  have hS : IsClosed S :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl
  have hSne : S.Nonempty := ⟨b, ⟨⟨hab, le_rfl⟩, hb⟩⟩
  have hSb : BddBelow S := ⟨a, fun _ hs => hs.1.1⟩
  let c := sInf S
  have hc : c ∈ S := hS.csInf_mem hSne hSb
  have hac : a < c := lt_of_le_of_ne hc.1.1 (by
    intro heq
    exact hc.2 (heq ▸ ha))
  have bFZ : MapsTo γ (Ico a c) U := by
    intro s hs
    by_contra hnot
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hc.1.2⟩, hnot⟩
    exact (not_le_of_gt hs.2) (csInf_le hSb hsS)
  have lEX : c ∈ closure (Ico a c) := by
    rw [closure_Ico hac.ne]
    exact ⟨hac.le, le_rfl⟩
  have hcl : γ c ∈ closure U :=
    ((hγ c hc.1).mono (Ico_subset_Icc_self.trans
      (Icc_subset_Icc le_rfl hc.1.2))).mem_closure lEX bFZ
  refine ⟨c, ⟨hac, hc.1.2⟩, ?_, bFZ, ?_⟩
  · rw [frontier, hU.interior_eq]
    exact ⟨hcl, hc.2⟩
  · intro s hs
    rcases lt_or_eq_of_le hs.2 with hsc | rfl
    · exact subset_closure (bFZ ⟨hs.1, hsc⟩)
    · exact hcl
theorem ContinuousOn.po4
    {X : Type*} [Qb X] {f : ℝ → X} {a b : ℝ}
    (hf : Qd f (Icc a b)) {U : Set X} (hU : IsOpen U) (ha : f a ∈ U)
    (hstep : ∀ c ∈ Ioc a b, MapsTo f (Ico a c) U → f c ∈ U) :
    MapsTo f (Icc a b) U := by
  intro t ht
  by_contra hnot
  obtain ⟨c, hc, cW, bFZ, _hclosed⟩ :=
    (hf.mono (Icc_subset_Icc le_rfl ht.2)).fll ht.1 hU ha hnot
  rw [frontier, hU.interior_eq] at cW
  exact cW.2 (hstep c ⟨hc.1, hc.2.trans ht.2⟩ bFZ)
end
section
open Set
theorem iqD {f f' : ℝ → ℝ} {a b C M q : ℝ}
    (hC : 0 < C) (hM : 0 < M) (hq : q ≤ M)
    (hcont : Qd f (Icc a b))
    (hderiv : ∀ s ∈ Ico a b, Jq f (f' s) (Ici s) s)
    (z5 : f a ≤ M)
    (apU : ∀ s ∈ Ico a b, q ≤ f s → f' s ≤ C * f s ^ 2)
    (htime : 8 * C * M * (b - a) ≤ 1) :
    ∀ s ∈ Icc a b, f s ≤ 2 * M := by
  let B : ℝ → ℝ := fun s => M + 8 * C * M ^ 2 * (s - a)
  have fPb (s : ℝ) (hs : s ∈ Icc a b) : M ≤ B s ∧ B s ≤ 2 * M := by
    have hlo : 0 ≤ 8 * C * M ^ 2 * (s - a) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hs.1)
    have aI4 : 8 * C * M * (s - a) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) (by positivity)).trans htime
    have hhi := mul_le_mul_of_nonneg_right aI4 hM.le
    dsimp [B]
    constructor <;> nlinarith
  have hBd (s : ℝ) : Qf B (8 * C * M ^ 2) s := by
    simpa only [B, id_eq, mul_one] using
      (((hasDerivAt_id s).sub_const a).const_mul (8 * C * M ^ 2)).const_add M
  have hle : ∀ s ∈ Icc a b, f s ≤ B s := by
    apply image_le_of_deriv_right_lt_deriv_boundary hcont hderiv
    · simpa only [B, sub_self, mul_zero, add_zero] using z5
    · exact hBd
    · intro s hs heq
      obtain ⟨hlo, hhi⟩ := fPb s ⟨hs.1, hs.2.le⟩
      have eHk : M ≤ f s := by rwa [heq]
      have iqE : f s ≤ 2 * M := by rwa [heq]
      have aek : f s ^ 2 ≤ 4 * M ^ 2 := by nlinarith
      have hbound := (apU s hs (hq.trans eHk)).trans
        (mul_le_mul_of_nonneg_left aek hC.le)
      have mo : 0 < C * M ^ 2 := mul_pos hC (sq_pos_of_pos hM)
      nlinarith
  intro s hs
  exact (hle s hs).trans (fPb s hs).2
end
section
open Set Filter
open scoped Topology
theorem Convex.wGW
    {E : Type*} [Qa E] [Qc ℝ E]
    {f : E → E} {U : Set E} (hU : Convex ℝ U) {c : ℝ}
    (hf : ∀ x ∈ U, Qi ℝ f x)
    (hbound : ∀ x ∈ U, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ c)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    (1 - c) * ‖y - x‖ ≤ ‖f y - f x‖ := by
  have h := hU.norm_image_sub_le_of_norm_fderiv_le' hf hbound hx hy
  simp only [ContinuousLinearMap.id_apply] at h
  have hn := norm_le_norm_sub_add (y - x) (f y - f x)
  rw [norm_sub_rev (y - x) (f y - f x)] at hn
  nlinarith
theorem Convex.wGX
    {E : Type*} [Qa E] [Qc ℝ E]
    {f : E → E} {U : Set E} (hU : Convex ℝ U) {c : ℝ} (hc : c < 1)
    (hf : ∀ x ∈ U, Qi ℝ f x)
    (hbound : ∀ x ∈ U, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    InjOn f U := by
  intro x hx y hy hxy
  have h := hU.wGW hf hbound hx hy
  rw [hxy, sub_self, norm_zero] at h
  have hn : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
theorem TendstoUniformlyOn.wGY
    {E ι : Type*} [Qa E] [Qc ℝ E]
    {l : Filter ι} {f : ι → E → E} {U : Set E} (hU : Convex ℝ U)
    (hf : ∀ i x, x ∈ U → Qi ℝ (f i) x)
    (hlim : Qv (fun i x => fderiv ℝ (f i) x)
      (fun _ => ContinuousLinearMap.id ℝ E) l U) :
    ∀ᶠ i in l, InjOn (f i) U := by
  have h := Metric.tendstoUniformlyOn_iff.mp hlim (1 / 2) (by norm_num)
  filter_upwards [h] with i hi
  apply hU.wGX (c := 1 / 2) (by norm_num) (hf i)
  intro x hx
  simpa only [dist_eq_norm, norm_sub_rev] using (hi x hx).le
theorem TendstoUniformlyOn.wGZ
    {E P ι : Type*} [Qa E] [Qc ℝ E] [Ja E]
    {l : Filter ι} {L : ι → P → E →L[ℝ] E} {U : Set P}
    (hlim : Qv L (fun _ => ContinuousLinearMap.id ℝ E) l U) :
    ∀ᶠ i in l, ∀ x ∈ U, Function.Bijective (L i x) := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with i hi
  intro x hx
  have hid : (1 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := rfl
  have hnorm : ‖(1 : E →L[ℝ] E) - L i x‖ < 1 := by
    simpa only [hid, dist_eq_norm] using hi x hx
  have hu : IsUnit (L i x) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hnorm
  have heq : ((ContinuousLinearEquiv.ofUnit hu.unit : E ≃L[ℝ] E) : E →L[ℝ] E) =
      L i x := hu.unit_spec
  exact heq ▸ (show Function.Bijective
    (((ContinuousLinearEquiv.ofUnit hu.unit : E ≃L[ℝ] E) : E →L[ℝ] E)) from
      (ContinuousLinearEquiv.ofUnit hu.unit).bijective)
end
section
open Set Filter Metric
open scoped Topology
theorem ContinuousOn.iqA
    {P E F ι : Type*} [MetricSpace E] [Ji E] [UniformSpace F]
    {l : Filter ι} {fseq : ι → P → E} {f : P → E} {s : Set P}
    {g : E → F} {U : Set E} (hg : Qd g U) (hU : IsOpen U)
    (hf : Qh (f '' s)) (hfU : MapsTo f s U)
    (hconv : Qv fseq f l s) :
    Qv (fun i x => g (fseq i x)) (fun x => g (f x)) l s := by
  obtain ⟨K, hK, hfK, hKU⟩ := exists_compact_between hf hU (image_subset_iff.mpr hfU)
  obtain ⟨delta, hdelta, hthick⟩ := hf.exists_cthickening_subset_open isOpen_interior hfK
  have wGM : ∀ᶠ i in l, ∀ x ∈ s, fseq i x ∈ K := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv delta hdelta] with i hi
    intro x hx
    apply interior_subset (hthick ?_)
    exact mem_cthickening_of_dist_le (fseq i x) (f x) delta (f '' s)
      (mem_image_of_mem f hx) (by simpa only [dist_comm] using (hi x hx).le)
  exact (hK.uniformContinuousOn_of_continuous (hg.mono hKU)).comp_tendstoUniformlyOn_eventually
    wGM (fun x hx => interior_subset (hfK (mem_image_of_mem f hx))) hconv
end
section
namespace PoincareMT.rH
theorem wGA
    {V : Type*} [Qa V] [Qc ℝ V]
    {B : V → V →L[ℝ] V →L[ℝ] ℝ} {C : V → V →L[ℝ] V →L[ℝ] V} {x : V}
    (hB : Qi ℝ B x) (hC : Qi ℝ C x)
    (d u v w : V) :
    fderiv ℝ (fun y => B y (C y u v) w) x d =
      fderiv ℝ B x d (C x u v) w + B x (fderiv ℝ C x d u v) w := by
  have he := (hB.hasFDerivAt.clm_apply
    ((hC.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply
      (hasFDerivAt_const v x))).clm_apply (hasFDerivAt_const w x)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, zero_apply, map_zero, add_zero, zero_add, add_comm] using
      congrArg (fun L => L d) he.fderiv
end PoincareMT.rH
end
section
open Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT.rH
variable {E J F K : Type*}
  [Qa E] [Qc ℝ E]
  [Qa J] [Qc ℝ J]
  [Qa F] [Qc ℝ F]
  [Qa K] [Qc ℝ K]
theorem po2 {f : E → J} {g : J → F} {x : E}
    (hf : Qs ℝ ∞ f x) (hg : Qs ℝ ∞ g (f x)) (u v : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x u v =
      fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) +
        fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x u v) := by
  have hf' := hf.fderiv_right (m := ∞) (by simp)
  have hg' := hg.fderiv_right (m := ∞) (by simp)
  have hchain := ((hg'.differentiableAt (by simp)).hasFDerivAt.comp x
    (hf.differentiableAt (by simp)).hasFDerivAt).clm_apply
      ((hf'.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have hcomp : Qs ℝ ∞ (g ∘ f) x := hg.comp x hf
  have heval := ((hcomp.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have heq : (fun y => fderiv ℝ (g ∘ f) y v) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ g (f y) (fderiv ℝ f y v)) := by
    have hfe := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    have hge := (hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [hfe, hf.continuousAt.eventually hge] with y hfy hgy
    rw [fderiv_comp y (hgy.differentiableAt (by simp)) (hfy.differentiableAt (by simp))]
    rfl
  have h := congrArg (fun A => A u)
    (heval.fderiv.symm.trans (heq.fderiv_eq.trans hchain.fderiv))
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, add_apply, zero_apply, map_zero, zero_add, add_zero, add_comm]
    using h
noncomputable def ae8O {X ι : Type*} [Fintype ι]
    (g : J → ℝ) (e : ι → E) (a : X → J) (b : X → E →L[ℝ] J)
    (d : X → E →L[ℝ] E →L[ℝ] J) (v : ι → X → E) (c : X → E) (x : X) : ℝ :=
  (∑ i, (fderiv ℝ (fderiv ℝ g) (a x) (b x (e i)) (b x (v i x)) +
    fderiv ℝ g (a x) (d x (e i) (v i x)))) - fderiv ℝ g (a x) (b x (c x))
noncomputable def po3 {X ι : Type*} [Fintype ι]
    (g : J → ℝ) (a : X → J) (b : ι → X → J) (d : ι → ι → X → J)
    (v : ι → ι → X → ℝ) (c : ι → X → ℝ) (x : X) : ℝ :=
  (∑ i, ∑ j, v i j x * (fderiv ℝ (fderiv ℝ g) (a x) (b i x) (b j x) +
    fderiv ℝ g (a x) (d i j x))) - ∑ i, c i x * fderiv ℝ g (a x) (b i x)
theorem wGH {X ι : Type*}
    [Qb X] [Fintype ι]
    {g : J → ℝ} {a : X → J} {b : ι → X → J} {d : ι → ι → X → J}
    {v : ι → ι → X → ℝ} {c : ι → X → ℝ} {x : X}
    (hg : Qs ℝ ∞ g (a x)) (ha : Qr a x)
    (hb : ∀ i, Qr (b i) x) (hd : ∀ i j, Qr (d i j) x)
    (hv : ∀ i j, Qr (v i j) x) (hc : ∀ i, Qr (c i) x) :
    Qr (po3 g a b d v c) x := by
  have hg' := hg.fderiv_right (m := ∞) (by simp)
  have hg'' := hg'.fderiv_right (m := ∞) (by simp)
  have fO := hg'.continuousAt.comp ha
  have kJ := hg''.continuousAt.comp ha
  apply ContinuousAt.sub
  · apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact (hv i j).mul (((kJ.clm_apply (hb i)).clm_apply (hb j)).add
      (fO.clm_apply (hd i j)))
  · apply tendsto_finsetSum
    intro i _
    exact (hc i).mul (fO.clm_apply (hb i))
theorem wGI {ι : Type*} [Fintype ι]
    (e : ι → E) (he : ∀ i, ‖e i‖ ≤ 1) (z : J)
    (A : E →L[ℝ] J) (B : E →L[ℝ] E →L[ℝ] J) {C : ℝ}
    (hz : ‖z‖ ≤ C) (hA : ‖A‖ ≤ C) (hB : ‖B‖ ≤ C) :
    ‖(z, (fun i => A (e i)), (fun i j => B (e i) (e j)))‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg z).trans hz
  have fO (i : ι) : ‖A (e i)‖ ≤ C :=
    (A.le_opNorm (e i)).trans ((mul_le_mul hA (he i) (norm_nonneg _) hC).trans_eq (mul_one C))
  have hsec (i j : ι) : ‖B (e i) (e j)‖ ≤ C := by
    have hi : ‖B (e i)‖ ≤ C :=
      (B.le_opNorm (e i)).trans
        ((mul_le_mul hB (he i) (norm_nonneg _) hC).trans_eq (mul_one C))
    exact ((B (e i)).le_opNorm (e j)).trans
      ((mul_le_mul hi (he j) (norm_nonneg _) hC).trans_eq (mul_one C))
  exact max_le hz (max_le ((pi_norm_le_iff_of_nonneg hC).mpr fO)
    ((pi_norm_le_iff_of_nonneg hC).mpr fun i => (pi_norm_le_iff_of_nonneg hC).mpr (hsec i)))
end PoincareMT.rH
end
section
namespace PoincareMT.rH
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem poZ (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ = ‖f x - g x‖ := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map]
theorem po0 (m : ℕ) (f g : E → F) (x : E) :
    ‖iteratedFDeriv ℝ m (fderiv ℝ f) x - iteratedFDeriv ℝ m (fderiv ℝ g) x‖ =
      ‖iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) g x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  let L := (continuousMultilinearCurryRightEquiv' ℝ m E F).symm
  change ‖iteratedFDeriv ℝ m (fderiv ℝ f) x - iteratedFDeriv ℝ m (fderiv ℝ g) x‖ =
    ‖L (iteratedFDeriv ℝ m (fderiv ℝ f) x) - L (iteratedFDeriv ℝ m (fderiv ℝ g) x)‖
  rw [← L.map_sub, L.norm_map]
theorem po1 (f g : E → F) (x : E) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ =
      ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ := by
  rw [← poZ (fderiv ℝ f) (fderiv ℝ g) x,
    po0]
end PoincareMT.rH
end
section
open Set
open scoped ContDiff Topology
namespace PoincareMT.rH
variable {V E : Type*} [Qa V] [Qc ℝ V]
  [Qa E] [Qc ℝ E]
theorem wGF {f : ℝ × V → E}
    {J : Set ℝ} {U : Set V} (hU : IsOpen U) {t : ℝ} (ht : t ∈ J)
    {x : V} (hx : x ∈ U) (hf : DifferentiableWithinAt ℝ f (J ×ˢ U) (t, x)) :
    fderiv ℝ (fun y => f (t, y)) x =
      (fderivWithin ℝ f (J ×ˢ U) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ V) := by
  have hi : Qo (fun y : V => (t, y)) (ContinuousLinearMap.inr ℝ ℝ V) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact ((hf.hasFDerivWithinAt.comp x hi.hasFDerivWithinAt
    (fun y hy => ⟨ht, hy⟩)).hasFDerivAt (hU.mem_nhds hx)).fderiv
theorem fTF {f : ℝ × V → E}
    {J : Set ℝ} {U : Set V} (hf : Qe ℝ ∞ f (J ×ˢ U))
    (hJ : Jc ℝ J) (hU : IsOpen U) :
    Qe ℝ ∞ (fun z : ℝ × V => fderiv ℝ (fun x => f (z.1, x)) z.2)
      (J ×ˢ U) := by
  have hd := (hf.fderivWithin (hJ.prod hU.uniqueDiffOn) (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ V))
  apply hd.congr
  intro z hz
  exact wGF hU hz.1 hz.2
    ((hf z hz).differentiableWithinAt (by simp))
theorem cSA {f : ℝ × V → E}
    {J : Set ℝ} {U : Set V} (hf : Qe ℝ ∞ f (J ×ˢ U))
    (hJ : Jc ℝ J) (hU : IsOpen U) (m : ℕ) :
    Qe ℝ ∞ (fun z : ℝ × V => iteratedFDeriv ℝ m (fun x => f (z.1, x)) z.2)
      (J ×ˢ U) := by
  induction m with
  | zero =>
      let e := (continuousMultilinearCurryFin0 ℝ V E).symm.toContinuousLinearEquiv
      exact e.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  | succ m ih =>
      let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) E).symm
      convert! e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
        (fTF ih hJ hU) using 1
theorem wGG {f : ℝ × V → E}
    {J : Set ℝ} {U : Set V} (hf : Qe ℝ ∞ f (J ×ˢ U))
    (hJ : Jc ℝ J) (hU : IsOpen U) (m : ℕ) {x : V} (hx : x ∈ U) :
    Qe ℝ ∞ (fun t => iteratedFDeriv ℝ m (fun y => f (t, y)) x) J :=
  (cSA hf hJ hU m).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht, hx⟩)
end PoincareMT.rH
end
section
open Set Filter
open scoped ContDiff Topology
namespace Poincare
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem wGC
    {f g : ℝ → E} {t : ℝ} (hf : Qr f t) (hg : Qr g t)
    (hderiv : ∀ᶠ s in 𝓝 t, s ≠ t → Qf f (g s) s) :
    Qf f (g t) t := by
  have hleft : ∀ᶠ s in 𝓝[<] t, Qf f (g s) s := by
    filter_upwards [hderiv.filter_mono inf_le_left, self_mem_nhdsWithin] with s hs hst
    exact hs (ne_of_lt hst)
  have hright : ∀ᶠ s in 𝓝[>] t, Qf f (g s) s := by
    filter_upwards [hderiv.filter_mono inf_le_left, self_mem_nhdsWithin] with s hs hst
    exact hs (ne_of_gt hst)
  have hL : Jq f (g t) (Iic t) t :=
    hasDerivWithinAt_Iic_of_tendsto_deriv
      (s := {s | Qf f (g s) s})
      (fun _ hs => hs.differentiableAt.differentiableWithinAt) hf.continuousWithinAt
      hleft ((hg.mono_left inf_le_left).congr' (hleft.mono fun _ hs => hs.deriv.symm))
  have hR : Jq f (g t) (Ici t) t :=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (s := {s | Qf f (g s) s})
      (fun _ hs => hs.differentiableAt.differentiableWithinAt) hf.continuousWithinAt
      hright ((hg.mono_left inf_le_left).congr' (hright.mono fun _ hs => hs.deriv.symm))
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
theorem poY
    {f g : ℝ → E} {J S : Set ℝ} (hJ : IsOpen J) (hS : S.Finite)
    (hf : Qd f J) (hg : Qd g J)
    (hderiv : ∀ t ∈ J, t ∉ S → Qf f (g t) t)
    {t : ℝ} (ht : t ∈ J) : Qf f (g t) t := by
  apply wGC
    (hf.continuousAt (hJ.mem_nhds ht)) (hg.continuousAt (hJ.mem_nhds ht))
  have iJ : (S \ {t})ᶜ ∈ 𝓝 t :=
    hS.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hJ.mem_nhds ht, iJ] with s hs abY hne
  exact hderiv s hs (fun hmem => abY ⟨hmem, hne⟩)
theorem wGD
    {V : Type*} [Qa V] [Qc ℝ V]
    {F : ℕ → Type*} [∀ i, Qa (F i)] [∀ i, Qc ℝ (F i)]
    {J S : Set ℝ} {U : Set V} (hJ : IsOpen J) (hU : IsOpen U) (hS : S.Finite)
    (f : ∀ i, ℝ × V → F i)
    (wA : ∀ i, F (i + 1) →L[ℝ] V →L[ℝ] F i)
    (arity : ℕ → ℕ)
    (rhs : ∀ i, (∀ j : Fin (arity i), F j.1) → F i)
    (domain : ∀ i, Set (∀ j : Fin (arity i), F j.1))
    (hrhs : ∀ i, Qe ℝ ∞ (rhs i) (domain i))
    (hrange : ∀ i p, p ∈ J ×ˢ U → (fun j : Fin (arity i) => f j.1 p) ∈ domain i)
    (hcont : ∀ i, Qd (f i) (J ×ˢ U))
    (ag1 : ∀ i t, t ∈ J → ∀ x ∈ U,
      Qo (fun y => f i (t, y)) (wA i (f (i + 1) (t, x))) x)
    (htime : ∀ i t, t ∈ J → t ∉ S → ∀ x ∈ U,
      Qf (fun s => f i (s, x))
        (rhs i (fun j : Fin (arity i) => f j.1 (t, x))) t) :
    ∀ i, Qe ℝ ∞ (f i) (J ×ˢ U) := by
  let H (i : ℕ) (p : ℝ × V) := rhs i (fun j : Fin (arity i) => f j.1 p)
  have hH : ∀ i, Qd (H i) (J ×ˢ U) := by
    intro i
    exact (hrhs i).continuousOn.comp (continuousOn_pi.mpr fun j => hcont j.1) (hrange i)
  have wGE (i : ℕ) (t : ℝ) (ht : t ∈ J) (x : V) (hx : x ∈ U) :
      Qf (fun s => f i (s, x)) (H i (t, x)) t := by
    apply poY hJ hS
      ((hcont i).comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hx⟩))
      ((hH i).comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hx⟩))
      (fun s hs hnot => htime i s hs hnot x hx) ht
  let D (i : ℕ) (p : ℝ × V) : ℝ × V →L[ℝ] F i :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (H i p)).coprod (wA i (f (i + 1) p))
  have hD (i : ℕ) (p : ℝ × V) (hp : p ∈ J ×ˢ U) : Qo (f i) (D i p) p := by
    have hcH : Qd
        (fun q => (ContinuousLinearMap.id ℝ ℝ).smulRight (H i q)) (J ×ˢ U) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ (F i)
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn
        (hH i)
    have hcX : Qd (fun q => wA i (f (i + 1) q)) (J ×ˢ U) :=
      (wA i).continuous.comp_continuousOn (hcont (i + 1))
    apply (hasStrictFDerivAt_uncurry_coprod (f := fun t x => f i (t, x))
      (f₁ := fun t x => (ContinuousLinearMap.id ℝ ℝ).smulRight (H i (t, x)))
      (f₂ := fun t x => wA i (f (i + 1) (t, x))) ?_ ?_
      (hcH.continuousAt ((hJ.prod hU).mem_nhds hp))
      (hcX.continuousAt ((hJ.prod hU).mem_nhds hp))).hasFDerivAt
    · filter_upwards [(hJ.prod hU).mem_nhds hp] with q hq
      exact (wGE i q.1 hq.1 q.2 hq.2).hasFDerivAt
    · filter_upwards [(hJ.prod hU).mem_nhds hp] with q hq
      exact ag1 i q.1 hq.1 q.2 hq.2
  have hfinite : ∀ n : ℕ, ∀ i, Qe ℝ n (f i) (J ×ˢ U) := by
    intro n
    induction n with
    | zero => exact fun i => contDiffOn_zero.mpr (hcont i)
    | succ n ih =>
      intro i
      have hHn : Qe ℝ n (H i) (J ×ˢ U) :=
        ((hrhs i).of_le (by exact_mod_cast le_top)).comp
          (contDiffOn_pi.mpr fun j => ih j.1) (hrange i)
      have hTn := (contDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight hHn
      have hXn : Qe ℝ n (fun p => wA i (f (i + 1) p)) (J ×ˢ U) :=
        (wA i).contDiff.comp_contDiffOn (ih (i + 1))
      have hDn : Qe ℝ n (D i) (J ×ˢ U) :=
        (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ)
          (F := V) (G := F i) ℝ).contDiff.comp_contDiffOn
          (hTn.prodMk hXn)
      rw [Nat.cast_add, Nat.cast_one]
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        (hJ.prod hU).uniqueDiffOn).mpr
      exact ⟨by simp, D i, hDn, fun p hp => (hD i p hp).hasFDerivWithinAt⟩
  exact fun i => contDiffOn_infty.mpr (fun n => hfinite n i)
end Poincare
end
section
open Set Filter
open scoped Topology NNReal
theorem poQ
    {E : Type*} [Qa E] [Qc ℝ E]
    {F G : E → E} {U : Set E} {K : ℝ≥0} (hG : Jl K G U)
    {γ η : ℝ → E} {T δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hγ : ∀ t ∈ Icc (0 : ℝ) T, Qf γ (F (γ t)) t)
    (hη : ∀ t ∈ Icc (0 : ℝ) T, Qf η (G (η t)) t)
    (hγU : MapsTo γ (Icc (0 : ℝ) T) U)
    (hηU : MapsTo η (Icc (0 : ℝ) T) U)
    (yJ : ∀ z ∈ U, dist (F z) (G z) ≤ ε)
    (z5 : dist (γ 0) (η 0) ≤ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (γ t) (η t) ≤ gronwallBound δ K ε T := by
  have h := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ => G) (s := fun _ => U) (εf := ε) (εg := 0)
    (fun _ _ => hG)
    (fun s hs => (hγ s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hγ s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => yJ _ (hγU (Ico_subset_Icc_self hs)))
    (fun _ hs => hγU (Ico_subset_Icc_self hs))
    (fun s hs => (hη s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hη s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun _ _ => by simp)
    (fun _ hs => hηU (Ico_subset_Icc_self hs)) z5 t ht
  simp only [add_zero, sub_zero] at h
  exact h.trans ((gronwallBound_mono hδ hε K.coe_nonneg) ht.2)
theorem wGp
    {ι : Type*} {l : Filter ι} {δ ε : ι → ℝ} {K T : ℝ}
    (hδ : Tendsto δ l (𝓝 0)) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => gronwallBound (δ i) K (ε i) T) l (𝓝 0) := by
  by_cases hK : K = 0
  · simp only [hK, gronwallBound_K0]
    simpa using hδ.add (hε.mul_const T)
  · simp only [gronwallBound_of_K_ne_0 hK]
    simpa using (hδ.mul_const (Real.exp (K * T))).add
      ((hε.div_const K).mul_const (Real.exp (K * T) - 1))
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.rH
variable {𝕜 : Type*} [Qg 𝕜]
  {E F : Type*} [Qa E] [Qc 𝕜 E]
  [Qa F] [Qc 𝕜 F]
  {H G : Type*} [Qb H] [Qb G]
  {I : Qz 𝕜 E H} {J : Qz 𝕜 F G}
  {M N : Type*} [Qb M] [Qb N]
  [Qx H M] [Qx G N]
def dTX (e : Qy I J M N ∞) :
    Diffeomorph I J (⟨e.source, e.open_source⟩ : Opens M)
      (⟨e.target, e.open_target⟩ : Opens N) ∞ where
  toFun x := ⟨e x, e.map_source x.2⟩
  invFun y := ⟨e.invFun y, e.map_target y.2⟩
  left_inv x := Subtype.ext (e.left_inv x.2)
  right_inv y := Subtype.ext (e.right_inv y.2)
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (⟨e.target, e.open_target⟩ : Opens N) _).mp
    intro x
    exact contMDiffAt_subtype_iff.mpr
      (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds x.2))
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (⟨e.source, e.open_source⟩ : Opens M) _).mp
    intro y
    exact contMDiffAt_subtype_iff.mpr
      (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds y.2))
theorem jOf (U : Opens M) :
    IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) := by
  intro x
  let hne : Nonempty U := ⟨x⟩
  let e := U.openPartialHomeomorphSubtypeCoe hne
  have hi : ContMDiffOn I I ∞ e.symm e.target := by
    intro y hy
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target y).mp
    apply contMDiffWithinAt_id.congr
    · intro z hz
      exact e.right_inv hz
    · exact e.right_inv hy
  let d : Qy I I U M ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := hi }
  exact d.isLocalDiffeomorphAt I I ∞ (mem_univ x)
noncomputable def atK (e : Qy I J M N ∞)
    (p : (⟨e.target, e.open_target⟩ : Opens N)) :
    M → (⟨e.target, e.open_target⟩ : Opens N) := by
  classical
  exact fun x => if hx : x ∈ e.source then ⟨e x, e.map_source hx⟩ else p
theorem cBQ (e : Qy I J M N ∞)
    (p : (⟨e.target, e.open_target⟩ : Opens N)) {x : M} (hx : x ∈ e.source) :
    (atK e p x).1 = e x := by
  simp only [atK, dif_pos hx]
theorem ebk (e : Qy I J M N ∞)
    (p : (⟨e.target, e.open_target⟩ : Opens N)) :
    ContMDiffOn I J ∞ (atK e p) e.source := by
  intro x hx
  apply (ContMDiffWithinAt.subtypeVal_comp_iff
    (⟨e.target, e.open_target⟩ : Opens N) _ _ _).mp
  apply (e.contMDiffOn_toFun x hx).congr
  · intro y hy
    exact cBQ e p hy
  · exact cBQ e p hx
noncomputable def eTI (e : Qy I J M N ∞)
    (p : (⟨e.target, e.open_target⟩ : Opens N)) :
    Qy I J M (⟨e.target, e.open_target⟩ : Opens N) ∞ where
  toFun := atK e p
  invFun y := e.invFun y.1
  source := e.source
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => e.map_target y.2
  left_inv' := fun x hx => by
    rw [cBQ e p hx]
    exact e.left_inv hx
  right_inv' := fun y _ => by
    apply Subtype.ext
    exact (cBQ e p (e.map_target y.2)).trans (e.right_inv y.2)
  open_source := e.open_source
  open_target := isOpen_univ
  contMDiffOn_toFun := ebk e p
  contMDiffOn_invFun :=
    (contMDiff_subtype_val.comp (dTX e).symm.contMDiff).contMDiffOn
end PoincareMT.rH
end
section
open Set
namespace OpenPartialHomeomorph
variable {X Y : Type*} [Qb X] [Qb Y] [T2Space Y]
theorem eTH (e : Qp X Y)
    {V : Set X} (hV : Qh (closure V)) (hsub : closure V ⊆ e.source) :
    e '' closure V = closure (e '' V) := by
  have hc : Qd e (closure V) := e.continuousOn.mono hsub
  exact hc.image_closure.antisymm
    (closure_minimal (image_mono subset_closure) (hV.image_of_continuousOn hc).isClosed)
theorem iqR (e : Qp X Y)
    {V : Set X} (hV : IsOpen V) (hcompact : Qh (closure V))
    (hsub : closure V ⊆ e.source) :
    e '' frontier V = frontier (e '' V) := by
  have hopen := e.isOpen_image_of_subset_source hV (subset_closure.trans hsub)
  rw [frontier, frontier, hV.interior_eq, hopen.interior_eq,
    ← e.eTH hcompact hsub]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_image_of_mem e hx.1, ?_⟩
    rintro ⟨y, hy, hxy⟩
    exact hx.2 (e.injOn (hsub (subset_closure hy)) (hsub hx.1) hxy ▸ hy)
  · rintro y ⟨⟨x, hx, rfl⟩, hnot⟩
    exact ⟨x, ⟨hx, fun hv => hnot (mem_image_of_mem e hv)⟩, rfl⟩
end OpenPartialHomeomorph
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
theorem ppJ
    {n : ℕ} {M : Type*} [Qb M] [Qx (E n) M]
    [Jn 𝓘(ℝ, E n) ∞ M]
    {f : E n → M} {V : Set (E n)} {R : Set M}
    (hV : IsOpen V) (hR : IsOpen R)
    (hf : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ f V) (hmap : MapsTo f V R)
    {x : E n} (hx : x ∈ V) :
    ∃ U W : Set (E n), IsOpen U ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      U ⊆ (extChartAt 𝓘(ℝ, E n) (f x)).target ∧
      (extChartAt 𝓘(ℝ, E n) (f x)).symm '' U ⊆ R ∧
      ∃ k : E n → E n, Qe ℝ ∞ k W ∧ MapsTo k W U ∧
        ∀ y ∈ W, f y = (extChartAt 𝓘(ℝ, E n) (f x)).symm (k y) := by
  let q := f x
  let z := extChartAt 𝓘(ℝ, E n) q q
  have hz : z ∈ (extChartAt 𝓘(ℝ, E n) q).target := mem_extChartAt_target q
  have hinv := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E n)) (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)
  have hroot : (extChartAt 𝓘(ℝ, E n) q).symm z = q := extChartAt_to_inv q
  have wHF : (extChartAt 𝓘(ℝ, E n) q).symm ⁻¹' R ∈ 𝓝 z :=
    hinv.continuousAt.preimage_mem_nhds (hR.mem_nhds (by rw [hroot]; exact hmap hx))
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((isOpen_extChartAt_target q).mem_nhds hz) wHF)
  let U := Metric.ball z epsilon
  have hUT : U ⊆ (extChartAt 𝓘(ℝ, E n) q).target := fun _ hy => (hball hy).1
  have hUR : (extChartAt 𝓘(ℝ, E n) q).symm '' U ⊆ R := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).2
  let k := (extChartAt 𝓘(ℝ, E n) q) ∘ f
  have hfx := hf.contMDiffAt (hV.mem_nhds hx)
  have hkx : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ k x :=
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, E n)) (x := q)).comp x hfx
  have wHG : k ⁻¹' U ∈ 𝓝 x := hkx.continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hepsilon))
  have wHH : f ⁻¹' (extChartAt 𝓘(ℝ, E n) q).source ∈ 𝓝 x :=
    hfx.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds q)
  obtain ⟨delta, hdelta, cQ⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hV.mem_nhds hx) (inter_mem wHH wHG))
  let W := Metric.ball x delta
  have hWV : W ⊆ V := fun _ hy => (cQ hy).1
  have hfW : MapsTo f W (chartAt (E n) q).source := by
    intro y hy
    have h := (cQ hy).2.1
    rwa [extChartAt_source] at h
  have hkW : Qe ℝ ∞ k W := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E n)) (x := q)).comp (hf.mono hWV) hfW
  refine ⟨U, W, Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self hdelta,
    hWV, hUT, hUR, k, hkW, fun _ hy => (cQ hy).2.2, ?_⟩
  intro y hy
  exact ((extChartAt 𝓘(ℝ, E n) q).left_inv ((cQ hy).2.1)).symm
end Poincare
end
section
namespace PoincareMT.rH
theorem wGe
    {V : Type*} [Qa V] [Qc ℝ V]
    (A B : V →L[ℝ] V →L[ℝ] V)
    (DA DB : V →L[ℝ] V →L[ℝ] V →L[ℝ] V)
    (u v w : V) (hA : A u v = A v u) :
    DB u v w - DB v u w + B u (B v w) - B v (B u w) =
      (DA u v w - DA v u w + A u (A v w) - A v (A u w)) +
      (((DB - DA) u v w + A u ((B - A) v w) -
          (B - A) (A u v) w - (B - A) v (A u w)) -
        ((DB - DA) v u w + A v ((B - A) u w) -
          (B - A) (A v u) w - (B - A) u (A v w))) +
      ((B - A) u ((B - A) v w) - (B - A) v ((B - A) u w)) := by
  simp only [sub_apply, map_sub, hA]
  abel
end PoincareMT.rH
end
section
set_option maxSynthPendingDepth 8
namespace PoincareMT.rH
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem wF8
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (bFz : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (adH : ∀ a b, R a b a b = 0) (a b c d : E) : R a b c d = 0 := by
  have hone (u v w : E) : R u v u w = 0 := by
    have h := adH u (v + w)
    simp only [map_add, LinearMap.add_apply] at h
    rw [adH, adH, hpair u w u v] at h
    linarith only [h]
  have htwo (u v w z : E) : R u v w z + R w v u z = 0 := by
    have h := hone (u + w) v z
    simp only [map_add, LinearMap.add_apply] at h
    rw [hone, hone] at h
    linarith only [h]
  linarith only [htwo a b c d, htwo b a c d,
    fO b a c d, fO c b a d, bFz a b c d]
end PoincareMT.rH
end
section
open Set Filter
open scoped Topology
theorem wGf
    {E : Type*} [Qa E] [Qn ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ B v v) (A : E →L[ℝ] E)
    (hA : ∀ v w, B (A v) (A w) = inner ℝ v w) :
    ‖A‖ ≤ Real.sqrt c⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have afR := hB (A v)
  rw [hA, real_inner_self_eq_norm_sq] at afR
  have hsq : ‖A v‖ ^ 2 ≤ c⁻¹ * ‖v‖ ^ 2 := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using afR)
  calc
    ‖A v‖ = Real.sqrt (‖A v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (c⁻¹ * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt c⁻¹ * ‖v‖ := by
      rw [Real.sqrt_mul (inv_pos.mpr hc).le, Real.sqrt_sq (norm_nonneg v)]
theorem wGg
    {E : Type*} [Qa E] [Qn ℝ E] [FiniteDimensional ℝ E]
    {B : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {B₀ : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : Tendsto B atTop (𝓝 B₀)) (L : ℕ → E →L[ℝ] E)
    (hframe : ∀ i v w, B i (L i v) (L i w) = inner ℝ v w)
    {C : ℝ} (hbound : ∀ i, ‖L i‖ ≤ C) :
    ∃ (φ : ℕ → ℕ), Jo φ ∧ ∃ L₀ : E ≃L[ℝ] E,
      Tendsto (fun i => L (φ i)) atTop (𝓝 L₀.toContinuousLinearMap) ∧
      ∀ v w, B₀ (L₀ v) (L₀ w) = inner ℝ v w := by
  obtain ⟨A, _, φ, hφ, hL⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) C).tendsto_subseq
    (fun i => by simpa only [Metric.mem_closedBall, dist_zero_right] using hbound i)
  have hA (v w : E) : B₀ (A v) (A w) = inner ℝ v w := by
    have hc : Qj
        (fun z : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) =>
          z.1 (z.2 v) (z.2 w)) :=
      (continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)).clm_apply
        (continuous_snd.clm_apply continuous_const)
    have hval := hc.continuousAt.tendsto.comp
      ((hB.comp hφ.tendsto_atTop).prodMk_nhds hL)
    exact tendsto_nhds_unique hval (by simpa only [Function.comp_def, hframe] using
      (tendsto_const_nhds               (x := inner ℝ v w) :
        Tendsto (fun _ : ℕ => inner ℝ v w) atTop (𝓝 (inner ℝ v w))))
  have hinj : Function.Injective A := by
    intro v w hvw
    have hzero : inner ℝ (v - w) (v - w) = 0 := by
      rw [← hA, map_sub, hvw, sub_self, map_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hbij : Function.Bijective A :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact ⟨φ, hφ, ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), hL, hA⟩
theorem wGh
    {E : Type*} [Qa E] [Qn ℝ E] [FiniteDimensional ℝ E]
    {B : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {B₀ : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : Tendsto B atTop (𝓝 B₀)) (L : ℕ → E →L[ℝ] E)
    (hframe : ∀ i v w, B i (L i v) (L i w) = inner ℝ v w)
    {C : ℝ} (hbound : ∀ᶠ i in atTop, ‖L i‖ ≤ C) :
    ∃ (φ : ℕ → ℕ), Jo φ ∧ ∃ L₀ : E ≃L[ℝ] E,
      Tendsto (fun i => L (φ i)) atTop (𝓝 L₀.toContinuousLinearMap) ∧
      ∀ v w, B₀ (L₀ v) (L₀ w) = inner ℝ v w := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hshift : Jo (fun i : ℕ => i + N) := fun _ _ h => Nat.add_lt_add_right h N
  obtain ⟨φ, hφ, L₀, hL₀, lLd⟩ := wGg
    (hB.comp hshift.tendsto_atTop) (fun i => L (i + N))
    (fun i => hframe (i + N)) (fun i => hN (i + N) (by omega))
  exact ⟨fun i => φ i + N, hshift.comp hφ, L₀, hL₀, lLd⟩
end
section
namespace LinearMap
theorem wF9
    {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E]
    (L : V →ₗ[K] E × K) (hL : Function.Injective L)
    (hP : ¬ Function.Injective (fun v => (L v).1)) :
    ∃ v : V, L v = (0, 1) := by
  obtain ⟨v, w, hvw, hne⟩ := Function.not_injective_iff.mp hP
  let a := v - w
  have ha : a ≠ 0 := sub_ne_zero.mpr hne
  have fO : (L a).1 = 0 := by
    change (L (v - w)).1 = 0
    simpa only [map_sub, Prod.fst_sub, sub_eq_zero] using hvw
  have kJ : (L a).2 ≠ 0 := by
    intro hz
    apply ha
    apply hL
    rw [map_zero]
    exact Prod.ext fO hz
  refine ⟨(L a).2⁻¹ • a, ?_⟩
  rw [map_smul]
  exact Prod.ext (by simp only [Prod.smul_fst, fO, smul_zero])
    (by simp only [Prod.smul_snd, smul_eq_mul, inv_mul_cancel₀ kJ])
theorem wGa
    {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E]
    (L : V →ₗ[K] E × K) (hL : Function.Injective L)
    (hdim : 1 < Module.finrank K V) (mJ : (0, 1) ∈ LinearMap.range L) :
    ∃ u : E, u ≠ 0 ∧ (u, 0) ∈ LinearMap.range L := by
  have hnonzero : ∃ v : V, (L v).1 ≠ 0 := by
    by_contra! h
    have hinj : Function.Injective ((LinearMap.snd K E K).comp L) := by
      intro v w hvw
      apply hL
      exact Prod.ext (by rw [h v, h w]) hvw
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_self] at hd
    exact (not_le_of_gt hdim) hd
  obtain ⟨v, hv⟩ := hnonzero
  refine ⟨(L v).1, hv, ?_⟩
  have hm := (LinearMap.range L).sub_mem (LinearMap.mem_range_self L v)
    ((LinearMap.range L).smul_mem (L v).2 mJ)
  convert hm using 1
  ext <;> simp
end LinearMap
end
section
open Set
open scoped RealInnerProductSpace
theorem HasDerivAt.poP
    {E : Type*} [Qa E] [Qn ℝ E]
    {γ : ℝ → E} {t a : ℝ} (hγ : Qf γ (a • γ t) t) (hne : γ t ≠ 0) :
    Qf (fun s => ‖γ s‖⁻¹ • γ s) 0 t := by
  have hnorm : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hn := hγ.norm_sq.sqrt (pow_ne_zero 2 hnorm)
  simp only [Real.sqrt_sq (norm_nonneg _), real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hn
  have hn' : Qf (fun s => ‖γ s‖) (a * ‖γ t‖) t := by
    convert hn using 1
    field_simp
  have h := (hn'.inv hnorm).smul hγ
  convert h using 1
  · rfl
  · change 0 = ‖γ t‖⁻¹ • (a • γ t) + (-(a * ‖γ t‖) / ‖γ t‖ ^ 2) • γ t
    rw [smul_smul, ← add_smul]
    have hc : ‖γ t‖⁻¹ * a + -(a * ‖γ t‖) / ‖γ t‖ ^ 2 = 0 := by
      field_simp
      ring
    rw [hc, zero_smul]
theorem wGi
    {E : Type*} [Qa E] [Qn ℝ E]
    {γ : ℝ → E} {a : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconn : IsPreconnected I)
    (hγ : ∀ t ∈ I, Qf γ (a t • γ t) t)
    (hne : ∀ t ∈ I, γ t ≠ 0) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖γ s‖⁻¹ • γ s = ‖γ t‖⁻¹ • γ t :=
  hI.is_const_of_deriv_eq_zero hconn
    (fun r hr =>
      ((hγ r hr).poP (hne r hr)).differentiableAt.differentiableWithinAt)
    (fun r hr => ((hγ r hr).poP (hne r hr)).deriv) hs ht
end
section
open Set
theorem IsPreconnected.wGj
    {X : Type*} [Qb X] {U V : Set X}
    (hU : IsPreconnected U) (fq : Disjoint U (frontier V)) :
    U ⊆ interior V ∨ U ⊆ (closure V)ᶜ := by
  apply hU.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
  · exact disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  · intro x hx
    by_cases hin : x ∈ interior V
    · exact Or.inl hin
    · right
      intro hclosure
      exact Set.disjoint_left.mp fq hx ⟨hclosure, hin⟩
theorem IsPreconnected.wGk
    {X : Type*} [Qb X] {U V : Set X}
    (hU : IsPreconnected U) (fq : Disjoint U (frontier V))
    (b6K : ∃ x ∈ U, x ∉ interior V) : U ⊆ (interior V)ᶜ := by
  obtain hin | hout := hU.wGj fq
  · obtain ⟨x, hx, hnot⟩ := b6K
    exact (hnot (hin hx)).elim
  · exact hout.trans (compl_subset_compl.mpr (interior_subset.trans subset_closure))
end
section
open scoped ContinuousMap
namespace IsCoveringMap
theorem wGl
    {E X : Type*} [Qb E] [Qb X]
    [Nonempty E] [PreconnectedSpace E] (f : C(E, X))
    (hf : IsCoveringMap f) (aag : f.Nullhomotopic) : ContractibleSpace E := by
  classical
  obtain ⟨y, ⟨H⟩⟩ := aag
  let e0 : E := Classical.ofNonempty
  have hzero : ∀ e, H.toContinuousMap (0, e) = f ((ContinuousMap.id E) e) :=
    fun e => H.apply_zero e
  let L := hf.liftHomotopy H.toContinuousMap (ContinuousMap.id E) hzero
  have hlift (e : E) : f (L (1, e)) = y :=
    (congrFun (hf.liftHomotopy_lifts H.toContinuousMap (ContinuousMap.id E) hzero)
      (1, e)).trans (H.apply_one e)
  have yP (e : E) : L (1, e) = L (1, e0) :=
    hf.const_of_comp (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun a b => (hlift a).trans (hlift b).symm) e e0
  apply (contractible_iff_id_nullhomotopic E).mpr
  refine ⟨L (1, e0), ⟨{
    toContinuousMap := L
    map_zero_left := ?_
    map_one_left := yP
  }⟩⟩
  exact hf.liftHomotopy_zero H.toContinuousMap (ContinuousMap.id E) hzero
end IsCoveringMap
end
section
open scoped BigOperators
namespace PoincareMT.ahq.Measure
variable {ι : Type*} [Fintype ι] [Jd ι]
noncomputable def fpA :
    Jg ℝ (fun _ : ι ↦ ι → ℝ) ℝ where
  toMultilinearMap := by
    let A := ContinuousMultilinearMap.alternatization
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ ι ℝ).compContinuousLinearMap
        (fun i ↦ (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)))
    exact A.toContinuousMultilinearMap.toMultilinearMap
  cont := by
    exact (ContinuousAlternatingMap.coe_continuous _)
theorem gLn (A : Matrix ι ι ℝ) :
    fpA A = A.det := by
  have c9v :
      (ContinuousMultilinearMap.alternatization
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ ι ℝ).compContinuousLinearMap
          (fun i ↦ (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)))).toAlternatingMap =
        Matrix.detRowAlternating := by
    ext v
    change _ = MultilinearMap.alternatization
      ((MultilinearMap.mkPiAlgebra ℝ ι ℝ).compLinearMap
        (fun i ↦ (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ))) v
    simp [MultilinearMap.alternatization_apply]
  change ((ContinuousMultilinearMap.alternatization
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ ι ℝ).compContinuousLinearMap
        (fun i ↦ (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)))).toContinuousMultilinearMap) A = _
  change ((ContinuousMultilinearMap.alternatization
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ ι ℝ).compContinuousLinearMap
        (fun i ↦ (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)))).toAlternatingMap) A = _
  rw [c9v]
  rfl
theorem meD {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {t : ℝ}
    (hA : Qf A B t) :
    Qf (fun s ↦ (A s).det) (∑ i, ((A t).updateRow i (B i)).det) t := by
  have h := ((fpA (ι := ι)).hasFDerivAt (A t)).comp_hasDerivAt t hA
  have h' := h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s ↦ (gLn (A s)).symm))
  apply h'.congr_deriv
  change (fpA (ι := ι)).linearDeriv
      (fun i ↦ A t i) (fun i ↦ B i) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← gLn ((A t).updateRow i (B i))]
  rfl
theorem meE {A : ℝ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ} {t : ℝ}
    (hA : Qf A (C * A t) t) :
    Qf (fun s ↦ (A s).det) (C.trace * (A t).det) t := by
  have hrow (i : ι) : (C * A t) i = ∑ k, C i k • A t k := by
    ext j
    simp [Matrix.mul_apply]
  have hdet (i : ι) : ((A t).updateRow i ((C * A t) i)).det = C i i * (A t).det := by
    rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul]
  simpa only [hdet, Matrix.trace, Matrix.diag, Finset.sum_mul] using meD hA
theorem meF {A : ℝ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ}
    {t : ℝ} (hA : Qf A (C * A t) t) (hpos : 0 < (A t).det) :
    Qf (fun s ↦ Real.sqrt (A s).det)
      (C.trace * Real.sqrt (A t).det / 2) t := by
  have yT : Real.sqrt (A t).det ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h := (meE hA).sqrt hpos.ne'
  convert h using 1
  field_simp [yT]
  rw [Real.sq_sqrt hpos.le]
theorem meG {A : ℝ → Matrix ι ι ℝ}
    {B : Matrix ι ι ℝ} {t : ℝ} (hA : Qf A B t) (hAt : A t = 1) :
    Qf (fun s ↦ Real.sqrt (A s).det) (B.trace / 2) t := by
  have h : HasDerivAt A (B * A t) t := by simpa only [hAt, mul_one] using hA
  have hpos : 0 < (A t).det := by simp only [hAt, Matrix.det_one, zero_lt_one]
  simpa only [hAt, Matrix.det_one, Real.sqrt_one, mul_one] using
    meF h hpos
end PoincareMT.ahq.Measure
end
section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace EuclideanSpace
theorem yJ1 {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    volume {x : Qk ℝ ι | ∀ i, x i ∈ Ioo (a i) (b i)} =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  have hset : {x : Qk ℝ ι | ∀ i, x i ∈ Ioo (a i) (b i)} =
      WithLp.ofLp ⁻¹' (pi univ (fun i => Ioo (a i) (b i))) := by
    ext x
    simp
  rw [hset, (PiLp.volume_preserving_ofLp ι).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).nullMeasurableSet,
    Real.volume_pi_Ioo]
end EuclideanSpace
end
section
open Set MeasureTheory
namespace EuclideanSpace
theorem yJ2 {ι : Type*} [Fintype ι] (i : ι) (a : ℝ) :
    volume {x : Qk ℝ ι | x i = a} = 0 := by
  have hset : {x : Qk ℝ ι | x i = a} =
      WithLp.ofLp ⁻¹' {x : ι → ℝ | x i = a} := rfl
  rw [hset, (PiLp.volume_preserving_ofLp ι).measure_preimage
    ((isClosed_eq (continuous_apply i) continuous_const).measurableSet.nullMeasurableSet)]
  exact Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i a
end EuclideanSpace
end
section
open Set
namespace Real
theorem yJV {f f' : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hc : Qd f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qf f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, f' t ≤ k * f t) :
    f b ≤ exp (k * (b - a)) * f a := by
  have hw : AntitoneOn (fun t => exp (-(k * t)) * f t) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      ((continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hc)
      (f' := fun t => exp (-(k * t)) * (f' t - k * f t))
    · intro t ht
      have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
      have h := (((hasDerivAt_id t).const_mul k).neg.exp).mul (hd t ht')
      exact (h.congr_deriv (by dsimp; ring)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo a b := by simpa only [interior_Icc] using ht
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (hbound t ht'))
  have h := mul_le_mul_of_nonneg_left
    (hw ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab) (exp_pos (k * b)).le
  calc
    f b = exp (k * b) * (exp (-(k * b)) * f b) := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ ≤ exp (k * b) * (exp (-(k * a)) * f a) := h
    _ = exp (k * (b - a)) * f a := by
      rw [← mul_assoc, ← exp_add]
      congr 2
      ring
end Real
end
section
open Set Filter
open scoped Topology ENNReal
namespace ENNReal
theorem yJ0 {f : ℝ → ℝ≥0∞} {s : Set ℝ} {k : ℝ}
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≤ b →
      f b ≤ ENNReal.ofReal (Real.exp (k * (b - a))) * f a) :
    AntitoneOn (fun t => ENNReal.ofReal (Real.exp (-(k * t))) * f t) s := by
  intro a ha b hb hab
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(k * b))) *
        (ENNReal.ofReal (Real.exp (k * (b - a))) * f a) :=
      mul_le_mul_right (h a ha b hb hab) _
    _ = _ := by
      rw [← mul_assoc, ← ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have he : -(k * b) + k * (b - a) = -(k * a) := by ring
      rw [he]
theorem pXc {f : ℝ → ℝ≥0∞} {a T k : ℝ}
    (haT : a < T) (hfa : f a ≠ ⊤)
    (h : ∀ s ∈ Ico a T, ∀ t ∈ Ico a T, s ≤ t →
      f t ≤ ENNReal.ofReal (Real.exp (k * (t - s))) * f s) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ Tendsto f (𝓝[<] T) (𝓝 L) := by
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(k * t))) * f t
  have hw : AntitoneOn w (Ico a T) := yJ0 h
  let c := (a + T) / 2
  have hc : c ∈ Ioo a T := by dsimp [c]; constructor <;> linarith
  have hfc : f c < ⊤ :=
    (h a ⟨le_rfl, haT⟩ c ⟨hc.1.le, hc.2⟩ hc.1.le).trans_lt
      (mul_lt_top ofReal_lt_top (lt_top_iff_ne_top.mpr hfa))
  let Lw := sInf (w '' Ioo a T)
  have hLw : Lw < ⊤ :=
    (sInf_le (mem_image_of_mem w hc)).trans_lt (mul_lt_top ofReal_lt_top hfc)
  have hlim : Tendsto w (𝓝[<] T) (𝓝 Lw) :=
    (hw.mono Ioo_subset_Ico_self).tendsto_nhdsWithin_Ioo_left ⟨c, hc⟩
      ⟨0, fun _ _ => bot_le⟩
  have hexp : Qj (fun t : ℝ => ENNReal.ofReal (Real.exp (k * t))) :=
    continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine ⟨ENNReal.ofReal (Real.exp (k * T)) * Lw, mul_ne_top ofReal_ne_top hLw.ne, ?_⟩
  have hprod := ENNReal.Tendsto.mul
    ((hexp.tendsto T).mono_left nhdsWithin_le_nhds) (Or.inr hLw.ne)
    hlim (Or.inr ofReal_ne_top)
  have heq (t : ℝ) : ENNReal.ofReal (Real.exp (k * t)) * w t = f t := by
    dsimp [w]
    rw [← mul_assoc, ← ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, ofReal_one, one_mul]
  simpa only [heq] using hprod
end ENNReal
end
section
open Set Filter
open scoped Topology
theorem yJT {β : Type*} [Preorder β] [Qb β]
    [OrderClosedTopology β] {f : ℝ → β} {a b : ℝ} (S : Finset ℝ)
    (hab : a ≤ b) (hS : (S : Set ℝ) ⊆ Ioc a b)
    (l7 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      Disjoint (S : Set ℝ) (Ioc x y) → f y ≤ f x)
    (fpz : ∀ T ∈ S, ∃ L, Tendsto f (𝓝[<] T) (𝓝 L) ∧ f T ≤ L) :
    f b ≤ f a := by
  classical
  induction S using Finset.induction_on_max generalizing a b with
  | empty =>
    exact l7 a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab (by simp)
  | insert T S hST ih =>
    have hT : T ∈ Ioc a b := hS (Finset.mem_insert_self T S)
    let c := (insert a S).max' (Finset.insert_nonempty a S)
    have hac : a ≤ c := (insert a S).le_max' a (Finset.mem_insert_self a S)
    have hzc (z : ℝ) (hz : z ∈ S) : z ≤ c :=
      (insert a S).le_max' z (Finset.mem_insert_of_mem hz)
    have hcT : c < T := ((insert a S).max'_lt_iff _).mpr (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hT.1
      · exact hST z hz)
    obtain ⟨L, hlim, bqZ⟩ := fpz T (Finset.mem_insert_self T S)
    have hL : L ≤ f a := by
      apply le_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsLT hcT] with t ht
      apply ih (hac.trans ht.1.le)
      · intro z hz
        exact ⟨(hS (Finset.mem_insert_of_mem hz)).1, (hzc z hz).trans ht.1.le⟩
      · intro x hx y hy hxy hdisjoint
        apply l7 x ⟨hx.1, hx.2.trans (ht.2.le.trans hT.2)⟩
          y ⟨hy.1, hy.2.trans (ht.2.le.trans hT.2)⟩ hxy
        apply disjoint_left.mpr
        intro z hz hzxy
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (not_le_of_gt (hy.2.trans_lt ht.2)) hzxy.2
        · exact disjoint_left.mp hdisjoint hz hzxy
      · intro z hz
        exact fpz z (Finset.mem_insert_of_mem hz)
    have hlast : f b ≤ f T := by
      apply l7 T ⟨hT.1.le, hT.2⟩ b ⟨hab, le_rfl⟩ hT.2
      apply disjoint_left.mpr
      intro z hz hTz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (lt_irrefl _) hTz.1
      · exact (not_lt_of_gt (hST z hz)) hTz.1
    exact hlast.trans (bqZ.trans hL)
end
section
open Set
namespace Matrix
open scoped Classical in
theorem yJY (ι : Type*) [Fintype ι] :
    ∃ eta : ℝ, 0 < eta ∧ ∀ A : Matrix ι ι ℝ,
      (∀ i j, |A i j - if i = j then 1 else 0| ≤ eta) →
        (1 / 2 : ℝ) ≤ Real.sqrt A.det ∧ Real.sqrt A.det ≤ 2 := by
  classical
  have hc : Qj (fun A : ι → ι → ℝ => Real.sqrt (Matrix.det A)) :=
    Real.continuous_sqrt.comp continuous_id.matrix_det
  obtain ⟨d, hd, hbound⟩ := (Metric.continuousAt_iff (α := ι → ι → ℝ)).mp
    (hc.continuousAt (x := (1 : Matrix ι ι ℝ)))
    (1 / 2) (by norm_num)
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro A hA
  have hdist : dist (show ι → ι → ℝ from A) (1 : Matrix ι ι ℝ) ≤ d / 2 := by
    apply (dist_pi_le_iff (half_pos hd).le).mpr
    intro i
    apply (dist_pi_le_iff (half_pos hd).le).mpr
    intro j
    simpa only [Real.dist_eq, Matrix.one_apply] using hA i j
  have hb := hbound (show dist (show ι → ι → ℝ from A) (1 : Matrix ι ι ℝ) < d by
    linarith)
  simp only [Matrix.det_one, Real.sqrt_one, Real.dist_eq] at hb
  have hb' := abs_lt.mp hb
  constructor <;> linarith
theorem yJZ {ι : Type*} [Fintype ι] [Jd ι]
    (A : Matrix ι ι ℝ) (hA : 0 < Real.sqrt A.det) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ B : Matrix ι ι ℝ,
      (∀ i j, |B i j - A i j| ≤ eta) →
        Real.sqrt A.det / 2 ≤ Real.sqrt B.det := by
  have hc : Qj (fun B : ι → ι → ℝ => Real.sqrt (Matrix.det B)) :=
    Real.continuous_sqrt.comp continuous_id.matrix_det
  obtain ⟨d, hd, hbound⟩ := (Metric.continuousAt_iff (α := ι → ι → ℝ)).mp
    (hc.continuousAt (x := A)) (Real.sqrt A.det / 2) (half_pos hA)
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro B hB
  have hdist : dist (show ι → ι → ℝ from B) A ≤ d / 2 := by
    apply (dist_pi_le_iff (half_pos hd).le).mpr
    intro i
    apply (dist_pi_le_iff (half_pos hd).le).mpr
    intro j
    simpa only [Real.dist_eq] using hB i j
  have hb := hbound (show dist (show ι → ι → ℝ from B) A < d by linarith)
  rw [Real.dist_eq, abs_lt] at hb
  linarith [hb.1]
end Matrix
end
section
namespace Matrix
theorem p7a {ι : Type*} [Fintype ι] [Jd ι]
    (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt ((c ^ 2 • A).det) = c ^ Fintype.card ι * Real.sqrt A.det := by
  rw [det_smul]
  have hp : (c ^ 2) ^ Fintype.card ι = (c ^ Fintype.card ι) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc _)]
end Matrix
end
section
open scoped BigOperators Matrix
namespace Matrix
set_option backward.isDefEq.respectTransparency false in
theorem yJX {ι σ : Type*} [Fintype ι] [Fintype σ] [Jd σ]
    {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (T : (σ → ι) → ℝ) :
    0 ≤ ∑ a : σ → ι, ∑ b : σ → ι,
      (∏ j : σ, G (a j) (b j)) * T a * T b := by
  classical
  have hK (s : Finset σ) :
      (show Matrix (σ → ι) (σ → ι) ℝ from
        fun a b => ∏ j ∈ s, G (a j) (b j)).PosSemidef := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.prod_empty, vecMulVec, of, Equiv.refl_apply, Pi.star_apply,
          star_one, mul_one] using!
          posSemidef_vecMulVec_self_star (fun _ : σ → ι => (1 : ℝ))
    | @insert j s hj ih =>
        have h := (hG.submatrix (fun a : σ → ι => a j)).hadamard ih
        simpa only [Finset.prod_insert hj, hadamard, submatrix, of] using! h
  have h := (hK Finset.univ).dotProduct_mulVec_nonneg T
  simpa only [star_trivial, dotProduct, mulVec, Finset.mul_sum,
    mul_left_comm, mul_assoc] using h
end Matrix
end
section
open Filter
open scoped Topology
namespace PoincareMT.ahq.Measure
variable {S X Y : Type*} [Qb S]
  [Qa X] [Qc ℝ X]
  [Qa Y] [Qn ℝ Y]
set_option backward.isDefEq.respectTransparency false in
theorem meN
    {B : S → X →L[ℝ] X →L[ℝ] ℝ} {s₀ : S} (hB : Qr B s₀)
    (L : X ≃L[ℝ] Y) (hcenter : ∀ v : X, B s₀ v v = ‖L v‖ ^ 2)
    {r : ℝ} (hr : 1 < r) :
    ∀ᶠ s in 𝓝 s₀, ∀ v : X,
      ‖L v‖ / r ≤ Real.sqrt (B s v v) ∧ Real.sqrt (B s v v) ≤ r * ‖L v‖ := by
  let A : ℝ := 1 + ‖L.symm.toContinuousLinearMap‖
  have hA : 0 < A := by dsimp only [A]; positivity
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hri : 0 < r⁻¹ := inv_pos.mpr hrpos
  have hri1 : r⁻¹ < 1 := (inv_lt_one₀ hrpos).mpr hr
  have hd₁ : 0 < r ^ 2 - 1 := by nlinarith
  have hd₂ : 0 < 1 - (r⁻¹) ^ 2 := by
    have hs := (sq_lt_sq₀ hri.le zero_le_one).mpr hri1
    nlinarith
  let d : ℝ := min (r ^ 2 - 1) (1 - (r⁻¹) ^ 2)
  have hd : 0 < d := lt_min hd₁ hd₂
  have oQ : 0 < d / A ^ 2 := div_pos hd (sq_pos_of_pos hA)
  have iJ : ∀ᶠ s in 𝓝 s₀, ‖B s - B s₀‖ < d / A ^ 2 := by
    have hb := hB (Metric.ball_mem_nhds (B s₀) oQ)
    change ∀ᶠ s in 𝓝 s₀, dist (B s) (B s₀) < d / A ^ 2 at hb
    filter_upwards [hb] with s hs
    rwa [dist_eq_norm (B s) (B s₀)] at hs
  filter_upwards [iJ] with s hs
  intro v
  have hv : ‖v‖ ≤ A * ‖L v‖ := calc
    ‖v‖ = ‖L.symm (L v)‖ := by rw [L.symm_apply_apply]
    _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L v‖ :=
      L.symm.toContinuousLinearMap.le_opNorm (L v)
    _ ≤ A * ‖L v‖ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have yJ : |B s v v - ‖L v‖ ^ 2| ≤ d * ‖L v‖ ^ 2 := calc
    _ = ‖(B s - B s₀) v v‖ := by
      change |B s v v - ‖L v‖ ^ 2| = |B s v v - B s₀ v v|
      rw [hcenter]
    _ ≤ ‖B s - B s₀‖ * ‖v‖ * ‖v‖ := (B s - B s₀).le_opNorm₂ v v
    _ ≤ (d / A ^ 2) * (A * ‖L v‖) * (A * ‖L v‖) := by gcongr
    _ = (d / A ^ 2 * A ^ 2) * ‖L v‖ ^ 2 := by ring
    _ = d * ‖L v‖ ^ 2 := by rw [div_mul_cancel₀ d (sq_pos_of_pos hA).ne']
  have j4 : B s v v ≤ (r * ‖L v‖) ^ 2 := by
    have hdu := mul_le_mul_of_nonneg_right (min_le_left (r ^ 2 - 1)
      (1 - (r⁻¹) ^ 2)) (sq_nonneg ‖L v‖)
    have he := (abs_le.mp yJ).2
    dsimp only [d] at he
    nlinarith
  have jG : (‖L v‖ / r) ^ 2 ≤ B s v v := by
    have hdl := mul_le_mul_of_nonneg_right (min_le_right (r ^ 2 - 1)
      (1 - (r⁻¹) ^ 2)) (sq_nonneg ‖L v‖)
    have he := (abs_le.mp yJ).1
    dsimp only [d] at he
    rw [div_eq_mul_inv]
    nlinarith
  have hnonneg : 0 ≤ B s v v := (sq_nonneg _).trans jG
  refine ⟨?_, (Real.sqrt_le_iff).mpr ⟨mul_nonneg hrpos.le (norm_nonneg _), j4⟩⟩
  have yT := Real.sq_sqrt hnonneg
  have hdiv : 0 ≤ ‖L v‖ / r := div_nonneg (norm_nonneg _) hrpos.le
  nlinarith [Real.sqrt_nonneg (B s v v)]
end PoincareMT.ahq.Measure
end
section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PoincareMT.ahq.Measure
variable {X : Type*} [Qq X]
theorem me2 (μ : Measure X)
    {J : X → ℝ} {A : Set X} (hA : Qm A)
    {c : ℝ} {r : ℝ≥0} (hr : (0 : ℝ) < r)
    (hlo : ∀ x ∈ A, c / r ≤ J x) (hhi : ∀ x ∈ A, J x ≤ r * c) :
    ENNReal.ofReal c * μ A ≤ (r : ℝ≥0∞) * (μ.withDensity (fun x ↦ ENNReal.ofReal (J x))) A ∧
      (μ.withDensity (fun x ↦ ENNReal.ofReal (J x))) A ≤
        (r : ℝ≥0∞) * ENNReal.ofReal c * μ A := by
  constructor
  · calc
      _ = ∫⁻ x in A, ENNReal.ofReal c ∂μ := by simp
      _ ≤ ∫⁻ x in A, (r : ℝ≥0∞) * ENNReal.ofReal (J x) ∂μ := by
        apply setLIntegral_mono' hA
        intro x hx
        have hreal : c ≤ (r : ℝ) * J x := by
          simpa only [mul_comm] using (div_le_iff₀ hr).mp (hlo x hx)
        simpa only [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_coe_nnreal] using
          ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, withDensity_apply _ hA]
  · rw [withDensity_apply _ hA]
    calc
      _ ≤ ∫⁻ x in A, (r : ℝ≥0∞) * ENNReal.ofReal c ∂μ := by
        apply setLIntegral_mono' hA
        intro x hx
        simpa only [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_coe_nnreal] using
          ENNReal.ofReal_le_ofReal (hhi x hx)
      _ = _ := by simp
end PoincareMT.ahq.Measure
end
section
open Set Filter
open scoped Topology NNReal
namespace PoincareMT.ahq.Measure
theorem iCZ {f g : ℝ → ℝ} {x d r : ℝ}
    (hg : Qf g d x) (heq : g x = f x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ g y) (hdr : d < r) :
    ∃ᶠ y in 𝓝[>] x, slope f x y < r := by
  have hs := hg.hasDerivWithinAt.limsup_slope_le' (s := Ioi x) (lt_irrefl x) hdr
  have iJ : ∀ᶠ y in 𝓝[>] x, f y ≤ g y := nhdsWithin_le_nhds hle
  apply Filter.Eventually.frequently
  filter_upwards [hs, iJ, self_mem_nhdsWithin] with y hys hy hxy
  apply lt_of_le_of_lt _ hys
  rw [slope_def_field, slope_def_field, heq]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hy _) (sub_pos.mpr hxy).le
end PoincareMT.ahq.Measure
end
section
open MeasureTheory Set
namespace PoincareMT.ahq.Measure
variable {X Y : Type*} [Qb X] [Qb Y]
  [Qq X] [Jj X] [Qq Y] [Jj Y]
theorem dbT (e : Qp X Y) (μ : Measure Y)
    {A : Set X} (hA : Qm A) (bo3 : A ⊆ e.source) :
    ((μ.restrict e.target).map e.symm) A = μ (e '' A) := by
  have hmeas : AEMeasurable e.symm (μ.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  rw [Measure.map_apply_of_aemeasurable hmeas hA,
    Measure.restrict_apply' e.open_target.measurableSet,
    e.image_eq_target_inter_inv_preimage bo3, inter_comm]
end PoincareMT.ahq.Measure
end
section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace PoincareMT.ahq.Measure
variable {X : Type*} [Qb X] [SecondCountableTopology X]
  [Qq X] [Jp X]
theorem ebz {μ ν : Measure X} {U : Set X} {c : ℝ≥0∞}
    (hlocal : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ A : Set X, Qm A → A ⊆ V → μ A ≤ c * ν A)
    {A : Set X} (hA : Qm A) (hAU : A ⊆ U) : μ A ≤ c * ν A := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have hAe : A = ∅ := subset_empty_iff.mp hAU
    simp only [hAe, measure_empty, mul_zero, le_refl]
  let : Nonempty U := hU.to_subtype
  choose V hVo hxV hV using fun x : U ↦ hlocal x x.2
  obtain ⟨e, he⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    V hVo (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let W : ℕ → Set X := fun k ↦ V (e k)
  let D : ℕ → Set X := fun k ↦ A ∩ disjointed W k
  have hDm : ∀ k, Qm (D k) := fun k ↦
    hA.inter (MeasurableSet.disjointed (fun j ↦ (hVo (e j)).measurableSet) k)
  have hDd : Pairwise (Disjoint on D) :=
    (disjoint_disjointed W).mono fun _ _ h ↦ h.mono inter_subset_right inter_subset_right
  have hcover : ⋃ k, D k = A := by
    dsimp only [D]
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr (hAU.trans he)]
  calc
    μ A = ∑' k, μ (D k) := by rw [← hcover, measure_iUnion hDd hDm]
    _ ≤ ∑' k, c * ν (D k) := ENNReal.tsum_le_tsum fun k ↦
      hV (e k) (D k) (hDm k) (inter_subset_right.trans (disjointed_subset W k))
    _ = c * ν A := by rw [ENNReal.tsum_mul_left, ← measure_iUnion hDd hDm, hcover]
theorem ijx {μ ν : Measure X} {U : Set X}
    (c : ℕ → ℝ≥0∞) (hc : Tendsto c atTop (𝓝 1))
    (yI : ∀ k, ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ A : Set X, Qm A → A ⊆ V → μ A ≤ c k * ν A)
    (ano : ∀ k, ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ A : Set X, Qm A → A ⊆ V → ν A ≤ c k * μ A)
    {A : Set X} (hA : Qm A) (hAU : A ⊆ U) : μ A = ν A := by
  have hlim (a : ℝ≥0∞) : Tendsto (fun k ↦ c k * a) atTop (𝓝 a) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hc (b := a) (Or.inl one_ne_zero)
  apply le_antisymm
  · exact ge_of_tendsto' (hlim (ν A)) fun k ↦
      ebz (yI k) hA hAU
  · exact ge_of_tendsto' (hlim (μ A)) fun k ↦
      ebz (ano k) hA hAU
end PoincareMT.ahq.Measure
end
section
universe u v
theorem Homeomorph.mev
    {X : Type u} {Y : Type v} [Qb X] [Qb Y]
    (e : X ≃ₜ Y) :
    Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  apply Nat.card_eq_of_bijective e.continuous.connectedComponentsMap
  refine ⟨?_, e.continuous.connectedComponentsMap_surjective e.surjective⟩
  intro c d h
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  have hi := congrArg e.symm.continuous.connectedComponentsMap h
  simpa only [Continuous.connectedComponentsMap_mk, Homeomorph.symm_apply_apply] using hi
end
section
open Set
open scoped Topology
universe u v
variable {X : Type u} [Qb X]
section LocallyConnected
variable [LocallyConnectedSpace X]
theorem IsClosed.yJI
    {R : Set X} (hR : IsClosed R) {x : X} (hx : x ∈ R)
    (hd : Disjoint (connectedComponentIn R x) (frontier R)) :
    connectedComponentIn R x = connectedComponent x := by
  have hclosed : IsClosed (connectedComponentIn R x) := by
    rw [connectedComponentIn_eq_image hx]
    exact hR.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hinterior : connectedComponentIn R x ⊆ interior R := by
    intro y hy
    apply (mem_interior_iff_notMem_frontier (connectedComponentIn_subset R x hy)).mpr
    exact fun hf => disjoint_left.mp hd hy hf
  have hopen : IsOpen (connectedComponentIn R x) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rw [connectedComponentIn_eq hy]
    exact connectedComponentIn_mem_nhds (mem_interior_iff_mem_nhds.mp (hinterior hy))
  have hclopen : IsClopen (connectedComponentIn R x) := ⟨hclosed, hopen⟩
  exact (isPreconnected_connectedComponentIn.subset_connectedComponent
    (mem_connectedComponentIn hx)).antisymm
      (hclopen.connectedComponent_subset (mem_connectedComponentIn hx))
noncomputable def IsClosed.p61
    {ι : Type v} {R : Set X} (hR : IsClosed R) (B : ι → Set X)
    (hB : ∀ i, IsPreconnected (B i)) (hBR : ∀ i, B i ⊆ R)
    (afW : frontier R ⊆ ⋃ i, B i) :
    ConnectedComponents R ↪ (ConnectedComponents X ⊕ ι) := by
  classical
  let p : ConnectedComponents R → R := fun c =>
    (ConnectedComponents.surjective_coe c).choose
  have hp (c : ConnectedComponents R) : ConnectedComponents.mk (p c) = c :=
    (ConnectedComponents.surjective_coe c).choose_spec
  let C (c : ConnectedComponents R) : Set X := connectedComponentIn R (p c).val
  have aLJ {c d : ConnectedComponents R} (h : C c = C d) : c = d := by
    have hsub : connectedComponent (p c) = connectedComponent (p d) := by
      apply Set.image_val_inj.mp
      simpa only [C, connectedComponentIn_eq_image (p c).property,
        connectedComponentIn_eq_image (p d).property] using h
    exact (hp c).symm.trans ((ConnectedComponents.coe_eq_coe.mpr hsub).trans (hp d))
  let hit (c : ConnectedComponents R) : Prop := ∃ i, (C c ∩ B i).Nonempty
  have oL {c : ConnectedComponents R} (hc : ¬hit c) :
      C c = connectedComponent (p c).val := by
    apply hR.yJI (p c).property
    apply disjoint_left.mpr
    intro x hxC hxF
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (afW hxF)
    exact hc ⟨i, x, hxC, hxi⟩
  let f (c : ConnectedComponents R) : ConnectedComponents X ⊕ ι :=
    if hc : hit c then Sum.inr hc.choose else Sum.inl (ConnectedComponents.mk (p c).val)
  refine ⟨f, ?_⟩
  intro c d hcd
  by_cases hc : hit c
  · by_cases hd : hit d
    · have hij : hc.choose = hd.choose := by
        simpa only [f, dif_pos hc, dif_pos hd, Sum.inr.injEq] using hcd
      obtain ⟨x, hxC, hxB⟩ := hc.choose_spec
      obtain ⟨y, hyC, hyB⟩ := hd.choose_spec
      have hBD : B hd.choose ⊆ C d := by
        have hsub := (hB hd.choose).subset_connectedComponentIn hyB (hBR hd.choose)
        rw [← connectedComponentIn_eq hyC] at hsub
        exact hsub
      have hxD : x ∈ C d := hBD (hij ▸ hxB)
      exact aLJ ((connectedComponentIn_eq hxC).trans (connectedComponentIn_eq hxD).symm)
    · simp [f, hc, hd] at hcd
  · by_cases hd : hit d
    · simp [f, hc, hd] at hcd
    · have hxy : ConnectedComponents.mk (p c).val = ConnectedComponents.mk (p d).val := by
        simpa only [f, dif_neg hc, dif_neg hd, Sum.inl.injEq] using hcd
      apply aLJ
      rw [oL hc, oL hd]
      exact ConnectedComponents.coe_eq_coe.mp hxy
theorem IsClosed.yJJ
    {ι : Type v} [Finite (ConnectedComponents X)] [Finite ι]
    {R : Set X} (hR : IsClosed R) (B : ι → Set X)
    (hB : ∀ i, IsPreconnected (B i)) (hBR : ∀ i, B i ⊆ R)
    (afW : frontier R ⊆ ⋃ i, B i) : Finite (ConnectedComponents R) := by
  let e := hR.p61 B hB hBR afW
  exact Finite.of_injective e e.injective
theorem IsClosed.yJK
    {ι : Type v} [Finite (ConnectedComponents X)] [Finite ι]
    {R : Set X} (hR : IsClosed R) (B : ι → Set X)
    (hB : ∀ i, IsPreconnected (B i)) (hBR : ∀ i, B i ⊆ R)
    (afW : frontier R ⊆ ⋃ i, B i) :
    Nat.card (ConnectedComponents R) ≤ Nat.card (ConnectedComponents X) + Nat.card ι := by
  let e := hR.p61 B hB hBR afW
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective e e.injective
end LocallyConnected
theorem IsClopen.yJL {R : Set X} (hR : IsClopen R) :
    Function.Injective
      (continuous_subtype_val : Qj (Subtype.val : R → X)).connectedComponentsMap := by
  intro c d hcd
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d
  change ConnectedComponents.mk p.val = ConnectedComponents.mk q.val at hcd
  apply ConnectedComponents.coe_eq_coe.mpr
  apply Set.image_val_inj.mp
  rw [← connectedComponentIn_eq_image p.property, ← connectedComponentIn_eq_image q.property,
    hR.connectedComponentIn_eq p.property, hR.connectedComponentIn_eq q.property]
  exact ConnectedComponents.coe_eq_coe.mp hcd
theorem IsClopen.yJM
    [Finite (ConnectedComponents X)] {R : Set X} (hR : IsClopen R) (x : X)
    (hx : connectedComponent x ⊆ Rᶜ) :
    Nat.card (ConnectedComponents R) < Nat.card (ConnectedComponents X) := by
  classical
  let f := (continuous_subtype_val : Qj (Subtype.val : R → X)).connectedComponentsMap
  have hf : Function.Injective f := hR.yJL
  let : Finite (ConnectedComponents R) := Finite.of_injective f hf
  let : Fintype (ConnectedComponents R) := Fintype.ofFinite _
  let : Fintype (ConnectedComponents X) := Fintype.ofFinite _
  have gLk : ConnectedComponents.mk x ∉ Set.range f := by
    rintro ⟨c, hc⟩
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk p.val = ConnectedComponents.mk x at hc
    exact hx (ConnectedComponents.coe_eq_coe'.mp hc) p.property
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_of_notMem f hf gLk
end
section
open Set MeasureTheory
namespace OpenPartialHomeomorph
variable {X Y : Type*} [Qb X] [Qq X] [Jj X]
  [Qb Y] [Qq Y] [Jj Y]
theorem p62 (e : Qp X Y)
    {D : Set Y} (hD : Qm D) : Qm (e ⁻¹' D ∩ e.source) := by
  have hsub : Qm ((Subtype.val : e.source → X) ⁻¹' (e ⁻¹' D)) :=
    hD.preimage e.continuousOn.domRestrict.measurable
  simpa only [Subtype.range_coe] using
    (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_preimage.mp hsub
theorem mez (e : Qp X Y)
    {C : Set X} (hC : Qm C) (hCs : C ⊆ e.source) :
    Qm (e '' C) := by
  rw [e.image_eq_target_inter_inv_preimage hCs, inter_comm]
  exact e.symm.p62 hC
end OpenPartialHomeomorph
end
section
open Set Filter
open scoped Topology
namespace PoincareMT
variable {E X : Type*} [Qb E] [T2Space E]
  [Qb X] [T2Space X]
theorem tsT {K : Set E} (hK : Qh K) {f : E → X}
    (hf : Qd f K)
    (hinj : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    Qh {z : E × E | z.1 ∈ K ∧ z.2 ∈ K ∧ f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
  let S : Set (E × E) := {z | z.1 ∈ K ∧ z.2 ∈ K ∧ f z.1 = f z.2 ∧ z.1 ≠ z.2}
  have hsub : S ⊆ K ×ˢ K := fun _ h => ⟨h.1, h.2.1⟩
  have d4R : IsClosed {z : E × E | z ∈ K ×ˢ K ∧ f z.1 = f z.2} :=
    (hK.prod hK).isClosed.isClosed_eq
      (hf.comp continuous_fst.continuousOn (fun _ h => h.1))
      (hf.comp continuous_snd.continuousOn (fun _ h => h.2))
  have hclosure : closure S ⊆ S := by
    intro z hz
    have tsU : S ⊆ {z : E × E | z ∈ K ×ˢ K ∧ f z.1 = f z.2} :=
      fun _ h => ⟨hsub h, h.2.2.1⟩
    have bgZ := closure_minimal tsU d4R hz
    refine ⟨bgZ.1.1, bgZ.1.2, bgZ.2, ?_⟩
    intro hdiag
    obtain ⟨U, hU, hUi⟩ := hinj z.1 bgZ.1.1
    have hU' : U ∈ 𝓝 z.2 := hdiag ▸ hU
    have hprod : U ×ˢ U ∈ 𝓝 z := by
      rw [nhds_prod_eq]
      exact prod_mem_prod hU hU'
    obtain ⟨w, hwU, hwS⟩ := mem_closure_iff_nhds.mp hz _ hprod
    exact hwS.2.2.2 (hUi hwU.1 hwU.2 hwS.2.2.1)
  have aNE : IsClosed S := isClosed_of_closure_subset hclosure
  exact (hK.prod hK).of_isClosed_subset aNE hsub
section Normed
variable {F : Type*} [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem oaW {f : F → X} {r : ℝ}
    (hf : Qd f (Metric.closedBall 0 r))
    (hinj : ∀ x ∈ Metric.closedBall 0 r, ∃ U ∈ 𝓝 x, InjOn f U)
    (hnot : ¬ InjOn f (Metric.closedBall 0 r)) :
    ∃ v ∈ Metric.closedBall 0 r, ∃ w ∈ Metric.closedBall 0 r,
      f v = f w ∧ v ≠ w ∧ 0 < max ‖v‖ ‖w‖ ∧
      ∀ x ∈ Metric.closedBall 0 r, ∀ y ∈ Metric.closedBall 0 r,
        f x = f y → x ≠ y → max ‖v‖ ‖w‖ ≤ max ‖x‖ ‖y‖ := by
  let S : Set (F × F) := {z | z.1 ∈ Metric.closedBall 0 r ∧
    z.2 ∈ Metric.closedBall 0 r ∧ f z.1 = f z.2 ∧ z.1 ≠ z.2}
  have hS : Qh S := tsT (isCompact_closedBall 0 r) hf hinj
  have hSne : S.Nonempty := by
    simp only [InjOn, not_forall] at hnot
    obtain ⟨v, hv, w, hw, heq, hne⟩ := hnot
    exact ⟨(v, w), hv, hw, heq, hne⟩
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hSne
    (show ContinuousOn (fun z : F × F => max ‖z.1‖ ‖z.2‖) S from
      (continuous_fst.norm.max continuous_snd.norm).continuousOn)
  refine ⟨z.1, hz.1, z.2, hz.2.1, hz.2.2.1, hz.2.2.2, ?_, ?_⟩
  · by_contra hpos
    have hzero : max ‖z.1‖ ‖z.2‖ ≤ 0 := le_of_not_gt hpos
    have hv : z.1 = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hzero) (norm_nonneg _))
    have hw : z.2 = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hzero) (norm_nonneg _))
    exact hz.2.2.2 (hv.trans hw.symm)
  · intro x hx y hy heq hne
    exact hmin (show (x, y) ∈ S from ⟨hx, hy, heq, hne⟩)
end Normed
section tsV
variable {F : Type*} [Qa F] [Qc ℝ F]
omit [T2Space X] in
private theorem oaY
    {f : F → X} {r : ℝ} {v w : F}
    (hv : ‖v‖ ≤ r) (hwv : ‖w‖ < ‖v‖) (heq : f v = f w) (hne : v ≠ w)
    (hf : Qr f v)
    (e : Qp F X) (hw : w ∈ e.source)
    (he : EqOn f e e.source)
    (hmin : ∀ x ∈ Metric.closedBall 0 r, ∀ y ∈ Metric.closedBall 0 r,
      f x = f y → x ≠ y → max ‖v‖ ‖w‖ ≤ max ‖x‖ ‖y‖) : False := by
  obtain ⟨U, V, hU, hV, hvU, hwV, hdisj⟩ := t2_separation hne
  let W := V ∩ e.source ∩ Metric.ball (0 : F) ‖v‖
  have hwW : w ∈ W := ⟨⟨hwV, hw⟩, by simpa only [Metric.mem_ball, dist_zero_right] using hwv⟩
  have hW : IsOpen W := (hV.inter e.open_source).inter Metric.isOpen_ball
  have hpre : ∀ᶠ x in 𝓝 v, f x ∈ e '' W := by
    apply hf.preimage_mem_nhds
    rw [heq, he hw]
    exact e.image_mem_nhds hw (hW.mem_nhds hwW)
  have iJ : ∀ᶠ t : ℝ in 𝓝 1, t • v ∈ U ∧ f (t • v) ∈ e '' W := by
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 1) (𝓝 v) := by
      simpa only [ContinuousAt, one_smul] using
        (show Continuous (fun t : ℝ => t • v) by fun_prop).continuousAt (x := 1)
    exact ht (inter_mem (hU.mem_nhds hvU) hpre)
  obtain ⟨a, b, kUC, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp iJ
  let t : ℝ := (max a 0 + 1) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; have := le_max_right a 0; linarith
  have ht1 : t < 1 := by dsimp [t]; have : max a 0 < 1 := max_lt kUC.1 zero_lt_one; linarith
  have hat : a < t := by dsimp [t]; have := le_max_left a 0; linarith [kUC.1]
  obtain ⟨htU, y, hyW, hy⟩ := hab ⟨hat, ht1.trans kUC.2⟩
  have alA : 0 < ‖v‖ := (norm_nonneg w).trans_lt hwv
  have htv : ‖t • v‖ < ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht0]
    exact (mul_lt_mul_of_pos_right ht1 alA).trans_eq (one_mul _)
  have hyv : ‖y‖ < ‖v‖ := by simpa only [Metric.mem_ball, dist_zero_right] using hyW.2
  have hty : t • v ≠ y := by
    intro h
    exact Set.disjoint_left.mp hdisj htU (h.symm ▸ hyW.1.1)
  have hbound := hmin (t • v)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using htv.le.trans hv)
    y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hyv.le.trans hv)
    (hy.symm.trans (he hyW.1.2).symm) hty
  exact (not_lt_of_ge hbound) ((max_lt htv hyv).trans_le (le_max_left _ _))
omit [T2Space X] in
theorem kUz
    {f : F → X} {r : ℝ} {v w : F}
    (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) (heq : f v = f w) (hne : v ≠ w)
    (hfv : Qr f v) (hfw : Qr f w)
    (ev ew : Qp F X) (hvs : v ∈ ev.source) (hws : w ∈ ew.source)
    (hev : EqOn f ev ev.source) (hew : EqOn f ew ew.source)
    (hmin : ∀ x ∈ Metric.closedBall 0 r, ∀ y ∈ Metric.closedBall 0 r,
      f x = f y → x ≠ y → max ‖v‖ ‖w‖ ≤ max ‖x‖ ‖y‖) : ‖v‖ = ‖w‖ := by
  apply le_antisymm
  · by_contra h
    exact oaY hv (lt_of_not_ge h) heq hne hfv ew hws hew hmin
  · by_contra h
    apply oaY hw (lt_of_not_ge h) heq.symm hne.symm
      hfw ev hvs hev
    simpa only [max_comm ‖w‖ ‖v‖] using hmin
omit [T2Space X] [Qc ℝ F] in
theorem tsC
    {f : F → X} {r : ℝ} {v w : F}
    (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) (heq : f v = f w) (hne : v ≠ w)
    (ev ew : Qp F X) (hvs : v ∈ ev.source) (hws : w ∈ ew.source)
    (hev : EqOn f ev ev.source) (hew : EqOn f ew ew.source)
    (hmin : ∀ x ∈ Metric.closedBall 0 r, ∀ y ∈ Metric.closedBall 0 r,
      f x = f y → x ≠ y → max ‖v‖ ‖w‖ ≤ max ‖x‖ ‖y‖) :
    IsLocalMin (fun q => max ‖ev.symm q‖ ‖ew.symm q‖) (f v) := by
  have hvt : f v ∈ ev.target := (hev hvs).symm ▸ ev.map_source hvs
  have hwt : f v ∈ ew.target := heq.symm ▸ (hew hws).symm ▸ ew.map_source hws
  have hiv : ev.symm (f v) = v := by rw [hev hvs, ev.left_inv hvs]
  have hiw : ew.symm (f v) = w := by rw [heq, hew hws, ew.left_inv hws]
  have iJ : ∀ᶠ q in 𝓝 (f v), ev.symm q ≠ ew.symm q :=
    ((ev.continuousAt_symm hvt).ne_iff_eventually_ne
      (ew.continuousAt_symm hwt)).mp (by rwa [hiv, hiw])
  change ∀ᶠ q in 𝓝 (f v), max ‖ev.symm (f v)‖ ‖ew.symm (f v)‖ ≤ _
  rw [hiv, hiw]
  filter_upwards [iJ, ev.open_target.mem_nhds hvt, ew.open_target.mem_nhds hwt]
    with q hne' hqv hqw
  by_cases hvq : ‖ev.symm q‖ ≤ r
  · by_cases hwq : ‖ew.symm q‖ ≤ r
    · apply hmin (ev.symm q) (by simpa using hvq) (ew.symm q) (by simpa using hwq)
      · rw [hev (ev.map_target hqv), hew (ew.map_target hqw),
          ev.right_inv hqv, ew.right_inv hqw]
      · exact hne'
    · exact (max_le hv hw).trans ((le_of_not_ge hwq).trans (le_max_right _ _))
  · exact (max_le hv hw).trans ((le_of_not_ge hvq).trans (le_max_left _ _))
end tsV
end PoincareMT
end
section
open Set Filter Function
open scoped Topology
namespace PoincareMT
theorem tte
    {X Y : Type*} [Qb X] [Qb Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) {c : ℝ → Y} (hc : Qj c)
    {T : ℝ} (hT : 0 ≤ T) {l : ℝ → X} (hl : Qd l (Icc 0 T))
    (r8 : EqOn (f ∘ l) c (Icc 0 T)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ l' : ℝ → X,
      Qd l' (Icc 0 (T + δ)) ∧ EqOn l' l (Icc 0 T) ∧
      EqOn (f ∘ l') c (Icc 0 (T + δ)) := by
  classical
  obtain ⟨e, hs, he⟩ := hf (l T)
  have ht : c T ∈ e.target := by
    rw [← r8 ⟨hT, le_rfl⟩, comp_apply, he]
    exact e.map_source hs
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht))
  let δ : ℝ := η / 2
  have hδ : 0 < δ := half_pos hη
  have hmaps : MapsTo c (Icc T (T + δ)) e.target := by
    intro t ht'
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1)]
    dsimp [δ] at ht'
    linarith [ht'.2]
  let l₂ : ℝ → X := e.symm ∘ c
  have hl₂ : Qd l₂ (Icc T (T + δ)) :=
    e.continuousOn_symm.comp hc.continuousOn hmaps
  have hjoin : l₂ T = l T := by
    change e.symm (c T) = l T
    rw [← r8 ⟨hT, le_rfl⟩, comp_apply, he]
    exact e.left_inv hs
  refine ⟨δ, hδ, (Iic T).piecewise l l₂, ?_, ?_, ?_⟩
  · apply ContinuousOn.piecewise
    · intro t ht'
      have : t = T := by simpa only [frontier_Iic, mem_singleton_iff] using ht'.2
      subst t
      exact hjoin.symm
    · exact hl.mono fun t ht' => ⟨ht'.1.1, by simpa using ht'.2⟩
    · exact hl₂.mono fun t ht' =>
        ⟨by simpa only [compl_Iic, closure_Ioi, mem_Ici] using ht'.2, ht'.1.2⟩
  · intro t ht'
    exact piecewise_eq_of_mem _ _ _ ht'.2
  · intro t ht'
    by_cases htT : t ∈ Iic T
    · simpa only [comp_apply, piecewise_eq_of_mem _ _ _ htT] using r8 ⟨ht'.1, htT⟩
    · simp only [comp_apply, piecewise_eq_of_notMem _ _ _ htT, l₂]
      rw [he]
      exact e.right_inv (hmaps ⟨(lt_of_not_ge htT).le, ht'.2⟩)
theorem ts4
    {X Y : Type*} [Qb X] [Qb Y] [T2Space Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) {c : ℝ → Y} (hc : Qj c)
    {q : X} (hq : f q = c 0) {K : Set X} (hK : Qh K)
    (crW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l : ℝ → X,
      Qd l (Icc 0 t) → l 0 = q → EqOn (f ∘ l) c (Icc 0 t) → l t ∈ K) :
    ∃ l : ℝ → X, Qd l (Icc 0 1) ∧ l 0 = q ∧ EqOn (f ∘ l) c (Icc 0 1) := by
  classical
  let A : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧
    ∃ l : ℝ → X, Qd l (Icc 0 t) ∧ l 0 = q ∧ EqOn (f ∘ l) c (Icc 0 t)}
  have hmono : ∀ t' ∈ A, ∀ t, 0 ≤ t → t ≤ t' → t ∈ A := by
    rintro t' ⟨ht', l, hl, h0, r8⟩ t ht0 htt'
    exact ⟨⟨ht0, htt'.trans ht'.2⟩, l, hl.mono (Icc_subset_Icc le_rfl htt'), h0,
      r8.mono (Icc_subset_Icc le_rfl htt')⟩
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun _ => q, continuousOn_const, rfl, ?_⟩
    intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1
    simpa only [this, comp_apply] using hq
  have hne : A.Nonempty := ⟨0, h0A⟩
  have hbdd : BddAbove A := ⟨1, fun t ht => ht.1.2⟩
  let T : ℝ := sSup A
  have hT0 : 0 ≤ T := le_csSup hbdd h0A
  have hT1 : T ≤ 1 := csSup_le hne (fun t ht => ht.1.2)
  have aeP : ∀ t, 0 ≤ t → t < T → t ∈ A := by
    intro t ht0 htT
    obtain ⟨t', ttf, htt'⟩ := exists_lt_of_lt_csSup hne htT
    exact hmono t' ttf t ht0 htt'.le
  have hTA : T ∈ A := by
    rcases eq_or_lt_of_le hT0 with hz | hpos
    · rwa [← hz]
    have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico (0 : ℝ) T := by
      filter_upwards [Ioo_mem_nhdsLT hpos] with t ht using ⟨ht.1.le, ht.2⟩
    let x : ℝ → X := fun t =>
      if ht : t ∈ Ico (0 : ℝ) T then (aeP t ht.1 ht.2).2.choose t else q
    have hx (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) :
        x t = (aeP t ht.1 ht.2).2.choose t := dif_pos ht
    have oa0 (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) : f (x t) = c t := by
      rw [hx t ht]
      exact (aeP t ht.1 ht.2).2.choose_spec.2.2 ⟨ht.1, le_rfl⟩
    have hxK (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) : x t ∈ K := by
      rw [hx t ht]
      have hs := (aeP t ht.1 ht.2).2.choose_spec
      exact crW t ⟨ht.1, ht.2.le.trans hT1⟩ _ hs.1 hs.2.1 hs.2.2
    have ttg : map x (𝓝[<] T) ≤ principal K := by
      rw [le_principal_iff, mem_map]
      filter_upwards [hev] with t ht using hxK t ht
    obtain ⟨r, _, hcl⟩ := hK.exists_clusterPt ttg
    have tth : Tendsto (fun t => f (x t)) (𝓝[<] T) (𝓝 (c T)) := by
      apply ((hc.tendsto T).mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [hev] with t ht using (oa0 t ht).symm
    have ttj : ClusterPt (f r) (𝓝 (c T)) :=
      hcl.map hf.continuous.continuousAt (tendsto_map'_iff.mpr tth)
    have hfr : f r = c T := by
      by_contra hne'
      exact ttj.ne' (disjoint_iff.mp (disjoint_nhds_nhds.mpr hne'))
    obtain ⟨e, hr, he⟩ := hf r
    have htarget : c T ∈ e.target := by rw [← hfr, he]; exact e.map_source hr
    obtain ⟨η, hη, kUG⟩ := Metric.mem_nhds_iff.mp
      (hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htarget))
    have hfreq : ∃ᶠ t in 𝓝[<] T, x t ∈ e.source := by
      have h := hcl.frequently (e.open_source.mem_nhds hr)
      exact frequently_map.mp h
    have lZ : ∀ᶠ t in 𝓝[<] T, T - t < η := by
      filter_upwards [Ioo_mem_nhdsLT (show T - η < T by linarith)] with t ht
      linarith [ht.1]
    obtain ⟨t', hsrc, ht', hdist⟩ := (hfreq.and_eventually (hev.and lZ)).exists
    let l₁ : ℝ → X := (aeP t' ht'.1 ht'.2).2.choose
    have hs₁ := (aeP t' ht'.1 ht'.2).2.choose_spec
    let l₂ : ℝ → X := e.symm ∘ c
    have hmaps : MapsTo c (Icc t' T) e.target := by
      intro u hu
      apply kUG
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
      linarith [hu.1]
    have hl₂ : Qd l₂ (Icc t' T) := e.continuousOn_symm.comp hc.continuousOn hmaps
    have ttm : EqOn (f ∘ l₂) c (Icc t' T) := by
      intro u hu
      change f (e.symm (c u)) = c u
      rw [he]
      exact e.right_inv (hmaps hu)
    have hjoin : l₂ t' = l₁ t' := by
      change e.symm (c t') = l₁ t'
      calc
        e.symm (c t') = x t' := by
          rw [← oa0 t' ht', he]
          exact e.left_inv hsrc
        _ = l₁ t' := hx t' ht'
    refine ⟨⟨hT0, hT1⟩, (Iic t').piecewise l₁ l₂, ?_, ?_, ?_⟩
    · apply ContinuousOn.piecewise
      · intro u hu
        have hut : u = t' := by simpa only [frontier_Iic, mem_singleton_iff] using hu.2
        subst u
        exact hjoin.symm
      · exact hs₁.1.mono fun u hu => ⟨hu.1.1, by simpa only [closure_Iic, mem_Iic] using hu.2⟩
      · exact hl₂.mono fun u hu =>
          ⟨by simpa only [compl_Iic, closure_Ioi, mem_Ici] using hu.2, hu.1.2⟩
    · rw [piecewise_eq_of_mem _ _ _ (show (0 : ℝ) ∈ Iic t' from ht'.1)]
      exact hs₁.2.1
    · intro u hu
      by_cases hut : u ∈ Iic t'
      · simp only [comp_apply, piecewise_eq_of_mem _ _ _ hut]
        exact hs₁.2.2 ⟨hu.1, hut⟩
      · simp only [comp_apply, piecewise_eq_of_notMem _ _ _ hut]
        exact ttm ⟨(lt_of_not_ge hut).le, hu.2⟩
  have hT : T = 1 := by
    rcases eq_or_lt_of_le hT1 with h | h
    · exact h
    exfalso
    obtain ⟨_, l, hl, h0, r8⟩ := hTA
    obtain ⟨δ, hδ, l', hl', heq, dlr⟩ :=
      tte hf hc hT0 hl r8
    have hnext : T < min (T + δ) 1 := lt_min (by linarith) h
    have ttn : min (T + δ) 1 ∈ A := by
      refine ⟨⟨hT0.trans hnext.le, min_le_right _ _⟩, l',
        hl'.mono (Icc_subset_Icc le_rfl (min_le_left _ _)), ?_, ?_⟩
      · exact (heq ⟨le_rfl, hT0⟩).trans h0
      · intro t ht
        exact dlr ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    exact (not_lt_of_ge (le_csSup hbdd ttn)) hnext
  obtain ⟨_, l, hl, h0, r8⟩ := hTA
  rw [hT] at hl r8
  exact ⟨l, hl, h0, r8⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace Poincare
theorem ttD
    {P E X : Type*} [Qb P] [Qb E]
    [Qb X] [T2Space X] {f : P → E → X} {p : P} {K : Set E}
    (hK : Qh K) (hinj : InjOn (f p) K)
    (hcont : ∀ v ∈ K, Qr (fun z : P × E => f z.1 z.2) (p, v))
    (hlocal : ∀ v ∈ K, ∃ U ∈ 𝓝 (p, v),
      InjOn (fun z : P × E => (z.1, f z.1 z.2)) U) :
    ∀ᶠ q in 𝓝 p, InjOn (f q) K := by
  have hpair : ∀ z ∈ K ×ˢ K,
      ∀ᶠ t : P × (E × E) in 𝓝 (p, z),
        f t.1 t.2.1 = f t.1 t.2.2 → t.2.1 = t.2.2 := by
    rintro ⟨v, w⟩ ⟨hv, hw⟩
    have hleft : Qr (fun t : P × (E × E) => (t.1, t.2.1)) (p, v, w) :=
      continuous_fst.continuousAt.prodMk continuous_snd.fst.continuousAt
    have hright : Qr (fun t : P × (E × E) => (t.1, t.2.2)) (p, v, w) :=
      continuous_fst.continuousAt.prodMk continuous_snd.snd.continuousAt
    by_cases h : v = w
    · subst w
      obtain ⟨U, hU, hUi⟩ := hlocal v hv
      filter_upwards [hleft.preimage_mem_nhds hU, hright.preimage_mem_nhds hU]
        with t ht₁ ht₂
      intro heq
      exact congrArg Prod.snd (hUi ht₁ ht₂ (Prod.ext rfl heq))
    · have hne : f p v ≠ f p w := fun heq => h (hinj hv hw heq)
      have ttJ : Qr (fun t : P × (E × E) => f t.1 t.2.1) (p, v, w) :=
        (hcont v hv).comp_of_eq hleft rfl
      have ttK : Qr (fun t : P × (E × E) => f t.1 t.2.2) (p, v, w) :=
        (hcont w hw).comp_of_eq hright rfl
      have iJ := (ttJ.ne_iff_eventually_ne ttK).mp hne
      filter_upwards [iJ] with t ht
      exact fun heq => False.elim (ht heq)
  filter_upwards [(hK.prod hK).eventually_forall_of_forall_eventually
    (P := fun q z => f q z.1 = f q z.2 → z.1 = z.2) hpair] with q hq
  exact fun v hv w hw heq => hq (v, w) ⟨hv, hw⟩ heq
end Poincare
end
section
open Set Filter
open scoped Topology
namespace PoincareMT
private theorem oaH
    {f : ℝ → ℝ} {a : ℝ} (hf : Qf f a 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  have hs := (hf.hasDerivWithinAt (s := Ioi 0)).limsup_slope_le' (by simp) ha
  filter_upwards [hs, self_mem_nhdsWithin] with t ht htpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ htpos, zero_mul] at ht
  exact sub_neg.mp ht
theorem tsa
    {f g : ℝ → ℝ} {a b : ℝ} (hf : Qf f a 0) (hg : Qf g b 0)
    (hmin : IsLocalMin (fun t => max (f t) (g t)) 0) : ¬ (a < 0 ∧ b < 0) := by
  intro hneg
  have hfl := oaH hf hneg.1
  have hgl := oaH hg hneg.2
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), max (f 0) (g 0) ≤ max (f t) (g t) :=
    hmin.filter_mono nhdsWithin_le_nhds
  have hfalse : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hfl, hgl, hm] with t hft hgt hmt
    exact (not_lt_of_ge hmt) (max_lt
      (hft.trans_le (le_max_left _ _)) (hgt.trans_le (le_max_right _ _)))
  exact hfalse.exists.choose_spec
theorem tsb
    {F : Type*} [Qa F] [Qc ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ)
    (a8J : ∀ u v, B u v = B v u)
    (am1 : ∀ u, u ≠ 0 → 0 < B u u)
    {f g : F → ℝ} {x u v : F}
    (hf : Qo f (B u) x) (hg : Qo g (B v) x)
    (hnorm : B u u = B v v)
    (hmin : IsLocalMin (fun y => max (f y) (g y)) x) : u = -v := by
  by_contra hne
  have huv : u + v ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
  have hpos := am1 (u + v) huv
  simp only [map_add, add_apply] at hpos
  rw [a8J v u, hnorm] at hpos
  have hu : B u (-(u + v)) < 0 := by
    rw [map_neg, map_add, hnorm]
    linarith
  have hv : B v (-(u + v)) < 0 := by
    rw [map_neg, map_add, a8J v u]
    linarith
  let c : ℝ → F := fun t => x + t • (-(u + v))
  have hc : Qf c (-(u + v)) 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const (-(u + v))).const_add x
  have hc0 : c 0 = x := by simp [c]
  have hf' : Qf (fun t => f (c t)) (B u (-(u + v))) 0 := by
    simpa only [Function.comp_def] using (hc0.symm ▸ hf).comp_hasDerivAt 0 hc
  have hg' : Qf (fun t => g (c t)) (B v (-(u + v))) 0 := by
    simpa only [Function.comp_def] using (hc0.symm ▸ hg).comp_hasDerivAt 0 hc
  have hm : IsLocalMin (fun t => max (f (c t)) (g (c t))) 0 := by
    have ht : Tendsto c (𝓝 0) (𝓝 x) := hc0 ▸ hc.continuousAt
    change ∀ᶠ t in 𝓝 0, max (f (c 0)) (g (c 0)) ≤ max (f (c t)) (g (c t))
    rw [hc0]
    exact ht hmin
  exact tsa hf' hg' hm ⟨hu, hv⟩
end PoincareMT
end
section
set_option autoImplicit true
open Module
namespace PoincareMT.dOi
variable {E : Type*} [Qa E] [Qn ℝ E]
  [FiniteDimensional ℝ E]
private theorem obe (f : E →ₗ[ℝ] E) : f.adjoint.det = f.det := by
  let b := stdOrthonormalBasis ℝ E
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose]
  simp [LinearMap.det_toMatrix]
theorem ttR (f : E ≃ₗᵢ[ℝ] E)
    (hdim : Even (finrank ℝ E)) (hdet : f.toLinearMap.det = -1) :
    ∃ v : E, v ≠ 0 ∧ f v = v := by
  let A := f.toLinearMap
  have horth : A.adjoint ∘ₗ A = LinearMap.id :=
    f.toLinearIsometry.adjoint_comp_self'
  have hid : A.adjoint ∘ₗ (A - LinearMap.id) =
      -(A - LinearMap.id).adjoint := by
    rw [LinearMap.comp_sub, horth, LinearMap.comp_id, map_sub,
      LinearMap.adjoint_id]
    exact (neg_sub _ _).symm
  have heq := congrArg LinearMap.det hid
  rw [LinearMap.det_comp, obe, hdet] at heq
  have hneg : (-(A - LinearMap.id).adjoint).det = (A - LinearMap.id).det := by
    rw [← neg_one_smul ℝ, LinearMap.det_smul, hdim.neg_one_pow, one_mul,
      obe]
  rw [hneg] at heq
  have hz : (A - LinearMap.id).det = 0 := by linarith
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
  refine ⟨v, hv0, ?_⟩
  change A v = v
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero] using hv
theorem ttS (f : E ≃ₗᵢ[ℝ] E)
    (hdim : finrank ℝ E = 2) (hdet : f.toLinearMap.det = -1) :
    ∃ v : E, v ≠ 0 ∧ f v = v :=
  ttR f (hdim ▸ by decide) hdet
theorem ttQ
    (f : E ≃ₗᵢ[ℝ] E) (hdim : finrank ℝ E = 3)
    (hdet : f.toLinearMap.det = -1) {v : E} (hv : v ≠ 0) (hfv : f v = v) :
    ∃ w : E, w ≠ 0 ∧ inner ℝ v w = 0 ∧ f w = w := by
  let K : Submodule ℝ E := ℝ ∙ v
  have hK : ∀ x : K, f x = x := by
    intro x
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
    rw [← ha, map_smul, hfv]
  have hnormal : Kᗮ ≤ Kᗮ.comap f.toLinearMap := by
    intro x hx
    change f x ∈ Kᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
    rw [← hfv, f.inner_map_map]
    exact hx
  let g : Kᗮ →ₗᵢ[ℝ] Kᗮ :=
    { f.toLinearMap.restrict hnormal with norm_map' x := f.norm_map x }
  let obf : Kᗮ ≃ₗᵢ[ℝ] Kᗮ := LinearIsometryEquiv.ofSurjective g
    (LinearMap.injective_iff_surjective.mp g.injective)
  let e : (K × Kᗮ) ≃ₗ[ℝ] E := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  have hconj : e.symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e.toLinearMap =
      (LinearMap.id : K →ₗ[ℝ] K).prodMap g.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    change f ((x.1 : E) + (x.2 : E)) = (x.1 : E) + f (x.2 : E)
    rw [map_add, hK]
  have ttT : obf.toLinearMap.det = -1 := by
    have he := LinearMap.det_conj f.toLinearMap e.symm
    rw [LinearEquiv.symm_symm, hconj, LinearMap.det_prodMap, LinearMap.det_id,
      one_mul] at he
    exact he.trans hdet
  have ttU : finrank ℝ Kᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [show finrank ℝ K = 1 from finrank_span_singleton hv, hdim] at hsum
    omega
  obtain ⟨w, hw, hgw⟩ :=
    ttS obf ttU ttT
  refine ⟨w, ?_, ?_, ?_⟩
  · exact fun h => hw (Subtype.ext h)
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  · exact congrArg Subtype.val hgw
end PoincareMT.dOi
end
section
set_option autoImplicit true
noncomputable section
namespace PoincareMT.Conjugate.Realization
open Set Filter _root_.Topology
variable {E : Type*} [Qa E] [Qc ℝ E]
variable {τ₀ τ₁ : ℝ} {ŷ Ŷ ĉ₀ ĉ₁ : ℝ → E}
def dly (τ₀ τ₁ : ℝ) (ŷ Ŷ ĉ₀ ĉ₁ : ℝ → E) (p : ℝ × ℝ) : E :=
  ŷ p.2 + p.1 • Ŷ p.2
    + ((τ₁ - p.2) / (τ₁ - τ₀)) • (ĉ₀ p.1 - ŷ τ₀ - p.1 • Ŷ τ₀)
    + ((p.2 - τ₀) / (τ₁ - τ₀)) • (ĉ₁ p.1 - ŷ τ₁ - p.1 • Ŷ τ₁)
theorem twi (hne : τ₀ ≠ τ₁) (s : ℝ) :
    dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁ (s, τ₀) = ĉ₀ s := by
  have h : τ₁ - τ₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  simp only [dly, sub_self, zero_div, div_self h, one_smul, zero_smul, add_zero]
  abel
theorem twj (hne : τ₀ ≠ τ₁) (s : ℝ) :
    dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁ (s, τ₁) = ĉ₁ s := by
  have h : τ₁ - τ₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  simp only [dly, sub_self, zero_div, div_self h, one_smul, zero_smul, add_zero]
  abel
theorem twk (hc₀ : ĉ₀ 0 = ŷ τ₀) (hc₁ : ĉ₁ 0 = ŷ τ₁) (t : ℝ) :
    dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁ (0, t) = ŷ t := by
  simp [dly, hc₀, hc₁]
theorem twl (hc₀' : Qf ĉ₀ (Ŷ τ₀) 0)
    (hc₁' : Qf ĉ₁ (Ŷ τ₁) 0) (t : ℝ) :
    Qf (fun s : ℝ => dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁ (s, t)) (Ŷ t) 0 := by
  have hid : Qf (fun s : ℝ => s) (1 : ℝ) 0 := hasDerivAt_id 0
  have h1 : Qf (fun s : ℝ => ŷ t + s • Ŷ t) ((1 : ℝ) • Ŷ t) 0 :=
    (hid.smul_const (Ŷ t)).const_add _
  have h2 : Qf (fun s : ℝ => ĉ₀ s - ŷ τ₀ - s • Ŷ τ₀) (Ŷ τ₀ - (1 : ℝ) • Ŷ τ₀) 0 :=
    (hc₀'.sub_const (ŷ τ₀)).sub (hid.smul_const (Ŷ τ₀))
  have h3 : Qf (fun s : ℝ => ĉ₁ s - ŷ τ₁ - s • Ŷ τ₁) (Ŷ τ₁ - (1 : ℝ) • Ŷ τ₁) 0 :=
    (hc₁'.sub_const (ŷ τ₁)).sub (hid.smul_const (Ŷ τ₁))
  have h :=
    ((h1.add (h2.const_smul ((τ₁ - t) / (τ₁ - τ₀)))).add
      (h3.const_smul ((t - τ₀) / (τ₁ - τ₀))))
  have hfun :
      (fun s : ℝ => dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁ (s, t)) =
        ((fun s : ℝ => ŷ t + s • Ŷ t) +
            ((τ₁ - t) / (τ₁ - τ₀)) •
              (fun s : ℝ => ĉ₀ s - ŷ τ₀ - s • Ŷ τ₀)) +
          ((t - τ₀) / (τ₁ - τ₀)) •
            (fun s : ℝ => ĉ₁ s - ŷ τ₁ - s • Ŷ τ₁) := by
    funext s
    rfl
  rw [hfun]
  simpa using h
theorem twm {s t : ℝ} (hy : Qi ℝ ŷ t)
    (hY : Qi ℝ Ŷ t) (h₀ : Qi ℝ ĉ₀ s)
    (h₁ : Qi ℝ ĉ₁ s) :
    Qi ℝ (dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁) (s, t) := by
  have hfst : Qi ℝ (fun p : ℝ × ℝ => p.1) (s, t) := differentiableAt_fst
  have hsnd : Qi ℝ (fun p : ℝ × ℝ => p.2) (s, t) := differentiableAt_snd
  have hy' : Qi ℝ (fun p : ℝ × ℝ => ŷ p.2) (s, t) := hy.comp _ hsnd
  have hY' : Qi ℝ (fun p : ℝ × ℝ => Ŷ p.2) (s, t) := hY.comp _ hsnd
  have h₀' : Qi ℝ (fun p : ℝ × ℝ => ĉ₀ p.1) (s, t) := h₀.comp _ hfst
  have h₁' : Qi ℝ (fun p : ℝ × ℝ => ĉ₁ p.1) (s, t) := h₁.comp _ hfst
  have hl₀ : Qi ℝ (fun p : ℝ × ℝ => (τ₁ - p.2) / (τ₁ - τ₀)) (s, t) := by
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_const τ₁).sub hsnd).mul_const (τ₁ - τ₀)⁻¹
  have hl₁ : Qi ℝ (fun p : ℝ × ℝ => (p.2 - τ₀) / (τ₁ - τ₀)) (s, t) := by
    simp only [div_eq_mul_inv]
    exact (hsnd.sub_const τ₀).mul_const (τ₁ - τ₀)⁻¹
  have hb₀ : Qi ℝ (fun p : ℝ × ℝ => ĉ₀ p.1 - ŷ τ₀ - p.1 • Ŷ τ₀) (s, t) :=
    (h₀'.sub_const (ŷ τ₀)).sub (hfst.smul (differentiableAt_const (Ŷ τ₀)))
  have hb₁ : Qi ℝ (fun p : ℝ × ℝ => ĉ₁ p.1 - ŷ τ₁ - p.1 • Ŷ τ₁) (s, t) :=
    (h₁'.sub_const (ŷ τ₁)).sub (hfst.smul (differentiableAt_const (Ŷ τ₁)))
  exact ((hy'.add (hfst.smul hY')).add (hl₀.smul hb₀)).add (hl₁.smul hb₁)
set_option linter.unusedVariables false in
theorem twn (hne : τ₀ ≠ τ₁)
    (hc₀ : ĉ₀ 0 = ŷ τ₀) (hc₁ : ĉ₁ 0 = ŷ τ₁)
    (hc₀' : Qf ĉ₀ (Ŷ τ₀) 0) (hc₁' : Qf ĉ₁ (Ŷ τ₁) 0)
    {t : ℝ} (hy : Qi ℝ ŷ t) (hY : Qi ℝ Ŷ t) :
    fderiv ℝ (dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁) (0, t) (1, 0) = Ŷ t := by
  have hdiff := twm (τ₀ := τ₀) (τ₁ := τ₁)
    (s := (0 : ℝ)) hy hY hc₀'.differentiableAt hc₁'.differentiableAt
  have hF : Qo (dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁)
      (fderiv ℝ (dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁) (0, t)) (0, t) := hdiff.hasFDerivAt
  have aak : Qf (fun s : ℝ => ((s, t) : ℝ × ℝ)) (1, 0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)
  have h1 := hF.comp_hasDerivAt 0 aak
  have h2 := twl (ŷ := ŷ) (τ₀ := τ₀) (τ₁ := τ₁) hc₀' hc₁' t
  exact (h1.unique h2)
set_option linter.unusedVariables false in
theorem twp {n : WithTop ℕ∞} (hne : τ₀ ≠ τ₁)
    (hŷ : Qt ℝ n ŷ) (hŶ : Qt ℝ n Ŷ)
    (hc₀ : Qt ℝ n ĉ₀) (hc₁ : Qt ℝ n ĉ₁) :
    Qt ℝ n (dly τ₀ τ₁ ŷ Ŷ ĉ₀ ĉ₁) := by
  have hfst : Qt ℝ n (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hsnd : Qt ℝ n (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have hy' : Qt ℝ n (fun p : ℝ × ℝ => ŷ p.2) := hŷ.comp hsnd
  have hY' : Qt ℝ n (fun p : ℝ × ℝ => Ŷ p.2) := hŶ.comp hsnd
  have h₀' : Qt ℝ n (fun p : ℝ × ℝ => ĉ₀ p.1) := hc₀.comp hfst
  have h₁' : Qt ℝ n (fun p : ℝ × ℝ => ĉ₁ p.1) := hc₁.comp hfst
  refine ((hy'.add (hfst.smul hY')).add ?_).add ?_
  · exact ((((contDiff_const).sub hsnd).div_const _)).smul
      ((h₀'.sub (contDiff_const)).sub (hfst.smul contDiff_const))
  · exact (((hsnd.sub (contDiff_const)).div_const _)).smul
      ((h₁'.sub (contDiff_const)).sub (hfst.smul contDiff_const))
end PoincareMT.Conjugate.Realization
end
end
section
set_option autoImplicit true
open Set Metric
noncomputable section
namespace PoincareMT.Conjugate.Realization
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem kU3 {f : ℝ → E} {a b c d : ℝ} {n : ℕ}
    (hf : Qe ℝ n f (Ioo a b)) (hac : a < c) (hcd : c ≤ d) (hdb : d < b) :
    ∃ (F : ℝ → E) (V : Set ℝ),
      Qt ℝ n F ∧ IsOpen V ∧ Icc c d ⊆ V ∧ V ⊆ Ioo a b ∧ EqOn F f V := by
  classical
  set m : ℝ := (c + d) / 2 with hm
  set h : ℝ := (d - c) / 2 with hh
  have hh0 : 0 ≤ h := by simp only [hh]; linarith
  set ε : ℝ := min (c - a) (b - d) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  set χ : ContDiffBump m :=
    { rIn := h + ε / 3
      rOut := h + 2 * ε / 3
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith } with hχ
  have twA : χ.rIn = h + ε / 3 := rfl
  have twB : χ.rOut = h + 2 * ε / 3 := rfl
  have twC : Icc c d ⊆ ball m χ.rIn := by
    intro x hx
    rw [Real.ball_eq_Ioo, twA]
    have : m - h = c ∧ m + h = d := by constructor <;> · simp only [hm, hh]; ring
    obtain ⟨hL, hR⟩ := this
    constructor
    · have := hx.1; linarith [hL ▸ (le_refl (m - h))]
    · have := hx.2; linarith [hR ▸ (le_refl (m + h))]
  have htsup : tsupport (χ : ℝ → ℝ) ⊆ Ioo a b := by
    rw [χ.tsupport_eq, Real.closedBall_eq_Icc, twB]
    intro x hx
    have hεa : ε ≤ c - a := min_le_left _ _
    have hεb : ε ≤ b - d := min_le_right _ _
    have hL : m - h = c := by simp only [hm, hh]; ring
    have hR : m + h = d := by simp only [hm, hh]; ring
    constructor
    · have := hx.1; nlinarith [hL]
    · have := hx.2; nlinarith [hR]
  have ob2 : ball m χ.rIn ⊆ Ioo a b :=
    (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (le_of_lt χ.rIn_lt_rOut))).trans
      (χ.tsupport_eq ▸ htsup)
  refine ⟨fun x => if x ∈ Ioo a b then χ x • f x else 0, ball m χ.rIn, ?_,
    isOpen_ball, twC, ob2, ?_⟩
  ·
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ioo a b
    ·
      have heq : (fun y => if y ∈ Ioo a b then χ y • f y else 0)
          =ᶠ[nhds x] fun y => χ y • f y := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        simp [hy]
      exact (((χ.contDiff (n := n)).contDiffOn.smul hf).contDiffAt
        (isOpen_Ioo.mem_nhds hx)).congr_of_eventuallyEq heq
    ·
      have twD : x ∉ tsupport (χ : ℝ → ℝ) := fun hc => hx (htsup hc)
      have heq : (fun y => if y ∈ Ioo a b then χ y • f y else 0)
          =ᶠ[nhds x] fun _ => (0 : E) := by
        filter_upwards [(isClosed_tsupport (χ : ℝ → ℝ)).isOpen_compl.mem_nhds twD]
          with y hy
        by_cases hy' : y ∈ Ioo a b
        · have : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [hy', this]
        · simp [hy']
      exact contDiffAt_const.congr_of_eventuallyEq heq
  ·
    intro x hx
    have hxab : x ∈ Ioo a b := ob2 hx
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [hxab, hχ1]
end PoincareMT.Conjugate.Realization
end
end
section
set_option autoImplicit true
noncomputable section
namespace PoincareMT.aRH
open scoped _root_.Topology
open Set Filter MeasureTheory
theorem ob5 {f : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin f x₀) (hc : Qr f x₀) :
    0 ≤ deriv (deriv f) x₀ := by
  by_contra hcon
  have hneg : deriv (deriv f) x₀ < 0 := not_le.mp hcon
  have hd : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hmax : IsLocalMax f x₀ := isLocalMax_of_deriv_deriv_neg hneg hd hc
  have hEq : f =ᶠ[𝓝 x₀] fun _ => f x₀ := by
    filter_upwards [hmin, hmax] with x h1 h2 using le_antisymm h2 h1
  have h1 : deriv f =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) := by
    have := hEq.deriv
    filter_upwards [this] with x hx
    simpa using hx
  have : deriv (deriv f) x₀ = deriv (fun _ => (0 : ℝ)) x₀ := h1.deriv_eq
  rw [this, deriv_const] at hneg
  exact lt_irrefl _ hneg
section Box
variable {F : ℝ → ℝ → ℝ} {a b s₀ r : ℝ}
theorem ob6 {g : ℝ × ℝ → ℝ} {I J : Set ℝ} (hg : Qd g (I ×ˢ J))
    {σ : ℝ} (hσ : σ ∈ I) : Qd (fun t => g (σ, t)) J :=
  hg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ⟨hσ, ht⟩
theorem hMo
    (hF : Qe ℝ 1 (Function.uncurry F)
            (Set.Ioo (s₀ - r) (s₀ + r) ×ˢ Set.Ioo (a - r) (b + r)))
    {σ t : ℝ} (hσ : σ ∈ Set.Ioo (s₀ - r) (s₀ + r)) (ht : t ∈ Set.Ioo (a - r) (b + r)) :
    Qf (fun ρ => F ρ t)
      (fderiv ℝ (Function.uncurry F) (σ, t) ((1 : ℝ), (0 : ℝ))) σ := by
  have hU : IsOpen (Set.Ioo (s₀ - r) (s₀ + r) ×ˢ Set.Ioo (a - r) (b + r)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hmem : ((σ, t) : ℝ × ℝ) ∈ Set.Ioo (s₀ - r) (s₀ + r) ×ˢ Set.Ioo (a - r) (b + r) :=
    ⟨hσ, ht⟩
  have hdiff : Qi ℝ (Function.uncurry F) (σ, t) :=
    ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hmem))
  have hfd : Qo (Function.uncurry F) (fderiv ℝ (Function.uncurry F) (σ, t)) (σ, t) :=
    hdiff.hasFDerivAt
  have hg : Qf (fun ρ : ℝ => (ρ, t)) ((1 : ℝ), (0 : ℝ)) σ :=
    (hasDerivAt_id σ).prodMk (hasDerivAt_const σ t)
  exact hfd.comp_hasDerivAt σ hg
theorem fG9
    {F : ℝ → ℝ → ℝ} {a b s₀ r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hF : Qe ℝ 1 (Function.uncurry F)
            (Set.Ioo (s₀ - r) (s₀ + r) ×ˢ Set.Ioo (a - r) (b + r)))
    {s : ℝ} (hs : s ∈ Set.Ioo (s₀ - r) (s₀ + r)) :
    Qf (fun σ => ∫ t in a..b, F σ t)
      (∫ t in a..b, deriv (fun σ => F σ t) s) s := by
  set I : Set ℝ := Set.Ioo (s₀ - r) (s₀ + r) with hI
  set J : Set ℝ := Set.Ioo (a - r) (b + r) with hJ
  have fHa : Set.Icc a b ⊆ J := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set F' : ℝ → ℝ → ℝ := fun σ t => fderiv ℝ (Function.uncurry F) (σ, t) ((1 : ℝ), (0 : ℝ))
    with aeZY
  have hHD : ∀ σ ∈ I, ∀ t ∈ J, Qf (fun ρ => F ρ t) (F' σ t) σ := by
    intro σ hσ t ht
    exact hMo hF hσ ht
  have hUopen : IsOpen (I ×ˢ J) := isOpen_Ioo.prod isOpen_Ioo
  have bzN : Qd (Function.uncurry F) (I ×ˢ J) := hF.continuousOn
  have twI : Qd (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p) (I ×ˢ J) :=
    hF.continuousOn_fderiv_of_isOpen hUopen le_rfl
  have ob7 : Qd (fun p : ℝ × ℝ => F' p.1 p.2) (I ×ˢ J) := by
    exact ContinuousOn.clm_apply twI continuousOn_const
  set ρ : ℝ := min (s - (s₀ - r)) ((s₀ + r) - s) / 2 with jnY
  have aLe : 0 < ρ := by
    have h1 : 0 < s - (s₀ - r) := by linarith [hs.1]
    have h2 : 0 < (s₀ + r) - s := by linarith [hs.2]
    have a2D : 0 < min (s - (s₀ - r)) ((s₀ + r) - s) := lt_min h1 h2
    rw [jnY]; linarith
  have ob8 : Set.Icc (s - ρ) (s + ρ) ⊆ I := by
    intro x hx
    have h1 : 0 < s - (s₀ - r) := by linarith [hs.1]
    have h2 : 0 < (s₀ + r) - s := by linarith [hs.2]
    have hm1 : ρ < s - (s₀ - r) := by
      have : min (s - (s₀ - r)) ((s₀ + r) - s) ≤ s - (s₀ - r) := min_le_left _ _
      have a2D : 0 < min (s - (s₀ - r)) ((s₀ + r) - s) := lt_min h1 h2
      rw [jnY]; linarith
    have hm2 : ρ < (s₀ + r) - s := by
      have : min (s - (s₀ - r)) ((s₀ + r) - s) ≤ (s₀ + r) - s := min_le_right _ _
      have a2D : 0 < min (s - (s₀ - r)) ((s₀ + r) - s) := lt_min h1 h2
      rw [jnY]; linarith
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK : Qh (Set.Icc (s - ρ) (s + ρ) ×ˢ Set.Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  have hKU : Set.Icc (s - ρ) (s + ρ) ×ˢ Set.Icc a b ⊆ I ×ˢ J :=
    Set.prod_mono ob8 fHa
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (ob7.mono hKU)
  set S : Set ℝ := Set.Ioo (s - ρ) (s + ρ) with hS
  have ob9 : S ∈ 𝓝 s := Ioo_mem_nhds (by linarith) (by linarith)
  have hSI : S ⊆ I := fun x hx => ob8 (Set.Ioo_subset_Icc_self hx)
  have jnZ : Set.uIoc a b = Set.Ioc a b := Set.uIoc_of_le hab
  have jn0 : Set.Ioc a b ⊆ Set.Icc a b := Set.Ioc_subset_Icc_self
  have sO : ∀ σ ∈ I, Qd (fun t => F σ t) (Set.Icc a b) := by
    intro σ hσ
    exact (ob6 bzN hσ).mono fHa
  have c8R : ∀ σ ∈ I, Qd (fun t => F' σ t) (Set.Icc a b) := by
    intro σ hσ
    exact (ob6 (g := fun p : ℝ × ℝ => F' p.1 p.2) ob7 hσ).mono fHa
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := s) (bound := fun _ => C) (s := S) ob9
    (Filter.eventually_of_mem (mem_of_superset ob9 (fun x hx => hSI hx) : I ∈ 𝓝 s)
      (fun x hx => by
        rw [jnZ]
        exact ((sO x hx).mono jn0).aestronglyMeasurable measurableSet_Ioc))
    (((sO s hs).mono (Set.uIcc_of_le hab).subset).intervalIntegrable)
    (by rw [jnZ]; exact ((c8R s hs).mono jn0).aestronglyMeasurable measurableSet_Ioc)
    (Filter.Eventually.of_forall (fun t ht x hx => by
      rw [jnZ] at ht
      exact hC (x, t) ⟨Set.Ioo_subset_Icc_self hx, jn0 ht⟩))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t ht x hx => by
      rw [jnZ] at ht
      exact hHD x (hSI hx) t (fHa (jn0 ht))))
  have hcongr : ∀ t ∈ Set.uIcc a b, deriv (fun σ => F σ t) s = F' s t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact (hHD s hs t (fHa ht)).deriv
  rw [intervalIntegral.integral_congr hcongr]
  exact key.2
theorem twJ
    {F : ℝ → ℝ → ℝ} {a b s₀ r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hF : Qe ℝ 2 (Function.uncurry F)
            (Set.Ioo (s₀ - r) (s₀ + r) ×ˢ Set.Ioo (a - r) (b + r))) :
    deriv (deriv (fun σ => ∫ t in a..b, F σ t)) s₀
      = ∫ t in a..b, deriv (fun σ => deriv (fun ρ => F ρ t) σ) s₀ := by
  set I : Set ℝ := Set.Ioo (s₀ - r) (s₀ + r) with hI
  set J : Set ℝ := Set.Ioo (a - r) (b + r) with hJ
  have hUopen : IsOpen (I ×ˢ J) := isOpen_Ioo.prod isOpen_Ioo
  have hs₀ : s₀ ∈ I := ⟨by linarith, by linarith⟩
  have kU5 : I ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF1 : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ J) := hF.of_le (by norm_num)
  set G : ℝ → ℝ → ℝ := fun σ t => deriv (fun ρ => F ρ t) σ with twK
  have hG1 : Qe ℝ 1 (Function.uncurry G) (I ×ˢ J) := by
    have hfd : Qe ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p) (I ×ˢ J) :=
      ContDiffOn.fderiv_of_isOpen hF hUopen (by norm_num)
    have happ : Qe ℝ 1
        (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p ((1 : ℝ), (0 : ℝ))) (I ×ˢ J) :=
      ContDiffOn.clm_apply hfd contDiffOn_const
    refine happ.congr ?_
    rintro ⟨σ, t⟩ ⟨hσ, ht⟩
    exact (hMo hF1 hσ ht).deriv
  have hEq : deriv (fun σ => ∫ t in a..b, F σ t) =ᶠ[𝓝 s₀] fun σ => ∫ t in a..b, G σ t := by
    filter_upwards [kU5] with σ hσ
    exact (fG9 hab hr hF1 hσ).deriv
  rw [hEq.deriv_eq]
  exact (fG9 hab hr hG1 hs₀).deriv
end Box
end PoincareMT.aRH
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PoincareMT.RiemannianMetric
def aI6 (κ t : ℝ) : ℝ :=
  if κ = 0 then t else Real.sinh (Real.sqrt κ * t) / Real.sqrt κ
def axf (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Qk ℝ (Fin n)) 1)).toReal
def akE (n : ℕ) (κ r : ℝ) : ℝ :=
  n * axf n *
    ∫ t in (0 : ℝ)..r, aI6 κ t ^ (n - 1)
@[simp] theorem fb9 (t : ℝ) : aI6 0 t = t := by
  simp [aI6]
@[simp] theorem obr (κ : ℝ) : aI6 κ 0 = 0 := by
  simp [aI6]
theorem fG7 (κ : ℝ) : Qj (aI6 κ) := by
  change Qj (fun t => aI6 κ t)
  by_cases hκ : κ = 0
  · simp only [aI6, hκ]
    exact continuous_id
  · simp only [aI6, if_neg hκ]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const _
theorem d2E {κ t : ℝ} (_hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    0 ≤ aI6 κ t := by
  by_cases hκ0 : κ = 0
  · simpa [hκ0] using ht
  · simp only [aI6, if_neg hκ0]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg κ) ht))
      (Real.sqrt_nonneg κ)
theorem d4P {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) :
    0 < aI6 κ t := by
  by_cases hκ0 : κ = 0
  · simpa [hκ0] using ht
  · have yT : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hκ0))
    simpa only [aI6, if_neg hκ0] using
      div_pos (Real.sinh_pos_iff.mpr (mul_pos yT ht)) yT
theorem bzK (n : ℕ) : 0 < axf n := by
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne
theorem cF1 (n : ℕ) : 0 ≤ axf n :=
  (bzK n).le
theorem d2D (n : ℕ) (κ a b : ℝ) :
    Qw (fun t => aI6 κ t ^ (n - 1)) volume a b :=
  ((fG7 κ).pow (n - 1)).intervalIntegrable a b
@[simp] theorem tuB (n : ℕ) (κ : ℝ) : akE n κ 0 = 0 := by
  simp [akE]
theorem jeJ (n : ℕ) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    0 ≤ akE n κ r := by
  apply mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (cF1 n))
  exact intervalIntegral.integral_nonneg hr fun t ht => pow_nonneg (d2E hκ ht.1) _
theorem bl1 {n : ℕ} (hn : 1 ≤ n) {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) :
    0 < akE n κ r := by
  apply mul_pos (mul_pos (Nat.cast_pos.mpr hn) (bzK n))
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (d2D n κ 0 r)
    (fun t ht => pow_pos (d4P hκ ht.1) _) hr
theorem jnN (n : ℕ) (κ : ℝ) : Qj (akE n κ) := by
  apply continuous_const.mul
  exact (intervalIntegral.differentiable_integral_of_continuous
    ((fG7 κ).pow (n - 1))).continuous
theorem c7h {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    akE n 0 r = axf n * r ^ n := by
  simp only [akE, fb9, integral_pow, Nat.sub_add_cancel hn,
    zero_pow (by omega : n ≠ 0), sub_zero]
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
theorem tuC {κ : ℝ} (hκ : 0 ≤ κ) :
    Qf (aI6 κ) 1 0 := by
  by_cases hκ0 : κ = 0
  · subst κ
    change Qf (fun t => aI6 0 t) 1 0
    simp only [fb9]
    exact hasDerivAt_id 0
  · have yT : Real.sqrt κ ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hκ0))).ne'
    change Qf (fun t => aI6 κ t) 1 0
    simp only [aI6, if_neg hκ0]
    simpa [yT] using (((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt κ)).sinh).div_const
      (Real.sqrt κ)
theorem tuD {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun t => aI6 κ t / t) (𝓝[>] 0) (𝓝 1) := by
  simpa only [zero_add, obr, sub_zero, smul_eq_mul, ← div_eq_inv_mul] using
    (tuC hκ).tendsto_slope_zero_right
theorem tuE (n : ℕ) (κ r : ℝ) :
    Qf (akE n κ)
      (n * axf n * aI6 κ r ^ (n - 1)) r := by
  exact (intervalIntegral.integral_hasDerivAt_right
    (d2D n κ 0 r)
    ((fG7 κ).pow (n - 1)).aestronglyMeasurable.stronglyMeasurableAtFilter
    ((fG7 κ).pow (n - 1)).continuousAt).const_mul _
theorem tuF {n : ℕ} (hn : 1 ≤ n)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    Tendsto (fun r => akE n κ r / (axf n * r ^ n))
      (𝓝[>] 0) (𝓝 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv0 := (bzK n).ne'
  apply HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun r => n * axf n * aI6 κ r ^ (n - 1))
    (g' := fun r => n * axf n * r ^ (n - 1))
  · exact Filter.Eventually.of_forall (tuE n κ)
  · filter_upwards with r
    simpa only [mul_left_comm, mul_assoc] using
      (hasDerivAt_pow n r).const_mul (axf n)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_ne_zero (mul_ne_zero hn0 hv0) (pow_ne_zero _ (ne_of_gt hr))
  · simpa only [tuB] using
      ((jnN n κ).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have h : Qj (fun r : ℝ => axf n * r ^ n) :=
      continuous_const.mul (continuous_id.pow n)
    simpa only [zero_pow (by omega : n ≠ 0), mul_zero] using
      (h.tendsto              0).mono_left nhdsWithin_le_nhds
  · simpa only [mul_div_mul_left _ _ (mul_ne_zero hn0 hv0), ← div_pow, one_pow] using
      (tuD hκ).pow (n - 1)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open MeasureTheory Measure Metric Set Module Filter
open scoped ENNReal NNReal Topology
namespace Poincare.aCt
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qq E] [Jj E] [FiniteDimensional ℝ E] [Nontrivial E]
private def eKM : sphere (0 : E) 1 × Ioi (0 : ℝ) → E :=
  fun p => (p.2 : ℝ) • (p.1 : E)
omit [Qq E] [Jj E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem tvt : Qj (eKM (E := E)) := by
  unfold eKM
  fun_prop
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem tvu : Jr (eKM (E := E)) :=
  tvt.measurable
omit [Qq E] [Jj E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem tvv
    (x : ({0}ᶜ : Set E)) :
    eKM (homeomorphUnitSphereProd E x) = (x : E) := by
  have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  simp [eKM, smul_smul, mul_inv_cancel₀ hn]
theorem tvw (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ≥0∞} (hf : Jr f) :
    ∫⁻ x, f x ∂μ =
      ∫⁻ ω : sphere (0 : E) 1,
        (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (finrank ℝ E - 1)) * f (t • (ω : E))) ∂μ.toSphere := by
  have hms : Qm ({0}ᶜ : Set E) :=
    (measurableSet_singleton (0 : E)).compl
  have step1 : ∫⁻ x, f x ∂μ =
      ∫⁻ x : ({0}ᶜ : Set E), f (x : E) ∂(μ.comap (↑)) := by
    rw [lintegral_subtype_comap hms, restrict_compl_singleton]
  have step2 : ∫⁻ x : ({0}ᶜ : Set E), f (x : E) ∂(μ.comap (↑))
      = ∫⁻ p, f (eKM p) ∂
        (μ.toSphere.prod (volumeIoiPow (finrank ℝ E - 1))) := by
    rw [← (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
      (Homeomorph.measurableEmbedding _) (fun p => f (eKM p))]
    exact lintegral_congr fun x => by
      rw [tvv x]
  have hmeas : Jr
      (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f (eKM p)) :=
    hf.comp tvu
  rw [step1, step2, lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hinner : Jr
      (fun t : Ioi (0 : ℝ) => f ((t : ℝ) • (ω : E))) :=
    hf.comp ((continuous_id.smul continuous_const).comp continuous_subtype_val).measurable
  have fG8 : Jr (fun t : Ioi (0 : ℝ) =>
      ENNReal.ofReal ((t : ℝ) ^ (finrank ℝ E - 1))) := by
    fun_prop
  simp only [eKM]
  rw [Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ fG8 hinner]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun t : ℝ => ENNReal.ofReal (t ^ (finrank ℝ E - 1)) *
      f (t • (ω : E)))
theorem tvx (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ≥0∞} (hf : Jr f) (r : ℝ) :
    ∫⁻ x in ball (0 : E) r, f x ∂μ =
      ∫⁻ ω : sphere (0 : E) 1,
        (∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (t ^ (finrank ℝ E - 1)) * f (t • (ω : E))) ∂μ.toSphere := by
  have hind : Jr ((ball (0 : E) r).indicator f) :=
    hf.indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball,
    tvw μ hind]
  refine lintegral_congr fun ω => ?_
  have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.1 ω.2
  rw [← lintegral_indicator measurableSet_Ioo,
    ← lintegral_indicator (measurableSet_Ioi (a := (0 : ℝ)))]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · have htpos : 0 < t := ht
    have hnorm : ‖t • (ω : E)‖ = t := by
      rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos htpos]
    by_cases htr : t < r
    · have hmem : t • (ω : E) ∈ ball (0 : E) r := by
        simpa [mem_ball, dist_eq_norm, hnorm] using htr
      simp [indicator_of_mem, ht, htr, htpos, hmem, mem_Ioo]
    · have hmem : t • (ω : E) ∉ ball (0 : E) r := by
        simpa [mem_ball, dist_eq_norm, hnorm] using htr
      simp [indicator_of_notMem, ht, htr, hmem, mem_Ioo]
  · have hnot : t ∉ Ioo (0 : ℝ) r := fun h => ht h.1
    simp [indicator_of_notMem, ht, hnot]
end Poincare.aCt
end
end
section
set_option autoImplicit true
open MeasureTheory Measure Set Metric Module
open scoped ENNReal NNReal
namespace Poincare.aCt
variable {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qq E] [Jj E]
instance aeZW (n : ℕ) :
    NullSingletonClass (Measure.volumeIoiPow n) where
  measure_singleton r := by
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [comap_subtype_coe_apply measurableSet_Ioi]
    simp
def obI (A : Set E) : Prop :=
  ∀ u ∈ sphere (0 : E) 1, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ → r₁ • u ∈ A → r₂ • u ∈ A → r₁ = r₂
theorem tvF (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : Set E} (hAmeas : Qm A) (hA0 : (0 : E) ∉ A) (acX : obI A) :
    μ A = 0 := by
  classical
  have hcompl : Qm ({0}ᶜ : Set E) := (measurableSet_singleton (0 : E)).compl
  set A' : Set ({0}ᶜ : Set E) := ((↑) : ({0}ᶜ : Set E) → E) ⁻¹' A with hA'
  have twa : Qm A' := hAmeas.preimage measurable_subtype_coe
  set Φ := homeomorphUnitSphereProd E with hΦ
  have hemb : MeasurableEmbedding Φ := Φ.measurableEmbedding
  have hmp : MeasurePreserving Φ (μ.comap ((↑) : ({0}ᶜ : Set E) → E))
      (μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) :=
    Measure.measurePreserving_homeomorphUnitSphereProd μ
  have himg : Qm (Φ '' A') := hemb.measurableSet_image.2 twa
  have sO : ∀ u : sphere (0 : E) 1,
      (Prod.mk u ⁻¹' (Φ '' A')).Subsingleton := by
    intro u r₁ hr₁ r₂ hr₂
    have key : ∀ r : Ioi (0 : ℝ), (u, r) ∈ Φ '' A' → (r : ℝ) • (u : E) ∈ A := by
      rintro r ⟨w, hw, hwr⟩
      have hsymm : (Φ.symm (u, r) : E) = (r : ℝ) • (u : E) := by
        simp [hΦ, homeomorphUnitSphereProd_symm_apply_coe]
      have hw' : (w : E) = (r : ℝ) • (u : E) := by
        have : Φ.symm (Φ w) = Φ.symm (u, r) := by rw [hwr]
        rw [Φ.symm_apply_apply] at this
        rw [← hsymm, ← this]
      exact hw' ▸ hw
    have h₁ := key r₁ hr₁
    have h₂ := key r₂ hr₂
    have : (r₁ : ℝ) = (r₂ : ℝ) :=
      acX u u.2 r₁ r₂ (mem_Ioi.1 r₁.2) (mem_Ioi.1 r₂.2) h₁ h₂
    exact Subtype.ext this
  have hprod : (μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) (Φ '' A') = 0 := by
    refine measure_prod_null_of_ae_null himg ?_
    filter_upwards with u
    exact (sO u).measure_zero _
  have twb : (μ.comap ((↑) : ({0}ᶜ : Set E) → E)) A' = 0 := by
    have hpre : Φ ⁻¹' (Φ '' A') = A' := Φ.injective.preimage_image A'
    calc (μ.comap ((↑) : ({0}ᶜ : Set E) → E)) A'
        = (μ.comap ((↑) : ({0}ᶜ : Set E) → E)) (Φ ⁻¹' (Φ '' A')) := by rw [hpre]
      _ = (μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) (Φ '' A') :=
          hmp.measure_preimage_emb hemb _
      _ = 0 := hprod
  have hsub : A ⊆ ({0}ᶜ : Set E) := by
    intro x hx
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    exact hA0 hx
  have himage : ((↑) : ({0}ᶜ : Set E) → E) '' A' = A := by
    rw [hA', Subtype.image_preimage_coe, inter_eq_self_of_subset_right hsub]
  rwa [comap_subtype_coe_apply hcompl, himage] at twb
end Poincare.aCt
end
section
open Filter
open scoped ENNReal NNReal Topology
namespace Poincare.aCt
theorem tuS
    {X : Type*} {l : Filter X} {a b : X → ℝ≥0∞} (m : ℕ)
    (hb : ∀ᶠ x in l, b x ≠ 0 ∧ b x ≠ ⊤)
    (h : ∀ K : ℝ≥0, 1 < K → ∀ᶠ x in l,
      a x ≤ (K : ℝ≥0∞) ^ m * b x ∧
        b x ≤ (K : ℝ≥0∞) ^ m * a x) :
    Tendsto (fun x => a x / b x) l (𝓝 1) := by
  have hpow : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) ^ m)
      (𝓝[>] 1) (𝓝 1) := by
    simpa using ENNReal.Tendsto.pow (n := m)
      (ENNReal.continuous_coe.continuousAt.mono_left
        (show 𝓝[>] (1 : ℝ≥0) ≤ 𝓝 1 from nhdsWithin_le_nhds))
  have hinv : Tendsto (fun K : ℝ≥0 => ((K : ℝ≥0∞) ^ m)⁻¹)
      (𝓝[>] 1) (𝓝 1) := by
    simpa using hpow.inv
  have hright : ∀ᶠ K : ℝ≥0 in 𝓝[>] 1, 1 < K := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨K, hK, hcK⟩ :=
      (hright.and (hinv.eventually (lt_mem_nhds hc))).exists
    filter_upwards [hb, h K hK] with x hx hxab
    apply hcK.trans_le
    have hK0 : (K : ℝ≥0∞) ^ m ≠ 0 := by
      exact pow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans hK).ne')
    have tuT : (K : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    have cZc := (ENNReal.div_le_iff' hK0 tuT).mpr hxab.2
    have obu := mul_le_mul' cZc (le_refl (b x)⁻¹)
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hx.1 hx.2,
      one_mul, ← div_eq_mul_inv] at obu
    exact obu
  · intro c hc
    obtain ⟨K, hK, hKc⟩ :=
      (hright.and (hpow.eventually (gt_mem_nhds hc))).exists
    filter_upwards [hb, h K hK] with x hx hxab
    exact ((ENNReal.div_le_iff hx.1 hx.2).mpr hxab.1).trans_lt hKc
end Poincare.aCt
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace PoincareMT.ah8
variable {P : Type*} [Qa P] [Qc ℝ P]
variable {E : Type*} [Qa E] [Qc ℝ E]
def aco (Γ : E → E →L[ℝ] E →L[ℝ] E) (u V : P → E) (d : P) (p : P) : E :=
  fderiv ℝ V p d + Γ (u p) (fderiv ℝ u p d) (V p)
theorem bp4 (Γ : E → E →L[ℝ] E →L[ℝ] E) (u V : P → E) (d p : P) :
    aco Γ u V d p
      = fderiv ℝ V p d + Γ (u p) (fderiv ℝ u p d) (V p) := rfl
def aWd (Γ : E → E →L[ℝ] E →L[ℝ] E) (x : E) (X Y Z : E) : E :=
  fderiv ℝ Γ x X Y Z - fderiv ℝ Γ x Y X Z + Γ x X (Γ x Y Z) - Γ x Y (Γ x X Z)
theorem b4D (Γ : E → E →L[ℝ] E →L[ℝ] E) (u : P → E)
    {V W : P → E} {p : P} (h : V =ᶠ[𝓝 p] W) (d : P) :
    aco Γ u V d p = aco Γ u W d p := by
  rw [bp4, bp4, h.fderiv_eq, h.eq_of_nhds]
theorem kL9 (Γ : E → E →L[ℝ] E →L[ℝ] E) (u : P → E) (d p : P) :
    aco Γ u (fun _ => (0 : E)) d p = 0 := by
  rw [bp4]
  simp
theorem dxL
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u V : P → E} {p : P}
    (hΓ : Qs ℝ ∞ Γ (u p)) (hu : Qs ℝ ∞ u p)
    (hV : Qs ℝ ∞ V p) (d : P) :
    Qs ℝ ∞ (aco Γ u V d) p := by
  have hdu := (hu.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := d))
  have hdV := (hV.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := d))
  exact hdV.add (((hΓ.comp p hu).clm_apply hdu).clm_apply hV)
theorem hhP
    (Γ : E → E →L[ℝ] E →L[ℝ] E) {u V : P → E} {c : ℝ → P}
    {t : ℝ} {d : P} (hu : Qi ℝ u (c t))
    (hV : Qi ℝ V (c t)) (hc : Qf c d t) :
    aco Γ (u ∘ c) (V ∘ c) (1 : ℝ) t =
      aco Γ u V d (c t) := by
  have huc := hu.hasFDerivAt.comp_hasDerivAt t hc
  have hVc := hV.hasFDerivAt.comp_hasDerivAt t hc
  simp only [aco, fderiv_eq_smul_deriv, one_smul,
    huc.deriv, hVc.deriv, Function.comp_apply]
theorem n11 {Γ : E → E →L[ℝ] E →L[ℝ] E} {u V : P → E}
    {p : P} (hu : Qs ℝ 2 u p) (hV : Qs ℝ 2 V p)
    (hΓ : Qi ℝ Γ (u p)) (d e : P) :
    fderiv ℝ (aco Γ u V d) p e
      = fderiv ℝ (fderiv ℝ V) p e d
        + fderiv ℝ Γ (u p) (fderiv ℝ u p e) (fderiv ℝ u p d) (V p)
        + Γ (u p) (fderiv ℝ (fderiv ℝ u) p e d) (V p)
        + Γ (u p) (fderiv ℝ u p d) (fderiv ℝ V p e) := by
  have h21 : ((1 : WithTop ℕ∞) + 1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hu1 : DifferentiableAt ℝ u p := hu.differentiableAt (by norm_num)
  have hV1 : DifferentiableAt ℝ V p := hV.differentiableAt (by norm_num)
  have kP6 : Qo (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p :=
    ((hu.fderiv_right h21).differentiableAt (by norm_num)).hasFDerivAt
  have eJI : Qo (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) p) p :=
    ((hV.fderiv_right h21).differentiableAt (by norm_num)).hasFDerivAt
  have s5P : Qo (fun q => fderiv ℝ V q d)
      ((fderiv ℝ (fderiv ℝ V) p).flip d) p := by
    have h := eJI.clm_apply (hasFDerivAt_const d p)
    simpa using h
  have s5Q : Qo (fun q => fderiv ℝ u q d)
      ((fderiv ℝ (fderiv ℝ u) p).flip d) p := by
    have h := kP6.clm_apply (hasFDerivAt_const d p)
    simpa using h
  have hΓu : Qo (fun q => Γ (u q))
      ((fderiv ℝ Γ (u p)).comp (fderiv ℝ u p)) p := by
    simpa [Function.comp_def] using
      HasFDerivAt.comp (x := p) (g := Γ) (f := u) hΓ.hasFDerivAt hu1.hasFDerivAt
  have hA : Qo (fun q => Γ (u q) (fderiv ℝ u q d))
      ((Γ (u p)).comp ((fderiv ℝ (fderiv ℝ u) p).flip d)
        + ((fderiv ℝ Γ (u p)).comp (fderiv ℝ u p)).flip (fderiv ℝ u p d)) p :=
    hΓu.clm_apply s5Q
  have hG := hA.clm_apply hV1.hasFDerivAt
  have fEc : Qo (aco Γ u V d)
      (((fderiv ℝ (fderiv ℝ V) p).flip d)
        + ((Γ (u p) (fderiv ℝ u p d)).comp (fderiv ℝ V p)
          + ((Γ (u p)).comp ((fderiv ℝ (fderiv ℝ u) p).flip d)
            + ((fderiv ℝ Γ (u p)).comp (fderiv ℝ u p)).flip
                (fderiv ℝ u p d)).flip (V p))) p := by
    exact s5P.add hG
  rw [fEc.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.flip_apply]
  abel
theorem fEj {Γ : E → E →L[ℝ] E →L[ℝ] E} {u V : P → E} {p : P}
    (hu : Qs ℝ 2 u p) (hV : Qs ℝ 2 V p)
    (hΓ : Qi ℝ Γ (u p)) (d₁ d₂ : P) :
    aco Γ u (aco Γ u V d₂) d₁ p
      - aco Γ u (aco Γ u V d₁) d₂ p
      = aWd Γ (u p) (fderiv ℝ u p d₁) (fderiv ℝ u p d₂) (V p) := by
  have h1 := n11 hu hV hΓ d₂ d₁
  have h2 := n11 hu hV hΓ d₁ d₂
  have hVs := (hV.isSymmSndFDerivAt (by simp)).eq d₂ d₁
  have hus := (hu.isSymmSndFDerivAt (by simp)).eq d₂ d₁
  rw [bp4 Γ u (aco Γ u V d₂) d₁ p,
    bp4 Γ u (aco Γ u V d₁) d₂ p, h1, h2,
    bp4 Γ u V d₂ p, bp4 Γ u V d₁ p]
  simp only [map_add, aWd]
  rw [hVs, hus]
  abel
theorem d3N {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E}
    {p : P} (hu : Qs ℝ 2 u p)
    (bHS : ∀ X Y, Γ (u p) X Y = Γ (u p) Y X) (d₁ d₂ : P) :
    aco Γ u (fun q => fderiv ℝ u q d₂) d₁ p
      = aco Γ u (fun q => fderiv ℝ u q d₁) d₂ p := by
  have h21 : ((1 : WithTop ℕ∞) + 1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have kP6 : Qo (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p :=
    ((hu.fderiv_right h21).differentiableAt (by norm_num)).hasFDerivAt
  have happ : ∀ d : P, fderiv ℝ (fun q => fderiv ℝ u q d) p
      = (fderiv ℝ (fderiv ℝ u) p).flip d := by
    intro d
    have h := kP6.clm_apply (hasFDerivAt_const d p)
    have h' : Qo (fun q => fderiv ℝ u q d)
        ((fderiv ℝ (fderiv ℝ u) p).flip d) p := by simpa using h
    exact h'.fderiv
  rw [bp4, bp4, happ d₁, happ d₂]
  simp only [ContinuousLinearMap.flip_apply]
  rw [(hu.isSymmSndFDerivAt (by simp)).eq d₁ d₂,
    bHS (fderiv ℝ u p d₁) (fderiv ℝ u p d₂)]
theorem nYY {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {u : P → E} {p : P} {ds dt : P}
    (hu : Qs ℝ 3 u p) (hΓ : Qi ℝ Γ (u p))
    (bHS : ∀ᶠ q in 𝓝 p, ∀ X Y, Γ (u q) X Y = Γ (u q) Y X)
    (ow : ∀ᶠ q in 𝓝 p, aco Γ u (fun r => fderiv ℝ u r dt) dt q = 0) :
    aco Γ u (aco Γ u (fun r => fderiv ℝ u r ds) dt) dt p
      + aWd Γ (u p) (fderiv ℝ u p ds) (fderiv ℝ u p dt)
          (fderiv ℝ u p dt)
      = 0 := by
  have hu2 : ContDiffAt ℝ 2 u p := hu.of_le (by norm_num)
  have hT2 : Qs ℝ 2 (fun r => fderiv ℝ u r dt) p :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hcomm := fEj hu2 hT2 hΓ ds dt
  have hzero : aco Γ u
      (aco Γ u (fun r => fderiv ℝ u r dt) dt) ds p = 0 := by
    rw [b4D Γ u (W := fun _ => (0 : E)) ow ds,
      kL9]
  have s5S : ∀ᶠ q in 𝓝 p, Qs ℝ 2 u q :=
    (hu.eventually (by simp)).mono fun q hq => hq.of_le (by norm_num)
  have hsymm : aco Γ u (fun r => fderiv ℝ u r ds) dt
      =ᶠ[𝓝 p] aco Γ u (fun r => fderiv ℝ u r dt) ds := by
    filter_upwards [s5S, bHS] with q hq hsym
    exact d3N hq hsym dt ds
  rw [b4D Γ u hsymm dt]
  rw [hzero, zero_sub, neg_eq_iff_eq_neg] at hcomm
  rw [hcomm]
  exact neg_add_cancel _
end PoincareMT.ah8
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory intervalIntegral Metric
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.abq
universe u v
variable {E : Type u} {F : Type v} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F] [Ja F]
def cYH (k : ℕ) (f : E → F) (x : E) : F :=
  ∫ t in (0 : ℝ)..1, t ^ k • f (t • x)
omit [Ja F] in
theorem sYN (k : ℕ) {f : E → F} {x : E} {C : ℝ}
    (_hC : 0 ≤ C) (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (t • x)‖ ≤ C) :
    ‖cYH k f x‖ ≤ C / (k + 1) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => t ^ k • f (t • x))
    (g := fun t : ℝ => t ^ k * C) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (by
      filter_upwards [] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le k)]
      exact mul_le_mul_of_nonneg_left (hbound t ⟨ht.1.le, ht.2⟩) (pow_nonneg ht.1.le k))
    (((continuous_id.pow k).mul_const C).intervalIntegrable 0 1)
  simpa [cYH, intervalIntegral.integral_mul_const, integral_pow, div_eq_mul_inv,
    mul_comm] using h
omit [Ja F] in
theorem jjI [FiniteDimensional ℝ E]
    (k : ℕ) {f : E → F} {r : ℝ}
    (hf : Qe ℝ 1 f (Metric.ball 0 r)) {x : E}
    (hx : x ∈ Metric.ball 0 r) :
    Qo (cYH k f)
      (cYH (k + 1) (fderiv ℝ f) x) x := by
  have hxr : ‖x‖ < r := by simpa using hx
  obtain ⟨a, hxa, har⟩ := exists_between hxr
  have ha : 0 < a := (norm_nonneg x).trans_lt hxa
  have acW {y : E} (hy : ‖y‖ ≤ a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      t • y ∈ Metric.closedBall 0 a := by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hy ht.1).trans
      ((mul_le_mul_of_nonneg_right ht.2 ha.le).trans_eq (one_mul a))
  have hsub : Metric.closedBall (0 : E) a ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball har
  have hDf := hf.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) a).exists_bound_of_continuousOn
    (hDf.mono hsub)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans
    (hD 0 (by simpa using ha.le))
  have hcont (y : E) (hy : ‖y‖ ≤ a) :
      Qd (fun t : ℝ => f (t • y)) (Icc 0 1) :=
    hf.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
      (fun t ht => hsub (acW hy ht))
  have hhG (y : E) (hy : ‖y‖ ≤ a) :
      Qd (fun t : ℝ => fderiv ℝ f (t • y)) (Icc 0 1) :=
    hDf.comp (continuous_id.smul continuous_const).continuousOn
      (fun t ht => hsub (acW hy ht))
  have hint (y : E) (hy : ‖y‖ ≤ a) :
      Qw (fun t : ℝ => t ^ k • f (t • y)) volume 0 1 :=
    (((continuous_id.pow k).continuousOn).smul (hcont y hy)).intervalIntegrable_of_Icc
      (by norm_num)
  have sYO : Qw
      (fun t : ℝ => t ^ (k + 1) • fderiv ℝ f (t • x)) volume 0 1 :=
    (((continuous_id.pow (k + 1)).continuousOn).smul (hhG x hxa.le)).intervalIntegrable_of_Icc
      (by norm_num)
  have hs : Metric.ball (0 : E) a ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa using hxa)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (s := Metric.ball (0 : E) a)
    (bound := fun _ => D) hs
  · filter_upwards [hs] with y hy
    exact (hint y (by simpa using (Metric.mem_ball.mp hy).le)).aestronglyMeasurable_restrict_uIoc
  · exact hint x hxa.le
  · exact sYO.aestronglyMeasurable_restrict_uIoc
  · rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [] with t ht y hy
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      have ht0 : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
      exact Ioc_subset_Icc_self ht0
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht'.1 _)]
    have hy' : ‖y‖ ≤ a := by simpa using (Metric.mem_ball.mp hy).le
    exact (mul_le_mul_of_nonneg_left (hD _ (acW hy' ht')) (pow_nonneg ht'.1 _)).trans
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ ht'.1 ht'.2) hD0).trans_eq (one_mul D))
  · exact intervalIntegrable_const
  · rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [] with t ht y hy
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      have ht0 : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
      exact Ioc_subset_Icc_self ht0
    have hy' : ‖y‖ ≤ a := by simpa using (Metric.mem_ball.mp hy).le
    have hfy := (hf.differentiableOn (by simp) _ (hsub (acW hy' ht'))).differentiableAt
      (isOpen_ball.mem_nhds (hsub (acW hy' ht')))
    convert (hfy.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul t)).const_smul (t ^ k)
      using 1 <;> try rfl
    ext z
    simp [pow_succ, mul_smul]
section sYP
variable [FiniteDimensional ℝ E] {G : Type u}
  [Qa G] [Qc ℝ G] [Ja G]
theorem sYQ (k : ℕ) {f : E → G} {r : ℝ}
    (hf : Qe ℝ ∞ f (ball 0 r)) :
    Qe ℝ ∞ (cYH k f) (ball 0 r) := by
  suffices h : ∀ n : ℕ, ∀ (G : Type u) [Qa G] [Qc ℝ G]
      [Ja G], ∀ (k : ℕ) (f : E → G),
      Qe ℝ ∞ f (ball 0 r) →
        Qe ℝ n (cYH k f) (ball 0 r) by
    exact contDiffOn_infty.mpr (fun n => h n G k f hf)
  intro n
  induction n with
  | zero =>
    intro G _ _ _ k f hf
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    exact (jjI k (hf.of_le (by simp)) hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro G _ _ _ k f hf
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx =>
      (jjI k (hf.of_le (by simp)) hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hDf : Qe ℝ ∞ (fderiv ℝ f) (ball 0 r) :=
      (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mp hf |>.2
    exact (ih (E →L[ℝ] G) (k + 1) (fderiv ℝ f) hDf).congr
      (fun x hx => (jjI k (hf.of_le (by simp)) hx).fderiv)
theorem sYR
    (m k : ℕ) {f : E → G} {r C : ℝ}
    (hf : Qe ℝ ∞ f (ball 0 r)) {x : E} (hx : x ∈ ball 0 r)
    (hC : 0 ≤ C) (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ m f (t • x)‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (cYH k f) x‖ ≤ C / (k + m + 1) := by
  induction m generalizing G k with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      sYN k hC
        (fun t ht => by simpa only [norm_iteratedFDeriv_zero] using hbound t ht)
  | succ m ih =>
    have hDf : Qe ℝ ∞ (fderiv ℝ f) (ball 0 r) :=
      (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mp hf |>.2
    have heq : fderiv ℝ (cYH k f) =ᶠ[𝓝 x]
        cYH (k + 1) (fderiv ℝ f) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (jjI k (hf.of_le (by simp)) hy).fderiv
    rw [← norm_iteratedFDeriv_fderiv,
      (heq.iteratedFDeriv ℝ m).eq_of_nhds]
    have h := ih (k + 1) hDf (fun t ht => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hbound t ht)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using h
end sYP
end PoincareMT.abq
end
end
section
noncomputable section
open Set Metric
open scoped ContDiff NNReal
namespace PoincareMT.atf
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma s0o {f : E → E} {R : ℝ}
    (hf : Qe ℝ ∞ f (ball 0 R))
    (lZ : ∀ x ∈ ball 0 R, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ApproximatesLinearOn f (ContinuousLinearMap.id ℝ E) (ball 0 R) (1 / 2) := by
  rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
  apply (convex_ball (0 : E) R).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro x hx
    exact ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).sub
      (ContinuousLinearMap.id ℝ E).differentiableAt
  · intro x hx
    rw [fderiv_sub
      ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
      (ContinuousLinearMap.id ℝ E).differentiableAt, ContinuousLinearMap.fderiv]
    exact lZ x hx
omit [Nontrivial E] in
lemma kOZ {A : E →L[ℝ] E}
    (hA : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) : A.IsInvertible := by
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    have h := (A - ContinuousLinearMap.id ℝ E).le_opNorm v
    have hmul := mul_le_mul_of_nonneg_right hA (norm_nonneg v)
    simp only [sub_apply, ContinuousLinearMap.id_apply, hv, zero_sub,
      norm_neg] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma nZW {A : E →L[ℝ] E}
    (hA : ‖A - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) (v : E) :
    ‖v‖ / 2 ≤ ‖A v‖ ∧ ‖A v‖ ≤ 3 * ‖v‖ / 2 := by
  have yJ : ‖A v - v‖ ≤ ‖v‖ / 2 := by
    have h := (A - ContinuousLinearMap.id ℝ E).le_opNorm v
    have hmul := mul_le_mul_of_nonneg_right hA (norm_nonneg v)
    simp only [sub_apply, ContinuousLinearMap.id_apply] at h
    linarith
  constructor
  · have h := norm_sub_le (A v - v) (A v)
    have heq : A v - v - A v = -v := by abel
    rw [heq, norm_neg] at h
    linarith
  · have h := norm_add_le (A v - v) v
    rw [sub_add_cancel] at h
    linarith
omit [Nontrivial E] in
lemma s0p
    (F : Qp E E) (hF : Qe ℝ ∞ F F.source)
    (lZ : ∀ x ∈ F.source, ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    {x : E} (hx : x ∈ F.target) (v : E) :
    (2 / 3 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ F.symm x v‖ ∧
      ‖fderiv ℝ F.symm x v‖ ≤ 2 * ‖v‖ := by
  have hy := F.map_target hx
  have hdiff := (hF.contDiffAt (F.open_source.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨A, hA⟩ := kOZ (lZ (F.symm x) hy)
  have hderiv : Qo F (A : E →L[ℝ] E) (F.symm x) := by
    simpa only [hA] using hdiff.hasFDerivAt
  rw [(F.hasFDerivAt_symm hx hderiv).fderiv]
  simp only [ContinuousLinearEquiv.coe_coe]
  have h := nZW
    (show ‖(A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 by
      rw [hA]; exact lZ _ hy) (A.symm v)
  simp only [ContinuousLinearEquiv.coe_coe, A.apply_symm_apply] at h
  constructor <;> linarith [h.1, h.2]
lemma s0q {f : E → E} {R : ℝ} (hR : 0 < R)
    (hf : Qe ℝ ∞ f (ball 0 R)) (hf0 : f 0 = 0)
    (lZ : ∀ x ∈ ball 0 R, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ F : Qp E E,
      (F : E → E) = f ∧ F.source = ball 0 R ∧ ball 0 (R / 4) ⊆ F.target ∧
      Qe ℝ ∞ F.symm F.target ∧ F.symm 0 = 0 := by
  let L := ContinuousLinearEquiv.refl ℝ E
  have akM : ApproximatesLinearOn f (L : E →L[ℝ] E) (ball 0 R) (1 / 2) :=
    s0o hf lZ
  have hc : Subsingleton E ∨ (1 / 2 : ℝ≥0) < ‖(L.symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    norm_num [L]
  let F := akM.toOpenPartialHomeomorph f (ball 0 R) hc isOpen_ball
  have hball : ball 0 (R / 4) ⊆ F.target := by
    have h := akM.closedBall_subset_target hc isOpen_ball
      (by positivity : 0 ≤ R / 2)
      (closedBall_subset_ball (by linarith : R / 2 < R))
    have h' : closedBall (0 : E) (R / 4) ⊆ F.target := by
      convert h using 1
      norm_num [L, hf0]
      congr 1
      ring
    exact ball_subset_closedBall.trans h'
  refine ⟨F, rfl, rfl, hball, ?_, ?_⟩
  · intro y hy
    have hx : F.symm y ∈ ball 0 R := F.map_target hy
    have hdiff := (hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    obtain ⟨A, hA⟩ := kOZ (lZ (F.symm y) hx)
    apply (F.contDiffAt_symm hy (f₀' := A) ?_
      (hf.contDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
    simpa only [F, ApproximatesLinearOn.toOpenPartialHomeomorph_coe, hA] using hdiff.hasFDerivAt
  · have hzero : (0 : E) ∈ F.source := mem_ball_self hR
    simpa only [show F 0 = 0 from hf0] using F.left_inv hzero
end PoincareMT.atf
end
end
section
noncomputable section
open Finset
namespace PoincareMT.atf
theorem s1M {χ D L : ℝ}
    (hχ : 1 < χ) (hD : 1 ≤ D) (hL : 1 ≤ L)
    {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hstep : ∀ k, u (k + 1) ≤ (D * L ^ k) ^ (1 / (2 * χ ^ k)) * u k)
    (k : ℕ) :
    u k ≤ Real.exp ((Real.log D / 2) * (1 - χ⁻¹)⁻¹ +
      (Real.log L / 2) * (χ⁻¹ / (1 - χ⁻¹) ^ 2)) * u 0 := by
  have hχ0 : 0 < χ := lt_trans zero_lt_one hχ
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let r := χ⁻¹
  have hr0 : 0 ≤ r := (inv_pos.mpr hχ0).le
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hχ
  have jkc : ‖r‖ < 1 := by simpa only [Real.norm_of_nonneg hr0] using hr1
  let a : ℕ → ℝ := fun k => (Real.log D + (k : ℝ) * Real.log L) / (2 * χ ^ k)
  let S := (Real.log D / 2) * (1 - r)⁻¹ +
    (Real.log L / 2) * (r / (1 - r) ^ 2)
  have ha (k : ℕ) : 0 ≤ a k := by
    dsimp only [a]
    exact div_nonneg (add_nonneg (Real.log_nonneg hD)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL))) (by positivity)
  have hsum : HasSum a S := by
    convert! ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.log D / 2)).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one jkc).mul_left (Real.log L / 2)) using 1
    ext k
    dsimp only [a, r]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  have hpartial (k : ℕ) : ∑ j ∈ range k, a j ≤ S :=
    sum_le_hasSum (range k) (fun j _ => ha j) hsum
  have xg (j : ℕ) : (D * L ^ j) ^ (1 / (2 * χ ^ j)) = Real.exp (a j) := by
    rw [Real.rpow_def_of_pos (mul_pos hD0 (pow_pos hL0 j)),
      Real.log_mul hD0.ne' (pow_ne_zero j hL0.ne'), Real.log_pow]
    congr 1
    dsimp only [a]
    ring
  have hprefix (j : ℕ) : u j ≤ Real.exp (∑ i ∈ range j, a i) * u 0 := by
    induction j with
    | zero => simp only [range_zero, sum_empty, Real.exp_zero, one_mul, le_refl]
    | succ j ih =>
      calc
        u (j + 1) ≤ Real.exp (a j) * u j := by simpa only [xg] using hstep j
        _ ≤ Real.exp (a j) * (Real.exp (∑ i ∈ range j, a i) * u 0) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (∑ i ∈ range (j + 1), a i) * u 0 := by
          rw [sum_range_succ, Real.exp_add]
          ring
  exact (hprefix k).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hpartial k)) (hu 0))
theorem s1N {χ D L : ℝ}
    (hχ : 1 < χ) (hD : 1 ≤ D) (hL : 1 ≤ L)
    {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hstep : ∀ k, u (k + 1) ≤ (D * L ^ k) ^ (1 / (2 * χ ^ k)) * u k)
    (k : ℕ) :
    u k ≤ (D ^ (χ / (2 * (χ - 1))) * L ^ (χ / (2 * (χ - 1) ^ 2))) * u 0 := by
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hχ1 : χ - 1 ≠ 0 := (sub_pos.mpr hχ).ne'
  have hexp : Real.exp ((Real.log D / 2) * (1 - χ⁻¹)⁻¹ +
      (Real.log L / 2) * (χ⁻¹ / (1 - χ⁻¹) ^ 2)) =
      D ^ (χ / (2 * (χ - 1))) * L ^ (χ / (2 * (χ - 1) ^ 2)) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hD),
      Real.rpow_def_of_pos (zero_lt_one.trans_le hL), ← Real.exp_add]
    congr 1
    field_simp [hχ0.ne', hχ1]
  simpa only [hexp] using s1M hχ hD hL hu hstep k
theorem s1O {χ D L : ℝ}
    (hχ : 1 < χ) (hD : 1 ≤ D) (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ u : ℕ → ℝ, (∀ k, 0 ≤ u k) →
        (∀ k, u (k + 1) ≤ ((D / r) * L ^ k) ^ (1 / (2 * χ ^ k)) * u k) →
        ∀ k, u k ≤ C * r ^ (-(χ / (2 * (χ - 1)))) * u 0 := by
  let α := χ / (2 * (χ - 1))
  let β := χ / (2 * (χ - 1) ^ 2)
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hχm : 0 < χ - 1 := sub_pos.mpr hχ
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hC : 1 ≤ D ^ α * L ^ β :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hD hα) (Real.one_le_rpow hL hβ)
  refine ⟨D ^ α * L ^ β, hC, ?_⟩
  intro r hr hr1 u hu hstep k
  have hDr : 1 ≤ D / r := (le_div_iff₀ hr).mpr (by simpa using hr1.trans hD)
  have h := s1N hχ hDr hL hu hstep k
  change u k ≤ ((D / r) ^ α * L ^ β) * u 0 at h
  change u k ≤ (D ^ α * L ^ β) * r ^ (-α) * u 0
  rw [Real.div_rpow (zero_lt_one.trans_le hD).le hr.le] at h
  simpa only [Real.rpow_neg hr.le, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
end PoincareMT.atf
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.atf
private theorem s2f (n : ℕ) {A ρ χ : ℝ}
    (hA : 0 < A) (hρ : 0 < ρ) (hχ : 1 < χ) :
    Tendsto (fun k : ℕ => ((ρ / (2 : ℝ) ^ k) ^ n * A) ^
      (1 / (2 * χ ^ k))) atTop (𝓝 (1 : ℝ)) := by
  have hconstant : Tendsto (fun k : ℕ => (1 : ℝ) / χ ^ k) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 hχ
  have aj7 : Tendsto (fun k : ℕ => (k : ℝ) / χ ^ k) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hχ
  have hlog : Tendsto (fun k : ℕ =>
      ((n : ℝ) * Real.log ρ + Real.log A) / 2 * (1 / χ ^ k) -
        ((n : ℝ) * Real.log 2) / 2 * ((k : ℝ) / χ ^ k)) atTop (𝓝 0) := by
    simpa using (hconstant.const_mul (((n : ℝ) * Real.log ρ + Real.log A) / 2)).sub
      (aj7.const_mul (((n : ℝ) * Real.log 2) / 2))
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  simp only [Real.exp_zero] at hexp
  apply hexp.congr'
  filter_upwards [] with k
  rw [Real.rpow_def_of_pos (mul_pos (pow_pos (div_pos hρ (by positivity)) n) hA),
    Real.log_mul (pow_ne_zero n (div_ne_zero hρ.ne' (by positivity))) hA.ne',
    Real.log_pow, Real.log_div hρ.ne' (by positivity), Real.log_pow]
  dsimp only [Function.comp_def]
  congr 1
  ring
theorem s2g {n : ℕ}
    (z : Qk ℝ (Fin n)) {ρ χ : ℝ} (hρ : 0 < ρ) (hχ : 1 < χ) :
    Tendsto (fun k : ℕ =>
      (volume (Metric.ball z (ρ / (2 : ℝ) ^ k))).toReal ^
        (1 / (2 * χ ^ k))) atTop (𝓝 (1 : ℝ)) := by
  let A := (volume (Metric.ball (0 : Qk ℝ (Fin n)) 1)).toReal
  have hA : 0 < A := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hvol (k : ℕ) :
      (volume (Metric.ball z (ρ / (2 : ℝ) ^ k))).toReal =
        (ρ / (2 : ℝ) ^ k) ^ n * A := by
    rw [Measure.addHaar_ball_of_pos volume z (div_pos hρ (by positivity)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [finrank_euclideanSpace_fin, A]
  simpa only [hvol] using s2f n hA hρ hχ
theorem s18 {n : ℕ}
    {f : Qk ℝ (Fin n) → ℝ} {z : Qk ℝ (Fin n)}
    (hf : Qr f z) {ρ χ B : ℝ} (hρ : 0 < ρ) (hχ : 1 < χ)
    (hfinite : ∀ k : ℕ,
      eLpNorm f (ENNReal.ofReal (2 * χ ^ k))
        (volume.restrict (Metric.ball z (ρ / (2 : ℝ) ^ k))) ≠ ⊤)
    (hbound : ∀ k : ℕ,
      (eLpNorm f (ENNReal.ofReal (2 * χ ^ k))
        (volume.restrict (Metric.ball z (ρ / (2 : ℝ) ^ k)))).toReal ≤ B) :
    |f z| ≤ B := by
  have hB : 0 ≤ B := ENNReal.toReal_nonneg.trans (hbound 0)
  by_contra hnot
  obtain ⟨c, hBc, hcf⟩ := exists_between (lt_of_not_ge hnot)
  have hc : 0 < c := hB.trans_lt hBc
  have iJ : ∀ᶠ x in 𝓝 z, c < |f x| :=
    continuousAt_const.eventually_lt hf.abs hcf
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp iJ
  have aao : Tendsto (fun k : ℕ => ρ / (2 : ℝ) ^ k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have ae3 : ∀ᶠ k : ℕ in atTop,
      c * (volume (Metric.ball z (ρ / (2 : ℝ) ^ k))).toReal ^
        (1 / (2 * χ ^ k)) ≤ B := by
    filter_upwards [aao.eventually_lt_const hr] with k hk
    have hp : 0 < 2 * χ ^ k := mul_pos (by norm_num) (pow_pos (zero_lt_one.trans hχ) _)
    have hmono : eLpNorm (fun _ : Qk ℝ (Fin n) => c)
        (ENNReal.ofReal (2 * χ ^ k))
        (volume.restrict (Metric.ball z (ρ / (2 : ℝ) ^ k))) ≤
      eLpNorm f (ENNReal.ofReal (2 * χ ^ k))
        (volume.restrict (Metric.ball z (ρ / (2 : ℝ) ^ k))) := by
      apply eLpNorm_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_eq_abs, abs_of_pos hc, Real.norm_eq_abs]
      exact (hball (y := x) ((Metric.mem_ball.mp hx).trans hk)).le
    have hreal := (ENNReal.toReal_mono (hfinite k) hmono).trans (hbound k)
    rw [eLpNorm_const' c (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
      ENNReal.toReal_ofReal hp.le, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      Real.norm_eq_abs, abs_of_pos hc] at hreal
    exact hreal
  have abE := (s2g z hρ hχ).const_mul c
  have hle : c ≤ B := by
    simpa only [mul_one] using le_of_tendsto abE ae3
  exact (not_le_of_gt hBc) hle
end PoincareMT.atf
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace Poincare.acI.Interior.Kernel
variable {E : Type*} [Qa E]
theorem s26 {F : ℝ → E} {t A : ℝ}
    (ht : 0 < t) (hF : AEStronglyMeasurable F (volume.restrict (Ioo 0 t)))
    (hbound : ∀ τ ∈ Ioo 0 t, ‖F τ‖ ≤ A * τ ^ (-(3 / 4 : ℝ))) :
    Qw F volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr
  have arJ : Qw (fun τ : ℝ => A * τ ^ (-(3 / 4 : ℝ))) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(3 / 4 : ℝ))).const_mul A
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp arJ).mono' hF
    ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => hbound τ hτ)
private theorem kPz [Qc ℝ E]
    {F : ℝ → E} {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : Qw F volume a b)
    (hq : Qw q volume a b)
    (hbound : ∀ τ ∈ Ioo a b, ‖F τ‖ ≤ q τ) :
    ‖∫ τ in a..b, F τ‖ ≤ ∫ τ in a..b, q τ :=
  (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo hab hF.norm hq hbound)
private theorem s27 {t : ℝ} :
    (∫ τ : ℝ in 0..t, τ ^ (-(3 / 4 : ℝ))) = 4 * t ^ (1 / 4 : ℝ) := by
  rw [integral_rpow (Or.inl (by norm_num : -1 < -(3 / 4 : ℝ)))]
  norm_num
  ring
private theorem n0Y {d : ℝ} (hd : 0 < d) :
    (d ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, Real.sqrt_eq_rpow]
  norm_num
private theorem s28 {d : ℝ} (hd : 0 < d) :
    d * (d ^ 2) ^ (-(1 / 4 : ℝ)) = Real.sqrt d := by
  have hpow : (d ^ 2) ^ (-(1 / 4 : ℝ)) = d ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    norm_num
  calc
    _ = d ^ (1 : ℝ) * d ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one, hpow]
    _ = d ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add hd _ _).symm
    _ = Real.sqrt d := by norm_num [Real.sqrt_eq_rpow]
theorem s22 [Qc ℝ E] [Ja E]
    {F : ℝ → E} {t d A B : ℝ}
    (ht : 0 < t) (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : AEStronglyMeasurable F (volume.restrict (Ioo 0 t)))
    (tO : ∀ τ ∈ Ioo 0 t, ‖F τ‖ ≤ A * τ ^ (-(3 / 4 : ℝ)))
    (atN : ∀ τ ∈ Ioo 0 t, ‖F τ‖ ≤ B * d * τ ^ (-(5 / 4 : ℝ))) :
    Qw F volume 0 t ∧
      ‖∫ τ in 0..t, F τ‖ ≤ 4 * (A + B) * Real.sqrt d := by
  have hFi := s26 ht hF tO
  refine ⟨hFi, ?_⟩
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have n0Z (s : ℝ) :
      Qw (fun τ : ℝ => A * τ ^ (-(3 / 4 : ℝ))) volume 0 s :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(3 / 4 : ℝ))).const_mul A
  have n00 (s : ℝ) :
      (∫ τ in 0..s, A * τ ^ (-(3 / 4 : ℝ))) = 4 * A * s ^ (1 / 4 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, s27]
    ring
  by_cases htd : t ≤ d ^ 2
  · calc
      _ ≤ ∫ τ in 0..t, A * τ ^ (-(3 / 4 : ℝ)) :=
        kPz ht.le hFi (n0Z t) tO
      _ = 4 * A * t ^ (1 / 4 : ℝ) := n00 t
      _ ≤ 4 * A * (d ^ 2) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htd (by norm_num)) (by positivity)
      _ = 4 * A * Real.sqrt d := by rw [n0Y hd]
      _ ≤ 4 * (A + B) * Real.sqrt d := by gcongr; exact le_add_of_nonneg_right hB
  · have hdt : d ^ 2 < t := lt_of_not_ge htd
    have fFo : Qw F volume 0 (d ^ 2) := by
      apply hFi.mono_set
      rw [uIcc_of_le hd2.le, uIcc_of_le ht.le]
      exact Icc_subset_Icc le_rfl hdt.le
    have n01 : Qw F volume (d ^ 2) t := by
      apply hFi.mono_set
      rw [uIcc_of_le hdt.le, uIcc_of_le ht.le]
      exact Icc_subset_Icc hd2.le le_rfl
    have s29 :
        Qw (fun τ : ℝ => B * d * τ ^ (-(5 / 4 : ℝ))) volume (d ^ 2) t := by
      apply IntervalIntegrable.const_mul
      apply intervalIntegral.intervalIntegrable_rpow
      right
      rw [uIcc_of_le hdt.le]
      exact fun h => (not_le_of_gt hd2) h.1
    have hhead : ‖∫ τ in 0..d ^ 2, F τ‖ ≤ 4 * A * Real.sqrt d := by
      calc
        _ ≤ ∫ τ in 0..d ^ 2, A * τ ^ (-(3 / 4 : ℝ)) :=
          kPz hd2.le fFo (n0Z (d ^ 2))
            (fun τ hτ => tO τ ⟨hτ.1, hτ.2.trans hdt⟩)
        _ = _ := by rw [n00, n0Y hd]
    have htail : ‖∫ τ in d ^ 2..t, F τ‖ ≤ 4 * B * Real.sqrt d := by
      calc
        _ ≤ ∫ τ in d ^ 2..t, B * d * τ ^ (-(5 / 4 : ℝ)) :=
          kPz hdt.le n01 s29
            (fun τ hτ => atN τ ⟨hd2.trans hτ.1, hτ.2⟩)
        _ = 4 * B * d * ((d ^ 2) ^ (-(1 / 4 : ℝ)) - t ^ (-(1 / 4 : ℝ))) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inr ⟨by norm_num, ?_⟩)]
          · norm_num
            ring
          · rw [uIcc_of_le hdt.le]
            exact fun h => (not_le_of_gt hd2) h.1
        _ ≤ 4 * B * d * (d ^ 2) ^ (-(1 / 4 : ℝ)) := by
          gcongr
          exact sub_le_self _ (Real.rpow_nonneg ht.le _)
        _ = 4 * B * Real.sqrt d := by
          rw [mul_assoc (4 * B), s28 hd]
    rw [← intervalIntegral.integral_add_adjacent_intervals fFo n01]
    exact (norm_add_le _ _).trans ((add_le_add hhead htail).trans_eq (by ring))
end Poincare.acI.Interior.Kernel
end
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {ι E F G : Type*}
  [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
  [Qa G] [Qc ℝ G]
def aOZ (n : ℕ) (s : Set E) (f : ι → E → F) : Prop :=
  ∀ m : ℕ, m ≤ n → ∃ C : ℝ, ∀ i x, x ∈ s →
    ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C
theorem aOZ.b4F {m n : ℕ} {s : Set E} {f : ι → E → F}
    (hmn : m ≤ n) (h : aOZ n s f) : aOZ m s f := by
  intro j hj
  exact h j (hj.trans hmn)
theorem aOZ.bound_nonneg {n : ℕ} {s : Set E} {f : ι → E → F}
    (h : aOZ n s f)
    {m : ℕ} (hm : m ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, x ∈ s →
      ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h m hm
  refine ⟨max C 0, le_max_right _ _, fun i x hx => (hC i x hx).trans (le_max_left _ _)⟩
private theorem aOZ.bp8 {n : ℕ} {s : Set E} {f : ι → E → F}
    (h : aOZ n s f) {m : ℕ} (hm : m ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, j ≤ m → ∀ i x, x ∈ s →
      ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C := by
  classical
  choose c hc using fun j : Finset.range (m + 1) => h j.1
    (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.1 j.2)) hm)
  let C : ℝ := ∑ j : Finset.range (m + 1), max (c j) 0
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => le_max_right _ _)
  refine ⟨C, hC, fun j hj i x hx => ?_⟩
  have hj' : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hs : max (c ⟨j, hj'⟩) 0 ≤ C :=
    Finset.single_le_sum (fun k _ => le_max_right _ _) (Finset.mem_univ _)
  exact (hc ⟨j, hj'⟩ i x hx).trans ((le_max_left _ _).trans hs)
private lemma nZi {A D : ℝ} (hD : D = max A 1)
    {m : ℕ} (hm : 1 ≤ m) : A ≤ D ^ m := by
  have hAD : A ≤ D := by rw [hD]; exact le_max_left _ _
  have hD1 : 1 ≤ D := by rw [hD]; exact le_max_right _ _
  exact hAD.trans (le_self_pow₀ hD1 (Nat.ne_of_gt hm))
theorem aOZ.comp {n : ℕ} {U : Set E} {V : Set F} {f : ι → E → F}
    {g : ι → F → G} (hU : IsOpen U) (hV : IsOpen V)
    (hf : aOZ n U f) (hg : aOZ n V g)
    (hcf : ∀ i, Qe ℝ (n : ℕ∞) (f i) U)
    (hcg : ∀ i, Qe ℝ (n : ℕ∞) (g i) V)
    (hmap : ∀ i, MapsTo (f i) U V) :
    aOZ n U (fun i => g i ∘ f i) := by
  intro m hm
  obtain ⟨Af, hAf, hAf'⟩ := aOZ.bp8 hf hm
  obtain ⟨Ag, hAg, kOF⟩ := aOZ.bp8 hg hm
  let D : ℝ := max Af 1
  refine ⟨Nat.factorial m * Ag * D ^ m, fun i x hx => ?_⟩
  have H := norm_iteratedFDerivWithin_comp_le (hcg i) (hcf i)
    (by exact_mod_cast hm) hV.uniqueDiffOn hU.uniqueDiffOn (hmap i) hx
    (C := Ag) (D := D) ?_ ?_
  · simpa only [iteratedFDerivWithin_of_isOpen m hU hx] using H
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j hV (hmap i hx)]
    exact kOF j hj i (f i x) (hmap i hx)
  · intro j hj₁ hj
    rw [iteratedFDerivWithin_of_isOpen j hU hx]
    exact (hAf' j hj i x hx).trans (nZi rfl hj₁)
theorem aOZ.sZF {n : ℕ} {U : Set E} {V K : Set F}
    {f : ι → E → F} {g : F → G} (hU : IsOpen U) (hV : IsOpen V)
    (hf : aOZ n U f)
    (hg : aOZ n K (fun _ : Unit => g))
    (hcf : ∀ i, Qe ℝ (n : ℕ∞) (f i) U)
    (hcg : Qe ℝ (n : ℕ∞) g V)
    (hK : ∀ i, MapsTo (f i) U K) (hKV : K ⊆ V) :
    aOZ n U (fun i => g ∘ f i) := by
  intro m hm
  obtain ⟨Af, hAf, hAf'⟩ := aOZ.bp8 hf hm
  obtain ⟨Ag, hAg, kOF⟩ := aOZ.bp8 hg hm
  let D : ℝ := max Af 1
  refine ⟨Nat.factorial m * Ag * D ^ m, fun i x hx => ?_⟩
  have H := norm_iteratedFDerivWithin_comp_le hcg (hcf i)
    (by exact_mod_cast hm) hV.uniqueDiffOn hU.uniqueDiffOn
    (fun y hy => hKV (hK i hy)) hx (C := Ag) (D := D) ?_ ?_
  · simpa only [iteratedFDerivWithin_of_isOpen m hU hx] using H
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j hV (hKV (hK i hx))]
    exact kOF j hj () (f i x) (hK i hx)
  · intro j hj₁ hj
    rw [iteratedFDerivWithin_of_isOpen j hU hx]
    exact (hAf' j hj i x hx).trans (nZi rfl hj₁)
theorem cyN {n : ℕ} {f : E → F}
    {g : F → G} {x : E} {C D : ℝ}
    (hg : Qs ℝ n g (f x)) (hf : Qs ℝ n f x)
    (hC : ∀ j, j ≤ n → ‖iteratedFDeriv ℝ j g (f x)‖ ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ D ^ j) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ Nat.factorial n * C * D ^ n := by
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨V, hVt, hV, hfxV⟩ := mem_nhds_iff.mp ht
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  have hsV : s ∩ f ⁻¹' V ∈ 𝓝 x :=
    inter_mem hs (hf.continuousAt.preimage_mem_nhds (hV.mem_nhds hfxV))
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.mp hsV
  have hUV : MapsTo f U V := fun y hy => (hUs hy).2
  have H := norm_iteratedFDerivWithin_comp_le (hgt.mono hVt)
    (hfs.mono (hUs.trans inter_subset_left)) (le_refl (n : ℕ∞ω))
    hV.uniqueDiffOn hU.uniqueDiffOn hUV hxU (C := C) (D := D) ?_ ?_
  · rwa [iteratedFDerivWithin_of_isOpen n hU hxU] at H
  · intro j hj
    rw [iteratedFDerivWithin_of_isOpen j hV hfxV]
    exact hC j hj
  · intro j hj₁ hj
    rw [iteratedFDerivWithin_of_isOpen j hU hxU]
    exact hD j hj₁ hj
theorem aOZ.congr_of_eventuallyEq {n : ℕ} {s : Set E}
    {f g : ι → E → F} (hs : IsOpen s) (hfg : ∀ i x, x ∈ s → f i x = g i x) :
    aOZ n s f ↔ aOZ n s g := by
  constructor <;> intro h m hm <;> obtain ⟨C, hC⟩ := h m hm <;> refine ⟨C, fun i x hx => ?_⟩
  · have heq : f i =ᶠ[𝓝 x] g i := Filter.Eventually.mono (hs.mem_nhds hx) (fun y hy => hfg i y hy)
    rw [← (heq.iteratedFDeriv ℝ m).self_of_nhds]
    exact hC i x hx
  · have heq : g i =ᶠ[𝓝 x] f i := Filter.Eventually.mono (hs.mem_nhds hx) (fun y hy => (hfg i y hy).symm)
    rw [← (heq.iteratedFDeriv ℝ m).self_of_nhds]
    exact hC i x hx
theorem aOZ.c71 {n : ℕ} {s : Set E} {f : ι → E → F}
    (h0 : ∃ C : ℝ, ∀ i x, x ∈ s → ‖f i x‖ ≤ C)
    (h : aOZ n s (fun i => fderiv ℝ (f i))) :
    aOZ (n + 1) s f := by
  intro m hm
  rcases m with _ | m
  · obtain ⟨C, hC⟩ := h0
    exact ⟨C, fun i x hx => by rw [norm_iteratedFDeriv_zero]; exact hC i x hx⟩
  · obtain ⟨C, hC⟩ := h m (Nat.le_of_succ_le_succ hm)
    refine ⟨C, fun i x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    exact hC i x hx
theorem aOZ.fderiv {n : ℕ} {s : Set E} {f : ι → E → F}
    (h : aOZ (n + 1) s f) :
    aOZ n s (fun i => fderiv ℝ (f i)) := by
  intro m hm
  obtain ⟨C, hC⟩ := h (m + 1) (Nat.add_le_add_right hm 1)
  refine ⟨C, fun i x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hC i x hx
end PoincareMT.aF4
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {E F G : Type*} [Qa E]
  [Qa F] [Qa G]
variable [Qc ℝ E] [Qc ℝ F]
theorem jjp
    {U : Set E} {V : Set F} (hV : IsOpen V)
    {a6s : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {A : E → E →L[ℝ] E →L[ℝ] ℝ}
    {apT : ℕ → F → F →L[ℝ] F →L[ℝ] ℝ}
    {B : F → F →L[ℝ] F →L[ℝ] ℝ}
    {fseq : ℕ → E → F} {f : E → F}
    (hA : ∀ x ∈ U, ∀ v w,
      Tendsto (fun k => a6s k x v w) atTop (𝓝 (A x v w)))
    (hB : TendstoLocallyUniformlyOn apT B atTop V)
    (bka : Qd B V) (hfV : MapsTo f U V)
    (hf : ∀ x ∈ U, Tendsto (fun k => fseq k x) atTop (𝓝 (f x)))
    (hD : ∀ x ∈ U, ∀ v, Tendsto (fun k => fderiv ℝ (fseq k) x v) atTop
      (𝓝 (fderiv ℝ f x v)))
    (d7 : ∀ x ∈ U, ∀ᶠ k in atTop, ∀ v w,
      apT k (fseq k x) (fderiv ℝ (fseq k) x v) (fderiv ℝ (fseq k) x w) =
        a6s k x v w) :
    ∀ x ∈ U, ∀ v w,
      B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = A x v w := by
  intro x hx v w
  have hcoeff := hB.tendsto_comp (bka (f x) (hfV hx)) (hfV hx)
    (tendsto_nhdsWithin_iff.mpr
      ⟨hf x hx, (hf x hx).eventually (hV.mem_nhds (hfV hx))⟩)
  have hv := hD x hx v
  have hw := hD x hx w
  have fO := isBoundedBilinearMap_apply.continuous.tendsto
    (B (f x), fderiv ℝ f x v) |>.comp (hcoeff.prodMk_nhds hv)
  have hvalue := isBoundedBilinearMap_apply.continuous.tendsto
    (B (f x) (fderiv ℝ f x v), fderiv ℝ f x w) |>.comp (fO.prodMk_nhds hw)
  exact tendsto_nhds_unique hvalue
    ((hA x hx v w).congr' ((d7 x hx).mono fun k hk => (hk v w).symm))
theorem ckD [Ji E]
    {U : Set E} (hU : IsOpen U) {fseq : ℕ → E → F} {f : E → F}
    (nQ : ∀ K, Qh K → K ⊆ U →
      Qv (fun k => iteratedFDeriv ℝ 0 (fseq k))
        (iteratedFDeriv ℝ 0 f) atTop K) :
    TendstoLocallyUniformlyOn fseq f atTop U := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K hKU hK
  simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
    (ContinuousMultilinearMap.uniformContinuous_eval_const (0 : Fin 0 → E)).comp_tendstoUniformlyOn
      (nQ K hK hKU)
theorem sXs [Ji E] [Ji F]
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {a6s : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {A : E → E →L[ℝ] E →L[ℝ] ℝ}
    {apT : ℕ → F → F →L[ℝ] F →L[ℝ] ℝ}
    {B : F → F →L[ℝ] F →L[ℝ] ℝ}
    {fseq : ℕ → E → F} {f : E → F}
    (hA : ∀ (m : ℕ) K, Qh K → K ⊆ U →
      Qv (fun k => iteratedFDeriv ℝ m (a6s k))
        (iteratedFDeriv ℝ m A) atTop K)
    (hB : ∀ (m : ℕ) K, Qh K → K ⊆ V →
      Qv (fun k => iteratedFDeriv ℝ m (apT k))
        (iteratedFDeriv ℝ m B) atTop K)
    (hf : ∀ (m : ℕ) K, Qh K → K ⊆ U →
      Qv (fun k => iteratedFDeriv ℝ m (fseq k))
        (iteratedFDeriv ℝ m f) atTop K)
    (bka : Qd B V) (hfV : MapsTo f U V)
    (d7 : ∀ x ∈ U, ∀ᶠ k in atTop, ∀ v w,
      apT k (fseq k x) (fderiv ℝ (fseq k) x v) (fderiv ℝ (fseq k) x w) =
        a6s k x v w) :
    ∀ x ∈ U, ∀ v w,
      B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = A x v w := by
  apply jjp hV ?_
    (ckD hV (hB 0)) bka hfV
    (fun x hx => (ckD hU (hf 0)).tendsto_at hx)
    ?_ d7
  · intro x hx v w
    exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.tendsto _).comp
        ((ckD hU (hA 0)).tendsto_at hx))
  · intro x hx v
    have hpoint := (hf 1 {x} isCompact_singleton (singleton_subset_iff.mpr hx)).tendsto_at
      (mem_singleton x)
    have hev := ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (F := F) (fun _ : Fin 1 => v)
    simpa only [Function.comp_def, iteratedFDeriv_one_apply] using
      (hev.continuous.tendsto _).comp hpoint
end PoincareMT.aF4
end
section
open scoped ENNReal
namespace Poincare.b9C
variable {X : Type*} [PseudoEMetricSpace X]
theorem n9r
    {a b c x y : X} {A B s t : ℝ}
    (hs : 0 ≤ s) (hsA : s ≤ A) (ht : 0 ≤ t) (htB : t ≤ B)
    (hab : edist a b = ENNReal.ofReal (A + B))
    (hax : edist a x ≤ ENNReal.ofReal (A - s))
    (hxc : edist x c ≤ ENNReal.ofReal s)
    (hcy : edist c y ≤ ENNReal.ofReal t)
    (hyb : edist y b ≤ ENNReal.ofReal (B - t)) :
    edist x y = ENNReal.ofReal (s + t) := by
  apply le_antisymm
  · calc
      edist x y ≤ edist x c + edist c y := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal s + ENNReal.ofReal t := add_le_add hxc hcy
      _ = ENNReal.ofReal (s + t) := (ENNReal.ofReal_add hs ht).symm
  · have h := (edist_triangle a x b).trans
      (add_le_add hax ((edist_triangle x y b).trans (add_le_add_right hyb _)))
    rw [hab] at h
    have heq : ENNReal.ofReal (A + B) =
        ENNReal.ofReal (A - s) +
          (ENNReal.ofReal (s + t) + ENNReal.ofReal (B - t)) := by
      rw [← ENNReal.ofReal_add (add_nonneg hs ht) (sub_nonneg.mpr htB),
        ← ENNReal.ofReal_add (sub_nonneg.mpr hsA)
          (by linarith : 0 ≤ s + t + (B - t))]
      congr 1
      ring
    rw [heq] at h
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
      (ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top h)
end Poincare.b9C
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ENNReal NNReal
namespace PoincareMT
variable {X : Type*} [EMetricSpace X]
theorem n9C
    {γ : ℝ → X} {p q : X} {D : ℝ} (hD : 0 ≤ D)
    (h0 : γ 0 = p) (hpq : edist p q = ENNReal.ofReal D)
    (j4 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edist (γ s) (γ t) ≤ ENNReal.ofReal (|s - t| * D))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (awd : edist (γ t) q = ENNReal.ofReal ((1 - t) * D)) :
    ∀ s ∈ Icc (0 : ℝ) t,
      edist p (γ s) = ENNReal.ofReal (s * D) ∧
      edist (γ s) q = ENNReal.ofReal ((1 - s) * D) := by
  intro s hs
  have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  have hleft : edist p (γ s) ≤ ENNReal.ofReal (s * D) := by
    simpa only [h0, zero_sub, abs_neg, abs_of_nonneg hs.1] using
      j4 0 (by simp) s hs1
  have hright : edist (γ s) q ≤ ENNReal.ofReal ((1 - s) * D) := by
    calc
      edist (γ s) q ≤ edist (γ s) (γ t) + edist (γ t) q := edist_triangle _ _ _
      _ ≤ ENNReal.ofReal ((t - s) * D) + ENNReal.ofReal ((1 - t) * D) := by
        apply add_le_add
        · simpa only [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] using
            j4 s hs1 t ht
        · exact awd.le
      _ = ENNReal.ofReal ((1 - s) * D) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hs.2) hD)
          (mul_nonneg (sub_nonneg.mpr ht.2) hD)]
        congr 1
        ring
  have hsum : ENNReal.ofReal (s * D) + ENNReal.ofReal ((1 - s) * D) ≤
      edist p (γ s) + edist (γ s) q := by
    rw [← ENNReal.ofReal_add (mul_nonneg hs.1 hD)
      (mul_nonneg (sub_nonneg.mpr hs1.2) hD)]
    rw [show s * D + (1 - s) * D = D by ring, ← hpq]
    exact edist_triangle _ _ _
  constructor
  · apply le_antisymm hleft
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (hsum.trans (add_le_add le_rfl hright))
  · apply le_antisymm hright
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
      (hsum.trans (add_le_add hleft le_rfl))
theorem tpk
    {γ : ℝ → X} {p q : X} {D : ℝ} (hD : 0 ≤ D)
    (h0 : γ 0 = p) (hpq : edist p q = ENNReal.ofReal D)
    (j4 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edist (γ s) (γ t) ≤ ENNReal.ofReal (|s - t| * D))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc (0 : ℝ) 1)
    (oC : edist (γ t₀) q = ENNReal.ofReal ((1 - t₀) * D))
    (hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) t,
        edist p (γ s) = ENNReal.ofReal (s * D) ∧
        edist (γ s) q = ENNReal.ofReal ((1 - s) * D)) →
      ∃ u ∈ Ioc t 1, edist (γ u) q = ENNReal.ofReal ((1 - u) * D)) :
    γ 1 = q ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      edist (γ s) (γ t) = ENNReal.ofReal (|s - t| * D) := by
  have hcont : Qd γ (Icc (0 : ℝ) 1) := by
    apply LipschitzOnWith.continuousOn (K := ⟨D, hD⟩)
    intro s hs t ht
    have h := j4 s hs t ht
    rw [ENNReal.ofReal_mul (abs_nonneg _)] at h
    rw [← ENNReal.ofReal_coe_nnreal]
    change edist (γ s) (γ t) ≤ ENNReal.ofReal D * edist s t
    rw [edist_dist, Real.dist_eq, mul_comm]
    exact h
  let S : Set ℝ := {t | edist (γ t) q = ENNReal.ofReal ((1 - t) * D)}
  have hsub : Icc t₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht₀.1.le
  have hclosed : IsClosed (S ∩ Icc t₀ 1) := by
    have h := isClosed_Icc.isClosed_eq
      (show ContinuousOn (fun t => edist (γ t) q) (Icc t₀ 1) from
        fun t ht => ((hcont.mono hsub) t ht).tendsto.edist tendsto_const_nhds)
      (show ContinuousOn (fun t : ℝ => ENNReal.ofReal ((1 - t) * D)) (Icc t₀ 1) by
        exact (ENNReal.continuous_ofReal.comp
          ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn)
    convert h using 1
    ext x
    simp only [S, mem_inter_iff, mem_ofPred_eq, and_comm]
  have hlast : (1 : ℝ) ∈ S := hclosed.mem_of_ge_of_forall_exists_gt oC ht₀.2
    (fun t ht => by
      obtain ⟨u, hu, tpz⟩ := hstep t ⟨ht₀.1.trans_le ht.2.1, ht.2.2⟩
        (n9C hD h0 hpq j4
          ⟨ht₀.1.le.trans ht.2.1, ht.2.2.le⟩ ht.1)
      exact ⟨u, tpz, hu⟩)
  have h1 : γ 1 = q := by
    apply edist_eq_zero.mp
    simpa only [S, mem_ofPred_eq, sub_self, zero_mul, ENNReal.ofReal_zero] using hlast
  have hprefix := n9C hD h0 hpq j4
    (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1) hlast
  have yI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      edist (γ s) (γ t) = ENNReal.ofReal (|s - t| * D) := by
    intro s hs t ht hst
    apply le_antisymm (j4 s hs t ht)
    rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    apply (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (s * D))
      ENNReal.ofReal_ne_top).mp
    apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal ((1 - t) * D))
      ENNReal.ofReal_ne_top).mp
    have aed : (ENNReal.ofReal (s * D) + ENNReal.ofReal ((t - s) * D)) +
        ENNReal.ofReal ((1 - t) * D) = ENNReal.ofReal D := by
      rw [← ENNReal.ofReal_add (mul_nonneg hs.1 hD)
        (mul_nonneg (sub_nonneg.mpr hst) hD),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hs.1 hD)
          (mul_nonneg (sub_nonneg.mpr hst) hD))
          (mul_nonneg (sub_nonneg.mpr ht.2) hD)]
      congr 1
      ring
    rw [aed, ← hpq, ← (hprefix s hs).1, ← (hprefix t ht).2]
    exact (edist_triangle p (γ s) q).trans
      ((add_le_add le_rfl (edist_triangle (γ s) (γ t) q)).trans_eq (add_assoc _ _ _).symm)
  refine ⟨h1, fun s hs t ht => ?_⟩
  rcases le_total s t with hst | hts
  · exact yI s hs t ht hst
  · simpa only [edist_comm, abs_sub_comm] using yI t ht s hs hts
end PoincareMT
end
section
namespace PoincareMT.RiemannianMetric
theorem kTQ {H eta : ℝ} (hH : 0 ≤ H) (jh : 0 < eta) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 4 ∧
      Real.sqrt (1 + t) / Real.sqrt (1 - t) ≤ 1 + eta ∧
      (((H + t) * (1 + t) + (1 + t) * t) + Real.sqrt (1 + t) * t) /
        (1 - t) ≤ H + eta := by
  let t := min (1 / 4) (eta / (4 * H + 10))
  have hden : 0 < 4 * H + 10 := by linarith
  have ht : 0 < t := lt_min (by norm_num) (div_pos jh hden)
  have eKu : t ≤ 1 / 4 := min_le_left _ _
  have jg : (4 * H + 10) * t ≤ eta := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1 / 4) (eta / (4 * H + 10)))
    simpa only [t, mul_comm] using h
  have hb : 0 < 1 - t := by linarith
  have hA : 0 ≤ 1 + t := by linarith
  have tpL : Real.sqrt (1 + t) ≤ 1 + t := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hA, by nlinarith [sq_nonneg t]⟩
  have tpM : 1 - t ≤ Real.sqrt (1 - t) := by
    nlinarith [Real.sq_sqrt hb.le, Real.sqrt_nonneg (1 - t)]
  have hHt : 0 ≤ H * t := mul_nonneg hH ht.le
  have aeZI := mul_nonneg jh.le (sub_nonneg.mpr eKu)
  have htt := mul_nonneg ht.le (sub_nonneg.mpr eKu)
  refine ⟨t, ht, eKu, ?_, ?_⟩
  · apply (div_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr
    have h := mul_le_mul_of_nonneg_left tpM (by linarith : 0 ≤ 1 + eta)
    nlinarith
  · apply (div_le_iff₀ hb).mpr
    have aeZJ := mul_le_mul_of_nonneg_right tpL ht.le
    nlinarith
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory Filter
namespace Poincare.Analysis.bkf
theorem thD {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ) ^ 2 + c * ((n : ℝ) + 1))) := by
  apply (Real.summable_exp_neg_nat.mul_left (Real.exp c)).of_norm_bounded_eventually_nat
  obtain ⟨N, hN⟩ := exists_nat_ge ((c + 1) / a)
  filter_upwards [eventually_ge_atTop N] with n hn
  have abo : (c + 1) / a ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have e8M : c + 1 ≤ a * (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ ha).mp abo
  have hprod := mul_nonneg (sub_nonneg.mpr e8M) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)
theorem thu
    {X : Type*} [Qq X] {μ : Measure X} {r q : X → ℝ}
    (hr : Jr r) (hq : AEStronglyMeasurable q μ)
    (hr0 : ∀ x, 0 ≤ r x) (hq0 : ∀ x, 0 ≤ q x)
    {a C c : ℝ} (ha : 0 < a)
    (hqi : ∀ n : ℕ, IntegrableOn q {x | r x < (n : ℝ) + 1} μ)
    (hbound : ∀ n : ℕ,
      (∫ x in {x | r x < (n : ℝ) + 1}, q x ∂μ) ≤
        C * Real.exp (c * ((n : ℝ) + 1))) :
    Integrable (fun x ↦ Real.exp (-a * r x ^ 2) * q x) μ := by
  let s : ℕ → Set X := fun n ↦ {x | (n : ℝ) ≤ r x ∧ r x < (n : ℝ) + 1}
  let f : X → ℝ := fun x ↦ Real.exp (-a * r x ^ 2) * q x
  have hs (n : ℕ) : Qm (s n) :=
    (measurableSet_le measurable_const hr).inter (measurableSet_lt hr measurable_const)
  have hsub (n : ℕ) : s n ⊆ {x | r x < (n : ℝ) + 1} := fun _ hx ↦ hx.2
  have hfm : AEStronglyMeasurable f μ :=
    ((hr.pow_const 2).const_mul (-a)).exp.aestronglyMeasurable.mul hq
  have hf0 (x : X) : 0 ≤ f x := mul_nonneg (Real.exp_nonneg _) (hq0 x)
  have hfi (n : ℕ) : IntegrableOn f (s n) μ := by
    apply ((hqi n).mono_set (hsub n)).mono' hfm.restrict
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (hf0 x)]
    exact mul_le_of_le_one_left (hq0 x) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (r x)]))
  have kSn (n : ℕ) :
      (∫ x in s n, ‖f x‖ ∂μ) ≤
        C * Real.exp (-a * (n : ℝ) ^ 2 + c * ((n : ℝ) + 1)) := by
    simp_rw [Real.norm_of_nonneg (hf0 _)]
    calc
      (∫ x in s n, f x ∂μ) ≤
          ∫ x in s n, Real.exp (-a * (n : ℝ) ^ 2) * q x ∂μ := by
        apply integral_mono_ae (hfi n) (((hqi n).mono_set (hsub n)).const_mul _)
        filter_upwards [ae_restrict_mem (hs n)] with x hx
        apply mul_le_mul_of_nonneg_right _ (hq0 x)
        apply Real.exp_le_exp.mpr
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have hsq : (n : ℝ) ^ 2 ≤ r x ^ 2 := by nlinarith [hx.1, hr0 x]
        exact mul_le_mul_of_nonpos_left hsq (by linarith)
      _ = Real.exp (-a * (n : ℝ) ^ 2) * (∫ x in s n, q x ∂μ) :=
        integral_const_mul _ _
      _ ≤ Real.exp (-a * (n : ℝ) ^ 2) *
          (∫ x in {x | r x < (n : ℝ) + 1}, q x ∂μ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact setIntegral_mono_set (hqi n) (ae_of_all _ hq0) (ae_of_all _ (hsub n))
      _ ≤ Real.exp (-a * (n : ℝ) ^ 2) * (C * Real.exp (c * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (hbound n) (Real.exp_nonneg _)
      _ = C * Real.exp (-a * (n : ℝ) ^ 2 + c * ((n : ℝ) + 1)) := by
        rw [Real.exp_add]
        ring
  have hsum : Summable (fun n : ℕ ↦ ∫ x in s n, ‖f x‖ ∂μ) :=
    ((thD ha c).mul_left C).of_nonneg_of_le
      (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) kSn
  have hcover : (⋃ n, s n) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊r x⌋₊, Nat.floor_le (hr0 x), Nat.lt_floor_add_one (r x)⟩
  simpa only [hcover, integrableOn_univ] using
    integrableOn_iUnion_of_summable_integral_norm hfi hsum
theorem thx {R A b C₀ V c : ℝ}
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hb : 0 ≤ b) (hC₀ : 0 ≤ C₀) (hV : 0 ≤ V) :
    (5 * R + A) ^ 2 * (1 + 4 * b * (C₀ / R) ^ 2) * V * Real.exp (c * (5 * R)) ≤
      ((5 + A) ^ 2 * (1 + 4 * b * C₀ ^ 2) * V) * Real.exp ((2 + 5 * c) * R) := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have aj7 : 5 * R + A ≤ (5 + A) * Real.exp R := by
    have thE : R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
    calc
      5 * R + A ≤ (5 + A) * R := by nlinarith
      _ ≤ (5 + A) * Real.exp R :=
        mul_le_mul_of_nonneg_left thE (by positivity)
  have am5 : (5 * R + A) ^ 2 ≤ (5 + A) ^ 2 * Real.exp (2 * R) := by
    calc
      (5 * R + A) ^ 2 ≤ ((5 + A) * Real.exp R) ^ 2 := by
        nlinarith [Real.exp_pos R]
      _ = (5 + A) ^ 2 * Real.exp (2 * R) := by
        rw [show 2 * R = R + R by ring, Real.exp_add]
        ring
  have hquot : C₀ / R ≤ C₀ := (div_le_iff₀ hR0).mpr (by nlinarith)
  have dyF : 0 ≤ C₀ / R := div_nonneg hC₀ hR0.le
  have xg : 1 + 4 * b * (C₀ / R) ^ 2 ≤ 1 + 4 * b * C₀ ^ 2 := by
    have hsq : (C₀ / R) ^ 2 ≤ C₀ ^ 2 := by nlinarith
    nlinarith
  calc
    (5 * R + A) ^ 2 * (1 + 4 * b * (C₀ / R) ^ 2) * V * Real.exp (c * (5 * R)) ≤
        ((5 + A) ^ 2 * Real.exp (2 * R)) * (1 + 4 * b * C₀ ^ 2) * V *
          Real.exp (c * (5 * R)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hV
      exact mul_le_mul am5 xg (by positivity) (by positivity)
    _ = ((5 + A) ^ 2 * (1 + 4 * b * C₀ ^ 2) * V) * Real.exp ((2 + 5 * c) * R) := by
      rw [show (2 + 5 * c) * R = 2 * R + c * (5 * R) by ring, Real.exp_add]
      ring
end Poincare.Analysis.bkf
end
section
open Set Filter
open scoped Topology ContDiff
namespace Poincare.Analysis
theorem kSS :
    ∃ (χ : ℝ → ℝ) (A B C : ℝ), 0 < A ∧ 0 < B ∧ 0 < C ∧
      Qt ℝ ∞ χ ∧ Antitone χ ∧ (∀ r, χ r ∈ Icc 0 1) ∧
      (∀ r, r ≤ 1 → χ r = 1) ∧ (∀ r, 2 ≤ r → χ r = 0) ∧
      (∀ r, deriv χ r ^ 2 ≤ A * χ r) ∧
      (∀ r, -B ≤ deriv (deriv χ) r) ∧ (∀ r, -C ≤ deriv χ r) := by
  let ψ := fun r : ℝ => Real.smoothTransition (2 - r)
  have hψ : Qt ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hψ0 (r : ℝ) : 0 ≤ ψ r := Real.smoothTransition.nonneg _
  have hψ1 (r : ℝ) : ψ r ≤ 1 := Real.smoothTransition.le_one _
  have bbH (r : ℝ) (hr : r ≤ 1) : ψ r = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have aV4 (r : ℝ) (hr : 2 ≤ r) : ψ r = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have tkx : Antitone ψ := fun r s hrs =>
    Real.smoothTransition.monotone (by linarith)
  have hsupport : Jb (deriv ψ) := by
    apply HasCompactSupport.intro' (K := Icc (1 : ℝ) 2) isCompact_Icc isClosed_Icc
    intro r hr
    simp only [mem_Icc, not_and_or, not_le] at hr
    rcases hr with hr | hr
    · have he : ψ =ᶠ[𝓝 r] fun _ => 1 := by
        filter_upwards [eventually_lt_nhds hr] with s hs
        exact bbH s hs.le
      rw [he.deriv_eq]
      simp
    · have he : ψ =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [eventually_gt_nhds hr] with s hs
        exact aV4 s hs.le
      rw [he.deriv_eq]
      simp
  obtain ⟨L, hL⟩ := hsupport.exists_bound_of_continuous (hψ.deriv' (n := ∞)).continuous
  let C := max 1 L
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound (r : ℝ) : |deriv ψ r| ≤ C := (hL r).trans (le_max_right _ _)
  let χ := fun r => ψ r ^ 2
  have hχ : Qt ℝ ∞ χ := hψ.pow 2
  have hderiv (r : ℝ) : deriv χ r = 2 * ψ r * deriv ψ r := by
    simpa only [χ, Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((hψ.differentiable (by simp) r).hasDerivAt.pow 2).deriv
  have hsχ : Jb (deriv χ) := hsupport.mono' (by
    intro r hr
    contrapose! hr
    simp only [Function.mem_support, ne_eq, not_not] at hr ⊢
    simp [hderiv, image_eq_zero_of_notMem_tsupport hr])
  obtain ⟨L₂, hL₂⟩ := hsχ.deriv.exists_bound_of_continuous
    ((hχ.deriv' (n := ∞)).deriv' (n := ∞)).continuous
  refine ⟨χ, 4 * C ^ 2, max 1 L₂, 2 * C, by positivity,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), by positivity, hχ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s hrs
    exact pow_le_pow_left₀ (hψ0 s) (tkx hrs) 2
  · intro r
    exact ⟨sq_nonneg _, by dsimp [χ]; nlinarith [hψ0 r, hψ1 r]⟩
  · intro r hr
    simp [χ, bbH r hr]
  · intro r hr
    simp [χ, aV4 r hr]
  · intro r
    rw [hderiv]
    have hd : deriv ψ r ^ 2 ≤ C ^ 2 := by
      have h := abs_le.mp (hbound r)
      nlinarith [mul_nonneg (show 0 ≤ C - deriv ψ r by linarith)
        (show 0 ≤ C + deriv ψ r by linarith)]
    dsimp [χ]
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg (ψ r))]
  · intro r
    exact (neg_le_neg (le_max_right 1 L₂)).trans (abs_le.mp (hL₂ r)).1
  · intro r
    rw [hderiv]
    have hd := (abs_le.mp (hbound r)).1
    nlinarith [mul_nonneg (hψ0 r) (show 0 ≤ deriv ψ r + C by linarith),
      mul_nonneg hC.le (show 0 ≤ 1 - ψ r by linarith [hψ1 r])]
end Poincare.Analysis
end
section
namespace PoincareMT.aO
open Filter Set
open scoped _root_.Topology
theorem tkE {I V d r t : ℝ} (ht : 0 < t)
    (hbound : ∀ a : ℝ, 0 ≤ a → ∀ ε : ℝ, 0 < ε →
      I ≤ V * Real.exp ((2 * a) ^ 2 * t + a * (r + ε) - a * (d - r - ε))) :
    I ≤ V * Real.exp (-(max (d - 2 * r) 0) ^ 2 / (16 * t)) := by
  have hzero (a : ℝ) (ha : 0 ≤ a) :
      I ≤ V * Real.exp ((2 * a) ^ 2 * t - a * (d - 2 * r)) := by
    have hc : Qj (fun ε : ℝ =>
        V * Real.exp ((2 * a) ^ 2 * t + a * (r + ε) - a * (d - r - ε))) := by
      fun_prop
    have hl := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have h := ge_of_tendsto hl
      (mem_of_superset self_mem_nhdsWithin (fun ε hε => hbound a ha ε hε))
    convert h using 1 <;> congr 2 <;> ring
  by_cases hsep : 0 ≤ d - 2 * r
  · rw [max_eq_left hsep]
    have ha : 0 ≤ (d - 2 * r) / (8 * t) := div_nonneg hsep (by positivity)
    have h := hzero ((d - 2 * r) / (8 * t)) ha
    convert h using 1 <;> congr 2 <;> field_simp <;> ring
  · rw [max_eq_right (le_of_not_ge hsep)]
    simpa using hzero 0 le_rfl
private theorem tkN {d t : ℝ}
    (hd : 0 ≤ d) (ht : 0 < t) :
    d ^ 2 / 2 - 4 * t ≤ (max (d - 2 * Real.sqrt t) 0) ^ 2 := by
  have yT := Real.sq_sqrt ht.le
  by_cases hsep : 0 ≤ d - 2 * Real.sqrt t
  · rw [max_eq_left hsep]
    nlinarith [sq_nonneg (d - 4 * Real.sqrt t)]
  · rw [max_eq_right (le_of_not_ge hsep)]
    have c7G : d ^ 2 ≤ (2 * Real.sqrt t) ^ 2 :=
      (sq_le_sq₀ hd (by positivity)).mpr (by linarith)
    nlinarith
theorem tkO {d t : ℝ}
    (hd : 0 ≤ d) (ht : 0 < t) :
    Real.exp (-(max (d - 2 * Real.sqrt t) 0) ^ 2 / (48 * t)) ≤
      Real.exp (1 / 12) * Real.exp (-d ^ 2 / (96 * t)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ (by positivity : 0 < 48 * t)).mpr
  have jg : ((1 / 12 : ℝ) + -d ^ 2 / (96 * t)) * (48 * t) =
      4 * t - d ^ 2 / 2 := by
    field_simp
    ring
  rw [jg]
  linarith [tkN hd ht]
theorem tkL (n : ℕ) {d t V W C h I : ℝ}
    (hd : 0 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1)
    (hV : 0 < V) (hW : 0 < W) (hC : 0 ≤ C)
    (hbound : h ≤ Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C * t + 1) /
      (V * W) * I)
    (hB6 : I ≤ Real.sqrt V * Real.sqrt W *
      Real.exp (-(max (d - 2 * Real.sqrt t) 0) ^ 2 / (48 * t))) :
    h ≤ Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C + 13 / 12) /
      (Real.sqrt V * Real.sqrt W) * Real.exp (-d ^ 2 / (96 * t)) := by
  have hroot : 0 < Real.sqrt V * Real.sqrt W :=
    mul_pos (Real.sqrt_pos.mpr hV) (Real.sqrt_pos.mpr hW)
  have hVW : V * W = (Real.sqrt V * Real.sqrt W) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hV.le, Real.sq_sqrt hW.le]
  have hexp :
      Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C * t + 1) * Real.exp (1 / 12) =
        Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C * t + 13 / 12) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    h ≤ Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C * t + 1) / (V * W) *
        (Real.sqrt V * Real.sqrt W *
          Real.exp (-(max (d - 2 * Real.sqrt t) 0) ^ 2 / (48 * t))) :=
      hbound.trans (mul_le_mul_of_nonneg_left hB6 (by positivity))
    _ = Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C * t + 1) /
        (Real.sqrt V * Real.sqrt W) *
          Real.exp (-(max (d - 2 * Real.sqrt t) 0) ^ 2 / (48 * t)) := by
      rw [hVW]
      field_simp
    _ ≤ Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C * t + 1) /
        (Real.sqrt V * Real.sqrt W) *
          (Real.exp (1 / 12) * Real.exp (-d ^ 2 / (96 * t))) :=
      mul_le_mul_of_nonneg_left (tkO hd ht) (by positivity)
    _ = Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C * t + 13 / 12) /
        (Real.sqrt V * Real.sqrt W) * Real.exp (-d ^ 2 / (96 * t)) := by
      rw [← hexp]
      ring
    _ ≤ Real.exp (2 * (n : ℝ) * Real.log 3 + 2 * C + 13 / 12) /
        (Real.sqrt V * Real.sqrt W) * Real.exp (-d ^ 2 / (96 * t)) := by
      apply mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hroot.le)
        (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left ht1 hC]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace Poincare.Analysis.bkf
variable {E F A : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F] [Ja F]
  [Qq A] {μ : Measure A} {U : Set E} {f : E → A → F}
theorem n7J
    (hU : IsOpen U)
    (hf : ∀ᵐ a ∂μ, Qe ℝ ∞ (fun x => f x a) U)
    (hmeas : ∀ (m : ℕ) (x : E), x ∈ U →
      AEStronglyMeasurable (fun a => iteratedFDeriv ℝ m (fun z => f z a) x) μ)
    (hbound : ∀ (x : E), x ∈ U → ∀ m : ℕ,
      ∃ V ∈ 𝓝 x, ∃ bound : A → ℝ, Integrable bound μ ∧
        ∀ᵐ a ∂μ, ∀ z ∈ V, ‖iteratedFDeriv ℝ m (fun w => f w a) z‖ ≤ bound a) :
    Qe ℝ ∞ (fun x => ∫ a, f x a ∂μ) U ∧
      ∀ (m : ℕ) (x : E), x ∈ U →
        iteratedFDeriv ℝ m (fun z => ∫ a, f z a ∂μ) x =
          ∫ a, iteratedFDeriv ℝ m (fun z => f z a) x ∂μ := by
  let p : E → FormalMultilinearSeries ℝ E F :=
    fun x m => ∫ a, iteratedFDeriv ℝ m (fun z => f z a) x ∂μ
  have hi (m : ℕ) (x : E) (hx : x ∈ U) :
      Integrable (fun a => iteratedFDeriv ℝ m (fun z => f z a) x) μ := by
    obtain ⟨V, hV, bound, hb, hdom⟩ := hbound x hx m
    apply hb.mono' (hmeas m x hx)
    filter_upwards [hdom] with a ha
    exact ha x (mem_of_mem_nhds hV)
  have hd (m : ℕ) (x : E) (hx : x ∈ U) :
      Qo (fun z => p z m) (p x (m + 1)).curryLeft x := by
    let L : (E [×(m + 1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [×m]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨V, hV, bound, hb, hdom⟩ := hbound x hx (m + 1)
    have thX : AEStronglyMeasurable
        (fun a => fderiv ℝ (iteratedFDeriv ℝ m (fun z => f z a)) x) μ := by
      simpa [L, fderiv_iteratedFDeriv, Function.comp_def] using
        L.continuous.comp_aestronglyMeasurable (hmeas (m + 1) x hx)
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun z a => iteratedFDeriv ℝ m (fun w => f w a) z)
      (F' := fun z a => fderiv ℝ (iteratedFDeriv ℝ m (fun w => f w a)) z)
      (s := V ∩ U) (bound := bound) (inter_mem hV (hU.mem_nhds hx))
      (Filter.eventually_of_mem (hU.mem_nhds hx) (fun z hz => hmeas m z hz))
      (hi m x hx) thX
      (by
        filter_upwards [hdom] with a ha
        intro z hz
        rw [norm_fderiv_iteratedFDeriv]
        exact ha z hz.1)
      hb
      (by
        filter_upwards [hf] with a ha
        intro z hz
        exact ((ha.contDiffAt (hU.mem_nhds hz.2)).differentiableAt_iteratedFDeriv (m := m)
          (by exact_mod_cast (WithTop.coe_lt_top m : (m : ℕ∞) < ⊤))).hasFDerivAt)
    change Qo (fun z => p z m)
      (∫ a, L (iteratedFDeriv ℝ (m + 1) (fun z => f z a) x) ∂μ) x at h
    have heq := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
      (E := E [×(m + 1)]→L[ℝ] F) (Fₗ := E →L[ℝ] E [×m]→L[ℝ] F)
      L (hi (m + 1) x hx)
    rw [heq] at h
    exact h
  have hp : HasFTaylorSeriesUpToOn ∞ (fun x => ∫ a, f x a ∂μ) p U := by
    constructor
    · intro x hx
      change (continuousMultilinearCurryFin0 ℝ E F)
        (∫ a, iteratedFDeriv ℝ 0 (fun z => f z a) x ∂μ) = _
      exact ((continuousMultilinearCurryFin0 ℝ E F).toLinearIsometry.integral_comp_comm
        (fun a => iteratedFDeriv ℝ 0 (fun z => f z a) x)).symm
    · intro m _ x hx
      exact (hd m x hx).hasFDerivWithinAt
    · intro m _ x hx
      exact (hd m x hx).continuousAt.continuousWithinAt
  refine ⟨hp.contDiffOn, ?_⟩
  intro m x hx
  have hm : (m : ℕ∞ω) ≤ ∞ := by
    exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    ((hp.contDiffOn.contDiffAt (hU.mem_nhds hx)).of_le hm) hx]
  exact (hp.eq_iteratedFDerivWithin_of_uniqueDiffOn hm hU.uniqueDiffOn hx).symm
end Poincare.Analysis.bkf
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.Homothety
theorem s6D
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] [Ja F]
    {f : F → E} {g : E → F} {s : Set E} {t : Set F}
    (hf : Qe ℝ ∞ f t) (ht : Jc ℝ t)
    (hg : Qd g s) (hmap : MapsTo g s t)
    (hfg : ∀ x ∈ s, f (g x) = x)
    (hinv : ∀ x ∈ s, (fderivWithin ℝ f t (g x)).IsInvertible) :
    Qe ℝ ∞ g s := by
  let G' : E → E →L[ℝ] F := fun x ↦
    ContinuousLinearMap.inverse (fderivWithin ℝ f t (g x))
  have hderiv : ∀ x ∈ s, Jh g (G' x) s x := by
    intro x hx
    obtain ⟨e, he⟩ := hinv x hx
    have hdf : Jh f (e : F →L[ℝ] E) t (g x) := by
      rw [he]
      exact (hf.differentiableOn (by simp) (g x) (hmap hx)).hasFDerivWithinAt
    have hleft : ∀ᶠ y in 𝓝[s] x, f (g y) = y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hfg y hy
    have hd := hdf.of_local_left_inverse ((hg x hx).tendsto_nhdsWithin hmap) hx hleft
    simpa only [G', ← he, ContinuousLinearMap.inverse_equiv] using hd
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr hg
  | succ k ih =>
      have hdf : Qe ℝ (k : ℕ∞ω)
          (fun x ↦ fderivWithin ℝ f t (g x)) s :=
        (hf.fderivWithin ht
          (by exact_mod_cast (le_top : (k : ℕ∞) + 1 ≤ ⊤))).comp ih hmap
      intro x hx
      have hG' : ContDiffWithinAt ℝ (k : ℕ∞ω) G' s x := by
        change ContDiffWithinAt ℝ (k : ℕ∞ω)
          (ContinuousLinearMap.inverse ∘ fun x ↦ fderivWithin ℝ f t (g x)) s x
        exact (hinv x hx).contDiffAt_map_inverse.comp_contDiffWithinAt x (hdf x hx)
      rw [Nat.cast_add, Nat.cast_one,
        contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp), insert_eq_of_mem hx]
      exact ⟨s, self_mem_nhdsWithin, (by simp), G', hderiv, hG'⟩
end PoincareMT.Homothety
end
section
open scoped BigOperators RealInnerProductSpace
namespace PoincareMT.Homothety
variable {E : Type*} [Qa E] [Qn ℝ E]
  [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem n2c (L : E →ₗ[ℝ] ℝ)
    (b : Jf ι ℝ E) (c : Jf κ ℝ E) :
    (∑ i, (L (b i)) ^ 2) = ∑ j, (L (c j)) ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ E).symm L.toContinuousLinearMap
  have hv (x : E) : inner ℝ v x = L x := InnerProductSpace.toDual_symm_apply
  calc
    (∑ i, (L (b i)) ^ 2) = ‖v‖ ^ 2 := by
      simpa only [hv] using b.sum_sq_inner_left v
    _ = ∑ j, (L (c j)) ^ 2 := by
      simpa only [hv] using (c.sum_sq_inner_left v).symm
theorem n2d (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : Jf ι ℝ E) (c : Jf κ ℝ E) :
    (∑ i, B (b i) (b i)) = ∑ j, B (c j) (c j) := by
  let v (j : κ) := (InnerProductSpace.toDual ℝ E).symm
    (B.toContinuousBilinearMap (c j))
  have hv (j : κ) (x : E) : inner ℝ (v j) x = B (c j) x :=
    InnerProductSpace.toDual_symm_apply
  calc
    (∑ i, B (b i) (b i)) = ∑ i, ∑ j, inner ℝ (c j) (b i) * B (c j) (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        B (b i) (b i) = B (∑ j, inner ℝ (c j) (b i) • c j) (b i) :=
          congrArg (fun y ↦ B y (b i)) (c.sum_repr' (b i)).symm
        _ = _ := by simp only [map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ j, ∑ i, inner ℝ (c j) (b i) * B (c j) (b i) := Finset.sum_comm
    _ = ∑ j, B (c j) (c j) := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        (∑ i, inner ℝ (c j) (b i) * B (c j) (b i)) =
            ∑ i, inner ℝ (c j) (b i) * inner ℝ (b i) (v j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← hv j (b i), real_inner_comm (v j) (b i)]
        _ = inner ℝ (c j) (v j) := b.sum_inner_mul_inner _ _
        _ = B (c j) (c j) := (real_inner_comm _ _).trans (hv j (c j))
theorem dkP (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : Jf ι ℝ E) (c : Jf κ ℝ E) :
    (∑ i, ∑ j, (B (b i) (b j)) ^ 2) = ∑ i, ∑ j, (B (c i) (c j)) ^ 2 := by
  calc
    (∑ i, ∑ j, (B (b i) (b j)) ^ 2) = ∑ i, ∑ j, (B (b i) (c j)) ^ 2 :=
      Finset.sum_congr rfl (fun i _ ↦ n2c (B (b i)) b c)
    _ = ∑ j, ∑ i, (B (b i) (c j)) ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, (B (c i) (c j)) ^ 2 :=
      Finset.sum_congr rfl (fun j _ ↦ n2c (B.flip (c j)) b c)
    _ = ∑ i, ∑ j, (B (c i) (c j)) ^ 2 := Finset.sum_comm
def s6k (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (w z : E) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ T u v w z)
    (fun u u' v ↦ by simp)
    (fun a u v ↦ by simp)
    (fun u v v' ↦ by simp)
    (fun a u v ↦ by simp)
theorem fbj {μ ν : Type*} [Fintype μ] [Fintype ν]
    (F : ι → κ → μ → ν → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ i, ∑ k, ∑ j, ∑ l, F i j k l :=
      Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, ∑ l, F i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, F i j k l :=
      Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm))
    _ = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l :=
      Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
theorem jkQ
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : Jf ι ℝ E) (c : Jf κ ℝ E) :
    (∑ i, ∑ j, ∑ k, ∑ l, (T (b i) (b j) (b k) (b l)) ^ 2) =
      ∑ i, ∑ j, ∑ k, ∑ l, (T (c i) (c j) (c k) (c l)) ^ 2 := by
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, (T (b i) (b j) (b k) (b l)) ^ 2) =
        ∑ i, ∑ j, ∑ k, ∑ l, (T (b i) (b j) (c k) (c l)) ^ 2 :=
      Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl
        (fun j _ ↦ dkP (T (b i) (b j)) b c))
    _ = ∑ k, ∑ l, ∑ i, ∑ j, (T (b i) (b j) (c k) (c l)) ^ 2 :=
      fbj _
    _ = ∑ k, ∑ l, ∑ i, ∑ j, (T (c i) (c j) (c k) (c l)) ^ 2 :=
      Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl
        (fun l _ ↦ dkP (s6k T (c k) (c l)) b c))
    _ = ∑ i, ∑ j, ∑ k, ∑ l, (T (c i) (c j) (c k) (c l)) ^ 2 :=
      (fbj _).symm
end PoincareMT.Homothety
end
section
open Bundle Set Filter
open scoped Topology
universe u v w
namespace PoincareMT.Proofs.lT
variable {B : Type u} [Qb B]
  {F : Type v} [Qa F] [Qc ℝ F]
  {E : B → Type w} [Qb (TotalSpace F E)]
  [∀ x, Qa (E x)] [∀ x, Qn ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]
theorem eH1 : Qj (fun v : TotalSpace F E => ‖v.2‖) := by
  have h : Qj (fun v : TotalSpace F E => inner ℝ v.2 v.2) :=
    continuous_id.inner_bundle continuous_id
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h.sqrt
theorem kJ4 [T2Space B] [Ji B] [ProperSpace F]
    {K : Set B} (hK : Qh K) (R : ℝ) :
    Qh {v : TotalSpace F E | v.proj ∈ K ∧ ‖v.2‖ ≤ R} := by
  classical
  have hlocal (x : B) : ∃ L : Set B, ∃ C : ℝ,
      L ∈ 𝓝 x ∧ Qh L ∧ 0 < C ∧
      ∀ y ∈ L, y ∈ (trivializationAt F E x).baseSet ∧
        ‖(trivializationAt F E x).continuousLinearMapAt ℝ y‖ < C := by
    obtain ⟨C, hC, hbound⟩ := eventually_norm_trivializationAt_lt F E x
    have hbase := (trivializationAt F E x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x)
    obtain ⟨L, hLx, hLU, hL⟩ :=
      LocallyCompactSpace.local_compact_nhds x _ (inter_mem hbase hbound)
    exact ⟨L, C, hLx, hL, hC, hLU⟩
  choose L C hLx hL hC hbound using hlocal
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover L (fun x _ => hLx x)
  let Q (x : B) : Set (TotalSpace F E) :=
    (fun z : B × F => TotalSpace.mk' F z.1 ((trivializationAt F E x).symm z.1 z.2)) ''
      (L x ×ˢ Metric.closedBall (0 : F) (C x * R))
  have hQ (x : B) : Qh (Q x) :=
    ((hL x).prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((trivializationAt F E x).continuousOn_symm.mono
        (prod_mono (fun y hy => (hbound x y hy).1) (subset_univ _)))
  have hclosed : IsClosed {v : TotalSpace F E | v.proj ∈ K ∧ ‖v.2‖ ≤ R} :=
    (hK.isClosed.preimage (FiberBundle.continuous_proj F E :
      Qj (TotalSpace.proj : TotalSpace F E → B))).inter
      (isClosed_le eH1 continuous_const)
  apply (s.isCompact_biUnion (fun x _ => hQ x)).of_isClosed_subset hclosed
  intro v hv
  obtain ⟨x, hxs, hx⟩ := mem_iUnion₂.mp (hs hv.1)
  apply mem_iUnion₂.mpr
  refine ⟨x, hxs, ?_⟩
  let e := trivializationAt F E x
  have d3h : v.proj ∈ e.baseSet := (hbound x v.proj hx).1
  refine ⟨(v.proj, e.continuousLinearMapAt ℝ v.proj v.2), ⟨hx, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact ((e.continuousLinearMapAt ℝ v.proj).le_opNorm v.2).trans
      (mul_le_mul (hbound x v.proj hx).2.le hv.2 (norm_nonneg _) (hC x).le)
  · change TotalSpace.mk' F v.proj (e.symm v.proj
      (e.continuousLinearMapAt ℝ v.proj v.2)) = v
    rw [← e.symmL_apply (R := ℝ) d3h, e.symmL_continuousLinearMapAt d3h]
end PoincareMT.Proofs.lT
end
section
namespace PoincareMT.LoopSpace
variable {E : Type*} [Qa E] [Qn ℝ E]
noncomputable def bOf (u v : E) : ℝ :=
  Real.sqrt (max 0 (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2))
theorem g8l (u v : E) : bOf u v ≤ ‖u‖ * ‖v‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  rw [max_le_iff, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow]
  exact ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _), sub_le_self _ (sq_nonneg _)⟩
theorem gl6 (u v : E) (a b c d : ℝ) :
    bOf (a • u + b • v) (c • u + d • v) =
      |a * d - b * c| * bOf u v := by
  have acN : inner ℝ (a • u + b • v) (a • u + b • v) *
      inner ℝ (c • u + d • v) (c • u + d • v) -
      (inner ℝ (a • u + b • v) (c • u + d • v)) ^ 2 =
      (a * d - b * c) ^ 2 * (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm v u]
    ring
  unfold bOf
  rw [acN]
  have hmax := mul_max_of_nonneg 0
    (inner ℝ u u * inner ℝ v v - (inner ℝ u v) ^ 2) (sq_nonneg (a * d - b * c))
  rw [mul_zero] at hmax
  rw [← hmax]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
end PoincareMT.LoopSpace
end
section
open Matrix Module
open scoped BigOperators InnerProductSpace
namespace Poincare.bRN
lemma tyC {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v : Fin (n + 1) → ℝ) (hv : G *ᵥ v = Pi.single 0 1) :
    G.det * v 0 = (G.submatrix Fin.succ Fin.succ).det := by
  have h := congrArg (fun w : Fin (n + 1) → ℝ => (G.adjugate *ᵥ w) 0) hv
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h
  simpa [mulVec_single, adjugate_fin_succ_eq_det_submatrix] using h
theorem tyD {n : ℕ} {E : Type*}
    [Qa E] [Qn ℝ E]
    (b : Basis (Fin (n + 1)) ℝ E) (z : E)
    (hz : ∀ i, ⟪z, b i⟫_ℝ = if i = 0 then 1 else 0) :
    (Matrix.gram ℝ b).det * ⟪z, z⟫_ℝ =
      (Matrix.gram ℝ (fun i : Fin n => b i.succ)).det := by
  have hG : Matrix.gram ℝ b *ᵥ b.repr z = Pi.single 0 1 := by
    ext i
    change (∑ j, ⟪b i, b j⟫_ℝ * b.repr z j) = _
    rw [show (∑ j, ⟪b i, b j⟫_ℝ * b.repr z j) = ⟪b i, z⟫_ℝ by
      conv_rhs => rw [← b.sum_repr z]
      simp only [inner_sum, inner_smul_right, mul_comm]]
    rw [real_inner_comm, hz]
    simp [Pi.single_apply]
  have hnorm : ⟪z, z⟫_ℝ = b.repr z 0 := by
    conv_lhs => rhs; rw [← b.sum_repr z]
    simp only [inner_sum, inner_smul_right, hz, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hnorm]
  exact tyC (Matrix.gram ℝ b) (b.repr z) hG
theorem tyE {n : ℕ} {E : Type*}
    [Qa E] [Qn ℝ E]
    (b : Basis (Fin (n + 1)) ℝ E) (z : E)
    (hz : ∀ i, ⟪z, b i⟫_ℝ = if i = 0 then 1 else 0) :
    Real.sqrt (Matrix.gram ℝ b).det * ‖z‖ =
      Real.sqrt (Matrix.gram ℝ (fun i : Fin n => b i.succ)).det := by
  have hdet : 0 ≤ (Matrix.gram ℝ b).det :=
    (Matrix.posDef_gram_of_linearIndependent b.linearIndependent).det_pos.le
  rw [← Real.sqrt_sq (norm_nonneg z), ← real_inner_self_eq_norm_sq,
    ← Real.sqrt_mul hdet, tyD b z hz]
end Poincare.bRN
end
section
open Set
open scoped BigOperators
namespace Poincare.bRN
variable {X : Type*} [Qb X] [T2Space X] [Ji X]
theorem ty3
    {ι : Type*} [Fintype ι] (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    {h : X → ℝ} (hh : Qj h) (hc : Jb h)
    (hcover : tsupport h ⊆ ⋃ i, U i) :
    ∃ H : ι → X → ℝ,
      (∀ i, Qj (H i)) ∧ (∀ i, Jb (H i)) ∧
      (∀ i, tsupport (H i) ⊆ U i ∩ tsupport h) ∧
      ∀ x, ∑ i, H i x = h x := by
  obtain ⟨ρ, hρ, _⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    hc.isCompact U hU (locallyFinite_of_finite U) hcover
  refine ⟨fun i x => ρ i x * h x, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ρ i).continuous.mul hh
  · intro i
    exact hc.mul_left
  · intro i
    exact subset_inter (tsupport_mul_subset_left.trans (hρ i)) tsupport_mul_subset_right
  · intro x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport h
    · have hsum : ∑ i, ρ i x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      rw [hsum, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
theorem ocJ
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    {h : X → ℝ} (hh : Qj h) (hc : Jb h)
    (hcover : tsupport h ⊆ ⋃ i, U i) :
    ∃ s : Finset ι, ∃ H : s → X → ℝ,
      (∀ i, Qj (H i)) ∧ (∀ i, Jb (H i)) ∧
      (∀ i, tsupport (H i) ⊆ U i ∩ tsupport h) ∧
      ∀ x, ∑ i, H i x = h x := by
  classical
  obtain ⟨s, hs⟩ := hc.isCompact.elim_finite_subcover U hU hcover
  have eKX : tsupport h ⊆ ⋃ i : s, U i := by
    simpa only [iUnion_subtype] using hs
  obtain ⟨H, hH⟩ := ty3
    (fun i : s => U i) (fun i => hU i) hh hc eKX
  exact ⟨s, H, hH⟩
end Poincare.bRN
end
section
set_option autoImplicit true
open Set Topology
namespace Poincare.bRN
variable {M : Type*} [Qb M] {f : M → ℝ} {I : Set ℝ}
theorem dxc
    (hf : IsProperMap (I.restrictPreimage f))
    {a b : ℝ} (hab : Icc a b ⊆ I) : Qh (f ⁻¹' Icc a b) := by
  have hK : Qh ((Subtype.val : I → ℝ) ⁻¹' Icc a b) :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc (by simpa using hab)
  have hpre := (hf.isCompact_preimage hK).image continuous_subtype_val
  rw [image_val_preimage_restrictPreimage] at hpre
  simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hab] using hpre
end Poincare.bRN
end
section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace Poincare.dx2
theorem eJb
    {X Y : Type*} [EMetricSpace X] [Qq X] [Jj X]
    [EMetricSpace Y] [Qq Y] [Jj Y]
    {f : X → Y} {s : Set X} {K : ℝ≥0} (hf : Jl K f s) (n : ℕ) :
    Measure.euclideanHausdorffMeasure n (f '' s) ≤
      (K : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm ((K : ℝ≥0∞) ^ n)]
  gcongr
  simpa only [ENNReal.rpow_natCast] using hf.hausdorffMeasure_image_le
    (show (0 : ℝ) ≤ n by positivity)
theorem jod
    {X : Type*} [Qb X] [SecondCountableTopology X]
    [Qq X] [Jp X]
    {μ ν : Measure X} {s : Set X} (hs : Qm s)
    (h : ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ t, Qm t → t ⊆ U ∩ s → μ t ≤ ν t) :
    μ s ≤ ν s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let : Nonempty s := hne.to_subtype
  choose U hUo hUx hU using fun x : s ↦ h x x.property
  obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover U hUo
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hUx ⟨x, hx⟩⟩)
  let V : ℕ → Set X := fun i ↦ U (a i) ∩ s
  have hVm (i : ℕ) : Qm (V i) := (hUo _).measurableSet.inter hs
  have hcover : (⋃ i, V i) = s := by
    apply Subset.antisymm
    · exact iUnion_subset fun i ↦ inter_subset_right
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ha hx)
      exact mem_iUnion.mpr ⟨i, hi, hx⟩
  have hDm (i : ℕ) : Qm (disjointed V i) := MeasurableSet.disjointed hVm i
  have hD (i : ℕ) : μ (disjointed V i) ≤ ν (disjointed V i) :=
    hU (a i) _ (hDm i) (disjointed_le V i)
  rw [← hcover, ← iUnion_disjointed (f := V),
    measure_iUnion (disjoint_disjointed V) hDm,
    measure_iUnion (disjoint_disjointed V) hDm]
  exact ENNReal.tsum_le_tsum hD
theorem ocw {a b : ℝ≥0∞} (m : ℕ)
    (h : ∀ K : ℝ≥0, 1 < K → a ≤ (K : ℝ≥0∞) ^ m * b) : a ≤ b := by
  have ht : Tendsto (fun K : ℝ≥0 ↦ (K : ℝ≥0∞) ^ m * b) (𝓝[>] 1) (𝓝 b) := by
    have ht := ENNReal.Tendsto.mul_const (b := b) (f := 𝓝[>] (1 : ℝ≥0))
      (ENNReal.Tendsto.pow (n := m)
        (ENNReal.continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds))
      (Or.inl (by simp : ((1 : ℝ≥0) : ℝ≥0∞) ^ m ≠ 0))
    simpa using ht
  exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with K hK using h K hK)
theorem tyl
    {X : Type*} [Qb X] [SecondCountableTopology X]
    [Qq X] [Jp X]
    {μ ν : Measure X} {s : Set X} (hs : Qm s) (m : ℕ)
    (h : ∀ K : ℝ≥0, 1 < K → ∀ x ∈ s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ t, Qm t → t ⊆ U ∩ s →
        μ t ≤ (K : ℝ≥0∞) ^ m * ν t ∧ ν t ≤ (K : ℝ≥0∞) ^ m * μ t) :
    μ s = ν s := by
  apply le_antisymm
  · apply ocw m
    intro K hK
    change μ s ≤ ((K : ℝ≥0∞) ^ m • ν) s
    apply jod hs
    intro x hx
    obtain ⟨U, hUo, hUx, hU⟩ := h K hK x hx
    exact ⟨U, hUo, hUx, fun t ht hts ↦ (hU t ht hts).1⟩
  · apply ocw m
    intro K hK
    change ν s ≤ ((K : ℝ≥0∞) ^ m • μ) s
    apply jod hs
    intro x hx
    obtain ⟨U, hUo, hUx, hU⟩ := h K hK x hx
    exact ⟨U, hUo, hUx, fun t ht hts ↦ (hU t ht hts).2⟩
end Poincare.dx2
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
abbrev RiemannianMetric (n : ℕ) (M : Type u) [Qb M]
    [Qx (Qk ℝ (Fin n)) M] [Jn (𝓡 n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Qk ℝ (Fin n))
    (Ql (𝓡 n) : M → Type _)
variable {n : ℕ} {M : Type u} [Qb M]
  [Qx (Qk ℝ (Fin n)) M] [Jn (𝓡 n) ∞ M]
namespace RiemannianMetric
noncomputable def cV (g : RiemannianMetric n M) (x : M)
    (v : Ql (𝓡 n) x) : ℝ :=
  Real.sqrt (g.inner x v v)
noncomputable def pathELength (g : RiemannianMetric n M) (γ : ℝ → M)
    (a b : ℝ) : ℝ≥0∞ :=
  letI : Bundle.RiemannianBundle (Ql (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  Manifold.pathELength (𝓡 n) γ a b
noncomputable def edist (g : RiemannianMetric n M) (x y : M) : ℝ≥0∞ :=
  letI : Bundle.RiemannianBundle (Ql (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist (𝓡 n) x y
def ball (g : RiemannianMetric n M) (x : M) (r : ℝ) : Set M :=
  {y | g.edist x y < ENNReal.ofReal r}
end RiemannianMetric
end PoincareMT
end
section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.q6
theorem nU0
    {E F : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsClosed K) {f : E → F} (hf : Qd f K)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ G : E → F, Qt ℝ ∞ G ∧ ∀ x ∈ K, dist (G x) (f x) < epsilon := by
  let : TietzeExtension F := TietzeExtension.of_homeo
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv.toHomeomorph
  let fK : C(K, F) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨a, ha⟩ := fK.exists_restrict_eq hK
  obtain ⟨G, hG, lZ, -⟩ := a.continuous.exists_contDiff_approx (⊤ : ℕ∞)
    continuous_const (fun _ => hepsilon)
  refine ⟨G, hG, ?_⟩
  intro x hx
  have heq : a x = f x := ContinuousMap.congr_fun ha ⟨x, hx⟩
  simpa only [heq] using lZ x
theorem jhL
    {F N : Type*} [Je F] [Je N]
    (h : Qp N F) {K : Set F}
    (hK : Qh K) (hKh : K ⊆ h.target) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ p ∈ K, ∀ q : F, dist q p < delta →
      q ∈ h.target ∧ dist (h.symm q) (h.symm p) < epsilon := by
  obtain ⟨r, hr, hrange⟩ := hK.exists_thickening_subset_open h.open_target hKh
  have hu := hK.uniformContinuousAt_of_continuousAt h.symm
    (fun p hp => h.continuousAt_symm (hKh hp)) (Metric.dist_mem_uniformity hepsilon)
  obtain ⟨s, hs, hdist⟩ := Metric.mem_uniformity_dist.mp hu
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro p hp q hqp
  refine ⟨hrange ?_, ?_⟩
  · exact (mem_thickening_iff_exists_edist_lt K q).mpr
      ⟨p, hp, by
        rw [edist_dist]
        exact ENNReal.ofReal_lt_ofReal_iff hr |>.mpr (hqp.trans_le (min_le_left _ _))⟩
  · have hps : dist p q < s := by
      rw [dist_comm]
      exact hqp.trans_le (min_le_right _ _)
    have hd : dist (h.symm p) (h.symm q) < epsilon := hdist hps hp
    simpa only [dist_comm] using hd
end PoincareMT.q6
end
section
open Set
namespace PoincareMT.q6
variable {H X : Type*} [Qb H] [PerfectSpace H]
  [Qb X] [Qx H X]
include H in
theorem kMd (p : X) : Dense ({p}ᶜ : Set X) := by
  apply dense_compl_singleton_iff_not_open.mpr
  intro hp
  have h := (chartAt H p).isOpen_image_of_subset_source hp
    (singleton_subset_iff.mpr (mem_chart_source H p))
  exact not_isOpen_singleton (chartAt H p p) (by simpa only [image_singleton] using h)
end PoincareMT.q6
end
section
open Set
namespace PoincareMT.q6
theorem nRM {e : Circle → Circle}
    (he : Function.Injective e) {H : ℝ → ℝ} (hcont : Qj H) (hmono : Jo H)
    (hlift : ∀ t, Circle.exp (H t) = e (Circle.exp t)) (t : ℝ) :
    H (t + 2 * Real.pi) = H t + 2 * Real.pi := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hinc : H t < H (t + 2 * Real.pi) := hmono (by linarith)
  have heq : Circle.exp (H (t + 2 * Real.pi)) = Circle.exp (H t) := by
    rw [hlift, Circle.exp_add_two_pi, hlift]
  have hle : H t + 2 * Real.pi ≤ H (t + 2 * Real.pi) := by
    by_contra! hlt
    have hinj := Circle.exp_injOn_Ico (a := H t) (b := H t + 2 * Real.pi)
      (by linarith)
    have ayt := hinj ⟨hinc.le, hlt⟩ ⟨le_rfl, by linarith⟩ heq
    exact hinc.ne' ayt
  apply le_antisymm _ hle
  by_contra! hlt
  obtain ⟨s, hs, hval⟩ := intermediate_value_Icc (a := t) (b := t + 2 * Real.pi)
    (by linarith) hcont.continuousOn (show H t + 2 * Real.pi ∈
      Icc (H t) (H (t + 2 * Real.pi)) from ⟨by linarith, hlt.le⟩)
  have hslt : s < t + 2 * Real.pi := hmono.lt_iff_lt.mp (hval ▸ hlt)
  have hexp : Circle.exp s = Circle.exp t := he (by
    rw [← hlift, ← hlift, hval, Circle.exp_add_two_pi])
  have hst := Circle.exp_injOn_Ico (a := t) (b := t + 2 * Real.pi)
    (by linarith) ⟨hs.1, hslt⟩ ⟨le_rfl, by linarith⟩ hexp
  rw [hst] at hval
  linarith
theorem sGN {e : Circle → Circle}
    (he : Function.Injective e) {H : ℝ → ℝ} (hcont : Qj H) (hanti : StrictAnti H)
    (hlift : ∀ t, Circle.exp (H t) = e (Circle.exp t)) (t : ℝ) :
    H (t + 2 * Real.pi) = H t - 2 * Real.pi := by
  have hmono : Jo (fun x => -H x) := fun x y hxy => neg_lt_neg (hanti hxy)
  have hinj : Function.Injective (fun z => (e z)⁻¹) := inv_injective.comp he
  have hnew : ∀ x, Circle.exp (-H x) = (e (Circle.exp x))⁻¹ := by
    intro x
    rw [Circle.exp_neg, hlift]
  have p8 := nRM hinj hcont.neg hmono hnew t
  simp only [Pi.neg_apply] at p8
  linarith
end PoincareMT.q6
end
section
open Set
open scoped Topology NNReal
namespace PoincareMT.q6
theorem fDH
    {X Y : Type*} [Je X] [PseudoEMetricSpace Y]
    {S : Set X} (hS : Qh S) {f : X → Y} (hf : LocallyLipschitzOn S f)
    (hfinite : ∀ x ∈ S, ∀ y ∈ S, edist (f x) (f y) ≠ ⊤) :
    ∃ K : ℝ≥0, Jl K f S := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let R := f '' S
  have hR (x y : R) : edist x y ≠ ⊤ := by
    obtain ⟨a, ha, hea⟩ := x.property
    obtain ⟨b, hb, heb⟩ := y.property
    change edist x.val y.val ≠ ⊤
    rw [← hea, ← heb]
    exact hfinite a ha b hb
  let : Je R := PseudoEMetricSpace.toPseudoMetricSpace hR
  let F : S → R := fun x => ⟨f x.val, mem_image_of_mem f x.property⟩
  have hF : LocallyLipschitz F := by
    intro x
    obtain ⟨K, U, hU, zO⟩ := hf.restrict x
    exact ⟨K, U, hU, fun a ha b hb => zO ha hb⟩
  obtain ⟨K, hK⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_univ : Qh (univ : Set S))
  exact ⟨K, fun x hx y hy => hK (mem_univ (⟨x, hx⟩ : S)) (mem_univ (⟨y, hy⟩ : S))⟩
end PoincareMT.q6
end
section
open Set Metric MeasureTheory Filter
namespace PoincareMT.q6
theorem cYd {E : Type*} [Qa E]
    [Qc ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [Qq E] [Jj E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (x : E) (r : ℝ) : ball x r =ᵐ[μ] closedBall x r := by
  filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere μ x r)] with y hy
  have hne : dist y x ≠ r := hy
  exact propext ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
end PoincareMT.q6
end
section
set_option autoImplicit true
namespace PoincareMT
abbrev aBi := Metric.sphere (0 : Qk ℝ (Fin 4)) 1
end PoincareMT
end
