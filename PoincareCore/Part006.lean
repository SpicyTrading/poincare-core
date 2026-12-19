/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.Support
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Push
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.Order.Lattice
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ModelWithCorners
local notation:max "Qh" => Continuous
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => ContMDiffAt
local notation:max "Qm" => Diffeomorph
local notation:max "Qn" => SimplyConnectedSpace
local notation:max "Qo" => IsCompact
local notation:max "Qp" => PreconnectedSpace
local notation:max "Qq" => MeasurableSpace
local notation:max "Qr" => HomotopyGroup
local notation:max "Qs" => HasDerivWithinAt
local notation:max "Qt" => IsManifold
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => LocallyPathConnectedSpace
local notation:max "Qw" => NontriviallyNormedField
local notation:max "Qx" => MDifferentiableAt
local notation:max "Qy" => InnerProductSpace
local notation:max "Qz" => ContDiffOn
local notation:max "Ja" => LipschitzOnWith
local notation:max "Jb" => ContDiffAt
local notation:max "Jc" => Measurable
local notation:max "Jd" => ContDiff
local notation:max "Je" => HasCompactSupport
local notation:max "Jf" => PseudoEMetricSpace
local notation:max "Jg" => LocallyConnectedSpace
local notation:max "Jh" => OrthonormalBasis
local notation:max "Ji" => TangentSpace
local notation:max "Jj" => BorelSpace
local notation:max "Jk" => HasFDerivAt
local notation:max "Jl" => OnePoint
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.q6
theorem kMi
    {X : Type*} [Qa X] [T2Space X] [Qq X] [Jj X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {F F' : ℝ → X → ℝ}
    {K : Set X} (hK : Qo K) {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ s ∈ Ioo (-ε) ε, Qh (F s))
    (hF' : Qj (Function.uncurry F') (Ioo (-ε) ε ×ˢ (univ : Set X)))
    (hdiff : ∀ s ∈ Ioo (-ε) ε, ∀ x, HasDerivAt (fun t => F t x) (F' s x) s)
    (hsupport : ∀ s ∈ Ioo (-ε) ε, ∀ x ∉ K, F s x = 0) :
    Integrable (F' 0) μ ∧
      HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, F' 0 x ∂μ) 0 := by
  classical
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have cQ : Icc (-ε / 2) (ε / 2) ⊆ Ioo (-ε) ε := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hK' : Qo (Icc (-ε / 2) (ε / 2) ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn
    (hF'.mono (prod_mono cQ (subset_univ K)))
  let bound : X → ℝ := K.indicator (fun _ => max C 0)
  have hbound : Integrable bound μ := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_ne_top
  have bzV : Integrable (F 0) μ := by
    apply (hF 0 hzero).integrable_of_hasCompactSupport
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (hsupport 0 hzero x hxK)
  have g9l : AEStronglyMeasurable (F' 0) μ :=
    (hF'.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hzero, mem_univ x⟩)).aestronglyMeasurable
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Ioo (-ε / 2) (ε / 2)) (bound := bound)
    (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) _ bzV g9l _ hbound _
  · filter_upwards [isOpen_Ioo.mem_nhds hzero] with s hs
    exact (hF s hs).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x s hs
    change ‖F' s x‖ ≤ K.indicator (fun _ => max C 0) x
    have hs' : s ∈ Ioo (-ε) ε := cQ ⟨hs.1.le, hs.2.le⟩
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hC (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩).trans (le_max_left _ _)
    · have hz : F' s x = 0 := (hdiff s hs' x).unique
        ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds hs'] with t ht
          exact hsupport t ht x hx))
      simp only [hz, norm_zero, indicator_of_notMem hx, le_refl]
  · exact Filter.Eventually.of_forall (fun x s hs => hdiff s (cQ ⟨hs.1.le, hs.2.le⟩) x)
end PoincareMT.q6
end
section
open Set Filter MeasureTheory Metric
open scoped Topology Convolution ContDiff
namespace PoincareMT.q6
noncomputable def cOP : ℂ → ℂ :=
  (ball (0 : ℂ) 3).indicator (fun z => (Real.pi⁻¹ : ℝ) • z⁻¹)
theorem g9m : Integrable cOP := by
  have hi : IntegrableOn (fun z : ℂ => z⁻¹) (ball 0 3) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Complex.finrank_real_complex])
      (by norm_num [Complex.finrank_real_complex])
    · exact Eventually.of_forall (fun z => by simp [Real.rpow_neg_one])
    · exact measurable_inv.aestronglyMeasurable
  exact (integrable_indicator_iff measurableSet_ball).2 (hi.smul (Real.pi⁻¹ : ℝ))
variable {V : Type*} [Qb V] [Qc ℂ V]
  [Qc ℝ V] [IsScalarTower ℝ ℂ V]
noncomputable def dkn (f : ℂ → V) : ℂ → V :=
  cOP ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] f
theorem sPE {k : ℕ∞} {f : ℂ → V}
    (hf : Jd ℝ k f) (hc : Je f) :
    Jd ℝ k (dkn f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ)
    g9m.locallyIntegrable hf
theorem nVf {f : ℂ → V} {B : ℝ}
    (hB : ∀ z, ‖f z‖ ≤ B) (z : ℂ) :
    ‖dkn f z‖ ≤ (∫ w : ℂ, ‖cOP w‖) * B := by
  change ‖∫ w : ℂ, cOP w • f (z - w)‖ ≤ _
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (g9m.norm.mul_const B)
  exact Eventually.of_forall fun w => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB (z - w)) (norm_nonneg _)
theorem kMk {f : ℂ → V}
    (hf : Jd ℝ 1 f) (hc : Je f) (z d : ℂ) :
    fderiv ℝ (dkn f) z d =
      dkn (fun w => fderiv ℝ f w d) z := by
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ)
    g9m.locallyIntegrable hf z
  rw [show fderiv ℝ (dkn f) z = _ from hd.fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℂ)
    g9m.locallyIntegrable (hc.fderiv ℝ)
    (hf.continuous_fderiv (by simp)) z d
end PoincareMT.q6
end
section
open scoped BigOperators
namespace PoincareMT.q6
noncomputable def cYq (n : ℕ) :
    Qe ℝ (Fin n) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i)
theorem jh9 {n : ℕ} (v : Qe ℝ (Fin n)) (i : Fin n) :
    cYq n v i = (v i : ℂ) := rfl
noncomputable def fav (n : ℕ) :
    (Qe ℝ (Fin n) →L[ℝ] Qe ℝ (Fin n)) →L[ℝ]
      ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => ContinuousLinearMap.pi fun i =>
        ∑ j : Fin n, (L (EuclideanSpace.basisFun (Fin n) ℝ j) i : ℂ) •
          ContinuousLinearMap.proj j
      map_add' := by
        intro L K
        ext v i
        simp [Finset.sum_add_distrib, add_mul]
      map_smul' := by
        intro r L
        ext v i
        simp [Complex.real_smul, Finset.mul_sum, mul_assoc] }
theorem sPs {n : ℕ}
    (L : Qe ℝ (Fin n) →L[ℝ] Qe ℝ (Fin n))
    (v : Fin n → ℂ) (i : Fin n) :
    fav n L v i =
      ∑ j : Fin n, (L (EuclideanSpace.basisFun (Fin n) ℝ j) i : ℂ) * v j := by
  simp [fav]
theorem sON {n : ℕ}
    (L : Qe ℝ (Fin n) →L[ℝ] Qe ℝ (Fin n))
    (v : Qe ℝ (Fin n)) :
    fav n L (cYq n v) =
      cYq n (L v) := by
  have hb : (∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin n) ℝ j) = v :=
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  ext i
  rw [sPs, jh9]
  simp only [jh9]
  calc
    _ = ((∑ j : Fin n, v j * L (EuclideanSpace.basisFun (Fin n) ℝ j) i : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (L (∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin n) ℝ j) i : ℂ) := by
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul]
    _ = _ := by rw [hb]
theorem sOS {n : ℕ}
    (a b : Qe ℝ (Fin n)) :
    cYq n a - Complex.I • cYq n b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have he (i : Fin n) := congrFun h i
    constructor
    · ext i
      change a i = 0
      have hr := congrArg Complex.re (he i)
      simpa only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, jh9,
        smul_eq_mul, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.zero_re]
        using hr
    · ext i
      change b i = 0
      have hi := congrArg Complex.im (he i)
      simpa only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, jh9,
        smul_eq_mul, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub,
        Complex.zero_im, neg_eq_zero] using hi
  · rintro ⟨rfl, rfl⟩
    simp
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold Topology
namespace PoincareMT.q6
theorem nRk
    {E F G H M : Type*} [Qb E] [Qc ℝ E]
    [Qb F] [Qc ℝ F]
    [Qb G] [Qc ℝ G] [Qa H]
    {I : Qg ℝ G H} [Qa M] [Qi H M]
    (e : Qd M F) (he : e.MDifferentiable I 𝓘(ℝ, F))
    {f : E → M} {z : E} (hf : ContinuousAt f z) (hz : f z ∈ e.source) :
    mfderiv 𝓘(ℝ, E) I f z =
      (mfderiv 𝓘(ℝ, F) I e.symm (e (f z))).comp (fderiv ℝ (e ∘ f) z) := by
  have hlocal : e.symm ∘ (e ∘ f) =ᶠ[𝓝 z] f := by
    filter_upwards [hf.preimage_mem_nhds (e.open_source.mem_nhds hz)] with y hy
    exact e.left_inv hy
  have hi := he.mdifferentiableAt_symm (e.map_source hz)
  by_cases hd : Qx 𝓘(ℝ, E) I f z
  · have hc := (he.mdifferentiableAt hz).comp z hd
    calc
      mfderiv 𝓘(ℝ, E) I f z = mfderiv 𝓘(ℝ, E) I (e.symm ∘ (e ∘ f)) z :=
        hlocal.mfderiv_eq.symm
      _ = (mfderiv 𝓘(ℝ, F) I e.symm (e (f z))).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (e ∘ f) z) := mfderiv_comp z hi hc
      _ = _ := by rw [mfderiv_eq_fderiv]
  · have hc : ¬Qu ℝ (e ∘ f) z := by
      intro hc
      exact hd ((hi.comp z hc.mdifferentiableAt).congr_of_eventuallyEq hlocal.symm)
    rw [mfderiv_zero_of_not_mdifferentiableAt hd, fderiv_zero_of_not_differentiableAt hc,
      ContinuousLinearMap.comp_zero]
end PoincareMT.q6
end
section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace PoincareMT.q6
variable {P E : Type*}
  [Qb P] [Qc ℝ P] [FiniteDimensional ℝ P]
  [Qq P] [Jj P]
  [Qb E] [Qc ℝ E] [CompleteSpace E]
  {μ : Measure P} [IsLocallyFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
theorem jhw
    {T : P → E} {O : Set P} (hO : IsOpen O) (hT : Qj T O)
    (af3 : ∀ ψ : P → ℝ, Jd ℝ ∞ ψ → Je ψ → tsupport ψ ⊆ O →
      ∫ x, ψ x • T x ∂μ = 0) :
    EqOn T (fun _ => 0) O := by
  have hae := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hT.locallyIntegrableOn hO.measurableSet) af3
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hO.measurableSet).2 hae)
    hO hT continuousOn_const
end PoincareMT.q6
end
end
section
open Set
open scoped ENNReal NNReal
namespace PoincareMT.q6
theorem sOK {E : Type*} [Jf E]
    {f : ℝ → E} {s : Set ℝ} {C : ℝ≥0} (hf : HasConstantSpeedOnWith f s C) :
    Ja C f s := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · simpa only [edist_comm] using this hy hx (le_of_not_ge hxy)
  calc
    edist (f x) (f y) ≤ eVariationOn f (s ∩ Icc x y) :=
      eVariationOn.edist_le f ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
    _ = ENNReal.ofReal (C * (y - x)) := hf hx hy
    _ = C * edist x y := by
      rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy),
        ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
theorem kJ5 {E : Type*} [Jf E]
    {f : ℝ → E} {s : Set ℝ} {C : ℝ≥0} (hf : Ja C f s)
    {a : ℝ} (ha : a ∈ s) : Ja C (variationOnFromTo f s a) s := by
  have hloc := hf.locallyBoundedVariationOn
  have hmono := variationOnFromTo.monotoneOn hloc ha
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · simpa only [edist_comm] using this hy hx (le_of_not_ge hxy)
  rw [edist_dist, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (hmono hx hy hxy)),
    variationOnFromTo.sub_right hloc ha hy hx,
    variationOnFromTo.eq_of_le f s hxy, ENNReal.ofReal_toReal (hloc x y hx hy)]
  calc
    eVariationOn f (s ∩ Icc x y) ≤ C * eVariationOn id (s ∩ Icc x y) := by
      simpa only [Function.comp_id] using
        hf.comp_eVariationOn_le (g := id) (fun _ hz => hz.1)
    _ ≤ C * eVariationOn id (Icc x y) := by
      gcongr
      exact eVariationOn.mono id inter_subset_right
    _ = C * edist x y := by
      rw [eVariationOn_id_Icc, edist_dist, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hxy)]
theorem sGy {E : Type*} [Jf E]
    {f : ℝ → E} {s : Set ℝ} (hf : LocallyBoundedVariationOn f s)
    {a : ℝ} (ha : a ∈ s) :
    Ja 1 (naturalParameterization f s a) (variationOnFromTo f s a '' s) :=
  sOK (has_unit_speed_naturalParameterization f hf ha)
theorem sOI {E : Type*} [Jf E]
    {f : ℝ → E} {s : Set ℝ} {phi : ℝ → ℝ} (jw : MonotoneOn phi s)
    {C : ℝ≥0} (hf : Ja C (f ∘ phi) s) {a : ℝ} (ha : a ∈ s) :
    Ja C (fun x => variationOnFromTo f (phi '' s) (phi a) (phi x)) s := by
  have zO := kJ5 hf ha
  intro x hx y hy
  change edist (variationOnFromTo f (phi '' s) (phi a) (phi x))
    (variationOnFromTo f (phi '' s) (phi a) (phi y)) ≤ _
  rw [← variationOnFromTo.comp_eq_of_monotoneOn f phi jw ha hx,
    ← variationOnFromTo.comp_eq_of_monotoneOn f phi jw ha hy]
  exact zO hx hy
end PoincareMT.q6
end
section
open Filter Asymptotics
open scoped Topology
namespace PoincareMT.q6
variable {E F G : Type*}
  [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F]
  [Qb G] [Qc ℝ G]
theorem sPa {f : ℝ → F} {g : ℝ → G}
    {x C : ℝ} (hf : HasDerivAt f 0 x)
    (hbound : ∀ᶠ y in 𝓝 x, ‖g y - g x‖ ≤ C * ‖f y - f x‖) :
    HasDerivAt g 0 x := by
  have cQ : (fun y => f y - f x) =o[𝓝 x] (fun y => y - x) := by
    simpa only [smul_zero, sub_zero] using hf.isLittleO
  have aPA : (fun y => g y - g x) =O[𝓝 x] (fun y => f y - f x) :=
    IsBigO.of_bound C hbound
  apply HasDerivAt.of_isLittleO
  simpa only [smul_zero, sub_zero] using aPA.trans_isLittleO cQ
theorem sPb {f : E → F} {g : E → G}
    {x : E} {C : ℝ} (hf : Qu ℝ f x)
    (hbound : ∀ᶠ y in 𝓝 x, ‖g y - g x‖ ≤ C * ‖f y - f x‖)
    {v : E} (hv : fderiv ℝ f x v = 0) : fderiv ℝ g x v = 0 := by
  by_cases hg : Qu ℝ g x
  · let delta := fun t : ℝ => x + t • v
    have hd : HasDerivAt delta v 0 := by
      simpa +instances only [one_smul] using!
        ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd0 : delta 0 = x := by simp [delta]
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (delta 0) := by
      simpa only [hd0] using hf.hasFDerivAt
    have hg0 : HasFDerivAt g (fderiv ℝ g x) (delta 0) := by
      simpa only [hd0] using hg.hasFDerivAt
    have hfd : HasDerivAt (f ∘ delta) 0 0 := by
      simpa only [hv] using hf0.comp_hasDerivAt 0 hd
    have hgd : HasDerivAt (g ∘ delta) (fderiv ℝ g x v) 0 := by
      exact hg0.comp_hasDerivAt 0 hd
    have hb : ∀ᶠ t in 𝓝 (0 : ℝ),
        ‖(g ∘ delta) t - (g ∘ delta) 0‖ ≤ C * ‖(f ∘ delta) t - (f ∘ delta) 0‖ := by
      filter_upwards [hd.continuousAt.tendsto.eventually (hd0.symm ▸ hbound)] with t ht
      simpa only [Function.comp_apply, hd0] using ht
    exact hgd.unique (sPa hfd hb)
  · rw [fderiv_zero_of_not_differentiableAt hg]
    exact zero_apply _
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold
namespace PoincareMT.q6
theorem sGD
    {E E' F H M : Type*} [Qb E] [Qc ℝ E]
    [Qb E'] [Qc ℝ E']
    [Qb F] [Qc ℝ F] [Qa H]
    {I : Qg ℝ F H} [Qa M] [Qi H M]
    (f : E' → M) (e : E ≃L[ℝ] E') (z : E) :
    mfderiv 𝓘(ℝ, E) I (fun x => f (e x)) z =
      (mfderiv 𝓘(ℝ, E') I f (e z)).comp e.toContinuousLinearMap := by
  have he : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') e z e.toContinuousLinearMap :=
    e.hasFDerivAt.hasMFDerivAt
  by_cases hf : Qx 𝓘(ℝ, E') I f (e z)
  · change mfderiv 𝓘(ℝ, E) I (f ∘ e) z = _
    erw [mfderiv_comp z hf he.mdifferentiableAt, he.mfderiv]
  · have hcomp : ¬Qx 𝓘(ℝ, E) I (fun x => f (e x)) z := by
      intro h
      have wL := h.comp_of_eq (e z) e.symm.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
        (e.symm_apply_apply z)
      apply hf
      simpa only [Function.comp_def, e.apply_symm_apply] using wL
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp, mfderiv_zero_of_not_mdifferentiableAt hf,
      ContinuousLinearMap.zero_comp]
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold
namespace PoincareMT.q6
theorem sHd
    {E F H M : Type*} [Qb E] [Qc ℝ E]
    [Qb F] [Qc ℝ F] [Qa H]
    {I : Qg ℝ F H} [Qa M] [Qi H M]
    (f : E → M) (c : ℝ) (z : E) :
    mfderiv 𝓘(ℝ, E) I (fun x => f (c • x)) z =
      c • mfderiv 𝓘(ℝ, E) I f (c • z) := by
  have hs (a : ℝ) (x : E) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
      (fun y : E => a • y) x (a • ContinuousLinearMap.id ℝ E) :=
    ((hasFDerivAt_id x).const_smul a).hasMFDerivAt
  by_cases hc : c = 0
  · subst c
    have heq : (fun x : E => f ((0 : ℝ) • x)) = (fun _ : E => f 0) := by
      funext x
      rw [zero_smul]
    simp only [zero_smul]
    rw [heq]
    exact mfderiv_const
  by_cases hf : Qx 𝓘(ℝ, E) I f (c • z)
  · change mfderiv 𝓘(ℝ, E) I (f ∘ (fun x => c • x)) z = _
    erw [mfderiv_comp z hf (hs c z).mdifferentiableAt, (hs c z).mfderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
    rfl
  · have hcomp : ¬Qx 𝓘(ℝ, E) I (fun x => f (c • x)) z := by
      intro h
      have wL := h.comp_of_eq (c • z) (hs c⁻¹ (c • z)).mdifferentiableAt
        (show c⁻¹ • (c • z) = z by simp [hc])
      apply hf
      simpa only [Function.comp_def, smul_inv_smul₀ hc] using wL
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp, mfderiv_zero_of_not_mdifferentiableAt hf,
      smul_zero]
end PoincareMT.q6
end
section
open Filter
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {P Q E : Type*}
  [Qb P] [Qc ℝ P]
  [Qb Q] [Qc ℝ Q]
  [Qb E] [Qc ℝ E]
theorem ckt {u : P → E} {z : P} (hu : Jb ℝ 2 u z) (v w : P) :
    fderiv ℝ (fun q => fderiv ℝ u q w) z v = fderiv ℝ (fderiv ℝ u) z v w := by
  rw [fderiv_clm_apply
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    (differentiableAt_const w)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
theorem dj9 {u : Q → E} {φ : P → Q} {z : P}
    (hu : Jb ℝ 2 u (φ z)) (hφ : Jb ℝ 2 φ z) (v w : P) :
    fderiv ℝ (fderiv ℝ (u ∘ φ)) z v w =
      fderiv ℝ (fderiv ℝ u) (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w) +
        fderiv ℝ u (φ z) (fderiv ℝ (fderiv ℝ φ) z v w) := by
  have hud := hu.differentiableAt (by simp)
  have hφd := hφ.differentiableAt (by simp)
  have hdu := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hdφ := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have he : (fun q => fderiv ℝ (u ∘ φ) q w) =ᶠ[𝓝 z]
      (fun q => fderiv ℝ u (φ q) (fderiv ℝ φ q w)) := by
    filter_upwards [hφ.eventually (by norm_num),
      hφ.continuousAt.eventually (hu.eventually (by norm_num))] with q hq hqu
    rw [fderiv_comp q (hqu.differentiableAt (by simp))
      (hq.differentiableAt (by simp))]
    rfl
  have hc := (hdu.hasFDerivAt.comp z hφd.hasFDerivAt).clm_apply
    (hdφ.hasFDerivAt.clm_apply (hasFDerivAt_const w z))
  change Jk (fun q => fderiv ℝ u (φ q) (fderiv ℝ φ q w)) _ z at hc
  rw [← ckt (hu.comp z hφ) v w, he.fderiv_eq, hc.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add]
  exact add_comm _ _
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped ContDiff Topology
namespace PoincareMT.q6
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F]
theorem sPd {f g : E → F} {p : E}
    (h : f =ᶠ[𝓝 p] g) (u v : E) :
    fderiv ℝ (fun q => fderiv ℝ f q u) p v =
      fderiv ℝ (fun q => fderiv ℝ g q u) p v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 p] fderiv ℝ g := h.fderiv
  have heq : (fun q => fderiv ℝ f q u) =ᶠ[𝓝 p] (fun q => fderiv ℝ g q u) :=
    h'.mono fun q hq => congrArg (fun L => L u) hq
  rw [heq.fderiv_eq]
theorem sPe {f g : E → F} {p : E}
    (hf : Jb ℝ 2 f p) (hg : Jb ℝ 2 g p) (u v : E) :
    fderiv ℝ (fun q => fderiv ℝ (fun r => f r - g r) q u) p v =
      fderiv ℝ (fun q => fderiv ℝ f q u) p v -
        fderiv ℝ (fun q => fderiv ℝ g q u) p v := by
  have heq : (fun q => fderiv ℝ (fun r => f r - g r) q u) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ f q u - fderiv ℝ g q u) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with q hfq hgq
    rw [fderiv_fun_sub (hfq.differentiableAt (by norm_num))
      (hgq.differentiableAt (by norm_num)), sub_apply]
  have hdf : Qu ℝ (fun q => fderiv ℝ f q u) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hdg : Qu ℝ (fun q => fderiv ℝ g q u) p :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  rw [heq.fderiv_eq, fderiv_fun_sub hdf hdg, sub_apply]
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped ContDiff Topology
namespace PoincareMT.q6
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem jh5 {a : E → ℝ} {p : E}
    (ha : Jb ℝ 2 a p) (hp : a p ≠ 0) (v : E) :
    fderiv ℝ (fun q => fderiv ℝ (fun r => Real.log (a r)) q v) p v =
      fderiv ℝ (fun q => fderiv ℝ a q v) p v / a p -
        (fderiv ℝ a p v) ^ 2 / (a p) ^ 2 := by
  have hda : Jb ℝ 1 (fun q => fderiv ℝ a q v) p :=
    (ha.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have heq : (fun q => fderiv ℝ (fun r => Real.log (a r)) q v) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ a q v / a q) := by
    filter_upwards [ha.eventually (by norm_num), ha.continuousAt.eventually_ne hp]
      with q hq hnq
    rw [((hq.differentiableAt (by norm_num)).hasFDerivAt.log hnq).fderiv]
    simp only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hd := (hda.differentiableAt (by norm_num)).hasFDerivAt.mul
    ((hasDerivAt_inv hp).comp_hasFDerivAt p (ha.differentiableAt (by norm_num)).hasFDerivAt)
  dsimp only [Pi.mul_apply, Function.comp_def] at hd
  change Jk (fun q => fderiv ℝ a q v * (a q)⁻¹) _ p at hd
  rw [heq.fderiv_eq]
  simp only [div_eq_mul_inv]
  rw [hd.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring
end PoincareMT.q6
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace PoincareMT.q6
theorem sOW
    {X : Type*} [Qq X] {mu : Measure X}
    {F : ℝ → X → ℝ} {F' bound : X → ℝ} {J : Set ℝ} {t : ℝ}
    [NeBot (𝓝[J \ {t}] t)]
    (hF : ∀ s : ℝ, Integrable (F s) mu) (hbound : Integrable bound mu)
    (hlip : ∀ᵐ x ∂mu, ∀ s ∈ J, ‖F s x - F t x‖ ≤ bound x * ‖s - t‖)
    (hdiff : ∀ᵐ x ∂mu, Qs (fun s => F s x) (F' x) J t) :
    Integrable F' mu ∧
      Qs (fun s => ∫ x, F s x ∂mu) (∫ x, F' x ∂mu) J t := by
  let Q := fun s x => slope (fun r => F r x) t s
  have hmeas (s : ℝ) : AEStronglyMeasurable (Q s) mu := by
    exact ((hF s).aestronglyMeasurable.sub (hF t).aestronglyMeasurable).const_smul (s - t)⁻¹
  have hlim : ∀ᵐ x ∂mu, Tendsto (fun s => Q s x) (𝓝[J \ {t}] t) (𝓝 (F' x)) :=
    hdiff.mono fun _ hx => hasDerivWithinAt_iff_tendsto_slope.mp hx
  have hquot (x : X) (hx : ∀ s ∈ J, ‖F s x - F t x‖ ≤ bound x * ‖s - t‖)
      {s : ℝ} (hs : s ∈ J \ {t}) : ‖Q s x‖ ≤ bound x := by
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hs.2
    simp only [Q, slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv,
      ← div_eq_inv_mul]
    exact (div_le_iff₀ (abs_pos.mpr hst)).mpr (hx s hs.1)
  have sOX : AEStronglyMeasurable F' mu :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[J \ {t}] t) hmeas hlim
  have sOY : ∀ᵐ x ∂mu, ‖F' x‖ ≤ bound x := by
    filter_upwards [hlip, hlim] with x hx abE
    apply le_of_tendsto abE.norm
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hquot x hx hs
  refine ⟨hbound.mono' sOX sOY, ?_⟩
  have abE := tendsto_integral_filter_of_dominated_convergence bound
    (Filter.Eventually.of_forall hmeas)
    (show ∀ᶠ s in 𝓝[J \ {t}] t, ∀ᵐ x ∂mu, ‖Q s x‖ ≤ bound x from by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hlip.mono fun x hx => hquot x hx hs)
    hbound hlim
  have hswap (s : ℝ) : (∫ x, Q s x ∂mu) = slope (fun r => ∫ x, F r x ∂mu) t s := by
    simp only [Q, slope_def_module, integral_smul, integral_sub (hF s) (hF t)]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simpa only [hswap] using abE
end PoincareMT.q6
end
section
namespace PoincareMT.q6
variable {A v : ℝ → ℝ} {a b c : ℝ}
theorem nUT
    (hderiv : ∀ t ∈ Set.Icc a b, Qs A (v t) (Set.Icc a b) t)
    (hbound : ∀ t ∈ Set.Icc a b, v t ≤ c * A t) (anchor : ℝ) :
    AntitoneOn (fun t => Real.exp (-c * (t - anchor)) * A t) (Set.Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Qs (fun t => Real.exp (-c * (t - anchor)) * A t)
        (Real.exp (-c * (t - anchor)) * (v t - c * A t)) (Set.Icc a b) t := by
    convert! ((((hasDerivAt_id t).sub_const anchor).const_mul (-c)).exp.hasDerivWithinAt.mul
      (hderiv t ht)) using 1
    dsimp only [id, Pi.neg_apply]
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
  intro t ht
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (sub_nonpos.mpr (hbound t (interior_subset ht)))
theorem sOE
    (hderiv : ∀ t ∈ Set.Icc a b, Qs A (v t) (Set.Icc a b) t)
    (hbound : ∀ t ∈ Set.Icc a b, -c * A t ≤ v t) (anchor : ℝ) :
    MonotoneOn (fun t => Real.exp (c * (t - anchor)) * A t) (Set.Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Qs (fun t => Real.exp (c * (t - anchor)) * A t)
        (Real.exp (c * (t - anchor)) * (v t + c * A t)) (Set.Icc a b) t := by
    convert! ((((hasDerivAt_id t).sub_const anchor).const_mul c).exp.hasDerivWithinAt.mul
      (hderiv t ht)) using 1
    dsimp only [id, Pi.neg_apply]
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
  intro t ht
  apply mul_nonneg (Real.exp_pos _).le
  have h := hbound t (interior_subset ht)
  linarith
theorem nUU
    (hderiv : ∀ t ∈ Set.Icc a b, Qs A (v t) (Set.Icc a b) t)
    (hbound : ∀ t ∈ Set.Icc a b, v t ≤ c * A t)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    A t ≤ Real.exp (c * (t - s)) * A s := by
  have h := nUT hderiv hbound s hs ht hst
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (c * (t - s))).le
  have he : Real.exp (c * (t - s)) * Real.exp (-c * (t - s)) = 1 := by
    rw [← Real.exp_add, show c * (t - s) + -c * (t - s) = 0 by ring, Real.exp_zero]
  rwa [← mul_assoc, he, one_mul] at h'
theorem sOF
    (hderiv : ∀ t ∈ Set.Icc a b, Qs A (v t) (Set.Icc a b) t)
    (hbound : ∀ t ∈ Set.Icc a b, -c * A t ≤ v t)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    A s ≤ Real.exp (c * (t - s)) * A t := by
  simpa only [sub_self, mul_zero, Real.exp_zero, one_mul] using
    sOE hderiv hbound s hs ht hst
theorem nUV
    (hderiv : ∀ t ∈ Set.Icc a b, Qs A (v t) (Set.Icc a b) t)
    (hbound : ∀ t ∈ Set.Icc a b, |v t| ≤ c * A t)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    A t ≤ Real.exp (c * |t - s|) * A s := by
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact nUU hderiv (fun t ht => (abs_le.mp (hbound t ht)).2)
      hs ht hst
  · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    exact sOF hderiv (fun t ht => by
      simpa only [neg_mul] using (abs_le.mp (hbound t ht)).1) ht hs hts
end PoincareMT.q6
end
section
open scoped BigOperators
namespace PoincareMT.q6
theorem nU9 (G H : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, (G⁻¹) i j * H j i) =
      (H 0 0 * G 1 1 + G 0 0 * H 1 1 - H 0 1 * G 1 0 - G 0 1 * H 1 0) /
        Matrix.det G := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
theorem sPf {G : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {H : Matrix (Fin 2) (Fin 2) ℝ} {J : Set ℝ} {t : ℝ}
    (hG : ∀ i j, Qs (fun s => G s i j) (H i j) J t)
    (hpos : 0 < Matrix.det (G t)) :
    Qs (fun s => Real.sqrt (Matrix.det (G s)))
      (((∑ i : Fin 2, ∑ j : Fin 2, ((G t)⁻¹) i j * H j i) / 2) *
        Real.sqrt (Matrix.det (G t))) J t := by
  have hdet : Qs (fun s => Matrix.det (G s))
      (H 0 0 * G t 1 1 + G t 0 0 * H 1 1 - H 0 1 * G t 1 0 - G t 0 1 * H 1 0) J t := by
    convert! ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0)) using 1
    · funext s
      exact Matrix.det_fin_two (G s)
    · ring
  convert hdet.sqrt hpos.ne' using 1
  rw [nU9]
  have yT : Real.sqrt (Matrix.det (G t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have aek := Real.sq_sqrt hpos.le
  field_simp
  rw [aek]
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
namespace PoincareMT.q6
local notation "E" => EuclideanSpace ℝ (Fin 2)
theorem sQa
    {a b : E → ℝ} {z : ℂ}
    (ha : Qu ℝ a (Complex.orthonormalBasisOneI.repr z))
    (hb : Qu ℝ b (Complex.orthonormalBasisOneI.repr z))
    (h1 : fderiv ℝ a (Complex.orthonormalBasisOneI.repr z)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      fderiv ℝ b (Complex.orthonormalBasisOneI.repr z)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    (h2 : fderiv ℝ a (Complex.orthonormalBasisOneI.repr z)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      -fderiv ℝ b (Complex.orthonormalBasisOneI.repr z)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)) :
    Qu ℂ (fun w => (a (Complex.orthonormalBasisOneI.repr w) : ℂ) +
      Complex.I * (b (Complex.orthonormalBasisOneI.repr w) : ℂ)) z := by
  let L := Complex.orthonormalBasisOneI.repr.toContinuousLinearMap
  have hL1 : L 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> simp [L, Complex.orthonormalBasisOneI_repr_apply,
      EuclideanSpace.basisFun_apply]
  have hLI : L Complex.I = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [L, Complex.orthonormalBasisOneI_repr_apply,
      EuclideanSpace.basisFun_apply]
  have hA := Complex.ofRealCLM.hasFDerivAt.comp z (ha.hasFDerivAt.comp z L.hasFDerivAt)
  have hB := Complex.ofRealCLM.hasFDerivAt.comp z (hb.hasFDerivAt.comp z L.hasFDerivAt)
  have hd := hA.add (hB.const_smul Complex.I)
  dsimp only [Function.comp_def, Complex.ofRealCLM_apply, smul_eq_mul] at hd
  change Jk (fun w => (a (Complex.orthonormalBasisOneI.repr w) : ℂ) +
    Complex.I * (b (Complex.orthonormalBasisOneI.repr w) : ℂ)) _ z at hd
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_apply, smul_eq_mul, hL1, hLI, h1, h2, Complex.ofReal_neg]
  rw [mul_add, ← mul_assoc, Complex.I_mul_I]
  ring
end PoincareMT.q6
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace PoincareMT.q6
variable {X E : Type*} [Qq X] {mu : Measure X}
  [Qb E] [Qc ℝ E]
  [Qq E] [Jj E]
def eIJ (F : X → E → ℝ) (u : Lp E 2 mu) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (F x (u x)) ∂mu
omit [Qc ℝ E] in
theorem jif (F : X → E → ℝ)
    (hF : Jc (Function.uncurry F)) (u : Lp E 2 mu) :
    AEMeasurable (fun x => ENNReal.ofReal (F x (u x))) mu := by
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    (hF.comp_aemeasurable (aemeasurable_id.prodMk (Lp.aestronglyMeasurable u).aemeasurable))
theorem sQc (F : X → E → ℝ)
    (hF : Jc (Function.uncurry F))
    (hc : ∀ x, ConvexOn ℝ univ (F x)) (C : ℝ≥0∞) :
    Convex ℝ {u : Lp E 2 mu | eIJ F u ≤ C} := by
  intro u hu v hv a b ha hb hab
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  calc
    eIJ F (a • u + b • v) ≤
        ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (F x (u x)) +
          ENNReal.ofReal b * ENNReal.ofReal (F x (v x)) ∂mu := by
      apply lintegral_mono_ae
      filter_upwards [Lp.coeFn_add (a • u) (b • v),
        Lp.coeFn_smul a u, Lp.coeFn_smul b v] with x hadd hau hbv
      rw [hadd, Pi.add_apply, hau, hbv, Pi.smul_apply, Pi.smul_apply]
      calc
        ENNReal.ofReal (F x (a • u x + b • v x)) ≤
            ENNReal.ofReal (a * F x (u x) + b * F x (v x)) :=
          ENNReal.ofReal_le_ofReal ((hc x).2 (mem_univ _) (mem_univ _) ha hb hab)
        _ ≤ _ := by
          grw [ENNReal.ofReal_add_le]
          rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    _ = ENNReal.ofReal a * eIJ F u +
        ENNReal.ofReal b * eIJ F v := by
      rw [lintegral_add_left' ((jif F hF u).const_mul _)]
      rw [lintegral_const_mul'' _ (jif F hF u),
        lintegral_const_mul'' _ (jif F hF v)]
      rfl
    _ ≤ ENNReal.ofReal a * C + ENNReal.ofReal b * C :=
      add_le_add (mul_le_mul' le_rfl hu) (mul_le_mul' le_rfl hv)
    _ = C := by rw [← add_mul, hab', one_mul]
omit [Qc ℝ E] in
theorem sQd (F : X → E → ℝ)
    (hF : Jc (Function.uncurry F))
    (hc : ∀ x, Qh (F x)) (C : ℝ≥0∞) :
    IsClosed {u : Lp E 2 mu | eIJ F u ≤ C} := by
  apply IsSeqClosed.isClosed
  intro u v hu huv
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  have hlim : ∀ᵐ x ∂mu, Tendsto
      (fun n => ENNReal.ofReal (F x (u (k n) x))) atTop
      (𝓝 (ENNReal.ofReal (F x (v x)))) := by
    filter_upwards [hk] with x hx
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hc x).continuousAt.tendsto.comp hx)
  calc
    eIJ F v =
        ∫⁻ x, liminf (fun n => ENNReal.ofReal (F x (u (k n) x))) atTop ∂mu := by
      apply lintegral_congr_ae
      exact hlim.mono fun x hx => hx.liminf_eq.symm
    _ ≤ liminf (fun n => eIJ F (u (k n))) atTop :=
      lintegral_liminf_le' (fun n => jif F hF (u (k n)))
    _ ≤ C := liminf_le_of_le (by isBoundedDefault) fun r hr => by
      obtain ⟨n, hn⟩ := hr.exists
      exact hn.trans (hu (k n))
theorem sQe (F : X → E → ℝ)
    (hF : Jc (Function.uncurry F))
    (hcont : ∀ x, Qh (F x)) (hc : ∀ x, ConvexOn ℝ univ (F x))
    {u : ℕ → Lp E 2 mu} {v : Lp E 2 mu}
    (hw : ∀ L : StrongDual ℝ (Lp E 2 mu),
      Tendsto (fun n => L (u n)) atTop (𝓝 (L v)))
    {C : ℝ≥0∞} (hC : ∀ᶠ n in atTop, eIJ F (u n) ≤ C) :
    eIJ F v ≤ C := by
  by_contra hv
  obtain ⟨L, r, hr, hrv⟩ := geometric_hahn_banach_closed_point
    (sQc F hF hc C)
    (sQd F hF hcont C) hv
  have hle : ∀ᶠ n in atTop, L (u n) ≤ r := hC.mono fun n hn => (hr (u n) hn).le
  exact hrv.not_ge (le_of_tendsto (hw L) hle)
end PoincareMT.q6
end
end
section
namespace PoincareMT.q6
local notation "E" => EuclideanSpace ℝ (Fin 2)
theorem sQb (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v w, B v w = B w v)
    (ayt : B (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      B (EuclideanSpace.basisFun (Fin 2) ℝ 1) (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    (horth : B (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0)
    (v w : E) :
    B v w = B (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0) *
      inner ℝ v w := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have aae (x : E) : x = x 0 • e 0 + x 1 • e 1 := by
    simpa only [e, Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using (e.sum_repr x).symm
  have ano : B (e 1) (e 0) = 0 := (hB _ _).trans horth
  calc
    B v w = (v 0 * w 0 + v 1 * w 1) * B (e 0) (e 0) := by
      conv_lhs => rw [aae v, aae w]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [horth, ano, ← ayt]
      ring
    _ = _ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial]
      ring
end PoincareMT.q6
end
section
open Set Filter Bornology
open scoped Topology
namespace PoincareMT.q6
theorem sP9 {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z, ‖f z‖ ≤ C / (‖z‖ ^ 2 + 4) ^ 2) (z : ℂ) : f z = 0 := by
  have hb : IsBounded (range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    refine (hbound w).trans (div_le_self hC ?_)
    nlinarith [sq_nonneg ‖w‖]
  have hden : Tendsto (fun r : ℝ => (r ^ 2 + 4) ^ 2) atTop atTop := by
    apply tendsto_atTop_mono (f := fun r : ℝ => r) _ tendsto_id
    intro r
    nlinarith [sq_nonneg (r - 1), sq_nonneg r, sq_nonneg (r ^ 2 + 3)]
  have hlim : Tendsto (fun r : ℝ => C / (r ^ 2 + 4) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto (b := atTop) tendsto_const_nhds hlim
  exact Eventually.of_forall fun r : ℝ => by
    rw [hf.apply_eq_apply_of_bounded hb z (r : ℂ)]
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hbound (r : ℂ)
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold Topology
universe u
namespace PoincareMT.q6
theorem sP7 {E : Type*}
    [Qb E] [Qc ℝ E]
    {n : ℕ} {M : Type u} [Qa M]
    [Qi (Qe ℝ (Fin n)) M] [Qt (𝓡 n) 1 M]
    {f : E → M} (hf : MDifferentiable 𝓘(ℝ, E) (𝓡 n) f)
    (hzero : ∀ x, mfderiv 𝓘(ℝ, E) (𝓡 n) f x = 0) (x y : E) : f x = f y := by
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    let c := extChartAt (𝓡 n) (f p)
    have hO : IsOpen (f ⁻¹' c.source) := hf.continuous.isOpen_preimage _
      (isOpen_extChartAt_source (f p))
    have hp : p ∈ f ⁻¹' c.source := mem_extChartAt_source _
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hp)
    have hdc (q : E) (hq : q ∈ Metric.ball p r) :
        Qx (𝓡 n) (𝓡 n) c (f q) := by
      have hs : Ql (𝓡 n) (𝓡 n) 1 c (f q) :=
        contMDiffAt_extChartAt' (x := f p) (n := 1) (by
          simpa only [c, Set.mem_preimage, extChartAt_source] using hsub hq)
      exact hs.mdifferentiableAt (by simp)
    have hd (q : E) (hq : q ∈ Metric.ball p r) :
        Qu ℝ (c ∘ f) q := ((hdc q hq).comp q (hf q)).differentiableAt
    have hz (q : E) (hq : q ∈ Metric.ball p r) : fderiv ℝ (c ∘ f) q = 0 := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp q (hdc q hq) (hf q), hzero]
      ext w
      change mfderiv (𝓡 n) (𝓡 n) c (f q) 0 = 0
      exact map_zero _
    filter_upwards [Metric.ball_mem_nhds p hr] with q hq
    have heq := (convex_ball p r).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hd z hz).differentiableWithinAt)
      (fun z aYy => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball aYy]
        exact hz z aYy) hq (Metric.mem_ball_self hr)
    exact c.injOn (hsub hq) hp heq
  exact hlc.apply_eq_of_preconnectedSpace x y
end PoincareMT.q6
end
section
open Set
namespace PoincareMT.q6
theorem sO9 {E : Type*} [Qb E] [ProperSpace E]
    {u : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : Qj u (Metric.closedBall 0 R))
    (hnonneg : ∀ x ∈ Metric.closedBall 0 R, 0 ≤ u x) (hzero : 0 < u 0) :
    ∃ (p : E) (s : ℝ), 0 < s ∧ s ≤ R / 2 ∧ 0 < u p ∧
      Metric.closedBall p s ⊆ Metric.ball 0 R ∧
      R ^ 2 * u 0 ≤ 4 * s ^ 2 * u p ∧
      ∀ x ∈ Metric.closedBall p s, u x ≤ 4 * u p := by
  let F : E → ℝ := fun x => (R - ‖x‖) ^ 2 * u x
  have h0 : (0 : E) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hR.le
  have hF : Qj F (Metric.closedBall 0 R) :=
    ((continuousOn_const.sub continuous_norm.continuousOn).pow 2).mul hu
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn ⟨0, h0⟩ hF
  have hpR : ‖p‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hp
  have hFp : R ^ 2 * u 0 ≤ (R - ‖p‖) ^ 2 * u p := by
    simpa only [F, norm_zero, sub_zero] using (show F 0 ≤ F p from hmax h0)
  have bxp : 0 < (R - ‖p‖) ^ 2 * u p :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos hR) hzero) hFp
  have hpd : ‖p‖ < R := by
    apply lt_of_le_of_ne hpR
    intro heq
    rw [heq, sub_self, zero_pow (by norm_num), zero_mul] at bxp
    exact (lt_irrefl 0 bxp)
  have hup : 0 < u p := by
    by_contra h
    have := hnonneg p hp
    have heq : u p = 0 := le_antisymm (le_of_not_gt h) this
    exact (lt_irrefl (0 : ℝ)) (by simpa only [heq, mul_zero] using bxp)
  let s : ℝ := (R - ‖p‖) / 2
  have hs : 0 < s := by dsimp only [s]; linarith
  have hsR : s ≤ R / 2 := by dsimp only [s]; linarith [norm_nonneg p]
  have hnorm (x : E) (hx : x ∈ Metric.closedBall p s) : ‖x‖ ≤ ‖p‖ + s := by
    have hd : ‖x - p‖ ≤ s := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have ht : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - p) p
    linarith
  have hsub : Metric.closedBall p s ⊆ Metric.ball 0 R := by
    intro x hx
    have hxnorm := hnorm x hx
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp only [s] at hxnorm
    linarith
  refine ⟨p, s, hs, hsR, hup, hsub, ?_, ?_⟩
  · dsimp only [s]
    nlinarith only [hFp]
  · intro x hx
    have hxR := Metric.ball_subset_closedBall (hsub hx)
    have hux := hnonneg x hxR
    have hm : (R - ‖x‖) ^ 2 * u x ≤ (R - ‖p‖) ^ 2 * u p := hmax hxR
    have aeYf : s ≤ R - ‖x‖ := by
      have hn := hnorm x hx
      dsimp only [s] at *
      linarith
    have hsq : s ^ 2 ≤ (R - ‖x‖) ^ 2 := by nlinarith
    have hb := mul_le_mul_of_nonneg_right hsq hux
    have hpe : (R - ‖p‖) ^ 2 = 4 * s ^ 2 := by dsimp only [s]; ring
    rw [hpe] at hm
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp (by nlinarith only [hb, hm])
end PoincareMT.q6
end
section
namespace PoincareMT.q6
theorem sGL {E X : Type*} [Qa E] [Qa X]
    [Qn E] [Qv E]
    {p : E → X} (hp : IsCoveringMap p) (e : X ≃ₜ X)
    (a b : E) (hab : p b = e (p a)) :
    ∃ H : E ≃ₜ E, H a = b ∧ ∀ x, p (H x) = e (p x) := by
  let f : C(E, X) := ⟨e ∘ p, e.continuous.comp hp.continuous⟩
  let g : C(E, X) := ⟨e.symm ∘ p, e.symm.continuous.comp hp.continuous⟩
  obtain ⟨F, ⟨hFa, hF⟩, _⟩ := hp.existsUnique_continuousMap_lifts f a b hab
  have hba : p a = g b := by
    change p a = e.symm (p b)
    rw [hab, e.symm_apply_apply]
  obtain ⟨G, ⟨hGb, hG⟩, _⟩ := hp.existsUnique_continuousMap_lifts g b a hba
  have hFx (x : E) : p (F x) = e (p x) := congrFun hF x
  have hGx (x : E) : p (G x) = e.symm (p x) := congrFun hG x
  have hGF : G ∘ F = id := by
    refine hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_ a ?_
    · funext x
      change p (G (F x)) = p x
      rw [hGx, hFx, e.symm_apply_apply]
    · change G (F a) = a
      rw [hFa, hGb]
  have hFG : F ∘ G = id := by
    refine hp.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_ b ?_
    · funext x
      change p (F (G x)) = p x
      rw [hFx, hGx, e.apply_symm_apply]
    · change F (G b) = b
      rw [hGb, hFa]
  exact ⟨{ toFun := F
           invFun := G
           left_inv := fun x => congrFun hGF x
           right_inv := fun x => congrFun hFG x
           continuous_toFun := F.continuous
           continuous_invFun := G.continuous }, hFa, hFx⟩
end PoincareMT.q6
end
section
open Set
namespace PoincareMT.q6
theorem sJH
    {X Y : Type*} [Qa X] [Qa Y]
    {F : ℝ × X → Y} {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Ioo (-ε) ε)
    (hF : Qj F (Ioo (-ε) ε ×ˢ univ))
    (h0 : Qh (fun x => F (0, x))) (h1 : Qh (fun x => F (s, x))) :
    ContinuousMap.Homotopic (⟨fun x => F (0, x), h0⟩ : ContinuousMap X Y)
      (⟨fun x => F (s, x), h1⟩ : ContinuousMap X Y) := by
  refine ⟨{
    toFun := fun q => F ((q.1 : ℝ) * s, q.2)
    continuous_toFun := ?_
    map_zero_left := by intro x; simp
    map_one_left := by intro x; simp }⟩
  apply hF.comp_continuous
    (((continuous_subtype_val.comp continuous_fst).mul_const s).prodMk continuous_snd)
  intro q
  refine ⟨?_, mem_univ q.2⟩
  change (q.1 : ℝ) * s ∈ Ioo (-ε) ε
  have nW := q.1.property.1
  have apz := q.1.property.2
  by_cases hsign : 0 ≤ s
  · constructor <;> nlinarith [hs.1, hs.2]
  · constructor <;> nlinarith [hs.1, hs.2]
end PoincareMT.q6
end
section
open Filter MeasureTheory
open scoped Topology
namespace PoincareMT.q6
variable {X : Type*} [Qq X] {μ : Measure X} {f g : X → ℝ}
theorem kMa
    (hf : AEMeasurable f μ) (hpos : ∀ᵐ x ∂μ, 0 < f x) (hg : Integrable g μ) :
    Tendsto (fun m : ℕ => ∫ x, (f x / (f x + 1 / ((m : ℝ) + 1))) * g x ∂μ)
      atTop (𝓝 (∫ x, g x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
  · intro m
    exact ((hf.div (hf.add aemeasurable_const)).aestronglyMeasurable).mul
      hg.aestronglyMeasurable
  · exact hg.norm
  · intro m
    filter_upwards [hpos] with x hx
    have he : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hq0 : 0 ≤ f x / (f x + 1 / ((m : ℝ) + 1)) := by positivity
    have hq1 : f x / (f x + 1 / ((m : ℝ) + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right he.le)
    rw [norm_mul, Real.norm_of_nonneg hq0]
    exact mul_le_of_le_one_left (norm_nonneg _) hq1
  · filter_upwards [hpos] with x hx
    have hlim := (tendsto_const_nhds (x := f x)).div
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
      (by simpa using hx.ne')
    simpa [hx.ne'] using hlim.mul_const (g x)
theorem sOH [IsFiniteMeasure μ]
    (hf : AEMeasurable f μ) (hpos : ∀ᵐ x ∂μ, 0 < f x) (hg : Integrable g μ)
    (hineq : ∀ ε : ℝ, 0 < ε →
      (∫ x, f x / (f x + ε) ∂μ) ≤ ∫ x, (f x / (f x + ε)) * g x ∂μ) :
    μ.real Set.univ ≤ ∫ x, g x ∂μ := by
  have hleft := kMa hf hpos (integrable_const (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul] at hleft
  apply le_of_tendsto_of_tendsto hleft (kMa hf hpos hg)
  exact Eventually.of_forall fun m => hineq _ (by positivity)
theorem nUX {a ε b c q : ℝ}
    (ha : 0 < a) (he : 0 < ε) (hq : 0 ≤ q)
    (hb : q / a + 2 * a - 2 * a * c ≤ b) :
    2 * a / (a + ε) - 2 * a * c / (a + ε) ≤
      b / (a + ε) - q / (a + ε) ^ 2 := by
  have hd : 0 < a + ε := add_pos ha he
  have hq' : q / (a + ε) ≤ q / a :=
    div_le_div_of_nonneg_left hq ha (le_add_of_nonneg_right he.le)
  have h : 2 * a - 2 * a * c ≤ b - q / (a + ε) := by linarith
  have hh := div_le_div_of_nonneg_right h hd.le
  simpa only [sub_div, div_div, pow_two] using hh
end PoincareMT.q6
end
section
open Set Metric
open scoped Convex NNReal ENNReal
attribute [local instance] Classical.propDecidable
namespace PoincareMT.q6
theorem g8q
    {E Y : Type*} [Qb E] [Qc ℝ E] [Jf Y]
    {S : Set E} (hS : Convex ℝ S) (φ : E → ℝ) (hφ : Qj φ S) (r : ℝ)
    {f h : E → Y} {K L : ℝ≥0}
    (hf : Ja K f (S ∩ {x | φ x ≤ r}))
    (hh : Ja L h (S ∩ {x | r ≤ φ x}))
    (heq : ∀ x ∈ S, φ x = r → f x = h x) :
    Ja (max K L) ({x | φ x ≤ r}.piecewise f h) S := by
  have mD {x y : E} (hx : x ∈ S) (hy : y ∈ S)
      (hxr : φ x ≤ r) (hyr : r ≤ φ y) :
      edist (f x) (h y) ≤ (↑(max K L) : ℝ≥0∞) * edist x y := by
    obtain ⟨z, hz, hzr⟩ := (convex_segment x y).isPreconnected.intermediate_value
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      (hφ.mono (hS.segment_subset hx hy)) ⟨hxr, hyr⟩
    have hzS : z ∈ S := hS.segment_subset hx hy hz
    have hdist : edist x z + edist z y = edist x y := by
      simp only [edist_dist]
      rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, dist_add_dist_of_mem_segment hz]
    calc
      edist (f x) (h y) ≤ edist (f x) (f z) + edist (f z) (h y) := edist_triangle _ _ _
      _ = edist (f x) (f z) + edist (h z) (h y) := by rw [heq z hzS hzr]
      _ ≤ K * edist x z + L * edist z y :=
        add_le_add (hf ⟨hx, hxr⟩ ⟨hzS, hzr.le⟩) (hh ⟨hzS, hzr.ge⟩ ⟨hy, hyr⟩)
      _ ≤ (↑(max K L) : ℝ≥0∞) * edist x z + (↑(max K L) : ℝ≥0∞) * edist z y := by
        gcongr
        · exact_mod_cast le_max_left K L
        · exact_mod_cast le_max_right K L
      _ = (↑(max K L) : ℝ≥0∞) * edist x y := by rw [← mul_add, hdist]
  intro x hx y hy
  by_cases hxr : φ x ≤ r <;> by_cases hyr : φ y ≤ r
  · simp only [piecewise, mem_ofPred_eq, if_pos hxr, if_pos hyr]
    apply (hf ⟨hx, hxr⟩ ⟨hy, hyr⟩).trans
    gcongr
    exact_mod_cast le_max_left K L
  · simp only [piecewise, mem_ofPred_eq, if_pos hxr, if_neg hyr]
    exact mD hx hy hxr (le_of_not_ge hyr)
  · simp only [piecewise, mem_ofPred_eq, if_neg hxr, if_pos hyr]
    simpa only [edist_comm] using mD hy hx hyr (le_of_not_ge hxr)
  · simp only [piecewise, mem_ofPred_eq, if_neg hxr, if_neg hyr]
    apply (hh ⟨hx, le_of_not_ge hxr⟩ ⟨hy, le_of_not_ge hyr⟩).trans
    gcongr
    exact_mod_cast le_max_right K L
end PoincareMT.q6
end
section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.q6
theorem nRR {X : Type*} [Qa X] [Qq X]
    (μ : Measure X) {S : Set X} (hS : IsLindelof S) {p : X → Prop}
    (hlocal : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ U → p y) :
    ∀ᵐ y ∂μ, y ∈ S → p y := by
  classical
  choose U hU hp using hlocal
  obtain ⟨T, hT, hcover⟩ := hS.elim_nhds_subcover' U hU
  have hall : ∀ᵐ y ∂μ, ∀ x ∈ T, y ∈ U (x : S) x.property → p y :=
    (ae_ball_iff hT).mpr (fun x _ => hp (x : S) x.property)
  filter_upwards [hall] with y hy hys
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hcover hys)
  obtain ⟨hxT, hyU⟩ := mem_iUnion.mp hx
  exact hy x hxT hyU
theorem sFX
    {X Y : Type*} [Qa X] [Qq X]
    [Qa Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    (μ : Measure X) {S : Set X} (hS : IsLindelof S) {f : X → Y}
    (hlocal : ∀ x ∈ S, ∃ U ∈ 𝓝 x, AEStronglyMeasurable f (μ.restrict U)) :
    AEStronglyMeasurable f (μ.restrict S) := by
  classical
  choose U hU hm using hlocal
  obtain ⟨T, hT, hcover⟩ := hS.elim_nhds_subcover' U hU
  let : Countable T := hT.to_subtype
  have hsub : S ⊆ ⋃ x : T, U x.val x.val.property := by
    intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hcover hy)
    obtain ⟨hxT, hyU⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨x, hxT⟩, hyU⟩
  have hall : AEStronglyMeasurable f (μ.restrict (⋃ x : T, U x.val x.val.property)) :=
    AEStronglyMeasurable.iUnion (fun x : T => hm x.val x.val.property)
  exact hall.mono_measure (Measure.restrict_mono hsub le_rfl)
end PoincareMT.q6
end
section
namespace PoincareMT.q6
theorem sHb {z : ℂ} (hz : z ≠ 0) :
    ∃ theta : ℂ → ℝ, Jb ℝ 1 theta z ∧
      ∀ w : ℂ, (‖w‖ : ℂ) * Complex.exp (theta w * Complex.I) = w := by
  let theta : ℂ → ℝ := fun w => z.arg + (Complex.log (w / z)).im
  refine ⟨theta, ?_, ?_⟩
  · have hlog : Jb ℝ 1 Complex.log (z / z) := by
      rw [div_self hz]
      exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
    have hdiv : Jd ℝ 1 (fun w : ℂ => w / z) := by
      simp only [div_eq_mul_inv]
      fun_prop
    exact contDiffAt_const.add
      (Complex.imCLM.contDiff.contDiffAt.comp z
        (hlog.comp z (f := fun w : ℂ => w / z) hdiv.contDiffAt))
  · intro w
    have hn : (‖w‖ : ℂ) = (‖z‖ : ℂ) * (‖w / z‖ : ℂ) := by
      rw [← Complex.ofReal_mul, ← norm_mul]
      congr 1
      field_simp
    dsimp only [theta]
    rw [Complex.log_im, Complex.ofReal_add, add_mul, Complex.exp_add, hn]
    calc
      _ = ((‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I)) *
          ((‖w / z‖ : ℂ) * Complex.exp ((w / z).arg * Complex.I)) := by ring
      _ = z * (w / z) := by rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = w := by field_simp
end PoincareMT.q6
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.q6
theorem sI8
    {X : Type*} [Qa X] [CompactSpace X] [Qp X]
    {S : Set X} (kZ : S ≠ univ)
    (hlocal : ∀ x : X, S ∈ 𝓝 x ∨ ∀ᶠ y in 𝓝[≠] x, y ∉ S) : S.Finite := by
  have hclosed : IsClosed (interior S) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hx' : S ∉ 𝓝 x := by
      simpa only [mem_compl_iff, mem_interior_iff_mem_nhds] using hx
    have hi := (hlocal x).resolve_left hx'
    rw [eventually_nhdsWithin_iff] at hi
    filter_upwards [hi] with y hy
    change y ∉ interior S
    intro hyS
    by_cases hyx : y = x
    · exact hx (hyx ▸ hyS)
    · exact hy hyx (interior_subset hyS)
  have hempty : interior S = ∅ := by
    rcases isClopen_iff.mp ⟨hclosed, isOpen_interior⟩ with h | h
    · exact h
    · exact False.elim (kZ (univ_subset_iff.mp (h ▸ interior_subset)))
  by_contra enX
  obtain ⟨x, hx⟩ := Set.Infinite.exists_accPt_principal enX
  have hi : ∀ᶠ y in 𝓝[≠] x, y ∉ S := (hlocal x).resolve_left fun h => by
    have hm := mem_interior_iff_mem_nhds.mpr h
    rw [hempty] at hm
    exact hm
  exact (accPt_iff_frequently_nhdsNE.mp hx) hi
end PoincareMT.q6
end
section
namespace PoincareMT.q6
variable {E : Type*} [Qb E] [Qy ℝ E]
  [FiniteDimensional ℝ E]
theorem sOD (hdim : Module.finrank ℝ E = 3)
    (u v : E) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) :
    ∃ b : Jh (Fin 3) ℝ E, b 0 = u ∧ b 1 = v := by
  let w : Fin 3 → E := ![u, v, 0]
  let s : Set (Fin 3) := {i | i < 2}
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
  have horth : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    change i < 2 at hi
    change j < 2 at hj
    have hi' : i = 0 ∨ i = 1 := by omega
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · change inner ℝ u u = 1
      exact hu
    · change inner ℝ u v = 0
      exact huv
    · change inner ℝ v u = 0
      exact hvu
    · change inner ℝ v v = 1
      exact hv
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using hdim)
  exact ⟨b, hb 0 (by decide), hb 1 (by decide)⟩
end PoincareMT.q6
end
section
namespace PoincareMT.q6
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem nUZ (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ u v, B u v = B v u) (hnonneg : ∀ w, 0 ≤ B w w)
    (u v w : E) {a : ℝ} (ha : 0 < a)
    (hu : B u u = a) (hv : B v v = a) (huv : B u v = 0) :
    (B w u) ^ 2 + (B w v) ^ 2 ≤ a * B w w := by
  have hvu : B v u = 0 := by rw [hsymm, huv]
  have huw : B u w = B w u := hsymm _ _
  have hvw : B v w = B w v := hsymm _ _
  have h := mul_nonneg ha.le (hnonneg (w - (B w u / a) • u - (B w v / a) • v))
  have heq : a * B (w - (B w u / a) • u - (B w v / a) • v)
      (w - (B w u / a) • u - (B w v / a) • v) =
      a * B w w - (B w u) ^ 2 - (B w v) ^ 2 := by
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
      hu, hv, huv, hvu, huw, hvw]
    field_simp
    ring
  rw [heq] at h
  linarith
theorem sOC (G : E →L[ℝ] E →L[ℝ] ℝ)
    (hsymm : ∀ u v, G u v = G v u) (hnonneg : ∀ w, 0 ≤ G w w)
    (u v A B : E) {a x y : ℝ}
    (ha : 0 < a) (hu : G u u = a) (hv : G v v = a) (huv : G u v = 0)
    (hAu : G A u = x / 2) (hAv : G A v = -y / 2)
    (hBu : G B u = y / 2) (hBv : G B v = x / 2) :
    (x ^ 2 + y ^ 2) / a ≤ 2 * (G A A + G B B) := by
  have hA := nUZ G hsymm hnonneg u v A ha hu hv huv
  have hB := nUZ G hsymm hnonneg u v B ha hu hv huv
  rw [hAu, hAv] at hA
  rw [hBu, hBv] at hB
  apply (div_le_iff₀ ha).mpr
  nlinarith
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.q6
theorem kJS
    {E F H M : Type*} [Qb E] [Qc ℝ E]
    [Qb F] [Qc ℝ F] [Qa H]
    {I : Qg ℝ F H} [Qa M] [Qi H M]
    [Qt I 1 M] [RiemannianBundle (Ji I : M → Type _)]
    [IsContinuousRiemannianBundle F (Ji I : M → Type _)]
    {q : E → M} {S : Set E} (hS : IsOpen S) (hq : Qf 𝓘(ℝ, E) I 1 q S) :
    Qj (fun p : E × (E × E) =>
      inner ℝ (mfderiv 𝓘(ℝ, E) I q p.1 p.2.1) (mfderiv 𝓘(ℝ, E) I q p.1 p.2.2))
      (S ×ˢ univ) := by
  have ht := hq.continuousOn_tangentMapWithin le_rfl hS.uniqueMDiffOn
  have hleft : Qj (fun p : E × (E × E) =>
      (⟨q p.1, mfderivWithin 𝓘(ℝ, E) I q S p.1 p.2.1⟩ : TangentBundle I M))
      (S ×ˢ univ) :=
    ht.comp (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).continuousOn) (fun _ hp => hp.1)
  have hright : Qj (fun p : E × (E × E) =>
      (⟨q p.1, mfderivWithin 𝓘(ℝ, E) I q S p.1 p.2.2⟩ : TangentBundle I M))
      (S ×ˢ univ) :=
    ht.comp (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      (continuous_fst.prodMk continuous_snd.snd)).continuousOn) (fun _ hp => hp.1)
  apply (hleft.inner_bundle hright).congr
  intro p hp
  dsimp only
  erw [mfderivWithin_of_mem_nhds (hS.mem_nhds hp.1)]
end PoincareMT.q6
end
section
open Set MeasureTheory
open scoped Pointwise
namespace PoincareMT.q6
variable {E : Type*} [Qb E] [Qc ℝ E]
  [Qq E] [Jj E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
theorem sHf {F : Type*} [Qb F]
    (f : E → F) (S : Set E) {c : ℝ} (hc : c ≠ 0) :
    IntegrableOn (fun x => f (c • x)) S μ ↔ IntegrableOn f (c • S) μ := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 c hc)).toMeasurableEquiv
  have he : e ⁻¹' (c • S) = S := by
    ext x
    change c • x ∈ c • S ↔ x ∈ S
    rw [mem_smul_set_iff_inv_smul_mem₀ hc, inv_smul_smul₀ hc]
  have hi := integrableOn_map_equiv e (f := f) (s := c • S) (μ := μ)
  rw [he] at hi
  change IntegrableOn f (c • S) (μ.map (fun x => c • x)) ↔
    IntegrableOn (fun x => f (c • x)) S μ at hi
  rw [Measure.map_addHaar_smul μ hc] at hi
  have hpos : ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| ≠ 0 := by
    simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos] using
      inv_ne_zero (pow_ne_zero (Module.finrank ℝ E) hc)
  simp only [IntegrableOn, Measure.restrict_smul,
    integrable_smul_measure hpos ENNReal.ofReal_ne_top] at hi
  exact hi.symm
end PoincareMT.q6
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.q6
variable {E H F K M N : Type*}
  [Qb E] [Qc ℝ E] [Qa H]
  [Qb F] [Qc ℝ F] [Qa K]
  [Qa M] [Qi H M]
  [PseudoMetricSpace N] [Qi K N]
  {I : Qg ℝ E H} {J : Qg ℝ F K}
theorem sPk
    {ι : Type*} [Finite ι] (W : ι → Set M) (S : Set M) (f₀ : C(M, N))
    (hcover : ∀ x, Ql I J 1 f₀ x ∨ ∃ i, x ∈ W i)
    {margin : ℝ} (aby : 0 < margin)
    (hstep : ∀ (i : ι) (f : C(M, N)),
      (∀ x, dist (f x) (f₀ x) < margin) → ∀ epsilon : ℝ, 0 < epsilon →
        ∃ g : C(M, N),
          (∀ x ∈ W i, Ql I J 1 g x) ∧
          (∀ x, Ql I J 1 f x → Ql I J 1 g x) ∧
          EqOn g f S ∧ (∀ x, dist (g x) (f x) < epsilon)) :
    ∃ g : C(M, N), Qk I J 1 g ∧ EqOn g f₀ S ∧
      ∀ x, dist (g x) (f₀ x) < margin := by
  classical
  let := Fintype.ofFinite ι
  have hfinite : ∀ A : Finset ι, ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ margin →
      ∃ g : C(M, N),
        (∀ i ∈ A, ∀ x ∈ W i, Ql I J 1 g x) ∧
        (∀ x, Ql I J 1 f₀ x → Ql I J 1 g x) ∧
        EqOn g f₀ S ∧ (∀ x, dist (g x) (f₀ x) < epsilon) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro epsilon hepsilon _
      exact ⟨f₀, by simp, fun _ hx => hx, fun _ _ => rfl, fun _ => by simpa using hepsilon⟩
    | @insert i A _ ih =>
      intro epsilon hepsilon kHL
      obtain ⟨f, buX, sPl, hfS, dxI⟩ :=
        ih (epsilon / 2) (half_pos hepsilon) (by linarith)
      obtain ⟨g, bR6, en0, hgS, d3O⟩ := hstep i f
        (fun x => (dxI x).trans_le (by linarith)) (epsilon / 2) (half_pos hepsilon)
      refine ⟨g, ?_, (fun x hx => en0 x (sPl x hx)), hgS.trans hfS, ?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact bR6 x hx
        · exact en0 x (buX j hj x hx)
      · intro x
        exact (dist_triangle (g x) (f x) (f₀ x)).trans_lt
          ((add_lt_add (d3O x) (dxI x)).trans_eq (add_halves epsilon))
  obtain ⟨g, bR6, en0, hgS, d3O⟩ :=
    hfinite Finset.univ margin aby le_rfl
  refine ⟨g, ?_, hgS, d3O⟩
  intro x
  rcases hcover x with hx | ⟨i, hi⟩
  · exact en0 x hx
  · exact bR6 i (Finset.mem_univ i) x hi
end PoincareMT.q6
end
section
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.q6
variable {E F M : Type*} [Qb E] [Qb F]
  [Qa M]
noncomputable def crg (e : Qd M E)
    (V : E → F) : M → F := by
  classical
  exact fun p => if p ∈ e.source then V (e p) else 0
theorem gm0 (e : Qd M E)
    (V : E → F) {p : M} (hp : p ∈ e.source) :
    crg e V p = V (e p) := by
  simp only [crg, if_pos hp]
variable [T2Space M]
theorem jhO (e : Qd M E)
    {V : E → F} (hV : Je V) (hsource : tsupport V ⊆ e.target) :
    tsupport (crg e V) ⊆ e.symm '' tsupport V := by
  have hclosed : IsClosed (e.symm '' tsupport V) :=
    (hV.image_of_continuousOn (e.continuousOn_symm.mono hsource)).isClosed
  apply closure_minimal _ hclosed
  intro p hp
  have hp' : p ∈ e.source := by
    by_contra h
    exact hp (by simp [crg, h])
  have hVp : e p ∈ tsupport V := subset_tsupport V (by
    simpa only [mem_support, gm0 e V hp'] using hp)
  exact ⟨e p, hVp, e.left_inv hp'⟩
theorem sPj (e : Qd M E)
    {V : E → F} (hV : Je V) (hsource : tsupport V ⊆ e.target) :
    Je (crg e V) :=
  (hV.image_of_continuousOn (e.continuousOn_symm.mono hsource)).of_isClosed_subset
    (isClosed_tsupport _) (jhO e hV hsource)
variable {H : Type*} [Qa H] [Qc ℝ E] [Qc ℝ F]
  [Qi H M] {I : Qg ℝ E H}
theorem nUA (e : Qd M E)
    (he : Qf I 𝓘(ℝ, E) ∞ e e.source) {V : E → F}
    (hV : Jd ℝ ∞ V) (hcompact : Je V)
    (hsource : tsupport V ⊆ e.target) :
    Qk I 𝓘(ℝ, F) ∞ (crg e V) := by
  intro p
  by_cases hp : p ∈ e.source
  · have he' := (he p hp).contMDiffAt (e.open_source.mem_nhds hp)
    apply (hV.contMDiff.contMDiffAt.comp p he').congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact gm0 e V hq
  · have hout : p ∉ tsupport (crg e V) := by
      intro h
      obtain ⟨z, hz, rfl⟩ := jhO e hcompact hsource h
      exact hp (e.map_target (hsource hz))
    apply (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (crg e V)).isOpen_compl.mem_nhds hout]
      with q hq
    exact image_eq_zero_of_notMem_tsupport hq
end PoincareMT.q6
end
section
noncomputable section
open Set
namespace Poincare.Topology
variable {Theta A B : Type*} [Qa Theta]
  [LinearOrder A] [Qa A] [OrderTopology A]
  [LinearOrder B] [Qa B] [OrderTopology B]
theorem nQI (f : Theta × A → B)
    (hf : Qh f)
    (hmono : ∀ theta, StrictMono (fun a => f (theta, a)))
    (hsurj : ∀ theta, Function.Surjective (fun a => f (theta, a))) :
    Qh (fun z : Theta × B =>
      ((hmono z.1).orderIsoOfSurjective (fun a => f (z.1, a)) (hsurj z.1)).symm z.2) := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  have sO : Qh (fun z : Theta × B => f (z.1, a)) :=
    hf.comp (continuous_fst.prodMk continuous_const)
  constructor
  · have heq :
        (fun z : Theta × B =>
          ((hmono z.1).orderIsoOfSurjective (fun a => f (z.1, a)) (hsurj z.1)).symm z.2)
            ⁻¹' Ioi a = {z : Theta × B | f (z.1, a) < z.2} := by
      ext z
      exact ((hmono z.1).orderIsoOfSurjective (fun a => f (z.1, a))
        (hsurj z.1)).lt_symm_apply
    rw [heq]
    exact isOpen_lt sO continuous_snd
  · have heq :
        (fun z : Theta × B =>
          ((hmono z.1).orderIsoOfSurjective (fun a => f (z.1, a)) (hsurj z.1)).symm z.2)
            ⁻¹' Iio a = {z : Theta × B | z.2 < f (z.1, a)} := by
      ext z
      exact ((hmono z.1).orderIsoOfSurjective (fun a => f (z.1, a))
        (hsurj z.1)).symm_apply_lt
    rw [heq]
    exact isOpen_lt continuous_snd sO
def kJe (f : Theta × A → B) (hf : Qh f)
    (hmono : ∀ theta, StrictMono (fun a => f (theta, a)))
    (hsurj : ∀ theta, Function.Surjective (fun a => f (theta, a))) :
    (Theta × A) ≃ₜ (Theta × B) where
  toFun z := (z.1, f z)
  invFun z := (z.1,
    ((hmono z.1).orderIsoOfSurjective (fun a => f (z.1, a)) (hsurj z.1)).symm z.2)
  left_inv z := Prod.ext rfl
    (((hmono z.1).orderIsoOfSurjective (fun a => f (z.1, a))
      (hsurj z.1)).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl
    (((hmono z.1).orderIsoOfSurjective (fun a => f (z.1, a))
      (hsurj z.1)).apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk hf
  continuous_invFun := continuous_fst.prodMk
    (nQI f hf hmono hsurj)
@[simp] theorem aeXa (f : Theta × A → B) (hf : Continuous f)
    (hmono : ∀ theta, StrictMono (fun a => f (theta, a)))
    (hsurj : ∀ theta, Function.Surjective (fun a => f (theta, a))) (z : Theta × A) :
    kJe f hf hmono hsurj z = (z.1, f z) := rfl
@[simp] theorem aeXb (f : Theta × A → B) (hf : Continuous f)
    (hmono : ∀ theta, StrictMono (fun a => f (theta, a)))
    (hsurj : ∀ theta, Function.Surjective (fun a => f (theta, a))) (z : Theta × B) :
    ((kJe f hf hmono hsurj).symm z).1 = z.1 := rfl
abbrev sDH
    (f : Theta × Ioi (0 : ℝ) → Ioi (0 : ℝ)) (hf : Qh f)
    (hmono : ∀ theta, StrictMono (fun r => f (theta, r)))
    (hsurj : ∀ theta, Function.Surjective (fun r => f (theta, r))) :
    (Theta × Ioi (0 : ℝ)) ≃ₜ (Theta × Ioi (0 : ℝ)) :=
  kJe f hf hmono hsurj
end Poincare.Topology
end
end
section
open Filter Set Metric
open scoped Topology
namespace Poincare.Riemannian.ayY
variable {M : Type*} [MetricSpace M]
def a3Q (ray : ℝ → M) : Prop :=
  ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → dist (ray s) (ray t) = |s - t|
def ces (curve : ℝ → M) (I : Set ℝ) : Prop :=
  ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → dist (curve s) (curve t) = |s - t|
def glI (M : Type*) [MetricSpace M] : Prop :=
  ∀ x y : M, ∃ curve : ℝ → M, curve 0 = x ∧ curve (dist x y) = y ∧
    ces curve (Icc 0 (dist x y))
def aQY (ray : ℝ → M) (t : ℝ) (x : M) : ℝ := dist (ray t) x - t
noncomputable def aiH (ray : ℝ → M) (x : M) : ℝ :=
  ⨅ t : Ici (0 : ℝ), aQY ray t x
theorem nQp {ray : ℝ → M} (acX : a3Q ray) (x : M) :
    AntitoneOn (fun t => aQY ray t x) (Ici (0 : ℝ)) := by
  intro s hs t ht hst
  have hd : dist (ray t) (ray s) = t - s := by
    rw [acX ht hs, abs_of_nonneg (sub_nonneg.mpr hst)]
  have h := dist_triangle (ray t) (ray s) x
  rw [hd] at h
  dsimp [aQY]
  linarith
theorem kI7 {ray : ℝ → M} (acX : a3Q ray)
    (x : M) {t : ℝ} (ht : 0 ≤ t) :
    -dist x (ray 0) ≤ aQY ray t x := by
  have hd : dist (ray 0) (ray t) = t := by
    simpa only [zero_sub, abs_neg, abs_of_nonneg ht] using acX le_rfl ht
  have h := dist_triangle (ray 0) x (ray t)
  rw [hd, dist_comm (ray 0) x, dist_comm x (ray t)] at h
  dsimp [aQY]
  linarith
theorem nQw {ray : ℝ → M} (acX : a3Q ray) (x : M) :
    BddBelow (range fun t : Ici (0 : ℝ) => aQY ray t x) :=
  ⟨-dist x (ray 0), by rintro _ ⟨t, rfl⟩; exact kI7 acX x t.2⟩
theorem kJa {ray : ℝ → M} (acX : a3Q ray)
    (x : M) {t : ℝ} (ht : 0 ≤ t) : aiH ray x ≤ aQY ray t x :=
  ciInf_le (nQw acX x) ⟨t, ht⟩
theorem nQi {ray : ℝ → M} (acX : a3Q ray) (x : M) :
    -dist x (ray 0) ≤ aiH ray x :=
  le_ciInf fun t => kI7 acX x t.2
theorem ckk {ray : ℝ → M} (acX : a3Q ray) (x : M) :
    Tendsto (fun t => aQY ray t x) atTop (𝓝 (aiH ray x)) :=
  tendsto_comp_val_Ici_atTop.mp
    (tendsto_atTop_ciInf (Set.antitoneOn_iff_antitone.mp (nQp acX x))
      (nQw acX x))
theorem dxm {ray : ℝ → M} (acX : a3Q ray) :
    LipschitzWith 1 (aiH ray) := by
  apply LipschitzWith.of_le_add
  intro x y
  have h : aiH ray x - dist x y ≤ aiH ray y := by
    apply le_ciInf
    rintro ⟨t, ht⟩
    have h₁ := kJa acX x ht
    have h₂ := dist_triangle (ray t) y x
    rw [dist_comm y x] at h₂
    dsimp [aQY] at h₁ ⊢
    linarith
  linarith
theorem sCX {ray : ℝ → M} (acX : a3Q ray)
    {s : ℝ} (hs : 0 ≤ s) : aiH ray (ray s) = -s := by
  apply le_antisymm
  · simpa only [aQY, dist_self, zero_sub] using kJa acX (ray s) hs
  · apply le_ciInf
    rintro ⟨t, ht⟩
    dsimp [aQY]
    rw [acX ht hs]
    linarith [le_abs_self (t - s)]
theorem nQv [ProperSpace M]
    {I : Set ℝ} (h0I : (0 : ℝ) ∈ I)
    {J : ℕ → Set ℝ} {curve : ℕ → ℝ → M}
    (aak : ∀ k, ces (curve k) (J k)) (h0J : ∀ k, (0 : ℝ) ∈ J k)
    (aJ2 : ∀ t ∈ I, ∀ᶠ k in atTop, t ∈ J k)
    {K : Set M} (hK : Qo K) (axB : ∀ k, curve k 0 ∈ K) :
    ∃ ray : ℝ → M, ces ray I ∧ ray 0 ∈ K ∧
      ∀ t ∈ I, Tendsto (fun k => curve k t) (hyperfilter ℕ : Filter ℕ) (𝓝 (ray t)) := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (curve 0 0)
  have hball : ∀ t ∈ I, ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),
      curve k t ∈ closedBall (curve 0 0) (R + |t|) := by
    intro t ht
    filter_upwards [(aJ2 t ht).filter_mono Nat.hyperfilter_le_atTop] with k hk
    have h₁ : dist (curve k t) (curve k 0) = |t| := by
      simpa only [sub_zero] using aak k hk (h0J k)
    have h₂ : dist (curve k 0) (curve 0 0) ≤ R := hR (axB k)
    have h₃ := dist_triangle (curve k t) (curve k 0) (curve 0 0)
    rw [mem_closedBall]
    linarith
  have abE : ∀ t : ℝ, ∃ x : M,
      t ∈ I → Tendsto (fun k => curve k t) (hyperfilter ℕ : Filter ℕ) (𝓝 x) := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨x, _, hx⟩ := (isCompact_closedBall (curve 0 0) (R + |t|)).ultrafilter_le_nhds'
        ((hyperfilter ℕ).map fun k => curve k t) (hball t ht)
      rw [Ultrafilter.coe_map] at hx
      exact ⟨x, fun _ => hx⟩
    · exact ⟨curve 0 0, fun h => absurd h ht⟩
  choose ray acX using abE
  refine ⟨ray, ?_, ?_, fun t ht => acX t ht⟩
  · intro s hs t ht
    have h₁ := (acX s hs).dist (acX t ht)
    have h₂ : (fun k => dist (curve k s) (curve k t)) =ᶠ[(hyperfilter ℕ : Filter ℕ)]
        fun _ => |s - t| := by
      filter_upwards [(aJ2 s hs).filter_mono Nat.hyperfilter_le_atTop,
        (aJ2 t ht).filter_mono Nat.hyperfilter_le_atTop] with k hks hkt
      exact aak k hks hkt
    exact tendsto_nhds_unique (h₁.congr' h₂) tendsto_const_nhds
  · exact hK.isClosed.mem_of_tendsto (acX 0 h0I) (Eventually.of_forall axB)
theorem jf8 [ProperSpace M]
    {K : Set M} (hK : IsClosed K) (hnc : ¬ Qo K) {p : M}
    (aDQ : ∀ q ∈ K, ∃ curve : ℝ → M, curve 0 = p ∧
      curve (dist p q) = q ∧ ces curve (Icc 0 (dist p q)) ∧
        MapsTo curve (Icc 0 (dist p q)) K) :
    ∃ ray : ℝ → M, a3Q ray ∧ ray 0 = p ∧ MapsTo ray (Ici 0) K := by
  classical
  have aFo : ∀ R : ℝ, ∃ q ∈ K, R ≤ dist p q := by
    intro R
    by_contra! h
    apply hnc
    apply (isCompact_closedBall p R).of_isClosed_subset hK
    intro q hq
    rw [mem_closedBall, dist_comm]
    exact (h q hq).le
  choose q hqK hq using aFo
  choose curve cq2 jga aak fCk using fun k : ℕ => aDQ (q k) (hqK k)
  have aJ2 : ∀ t ∈ Ici (0 : ℝ), ∀ᶠ k in atTop,
      t ∈ Icc 0 (dist p (q (k : ℕ))) := by
    intro t ht
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with k hk
    exact ⟨ht, (Nat.le_ceil t).trans ((Nat.cast_le.mpr hk).trans (hq k))⟩
  obtain ⟨ray, acX, aUc, abE⟩ := nQv
    (I := Ici 0) self_mem_Ici aak (fun _ => ⟨le_rfl, dist_nonneg⟩)
      aJ2 isCompact_singleton (fun k => show curve k 0 ∈ ({p} : Set M) from cq2 k)
  refine ⟨ray, acX, aUc, ?_⟩
  intro t ht
  apply hK.mem_of_tendsto (abE t ht)
  filter_upwards [(aJ2 t ht).filter_mono Nat.hyperfilter_le_atTop] with k hk
  exact fCk k hk
end Poincare.Riemannian.ayY
end
section
noncomputable section
open Matrix
namespace Poincare.Geometry.Riemannian.akh
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem sBC
    (A : Matrix ι ι ℝ)
    (hfree : ∀ x : Qe ℝ ι, ‖x‖ = 1 →
      A *ᵥ WithLp.ofLp x ≠ WithLp.ofLp x) :
    (A - 1).det ≠ 0 := by
  have nT : ∀ x : ι → ℝ, A *ᵥ x = x → x = 0 := by
    intro x hx
    by_contra hne
    let v : Qe ℝ ι := WithLp.toLp 2 x
    have hv : v ≠ 0 := by
      intro hz
      exact hne (congrArg WithLp.ofLp hz)
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hn]
    apply hfree (‖v‖⁻¹ • v) hunit
    simpa only [WithLp.ofLp_smul, Matrix.mulVec_smul, v, WithLp.ofLp_toLp] using
      congrArg (fun y : ι → ℝ => ‖v‖⁻¹ • y) hx
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det (A - 1)).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  apply nT
  have hz : (A - 1) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] using hz
theorem sBB
    (A : Matrix ι ι ℝ) (hA : A * A.transpose = 1)
    (heven : Even (Fintype.card ι))
    (hfree : ∀ x : Qe ℝ ι, ‖x‖ = 1 →
      A *ᵥ WithLp.ofLp x ≠ WithLp.ofLp x) :
    A.det = 1 := by
  have hdet := sBC A hfree
  have eHG : (1 - A.transpose).det = (A - 1).det := by
    rw [← Matrix.det_transpose (1 - A.transpose)]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose]
    rw [show (1 : Matrix ι ι ℝ) - A = -(A - 1) by abel, Matrix.det_neg,
      heven.neg_one_pow, one_mul]
  have hmul : A * (1 - A.transpose) = A - 1 := by
    rw [mul_sub, mul_one, hA]
  have h := congrArg Matrix.det hmul
  rw [Matrix.det_mul, eHG] at h
  exact mul_right_cancel₀ hdet (h.trans (one_mul _).symm)
end Poincare.Geometry.Riemannian.akh
end
end
section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace PoincareMT.Surface
theorem kQh {a b : ℝ} (hunit : a ^ 2 + b ^ 2 = 1) (hb : 0 < b) :
    Real.arccos a ∈ Ioo 0 Real.pi ∧
      Real.cos (Real.arccos a) = a ∧ Real.sin (Real.arccos a) = b := by
  have ha₁ : -1 < a := by nlinarith [sq_pos_of_pos hb]
  have ha₂ : a < 1 := by nlinarith [sq_pos_of_pos hb]
  refine ⟨⟨Real.arccos_pos.mpr ha₂, Real.arccos_lt_pi.mpr ha₁⟩,
    Real.cos_arccos ha₁.le ha₂.le, ?_⟩
  rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb.le]
theorem s62 {a b c d : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hcd : c ^ 2 + d ^ 2 = 1)
    (hb : 0 < b) (hd : 0 < d) (hdet : 0 < a * d - b * c) :
    Real.arccos a < Real.arccos c := by
  obtain ⟨hα, hcα, hsα⟩ := kQh hab hb
  obtain ⟨hβ, hcβ, hsβ⟩ := kQh hcd hd
  have hsin : 0 < Real.sin (Real.arccos c - Real.arccos a) := by
    rw [Real.sin_sub, hcα, hsα, hcβ, hsβ]
    nlinarith
  by_contra h
  have atw := Real.sin_nonpos_of_nonpos_of_neg_pi_le
    (sub_nonpos.mpr (le_of_not_gt h)) (show -Real.pi ≤
      Real.arccos c - Real.arccos a by linarith [hα.2, hβ.1])
  linarith
end PoincareMT.Surface
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.Topology.Surface
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem tbb
    {A : Set E} (hA : IsClosed A)
    (hsmul : ∀ r : ℝ, 0 < r → ∀ v ∈ A, r • v ∈ A)
    {f : ℝ → E} {v : E} (hf : HasDerivAt f v 0)
    (iJ : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t - f 0 ∈ A) : v ∈ A := by
  apply hA.mem_of_tendsto hf.tendsto_slope_zero_right
  filter_upwards [iJ, self_mem_nhdsWithin] with t ht hpos
  simpa only [zero_add] using hsmul t⁻¹ (inv_pos.mpr hpos) (f t - f 0) ht
theorem tcC {a b : ℝ}
    (h1 : ∀ s : ℝ, 0 ≤ s → a + s ≤ 0 ∨ b ≤ 0)
    (h2 : ∀ s : ℝ, 0 ≤ s → a ≤ 0 ∨ b + s ≤ 0) : a ≤ 0 ∧ b ≤ 0 := by
  constructor
  · have h := h2 (max 0 (-b) + 1) (by linarith [le_max_left 0 (-b)])
    exact h.resolve_right (by linarith [le_max_right 0 (-b)])
  · have h := h1 (max 0 (-a) + 1) (by linarith [le_max_left 0 (-a)])
    exact h.resolve_left (by linarith [le_max_right 0 (-a)])
theorem n4W
    (l1 l2 : E →ₗ[ℝ] ℝ) (u d1 d2 : E)
    (h11 : l1 d1 = 1) (h21 : l2 d1 = 0)
    (h12 : l1 d2 = 0) (h22 : l2 d2 = 1)
    (h1 : ∀ s : ℝ, 0 ≤ s → l1 (u + s • d1) ≤ 0 ∨ l2 (u + s • d1) ≤ 0)
    (h2 : ∀ s : ℝ, 0 ≤ s → l1 (u + s • d2) ≤ 0 ∨ l2 (u + s • d2) ≤ 0) :
    l1 u ≤ 0 ∧ l2 u ≤ 0 := by
  apply tcC
  · simpa only [map_add, map_smul, h11, h21, smul_eq_mul, mul_one, mul_zero,
      add_zero] using h1
  · simpa only [map_add, map_smul, h12, h22, smul_eq_mul, mul_one, mul_zero,
      add_zero] using h2
end PoincareMT.Topology.Surface
end
section
open Set
namespace PoincareMT.Topology.Surface
theorem kRv
    {X : Type*} [Qa X] {U K : Set X}
    (hU : IsPreconnected U) (hK : IsClosed K) (cW : Disjoint U (frontier K)) :
    U ⊆ interior K ∨ U ⊆ Kᶜ := by
  apply hU.subset_or_subset isOpen_interior hK.isOpen_compl
  · exact disjoint_left.mpr fun _ hi hn => hn (interior_subset hi)
  · intro x hx
    by_cases hmem : x ∈ K
    · left
      by_contra hn
      exact disjoint_left.mp cW hx ⟨subset_closure hmem, hn⟩
    · exact Or.inr hmem
end PoincareMT.Topology.Surface
end
section
open Set MeasureTheory
open scoped Interval
namespace PoincareMT.Surface
theorem tgh
    (P Q : ℝ × ℝ → ℝ)
    (hP : Jd ℝ 1 P) (hQ : Jd ℝ 1 Q)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂,
      fderiv ℝ Q (x, y) (1, 0) - fderiv ℝ P (x, y) (0, 1)) =
      ((∫ x in a₁..b₁, P (x, a₂)) - ∫ x in a₁..b₁, P (x, b₂)) +
        (∫ y in a₂..b₂, Q (b₁, y)) - ∫ y in a₂..b₂, Q (a₁, y) := by
  have hR : Qo (Icc (a₁, a₂) (b₁, b₂)) := isCompact_Icc
  have hcont : Qj
      (fun x : ℝ × ℝ => fderiv ℝ Q x (1, 0) - fderiv ℝ P x (0, 1))
        (Icc (a₁, a₂) (b₁, b₂)) := by
    exact ((hQ.continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
      ((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const) |>.continuousOn
  have hi : IntegrableOn
      (fun x : ℝ × ℝ => fderiv ℝ Q x (1, 0) - fderiv ℝ P x (0, 1))
        (Icc (a₁, a₂) (b₁, b₂)) :=
    hcont.integrableOn_compact hR
  have h := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt
    Q (fun x => -P x) (fderiv ℝ Q) (fun x => -(fderiv ℝ P x))
    a₁ a₂ b₁ b₂ hQ.continuous.continuousOn hP.continuous.neg.continuousOn
    (fun x _ => (hQ.differentiable one_ne_zero x).hasFDerivAt)
    (fun x _ => (hP.differentiable one_ne_zero x).hasFDerivAt.neg) (by
      simpa only [uIcc_of_le ha₁, uIcc_of_le ha₂, Icc_prod_Icc,
        neg_apply, ← sub_eq_add_neg] using hi)
  simpa only [neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg,
    neg_sub_neg] using h
end PoincareMT.Surface
end
section
open scoped ContDiff Topology
universe u
namespace PoincareMT
structure mO where
  domain : Set ℝ
  ordConnected : domain.OrdConnected
  nontrivial : domain.Nontrivial
structure byX (n : ℕ) (X : Type u) [Qa X]
    (time : X → ℝ) (I : mO) where
  interval : mO
  wA : TopologicalSpace.Opens (Qe ℝ (Fin n))
  wA_nonempty : (wA : Set (Qe ℝ (Fin n))).Nonempty
  c0Q :
    ∃ U : Set ℝ, IsOpen U ∧ interval.domain = I.domain ∩ U
  tol9 : interval.domain × wA → X
  cTR : Topology.IsOpenEmbedding tol9
  edC : ∀ p, time (tol9 p) = p.1.1
  metric : ℝ × Qe ℝ (Fin n) →
    Qe ℝ (Fin n) →L[ℝ] Qe ℝ (Fin n) →L[ℝ] ℝ
  dDa : Qz ℝ ∞ metric
    (interval.domain ×ˢ (wA : Set (Qe ℝ (Fin n))))
  iBS : ∀ t ∈ interval.domain, ∀ x ∈ wA, ∀ v w,
    metric (t, x) v w = metric (t, x) w v
  gKG : ∀ t ∈ interval.domain, ∀ x ∈ wA, ∀ v, v ≠ 0 →
    0 < metric (t, x) v v
theorem byX.adn {n : ℕ} {X : Type u}
    [Qa X] {time : X → ℝ} {I : mO}
    (b : byX n X time I) : b.interval.domain ⊆ I.domain := by
  rcases b.c0Q with ⟨U, _, hU⟩
  rw [hU]
  exact Set.inter_subset_left
structure eWo {n : ℕ} {X : Type u} [Qa X]
    {time : X → ℝ} {I : mO}
    (b c : byX n X time I)
    (t : ℝ) (x y : Qe ℝ (Fin n)) where
  interval : mO
  c0Q :
    ∃ U : Set ℝ, IsOpen U ∧ interval.domain = I.domain ∩ U
  adn_left : interval.domain ⊆ b.interval.domain
  adn_right : interval.domain ⊆ c.interval.domain
  agF : t ∈ interval.domain
  a9n : Qd
    (Qe ℝ (Fin n)) (Qe ℝ (Fin n))
  ayI : a9n.source ⊆ b.wA
  cKm : a9n.target ⊆ c.wA
  source_mem : x ∈ a9n.source
  iBL : a9n x = y
  smooth : Qz ℝ ∞ a9n a9n.source
  bru : Qz ℝ ∞ a9n.symm a9n.target
  iBM : ∀ s (hs : s ∈ interval.domain),
    ∀ z (hz : z ∈ a9n.source),
      b.tol9
          (⟨s, adn_left hs⟩, ⟨z, ayI hz⟩) =
        c.tol9
          (⟨s, adn_right hs⟩,
            ⟨a9n z, cKm (a9n.map_source hz)⟩)
  ahN : ∀ s ∈ interval.domain, ∀ z ∈ a9n.source, ∀ v w,
    b.metric (s, z) v w =
      c.metric (s, a9n z)
        (fderiv ℝ a9n z v) (fderiv ℝ a9n z w)
structure apE (n : ℕ) (X : Type u) [Qa X] where
  time : X → ℝ
  interval : mO
  cf8 : Qh time
  ct9 : Set.range time = interval.domain
  alS : Type u
  box : alS → byX n X time interval
  bIK : ∀ p : X, ∃ b, ∃ q, (box b).tol9 q = p
  transitions : ∀ b c, ∀ t,
    ∀ (hb : t ∈ (box b).interval.domain) (hc : t ∈ (box c).interval.domain),
    ∀ (x : (box b).wA) (y : (box c).wA),
      (box b).tol9 (⟨t, hb⟩, x) =
        (box c).tol9 (⟨t, hc⟩, y) →
      Nonempty (eWo (box b) (box c) t x y)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace Poincare.l9.Realization
theorem cIN {E : Type*} [Qb E] [Qc ℝ E]
    (U : TopologicalSpace.Opens E) (x : U) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) x =
      ContinuousLinearMap.id ℝ E := by
  have hd : Qx 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) x :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  have heq := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq
    (H := E) U (x := x)
  change (id : E → E) =ᶠ[𝓝 x.val] Subtype.val ∘ (chartAt E x).symm at heq
  rw [hd.mfderiv]
  have hderiv := heq.symm.fderiv_eq (𝕜 := ℝ)
  have hx : chartAt E x x = x.val := rfl
  simpa only [writtenInExtChartAt, extChartAt, mfld_simps, fderivWithin_univ, fderiv_id, hx]
    using hderiv
end Poincare.l9.Realization
end
section
open Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.l9.Realization
variable {EB : Type*} [Qb EB] [Qc ℝ EB]
  {HB : Type*} [Qa HB] {IB : Qg ℝ EB HB}
  {B : Type*} [Qa B] [Qi HB B]
  {EM : Type*} [Qb EM] [Qc ℝ EM]
  {HM : Type*} [Qa HM] {IM : Qg ℝ EM HM}
  {M : Type*} [Qa M] [Qi HM M]
  {F : Type*} [Qb F] [Qc ℝ F]
  {E : B → Type*} [∀ p, Qa (E p)]
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [Qa (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {b : M → B} {s t : ∀ x : M, E (b x)}
theorem zqs
    (hs : Qk IM (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (b x) (s x)))
    (ht : Qk IM (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (b x) (t x))) :
    Qk IM (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (b x) (s x - t x)) := by
  intro x
  have hsx := contMDiffAt_totalSpace.mp (hs x)
  have htx := contMDiffAt_totalSpace.mp (ht x)
  apply contMDiffAt_totalSpace.mpr
  refine ⟨hsx.1, ?_⟩
  let e := trivializationAt F E (b x)
  apply (hsx.2.sub htx.2).congr_of_eventuallyEq
  filter_upwards [hsx.1.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F E (b x)))] with y hy
  exact (e.linear ℝ hy).map_sub (s y) (t y)
theorem zqt {f : M → ℝ}
    (hf : Qk IM 𝓘(ℝ) ∞ f)
    (hs : Qk IM (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (b x) (s x))) :
    Qk IM (IB.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (b x) (f x • s x)) := by
  intro x
  have hsx := contMDiffAt_totalSpace.mp (hs x)
  apply contMDiffAt_totalSpace.mpr
  refine ⟨hsx.1, ?_⟩
  let e := trivializationAt F E (b x)
  apply ((hf x).smul hsx.2).congr_of_eventuallyEq
  filter_upwards [hsx.1.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt F E (b x)))] with y hy
  exact (e.linear ℝ hy).map_smul (f y) (s y)
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Module Function
open scoped Manifold ContDiff
namespace Poincare.l9.Realization
variable {EB : Type*} [Qb EB] [Qc ℝ EB]
  {HB : Type*} [Qa HB] {IB : Qg ℝ EB HB}
  {B : Type*} [Qa B] [Qi HB B]
  {E F : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F] [FiniteDimensional ℝ E]
  {k : WithTop ℕ∞}
theorem dA7 {f : B → E →L[ℝ] F} {s : Set B} {p : B}
    (h : ∀ v, ContMDiffWithinAt IB 𝓘(ℝ, F) k (fun x ↦ f x v) s p) :
    ContMDiffWithinAt IB 𝓘(ℝ, E →L[ℝ] F) k f s p := by
  let d := finrank ℝ E
  have hd : d = finrank ℝ (Fin d → ℝ) := (finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt p
    (contMDiffWithinAt_pi_space.mpr fun i ↦ h _)
theorem qlw {f : B → E →L[ℝ] F} {s : Set B}
    (h : ∀ v, Qf IB 𝓘(ℝ, F) k (fun x ↦ f x v) s) :
    Qf IB 𝓘(ℝ, E →L[ℝ] F) k f s := by
  let d := finrank ℝ E
  have hd : d = finrank ℝ (Fin d → ℝ) := (finrank_fin_fun ℝ).symm
  let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.mpr fun i ↦ h _)
end Poincare.l9.Realization
end
section
open Set Metric Bornology
namespace Poincare.l9.Realization
theorem iie {E : Type*} [Qb E]
    [Qc ℝ E] [FiniteDimensional ℝ E] (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v) :
    IsVonNBounded ℝ {v : E | g v v < 1} := by
  apply NormedSpace.isVonNBounded_of_isBounded
  by_cases hsub : Subsingleton E
  · let := hsub
    exact (isBounded_singleton (x := (0 : E))).subset (fun v _ ↦ Subsingleton.elim v 0)
  let : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have hcont : Qh (fun v ↦ g v v) := g.continuous₂.comp (continuous_id.prodMk continuous_id)
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
  have hu0 : u ≠ 0 := ne_of_mem_sphere hu one_ne_zero
  have hδ := hpos u hu0
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max 1 (1 / g u u), ?_⟩
  intro v hv
  change g v v < 1 at hv
  by_cases hv0 : v = 0
  · simp only [hv0, norm_zero]
    exact (by positivity : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hunit : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
    simp [norm_smul, norm_inv, hnorm]
  have hbound := mul_le_mul_of_nonneg_left (hmin hunit) (sq_nonneg ‖v‖)
  have jg : ‖v‖ ^ 2 * g (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = g v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  rw [jg] at hbound
  by_contra! abo
  have afua : 1 < ‖v‖ := (le_max_left _ _).trans_lt abo
  have zqv : 1 < g u u * ‖v‖ := by
    have := (le_max_right 1 (1 / g u u)).trans_lt abo
    have := (div_lt_iff₀ hδ).mp this
    nlinarith
  have := mul_lt_mul_of_pos_right zqv (norm_pos_iff.mpr hv0)
  nlinarith
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.l9.Realization
theorem zqu
    {E : Type*} [Qb E] [Qc ℝ E]
    {H : Type*} [Qa H] {I : Qg ℝ E H}
    {M : Type*} [Qa M] [Qi H M] [Qt I ∞ M]
    {F : Type*} [Qb F] [Qc ℝ F]
    {f : M → F} {s : Set M} (hf : Qf I 𝓘(ℝ, F) ∞ f s) (hs : IsOpen s) :
    Qf (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞
      (fun v : TangentBundle I M ↦ mfderiv I 𝓘(ℝ, F) f v.proj v.2)
      ((π E (Ji I : M → Type _)) ⁻¹' s) := by
  have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn
  have h := (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp_contMDiffOn ht
  apply h.congr
  intro v hv
  change mfderiv I 𝓘(ℝ, F) f v.proj v.2 = mfderivWithin I 𝓘(ℝ, F) f s v.proj v.2
  rw [mfderivWithin_of_isOpen hs hv]
end Poincare.l9.Realization
end
section
namespace Poincare.l9.Realization
variable {E F G : Type*}
  [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F]
  [Qb G] [Qc ℝ G]
noncomputable def qk9 (e : (E × F) ≃L[ℝ] G) (dt : G →L[ℝ] ℝ)
    (a : E ≃L[ℝ] ℝ) (h : ∀ v, dt (e v) = a v.1) : F ≃L[ℝ] dt.ker := by
  let f : F →L[ℝ] dt.ker :=
    (e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E F)).codRestrict dt.ker
      (fun v ↦ by
        change dt (e (0, v)) = 0
        rw [h, map_zero])
  let g : dt.ker →L[ℝ] F :=
    (ContinuousLinearMap.snd ℝ E F).comp (e.symm.toContinuousLinearMap.comp dt.ker.subtypeL)
  refine ContinuousLinearEquiv.equivOfInverse f g ?_ ?_
  · intro v
    change (e.symm (e (0, v))).2 = v
    rw [e.symm_apply_apply]
  · intro v
    apply Subtype.ext
    have hzero : (e.symm v.val).1 = 0 := by
      apply a.injective
      rw [map_zero, ← h, e.apply_symm_apply]
      exact v.property
    change e (0, (e.symm v.val).2) = v.val
    rw [← hzero]
    exact e.apply_symm_apply v.val
noncomputable def j4L (dt : G →L[ℝ] ℝ) (v : G) (hv : dt v = 1) :
    G →L[ℝ] dt.ker :=
  dt.projKerOfRightInverse ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (by
    intro t
    change dt (t • v) = t
    rw [map_smul, hv, smul_eq_mul, mul_one])
theorem zqC (dt : G →L[ℝ] ℝ) (v : G) (hv : dt v = 1)
    (w : G) : (j4L dt v hv w).val = w - dt w • v := rfl
theorem zqx (dt : G →L[ℝ] ℝ) (v : G) (hv : dt v = 1)
    (w : dt.ker) : j4L dt v hv w.val = w := by
  apply ContinuousLinearMap.projKerOfRightInverse_apply_idem
theorem zqy (dt : G →L[ℝ] ℝ) (v : G) (hv : dt v = 1)
    (w : G) : w = dt w • v + (j4L dt v hv w).val := by
  rw [zqC, add_sub_cancel]
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
namespace Poincare.l9.Realization
variable {E : Type*} [Qb E] [Qc ℝ E] [CompleteSpace E]
  {F : Type*} [Qb F] [Qc ℝ F]
  {M : Type*} [Qa M] [Qi E M]
  {N : Type*} [Qa N] [Qi F N]
theorem zpS (e : Qd M N) {a : N}
    (ha : a ∈ e.target) (he : Ql 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e (e.symm a))
    (e' : E ≃L[ℝ] F)
    (he' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e (e.symm a) = e'.toContinuousLinearMap) :
    Ql 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm a := by
  let c₁ := chartAt E (e.symm a)
  let c₂ := chartAt F a
  let c := c₁.symm.trans (e.trans c₂)
  have h₂ : c₂ a ∈ c₂.target := mem_chart_target F a
  have hc : c₂ a ∈ c.target := by
    change (c₂ a ∈ c₂.target ∧ c₂.symm (c₂ a) ∈ e.target) ∧
      e.symm (c₂.symm (c₂ a)) ∈ c₁.source
    rw [c₂.left_inv (mem_chart_source F a)]
    exact ⟨⟨h₂, ha⟩, mem_chart_source E (e.symm a)⟩
  have hpoint : c.symm (c₂ a) = c₁ (e.symm a) := by
    change c₁ (e.symm (c₂.symm (c₂ a))) = _
    rw [c₂.left_inv (mem_chart_source F a)]
  have hs : Jb ℝ ∞ c (c₁ (e.symm a)) := by
    simpa [c, c₁, c₂, extChartAt_coe, extChartAt_coe_symm, e.right_inv ha,
      contDiffWithinAt_univ, Function.comp_assoc]
      using (contMDiffAt_iff.mp he).2
  have hd : Jk c e'.toContinuousLinearMap (c₁ (e.symm a)) := by
    have h := (he.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [he'] at h
    simpa [c, c₁, c₂, writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm,
      e.right_inv ha, Function.comp_assoc] using h
  have hinv := c.contDiffAt_symm hc (hpoint ▸ hd) (hpoint ▸ hs)
  apply contMDiffAt_iff.mpr
  refine ⟨e.continuousOn_symm.continuousAt (e.open_target.mem_nhds ha), ?_⟩
  simpa [c, c₁, c₂, extChartAt_coe, extChartAt_coe_symm, contDiffWithinAt_univ]
    using hinv
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace Poincare.l9.Realization
variable {E : Type*} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {J : Qg ℝ E H}
  {X : Type*} [Qa X] {ι : Type*} {Y : ι → Type*}
  [∀ i, Qa (Y i)] [∀ i, Qi H (Y i)]
def eXY (e : ∀ i, Qd (Y i) X) (i : ι) (y : Y i) :
    Qd X H :=
  (e i).symm.trans (chartAt H y)
noncomputable abbrev dV6 (e : ∀ i, Qd (Y i) X)
    (hc : ∀ x : X, ∃ i, x ∈ (e i).target) : Qi H X where
  atlas := {c | ∃ i y, c = eXY (H := H) e i y}
  chartAt x := eXY (H := H) e (Classical.choose (hc x))
    ((e (Classical.choose (hc x))).symm x)
  mem_chart_source x := ⟨Classical.choose_spec (hc x), mem_chart_source H _⟩
  chart_mem_atlas _ := ⟨_, _, rfl⟩
theorem zpT [∀ i, Qt J ∞ (Y i)]
    (e : ∀ i, Qd (Y i) X)
    (hs : ∀ i j, Qf J J ∞ ((e i).trans (e j).symm)
      ((e i).trans (e j).symm).source)
    (i j : ι) (y : Y i) (z : Y j) :
    Qf J J ∞ ((eXY (H := H) e i y).symm.trans
      (eXY (H := H) e j z))
      ((eXY (H := H) e i y).symm.trans (eXY (H := H) e j z)).source := by
  have hy : Qf J J ∞ (chartAt H y).symm (chartAt H y).target :=
    contMDiffOn_chart_symm
  have hz : Qf J J ∞ (chartAt H z) (chartAt H z).source :=
    contMDiffOn_chart
  apply (hz.comp' ((hs i j).comp' hy)).mono
  dsimp [eXY]
  mfld_set_tac
theorem j4B [∀ i, Qt J ∞ (Y i)]
    (e : ∀ i, Qd (Y i) X)
    (hc : ∀ x : X, ∃ i, x ∈ (e i).target)
    (hs : ∀ i j, Qf J J ∞ ((e i).trans (e j).symm)
      ((e i).trans (e j).symm).source) :
    letI := dV6 (H := H) e hc
    Qt J ∞ X := by
  let := dV6 (H := H) e hc
  apply isManifold_of_contDiffOn
  rintro c d ⟨i, y, rfl⟩ ⟨j, z, rfl⟩
  rw [← contMDiffOn_iff_contDiffOn]
  apply J.contMDiff.comp_contMDiffOn
  exact (zpT e hs i j y z).comp
    (J.contMDiffOn_symm.mono inter_subset_right) inter_subset_left
theorem qlf [∀ i, Qt J ∞ (Y i)]
    (e : ∀ i, Qd (Y i) X)
    (hc : ∀ x : X, ∃ i, x ∈ (e i).target)
    (hs : ∀ i j, Qf J J ∞ ((e i).trans (e j).symm)
      ((e i).trans (e j).symm).source) (i : ι) :
    letI := dV6 (H := H) e hc
    Qf J J ∞ (e i) (e i).source := by
  let := dV6 (H := H) e hc
  let : Qt J ∞ X := j4B e hc hs
  intro y hy
  let c := eXY (H := H) e i y
  have aNQ : c ∈ IsManifold.maximalAtlas J ∞ X :=
    IsManifold.subset_maximalAtlas ⟨i, y, rfl⟩
  have htarget : chartAt H y y ∈ c.target := by
    refine ⟨mem_chart_target _ y, ?_⟩
    change (chartAt H y).symm (chartAt H y y) ∈ (e i).source
    rw [(chartAt H y).left_inv (mem_chart_source H y)]
    exact hy
  have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas aNQ htarget).comp y
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
      (mem_chart_source H y))
  apply ContMDiffAt.contMDiffWithinAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [chart_source_mem_nhds (H := H) y] with z hz
  change e i z = e i ((chartAt H y).symm (chartAt H y z))
  rw [(chartAt H y).left_inv hz]
theorem j4C [∀ i, Qt J ∞ (Y i)]
    (e : ∀ i, Qd (Y i) X)
    (hc : ∀ x : X, ∃ i, x ∈ (e i).target)
    (hs : ∀ i j, Qf J J ∞ ((e i).trans (e j).symm)
      ((e i).trans (e j).symm).source) (i : ι) :
    letI := dV6 (H := H) e hc
    Qf J J ∞ (e i).symm (e i).target := by
  let := dV6 (H := H) e hc
  let : Qt J ∞ X := j4B e hc hs
  intro x hx
  let y := (e i).symm x
  let c := eXY (H := H) e i y
  have aNQ : c ∈ IsManifold.maximalAtlas J ∞ X :=
    IsManifold.subset_maximalAtlas ⟨i, y, rfl⟩
  have hsource : x ∈ c.source := ⟨hx, mem_chart_source H y⟩
  have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := J) y) (mem_chart_target H y)).comp x
    (contMDiffAt_of_mem_maximalAtlas aNQ hsource)
  apply ContMDiffAt.contMDiffWithinAt
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hsource] with z hz
  change (e i).symm z = (chartAt H y).symm (chartAt H y ((e i).symm z))
  have hz' : (e i).symm z ∈ (chartAt H y).source := hz.2
  exact ((chartAt H y).left_inv hz').symm
theorem qlg [∀ i, Qt J ∞ (Y i)]
    (e : ∀ i, Qd (Y i) X)
    (hc : ∀ x : X, ∃ i, x ∈ (e i).target)
    (hs : ∀ i j, Qf J J ∞ ((e i).trans (e j).symm)
      ((e i).trans (e j).symm).source) (i : ι)
    (hsource : (e i).source = univ) :
    letI := dV6 (H := H) e hc
    IsLocalDiffeomorph J J ∞ (e i) := by
  let := dV6 (H := H) e hc
  intro y
  refine ⟨{
    toPartialEquiv := (e i).toPartialEquiv
    open_source := (e i).open_source
    open_target := (e i).open_target
    contMDiffOn_toFun := qlf e hc hs i
    contMDiffOn_invFun := j4C e hc hs i
  }, ?_, fun _ _ ↦ rfl⟩
  change y ∈ (e i).source
  rw [hsource]
  trivial
theorem j4D [∀ i, Qt J ∞ (Y i)]
    {F : Type*} [Qb F] [Qc ℝ F]
    {K : Type*} [Qa K] {L : Qg ℝ F K}
    {N : Type*} [Qa N] [Qi K N]
    (e : ∀ i, Qd (Y i) X)
    (hc : ∀ x : X, ∃ i, x ∈ (e i).target)
    (hs : ∀ i j, Qf J J ∞ ((e i).trans (e j).symm)
      ((e i).trans (e j).symm).source) (f : X → N) :
    letI := dV6 (H := H) e hc
    Qk J L ∞ f ↔ ∀ i, Qf J L ∞ (f ∘ e i) (e i).source := by
  let := dV6 (H := H) e hc
  constructor
  · intro hf i
    exact hf.comp_contMDiffOn (qlf e hc hs i)
  · intro hf x
    obtain ⟨i, hi⟩ := hc x
    have hy := (e i).map_target hi
    have hlocal := (hf i).contMDiffAt ((e i).open_source.mem_nhds hy)
    have yQ := (j4C e hc hs i).contMDiffAt
      ((e i).open_target.mem_nhds hi)
    apply (hlocal.comp x yQ).congr_of_eventuallyEq
    filter_upwards [(e i).open_target.mem_nhds hi] with z hz
    change f z = f (e i ((e i).symm z))
    rw [(e i).right_inv hz]
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace Poincare.l9.Realization
variable {E : Type*} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {J : Qg ℝ E H}
  {M : Type*} [Qa M] [Qi H M]
theorem qlh (U : TopologicalSpace.Opens M) :
    IsLocalDiffeomorph J J ∞ (Subtype.val : U → M) := by
  intro x
  let e := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  have hi : Qf J J ∞ e.symm e.target := by
    intro p hp
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target p).mp
    apply contMDiffWithinAt_id.congr_of_mem _ hp
    intro q hq
    exact e.right_inv hq
  exact ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := hi
  }, mem_univ x, fun _ _ ↦ rfl⟩
theorem gxt (U : TopologicalSpace.Opens M) (x : U) :
    Function.Injective (mfderiv J J (Subtype.val : U → M) x) :=
  ((qlh (J := J) U x).mfderivToContinuousLinearEquiv (by simp)).injective
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
namespace Poincare.l9.Realization
variable {E : Type*} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {I : Qg ℝ E H}
  {M : Type*} [Qa M] [Qi H M] [Qt I ∞ M]
theorem zra (x : M) {y : E} (hy : y ∈ (extChartAt I x).target)
    {f : M → ℝ} (hf : Qx I 𝓘(ℝ) f ((extChartAt I x).symm y))
    (V : ∀ p : M, Ji I p) :
    fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) y
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm V (range I) y) =
        mfderiv I 𝓘(ℝ) f ((extChartAt I x).symm y) (V ((extChartAt I x).symm y)) := by
  have hc := mfderiv_comp_mfderivWithin y hf
    (mdifferentiableWithinAt_extChartAt_symm hy)
    (I.uniqueMDiffOn y (extChartAt_target_subset_range x hy))
  rw [mfderivWithin_eq_fderivWithin] at hc
  rw [hc, VectorField.mpullbackWithin_apply]
  change mfderiv I 𝓘(ℝ) f ((extChartAt I x).symm y)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y
        ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y).inverse
          (V ((extChartAt I x).symm y)))) = _
  exact congrArg (mfderiv I 𝓘(ℝ) f ((extChartAt I x).symm y))
    ((isInvertible_mfderivWithin_extChartAt_symm hy).self_apply_inverse _)
omit [Qt I ∞ M] in
theorem zrb (x : M) {f : M → ℝ}
    (hf : Qx I 𝓘(ℝ) f x) (v : Ji I x) :
    mfderiv I 𝓘(ℝ) f x v =
      fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) v := by
  rw [hf.mfderiv]
  rfl
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.l9.Realization
variable {B : Type*} [Qa B]
  {F : Type*} [Qb F] [Qc ℝ F]
  {E : B → Type*} [∀ p, Qa (E p)]
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
noncomputable def fqv (U : TopologicalSpace.Opens B)
    (e : ∀ p, p ∈ U → E p ≃L[ℝ] F) : Pretrivialization F (π F E) := by
  classical
  exact {
    toFun v := (v.proj, if h : v.proj ∈ U then e v.proj h v.2 else 0)
    invFun v := TotalSpace.mk' F v.1 (if h : v.1 ∈ U then (e v.1 h).symm v.2 else 0)
    source := (π F E) ⁻¹' U
    target := (U : Set B) ×ˢ univ
    map_source' := fun _ h ↦ ⟨h, mem_univ _⟩
    map_target' := fun _ h ↦ h.1
    left_inv' := by
      rintro ⟨p, v⟩ hp
      have hp' : p ∈ U := hp
      change TotalSpace.mk' F p
        (if h : p ∈ U then (e p h).symm (if h : p ∈ U then e p h v else 0) else 0) =
          TotalSpace.mk' F p v
      simp only [dif_pos hp', ContinuousLinearEquiv.symm_apply_apply]
    right_inv' := by
      rintro ⟨p, v⟩ hp
      have hp' : p ∈ U := hp.1
      change (p, if h : p ∈ U then e p h (if h : p ∈ U then (e p h).symm v else 0)
        else 0) = (p, v)
      simp only [dif_pos hp', ContinuousLinearEquiv.apply_symm_apply]
    open_target := U.isOpen.prod isOpen_univ
    baseSet := U
    open_baseSet := U.isOpen
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ ↦ rfl
  }
theorem iGq (U : TopologicalSpace.Opens B)
    (e : ∀ p, p ∈ U → E p ≃L[ℝ] F) (p : B) (hp : p ∈ U) (v : E p) :
    fqv U e (TotalSpace.mk' F p v) = (p, e p hp v) := by
  classical
  change (p, if h : p ∈ U then e p h v else 0) = (p, e p hp v)
  rw [dif_pos hp]
theorem mnW (U : TopologicalSpace.Opens B)
    (e : ∀ p, p ∈ U → E p ≃L[ℝ] F) (p : B) (hp : p ∈ U) (v : F) :
    (fqv U e).symm p v = (e p hp).symm v := by
  classical
  rw [Pretrivialization.symm_apply _ hp]
  change (if h : p ∈ U then (e p h).symm v else 0) = (e p hp).symm v
  rw [dif_pos hp]
theorem zq8 (U : TopologicalSpace.Opens B)
    (e : ∀ p, p ∈ U → E p ≃L[ℝ] F) :
    (fqv U e).IsLinear ℝ := by
  constructor
  intro p hp
  change p ∈ U at hp
  have heq : (fun v : E p ↦ (fqv U e ⟨p, v⟩).2) = e p hp := by
    funext v
    rw [iGq U e p hp]
  rw [heq]
  exact (e p hp).toLinearMap.isLinear
theorem zq9 (U : TopologicalSpace.Opens B)
    (e : ∀ p, p ∈ U → E p ≃L[ℝ] F) (p : B) (hp : p ∈ U) :
    Topology.IsInducing (fqv U e ∘ TotalSpace.mk' F p) := by
  have heq : fqv U e ∘ TotalSpace.mk' F p =
      (fun v : E p ↦ (p, e p hp v)) :=
    funext (iGq U e p hp)
  rw [heq, Topology.isInducing_const_prod]
  exact (e p hp).toHomeomorph.isInducing
variable {ι : Type*}
  (U : ι → TopologicalSpace.Opens B) (e : ∀ i p, p ∈ U i → E p ≃L[ℝ] F)
  (hc : ∀ p : B, ∃ i, p ∈ U i) (L : ι → ι → B → F →L[ℝ] F)
  (hL : ∀ i j, Qj (L i j) ((U i : Set B) ∩ U j))
  (lV : ∀ i j p (hp : p ∈ (U i : Set B) ∩ U j) v,
    L i j p v = e j p hp.2 ((e i p hp.1).symm v))
noncomputable def qlC : VectorPrebundle ℝ F E where
  pretrivializationAtlas := range (fun i ↦ fqv (U i) (e i))
  pretrivialization_linear' := by
    rintro _ ⟨i, rfl⟩
    exact zq8 (U i) (e i)
  pretrivializationAt p := fqv (U (Classical.choose (hc p)))
    (e (Classical.choose (hc p)))
  mem_base_pretrivializationAt p := Classical.choose_spec (hc p)
  pretrivialization_mem_atlas p := ⟨Classical.choose (hc p), rfl⟩
  exists_coordChange := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨L i j, hL i j, ?_⟩
    intro p hp v
    rw [mnW (U i) (e i) p hp.1,
      iGq (U j) (e j) p hp.2]
    exact lV i j p hp v
  totalSpaceMk_isInducing p :=
    zq9 _ _ p (Classical.choose_spec (hc p))
theorem zqF
    {V : Type*} [Qb V] [Qc ℝ V]
    {H : Type*} [Qa H] {J : Qg ℝ V H} [Qi H B]
    (hs : ∀ i j, Qf J 𝓘(ℝ, F →L[ℝ] F) ∞ (L i j) ((U i : Set B) ∩ U j)) :
    (qlC U e hc L hL lV).IsContMDiff J ∞ := by
  constructor
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  refine ⟨L i j, hs i j, ?_⟩
  intro p hp v
  rw [mnW (U i) (e i) p hp.1,
    iGq (U j) (e j) p hp.2]
  exact lV i j p hp v
end Poincare.l9.Realization
end
section
open scoped BigOperators
namespace Poincare.LinearAlgebra
variable {ι E : Type*} [Fintype ι] [Qb E] [Qy ℝ E]
private lemma kFb (b : Jh ι ℝ E) (v : E) :
    (∑ i, (inner ℝ v (b i)) ^ 2) = inner ℝ v v := by
  simpa only [real_inner_comm (b _), pow_two] using b.sum_inner_mul_inner v v
private lemma snr (b : Jh ι ℝ E)
    (u v : E) (hu : inner ℝ u u = 1) :
    (∑ i, (inner ℝ v (b i - (inner ℝ u (b i)) • u)) ^ 2) =
      inner ℝ v v - (inner ℝ v u) ^ 2 := by
  have mD : (∑ i, inner ℝ v (b i) * inner ℝ u (b i)) = inner ℝ v u := by
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner v u
  simp only [inner_sub_right, inner_smul_right]
  simp_rw [show ∀ a c d : ℝ, (a - c * d) ^ 2 = a ^ 2 - 2 * d * (a * c) + d ^ 2 * c ^ 2
    from fun a c d => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, kFb, mD, hu]
  ring
lemma aeV4 (b : Jh ι ℝ E)
    (A : E →L[ℝ] E) (hA : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (u : E) (hu : inner ℝ u u = 1) :
    (∑ i, ∑ j, (inner ℝ
      (A (b i - (inner ℝ u (b i)) • u))
      (b j - (inner ℝ u (b j)) • u)) ^ 2) =
      (∑ i, ∑ j, (inner ℝ (A (b i)) (b j)) ^ 2) -
        2 * inner ℝ (A u) (A u) + (inner ℝ (A u) u) ^ 2 := by
  have mD : (∑ i, inner ℝ u (b i) * inner ℝ (A (b i)) (A u)) =
      inner ℝ (A u) (A u) := by
    simp_rw [hA]
    rw [b.sum_inner_mul_inner]
  have hnorm : (∑ i, inner ℝ (A (b i - (inner ℝ u (b i)) • u))
      (A (b i - (inner ℝ u (b i)) • u))) =
        (∑ i, inner ℝ (A (b i)) (A (b i))) - inner ℝ (A u) (A u) := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    conv_lhs =>
      arg 2
      ext i
      rw [real_inner_comm (A (b i)) (A u)]
    have heq (i : ι) :
        inner ℝ (A (b i)) (A (b i)) - inner ℝ u (b i) * inner ℝ (A (b i)) (A u) -
          (inner ℝ u (b i) * inner ℝ (A (b i)) (A u) -
            inner ℝ u (b i) * (inner ℝ u (b i) * inner ℝ (A u) (A u))) =
        inner ℝ (A (b i)) (A (b i)) -
          2 * (inner ℝ u (b i) * inner ℝ (A (b i)) (A u)) +
            inner ℝ (A u) (A u) * (inner ℝ u (b i)) ^ 2 := by ring
    simp_rw [heq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, mD, kFb, hu]
    ring
  simp_rw [snr b u _ hu]
  rw [Finset.sum_sub_distrib, hnorm]
  have hnormal (i : ι) :
      inner ℝ (A (b i - (inner ℝ u (b i)) • u)) u =
        inner ℝ (A u) (b i - (inner ℝ u (b i)) • u) := by
    rw [hA, real_inner_comm]
  simp_rw [hnormal, snr b u (A u) hu, kFb]
  ring
lemma kGk (b : Jh ι ℝ E)
    (A : E →L[ℝ] E) (hA : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (u : E) (hu : inner ℝ u u = 1) :
    (∑ i, inner ℝ (A (b i - (inner ℝ u (b i)) • u))
      (b i - (inner ℝ u (b i)) • u)) =
        (∑ i, inner ℝ (A (b i)) (b i)) - inner ℝ (A u) u := by
  have hc : (∑ i, inner ℝ u (b i) * inner ℝ (A (b i)) u) = inner ℝ (A u) u := by
    simp_rw [hA]
    rw [b.sum_inner_mul_inner]
  have heq (i : ι) :
      inner ℝ (A (b i - (inner ℝ u (b i)) • u))
        (b i - (inner ℝ u (b i)) • u) =
      inner ℝ (A (b i)) (b i) - 2 * (inner ℝ u (b i) * inner ℝ (A (b i)) u) +
        inner ℝ (A u) u * (inner ℝ u (b i)) ^ 2 := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [hA (b i) u, real_inner_comm (A u) (b i)]
    ring
  simp_rw [heq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, hc, kFb, hu]
  ring
lemma jek (b : Jh ι ℝ E)
    (A : E →L[ℝ] E) (hA : ∀ v w, inner ℝ (A v) w = inner ℝ v (A w))
    (u : E) (hu : inner ℝ u u = 1) :
    (∑ i, inner ℝ (A (b i - (inner ℝ u (b i)) • u))
      (b i - (inner ℝ u (b i)) • u)) ^ 2 -
      (∑ i, ∑ j, (inner ℝ (A (b i - (inner ℝ u (b i)) • u))
        (b j - (inner ℝ u (b j)) • u)) ^ 2) =
    (∑ i, inner ℝ (A (b i)) (b i)) ^ 2 -
      (∑ i, ∑ j, (inner ℝ (A (b i)) (b j)) ^ 2) -
      2 * (∑ i, inner ℝ (A (b i)) (b i)) * inner ℝ (A u) u +
      2 * inner ℝ (A u) (A u) := by
  rw [kGk b A hA u hu, aeV4 b A hA u hu]
  ring
end Poincare.LinearAlgebra
end
section
set_option autoImplicit true
open scoped BigOperators
namespace Poincare.LinearAlgebra
variable {I : Type*} [Fintype I]
theorem jft (B : I → I → ℝ)
    (hB : ∀ v : I → ℝ, 0 ≤ ∑ i, ∑ j, B i j * v i * v j)
    (v : I → ℝ) :
    (∑ i, ∑ j, B i j * v i * v j) ≤ (∑ i, B i i) * ∑ i, (v i) ^ 2 := by
  classical
  have hpair (i j : I) :
      0 ≤ B i i * (v j) ^ 2 - B i j * v j * v i -
        B j i * v i * v j + B j j * (v i) ^ 2 := by
    have h := hB (fun k => (if k = i then v j else 0) - (if k = j then v i else 0))
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at h
    simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    nlinarith
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ => hpair i j))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hdiag : (∑ i, ∑ j, B i i * (v j) ^ 2) =
      (∑ i, B i i) * ∑ j, (v j) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have fQS : (∑ i, ∑ j, B j j * (v i) ^ 2) =
      (∑ i, B i i) * ∑ j, (v j) ^ 2 := by
    rw [Finset.sum_comm]
    exact hdiag
  have mD : (∑ i, ∑ j, B i j * v j * v i) =
      ∑ i, ∑ j, B i j * v i * v j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have bn2 : (∑ i, ∑ j, B j i * v i * v j) =
      ∑ i, ∑ j, B i j * v i * v j := by
    rw [Finset.sum_comm]
    exact mD
  rw [hdiag, fQS, mD, bn2] at hsum
  linarith
end Poincare.LinearAlgebra
end
section
set_option autoImplicit true
open Matrix
namespace Poincare.LinearAlgebra
theorem snn {u v : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = 1 := by
  rw [cross_dot_cross, hu, hv, huv]
  ring
private theorem aeVZ (w : Fin 3 → ℝ) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ w = 0 := by
  by_cases hzero : w 0 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · norm_num [vec3_dotProduct]
    · simpa [vecHead] using hzero
  · let r : ℝ := Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2)
    have hpos : 0 < (w 0) ^ 2 + (w 1) ^ 2 := by
      positivity
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    have bOk : r ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 :=
      Real.sq_sqrt hpos.le
    refine ⟨r⁻¹ • ![-w 1, w 0, 0], ?_, ?_⟩
    · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, vec3_dotProduct,
        cons_val_zero, cons_val_one, cons_val_two, vecHead, vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one]
      field_simp
      nlinarith
    · simp only [smul_dotProduct, smul_eq_mul, vec3_dotProduct,
        cons_val_zero, cons_val_one, cons_val_two, vecHead, vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one]
      ring
theorem sno (w : Fin 3 → ℝ)
    (hw : w ⬝ᵥ w = 1) :
    ∃ u v : Fin 3 → ℝ,
      u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧ u ⨯₃ v = w := by
  obtain ⟨u, hu, huw⟩ := aeVZ w
  have hwu : w ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  refine ⟨u, w ⨯₃ u, hu, ?_, dot_cross_self w u, ?_⟩
  · exact snn hw hu hwu
  · rw [cross_cross_eq_smul_sub_smul', hu, hwu]
    simp
theorem aeV0 (w : Qe ℝ (Fin 3))
    (hw : dotProduct w w = 1) :
    ∃ u v : Qe ℝ (Fin 3),
      dotProduct u u = 1 ∧ dotProduct v v = 1 ∧ dotProduct u v = 0 ∧
        crossProduct u v = (w : Fin 3 → ℝ) := by
  obtain ⟨u, v, hu, hv, huv, jdH⟩ := sno w hw
  exact ⟨WithLp.toLp 2 u, WithLp.toLp 2 v, hu, hv, huv, jdH⟩
theorem kHW (w : Qe ℝ (Fin 3))
    (hw : ‖w‖ = 1) :
    ∃ u v : Qe ℝ (Fin 3),
      dotProduct u u = 1 ∧ dotProduct v v = 1 ∧ dotProduct u v = 0 ∧
        crossProduct u v = (w : Fin 3 → ℝ) := by
  apply aeV0
  have h := real_inner_self_eq_norm_sq w
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hw, one_pow] using h
theorem szk {u v : Qe ℝ (Fin 3)}
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (huv : dotProduct u v = 0) :
    ‖(WithLp.toLp 2 (crossProduct u v) : Qe ℝ (Fin 3))‖ = 1 := by
  let w : Qe ℝ (Fin 3) := WithLp.toLp 2 (crossProduct u v)
  have aFr : dotProduct w w = 1 := snn hu hv huv
  have aek : ‖w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact aFr
  nlinarith [norm_nonneg w]
end Poincare.LinearAlgebra
end
section
namespace Poincare.MeasureTheory.eKe
theorem nIL (k : ℕ) (B : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ k *
      Real.exp (B * ((j : ℝ) + 1) - (j : ℝ) ^ 2 / c)) := by
  let M := B + 1 + c * (B + 1) ^ 2 / 4
  have hs : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ k * Real.exp (-((j : ℝ) + 1))) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_pow_mul_exp_neg_nat_mul k (show (0 : ℝ) < 1 by norm_num))
  apply (hs.mul_left (Real.exp M)).of_nonneg_of_le (fun _ ↦ by positivity)
  intro j
  have afR : B * ((j : ℝ) + 1) - (j : ℝ) ^ 2 / c ≤ M - ((j : ℝ) + 1) := by
    apply (le_sub_iff_add_le).mpr
    dsimp [M]
    have hsq := sq_nonneg ((j : ℝ) - c * (B + 1) / 2)
    have heq : (j : ℝ) ^ 2 / c * c = (j : ℝ) ^ 2 := div_mul_cancel₀ _ hc.ne'
    nlinarith
  calc
    _ ≤ ((j : ℝ) + 1) ^ k * Real.exp (M - ((j : ℝ) + 1)) := by gcongr
    _ = Real.exp M * (((j : ℝ) + 1) ^ k * Real.exp (-((j : ℝ) + 1))) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
theorem aeMt (k : ℕ) (B : ℝ) {c : ℝ} (hc : 0 < c) :
    0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ k *
      Real.exp (B * ((j : ℝ) + 1) - (j : ℝ) ^ 2 / c) := by
  exact (nIL k B hc).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)
end Poincare.MeasureTheory.eKe
end
section
open Set MeasureTheory Function
open scoped ENNReal
namespace Poincare.MeasureTheory.eKe
variable {X : Type*} [MetricSpace X] [Qq X] [Jj X]
def shell (x : X) (r : ℝ) (j : ℕ) : Set X :=
  {y | (j : ℝ) * r ≤ dist x y ∧ dist x y < ((j : ℝ) + 1) * r}
theorem sjy (x : X) (r : ℝ) (j : ℕ) :
    MeasurableSet (shell x r j) :=
  (measurableSet_le measurable_const (continuous_const.dist continuous_id).measurable).inter
    (measurableSet_lt (continuous_const.dist continuous_id).measurable measurable_const)
omit [Qq X] [Jj X] in
theorem sjw (x : X) (r : ℝ) (j : ℕ) :
    shell x r j ⊆ Metric.ball x (((j : ℝ) + 1) * r) := by
  intro y hy
  simpa only [Metric.mem_ball, dist_comm] using hy.2
omit [Qq X] [Jj X] in
theorem sjz (x : X) {r : ℝ} (hr : 0 < r) :
    ⋃ j : ℕ, shell x r j = univ := by
  apply eq_univ_of_forall
  intro y
  refine mem_iUnion.mpr ⟨⌊dist x y / r⌋₊, ?_⟩
  constructor
  · exact (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg dist_nonneg hr.le))
  · exact (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (dist x y / r))
omit [Qq X] [Jj X] in
theorem aeMw (x : X) {r : ℝ} (hr : 0 < r) :
    Pairwise (Disjoint on shell x r) := by
  intro i j hij
  apply disjoint_left.mpr
  intro y hi hj
  rcases lt_or_gt_of_ne hij with hij | hji
  · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact (not_lt_of_ge (hj.1.trans' (mul_le_mul_of_nonneg_right h hr.le))) hi.2
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
    exact (not_lt_of_ge (hi.1.trans' (mul_le_mul_of_nonneg_right h hr.le))) hj.2
theorem aeMv (μ : Measure X) (x : X) {r : ℝ} (hr : 0 < r)
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) (K D : ℕ → ℝ)
    (hfinite : ∀ j, μ (shell x r j) < ⊤)
    (hbound : ∀ j, ∀ y ∈ shell x r j, ‖f y‖ ≤ K j)
    (hKD : ∀ j, K j * μ.real (shell x r j) ≤ D j)
    (hD : Summable D) :
    Integrable f μ ∧ (∫ y, ‖f y‖ ∂μ) ≤ ∑' j, D j := by
  have hi : ∀ j, IntegrableOn f (shell x r j) μ := by
    intro j
    apply IntegrableOn.of_bound (hfinite j) hf.restrict (K j)
    exact (ae_restrict_iff' (sjy x r j)).mpr
      (Filter.Eventually.of_forall (hbound j))
  have hle : ∀ j, (∫ y in shell x r j, ‖f y‖ ∂μ) ≤ D j := by
    intro j
    calc
      (∫ y in shell x r j, ‖f y‖ ∂μ) =
          ‖∫ y in shell x r j, ‖f y‖ ∂μ‖ :=
        (Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))).symm
      _ ≤ K j * μ.real (shell x r j) :=
        norm_setIntegral_le_of_norm_le_const (hfinite j)
          (fun y hy ↦ by simpa only [norm_norm] using hbound j y hy)
      _ ≤ D j := hKD j
  have hs : Summable (fun j ↦ ∫ y in shell x r j, ‖f y‖ ∂μ) :=
    hD.of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hle
  have hint := integrableOn_iUnion_of_summable_integral_norm hi hs
  rw [sjz x hr, integrableOn_univ] at hint
  refine ⟨hint, ?_⟩
  have heq := integral_iUnion (sjy x r)
    (aeMw x hr) hint.norm.integrableOn
  rw [sjz x hr, setIntegral_univ] at heq
  rw [heq]
  exact hs.tsum_le_tsum hle hD
end Poincare.MeasureTheory.eKe
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal
namespace Poincare.MeasureTheory
variable {X : Type*} [Qq X] {μ : Measure X} [SFinite μ]
theorem aeMr
    {d K L : X → X → ℝ≥0∞}
    (hd : Jc (Function.uncurry d))
    (hL : Jc (Function.uncurry L))
    (htri : ∀ x z y, d x y ≤ d x z + d z y)
    (hK : ∀ x, Jc (K x))
    (hmK : ∀ x, ∫⁻ y, K x y ∂μ ≤ 1)
    (hmL : ∀ x, ∫⁻ y, L x y ∂μ ≤ 1)
    {A B : ℝ≥0∞}
    (hA : ∀ x, ∫⁻ y, d x y * K x y ∂μ ≤ A)
    (hB : ∀ x, ∫⁻ y, d x y * L x y ∂μ ≤ B) (x : X) :
    ∫⁻ y, d x y * (∫⁻ z, K x z * L z y ∂μ) ∂μ ≤ A + B := by
  have fJI (z : X) : Jc (d z) := hd.comp measurable_prodMk_left
  have nIK (z : X) : Jc (L z) := hL.comp measurable_prodMk_left
  calc
    ∫⁻ y, d x y * (∫⁻ z, K x z * L z y ∂μ) ∂μ =
        ∫⁻ y, ∫⁻ z, d x y * (K x z * L z y) ∂μ ∂μ := by
      apply lintegral_congr
      intro y
      exact (lintegral_const_mul _
        ((hK x).mul (hL.comp measurable_prodMk_right))).symm
    _ = ∫⁻ z, ∫⁻ y, d x y * (K x z * L z y) ∂μ ∂μ := by
      exact lintegral_lintegral_swap
        (((fJI x).comp measurable_fst).mul
          (((hK x).comp measurable_snd).mul (hL.comp measurable_swap))).aemeasurable
    _ ≤ ∫⁻ z, d x z * K x z + K x z * B ∂μ := by
      apply lintegral_mono
      intro z
      calc
        ∫⁻ y, d x y * (K x z * L z y) ∂μ ≤
            ∫⁻ y, (d x z + d z y) * (K x z * L z y) ∂μ :=
          lintegral_mono fun y => mul_le_mul_left (htri x z y) _
        _ = d x z * K x z * (∫⁻ y, L z y ∂μ) +
            K x z * (∫⁻ y, d z y * L z y ∂μ) := by
          simp_rw [add_mul, ← mul_assoc]
          rw [lintegral_add_left
            ((nIK z).const_mul (d x z * K x z))]
          rw [lintegral_const_mul _ (nIK z)]
          congr 1
          simp_rw [mul_comm (d z _) (K x z), mul_assoc]
          exact lintegral_const_mul _ ((fJI z).mul (nIK z))
        _ ≤ d x z * K x z + K x z * B := by
          simpa only [mul_one] using
            add_le_add (mul_le_mul_right (hmL z) _) (mul_le_mul_right (hB z) _)
    _ = (∫⁻ z, d x z * K x z ∂μ) + (∫⁻ z, K x z ∂μ) * B := by
      rw [lintegral_add_left (f := fun z => d x z * K x z)
        ((fJI x).mul (hK x)), lintegral_mul_const _ (hK x)]
    _ ≤ A + B := by
      simpa only [one_mul] using add_le_add (hA x) (mul_le_mul_left (hmK x) B)
theorem aeMs
    {d : X → X → ℝ≥0∞} {K : ℝ → X → X → ℝ≥0∞}
    (hd : Jc (Function.uncurry d))
    (htri : ∀ x z y, d x y ≤ d x z + d z y)
    (hK : ∀ t, 0 < t → Jc (Function.uncurry (K t)))
    (al5 : ∀ t, 0 < t → ∀ x, ∫⁻ y, K t x y ∂μ ≤ 1)
    (hadd : ∀ s t, 0 < s → 0 < t → ∀ x y,
      K (s + t) x y = ∫⁻ z, K s x z * K t z y ∂μ)
    {C : ℝ≥0∞}
    (cQ : ∀ t, 0 < t → t ≤ 1 → ∀ x, ∫⁻ y, d x y * K t x y ∂μ ≤ C)
    (N : ℕ) {t : ℝ} (ht : 0 < t) (hN : t ≤ N) (x : X) :
    ∫⁻ y, d x y * K t x y ∂μ ≤ N * C := by
  induction N generalizing t x with
  | zero => norm_num at hN; linarith
  | succ N ih =>
    by_cases ht1 : t ≤ 1
    · exact (cQ t ht ht1 x).trans (by
        have h : (1 : ℝ≥0∞) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
        simpa only [one_mul] using mul_le_mul_left h C)
    · have hs : 0 < t - 1 := by linarith
      have hsN : t - 1 ≤ (N : ℝ) := by
        push_cast at hN
        linarith
      have heq : K t = K ((t - 1) + 1) := by congr 1; ring
      simp_rw [heq, hadd (t - 1) 1 hs zero_lt_one]
      have h := aeMr (K := K (t - 1)) hd (hK 1 zero_lt_one) htri
        (fun z => (hK (t - 1) hs).comp measurable_prodMk_left)
        (al5 (t - 1) hs) (al5 1 zero_lt_one)
        (fun z => ih hs hsN z) (cQ 1 zero_lt_one le_rfl) x
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        Function.comp_apply, Function.uncurry_apply_pair] using h
theorem tlq
    {d : X → X → ℝ} {K : ℝ → X → X → ℝ}
    (hd : Jc (Function.uncurry d)) (hd0 : ∀ x y, 0 ≤ d x y)
    (htri : ∀ x z y, d x y ≤ d x z + d z y)
    (hK : ∀ t, 0 < t → Jc (Function.uncurry (K t)))
    (hK0 : ∀ t, 0 < t → ∀ x y, 0 ≤ K t x y)
    (al5 : ∀ t, 0 < t → ∀ x,
      Integrable (K t x) μ ∧ (∫ y, K t x y ∂μ) ≤ 1)
    (hadd : ∀ s t, 0 < s → 0 < t → ∀ x y,
      Integrable (fun z => K s x z * K t z y) μ ∧
        K (s + t) x y = ∫ z, K s x z * K t z y ∂μ)
    {C : ℝ}
    (cQ : ∀ t, 0 < t → t ≤ 1 → ∀ x,
      Integrable (fun y => d x y * K t x y) μ ∧
        (∫ y, d x y * K t x y ∂μ) ≤ C)
    {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (fun y => d x y * K t x y) μ := by
  have hm : ∀ s, 0 < s → ∀ z, ∫⁻ y, ENNReal.ofReal (K s z y) ∂μ ≤ 1 := by
    intro s hs z
    rw [← ofReal_integral_eq_lintegral_ofReal (al5 s hs z).1
      (Filter.Eventually.of_forall (hK0 s hs z))]
    exact (ENNReal.ofReal_le_ofReal (al5 s hs z).2).trans_eq (by simp)
  have ha : ∀ s r, 0 < s → 0 < r → ∀ z y,
      ENNReal.ofReal (K (s + r) z y) =
        ∫⁻ w, ENNReal.ofReal (K s z w) * ENNReal.ofReal (K r w y) ∂μ := by
    intro s r hs hr z y
    rw [(hadd s r hs hr z y).2,
      ofReal_integral_eq_lintegral_ofReal (hadd s r hs hr z y).1
        (Filter.Eventually.of_forall fun w => mul_nonneg (hK0 s hs z w) (hK0 r hr w y))]
    simp_rw [ENNReal.ofReal_mul (hK0 s hs z _)]
  have hsm : ∀ s, 0 < s → s ≤ 1 → ∀ z,
      ∫⁻ y, ENNReal.ofReal (d z y) * ENNReal.ofReal (K s z y) ∂μ ≤
        ENNReal.ofReal C := by
    intro s hs hs1 z
    simp_rw [← ENNReal.ofReal_mul (hd0 z _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (cQ s hs hs1 z).1
      (Filter.Eventually.of_forall fun y => mul_nonneg (hd0 z y) (hK0 s hs z y))]
    exact ENNReal.ofReal_le_ofReal (cQ s hs hs1 z).2
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hbound := aeMs
    (μ := μ) (d := fun z y => ENNReal.ofReal (d z y))
    (K := fun s z y => ENNReal.ofReal (K s z y)) hd.ennreal_ofReal
    (fun z w y => (ENNReal.ofReal_le_ofReal (htri z w y)).trans
      ENNReal.ofReal_add_le)
    (fun s hs => (hK s hs).ennreal_ofReal) hm ha hsm N ht hN x
  have hnonneg : ∀ y, 0 ≤ d x y * K t x y :=
    fun y => mul_nonneg (hd0 x y) (hK0 t ht x y)
  refine ⟨((hd.comp measurable_prodMk_left).mul
    ((hK t ht).comp measurable_prodMk_left)).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnonneg)).mpr
  simp_rw [ENNReal.ofReal_mul (hd0 x _)]
  exact hbound.trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
end Poincare.MeasureTheory
end
section
open Set MeasureTheory
open scoped ENNReal
namespace Poincare.MeasureTheory
variable {X : Type*} [Jf X] [Qq X] [Jj X]
theorem sjA
    (μ : Measure X) (s : Finset X) {r v : ℝ≥0∞} {U : Set X}
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r + r ≤ edist x y)
    (hsub : ∀ x ∈ s, Metric.eball x r ⊆ U)
    (hvol : ∀ x ∈ s, v ≤ μ (Metric.eball x r)) :
    (s.card : ℝ≥0∞) * v ≤ μ U := by
  have hdisj : (s : Set X).PairwiseDisjoint (fun x => Metric.eball x r) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hxz hyz
    have htri := edist_triangle x z y
    have cQ : edist x z + edist z y < r + r := by
      exact ENNReal.add_lt_add (by simpa only [Metric.mem_eball, edist_comm] using hxz) hyz
    exact (not_lt_of_ge (hsep x hx y hy hxy)) (htri.trans_lt cQ)
  calc
    (s.card : ℝ≥0∞) * v = ∑ x ∈ s, v := by simp
    _ ≤ ∑ x ∈ s, μ (Metric.eball x r) := Finset.sum_le_sum hvol
    _ = μ (⋃ x ∈ s, Metric.eball x r) :=
      (measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_eball.measurableSet)).symm
    _ ≤ μ U := measure_mono (iUnion₂_subset hsub)
theorem lly
    (μ : Measure X) (s : Finset X) {r : ℝ≥0∞} {v : ℝ} {U : Set X}
    (hv : 0 < v) (hU : μ U ≠ ⊤)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r + r ≤ edist x y)
    (hsub : ∀ x ∈ s, Metric.eball x r ⊆ U)
    (hvol : ∀ x ∈ s, ENNReal.ofReal v ≤ μ (Metric.eball x r)) :
    (s.card : ℝ) ≤ (μ U).toReal / v := by
  have h := sjA μ s hsep hsub hvol
  have hreal := ENNReal.toReal_mono hU h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hv.le] at hreal
  exact (le_div_iff₀ hv).mpr hreal
theorem tqH
    (μ : Measure X) (s : Finset X) {r : ℝ≥0∞} {c : ℝ} {U : Set X}
    (hc : 0 < c) (hU0 : μ U ≠ 0) (hU : μ U ≠ ⊤)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r + r ≤ edist x y)
    (hsub : ∀ x ∈ s, Metric.eball x r ⊆ U)
    (hvol : ∀ x ∈ s, ENNReal.ofReal c * μ U ≤ μ (Metric.eball x r)) :
    (s.card : ℝ) ≤ c⁻¹ := by
  have h := sjA μ s hsep hsub hvol
  have hreal := ENNReal.toReal_mono hU h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hc.le] at hreal
  have mo : 0 < (μ U).toReal := ENNReal.toReal_pos hU0 hU
  have hcard : (s.card : ℝ) * c ≤ 1 := by
    apply (mul_le_mul_iff_left₀ mo).mp
    simpa only [mul_assoc, one_mul] using hreal
  simpa only [one_div] using (le_div_iff₀ hc).mpr hcard
end Poincare.MeasureTheory
end
section
open Metric Set Topology
universe u v
namespace Poincare.Topology
theorem zYc {X : Type u} {Y : Type v}
    [Qa X] [Qa Y]
    [CWComplex (univ : Set X)] [CWComplex.Finite (univ : Set X)]
    (h : X ≃ₜ Y) :
    ∃ D : CWComplex (univ : Set Y),
      letI := D
      CWComplex.Finite (univ : Set Y) ∧
        ∀ n : ℕ, Nonempty (Topology.CWComplex.cell (univ : Set Y) n ≃
          Topology.CWComplex.cell (univ : Set X) n) := by
  classical
  let e6W : ℕ → Type u := fun n => Topology.RelCWComplex.cell (univ : Set X) n
  let afEK (n : ℕ) : _root_.Finite (e6W n) :=
    Topology.CWComplex.FiniteType.finite_cell (C := (univ : Set X)) n
  let afEL (n : ℕ) : Fintype (e6W n) := Fintype.ofFinite _
  let dv1 : ℕ → Type v :=
    fun n => ULift.{v} (Fin (Fintype.card (e6W n)))
  let diV (n : ℕ) : dv1 n ≃ e6W n :=
    Equiv.ulift.trans (Fintype.equivFin (e6W n)).symm
  let indexEquiv : (Σ n, dv1 n) ≃ (Σ n, e6W n) :=
    Equiv.sigmaCongrRight diV
  let d1l : (n : ℕ) → dv1 n → PartialEquiv (Fin n → ℝ) Y :=
    fun n i => (Topology.RelCWComplex.map (C := (univ : Set X)) n (diV n i)).transEquiv
      h.toEquiv
  have hsource (n : ℕ) (i : dv1 n) : (d1l n i).source = ball 0 1 := by
    exact Topology.RelCWComplex.source_eq (C := (univ : Set X)) n (diV n i)
  have afe (n : ℕ) (i : dv1 n) :
      Qj (d1l n i) (closedBall 0 1) := by
    exact h.continuous.comp_continuousOn
      (Topology.RelCWComplex.continuousOn (C := (univ : Set X)) n (diV n i))
  have yQ (n : ℕ) (i : dv1 n) :
      Qj (d1l n i).symm (d1l n i).target := by
    exact (Topology.RelCWComplex.continuousOn_symm (C := (univ : Set X)) n (diV n i)).comp
      h.symm.continuous.continuousOn (fun _ hx => hx)
  have hfinite (n : ℕ) : _root_.Finite (dv1 n) := inferInstance
  have fpT : ∀ᶠ n in Filter.atTop, IsEmpty (dv1 n) := by
    have hold : ∀ᶠ n in Filter.atTop, IsEmpty (e6W n) := by
      change ∀ᶠ n in Filter.atTop,
        IsEmpty (Topology.RelCWComplex.cell (univ : Set X) n)
      exact Topology.CWComplex.FiniteDimensional.eventually_isEmpty_cell
    filter_upwards [hold] with n hn
    let : IsEmpty (e6W n) := hn
    exact ⟨fun i => isEmptyElim (diV n i)⟩
  have hdisjoint :
      (univ : Set (Σ n, dv1 n)).PairwiseDisjoint
        (fun ni => d1l ni.1 ni.2 '' ball 0 1) := by
    intro ⟨n, i⟩ _ ⟨m, j⟩ _ hne
    change Disjoint
      ((h ∘ Topology.RelCWComplex.map (C := (univ : Set X)) n (diV n i)) '' ball 0 1)
      ((h ∘ Topology.RelCWComplex.map (C := (univ : Set X)) m (diV m j)) '' ball 0 1)
    rw [image_comp, image_comp, disjoint_image_iff h.injective]
    change Disjoint
      (Topology.RelCWComplex.openCell n (diV n i))
      (Topology.RelCWComplex.openCell m (diV m j))
    apply Topology.CWComplex.disjoint_openCell_of_ne
    intro hold
    apply hne
    exact indexEquiv.injective hold
  have aph (n : ℕ) (i : dv1 n) :
      MapsTo (d1l n i) (sphere 0 1)
        (⋃ (m < n) (j : dv1 m), d1l m j '' closedBall 0 1) := by
    obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo (C := (univ : Set X)) n (diV n i)
    intro x hx
    change h (Topology.RelCWComplex.map (C := (univ : Set X)) n (diV n i) x) ∈ _
    obtain ⟨m, hm, j, _, z, hz, hzx⟩ := by
      simpa only [mem_iUnion, mem_image] using hI hx
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr
      ⟨(diV m).symm j, z, hz, ?_⟩⟩⟩
    simpa only [d1l, PartialEquiv.coe_transEquiv, Homeomorph.coe_toEquiv,
      Function.comp_apply, Equiv.apply_symm_apply] using congrArg h hzx
  have hcover :
      ⋃ (n : ℕ) (i : dv1 n), d1l n i '' closedBall 0 1 =
        (univ : Set Y) := by
    apply Subset.antisymm (subset_univ _)
    intro y _
    have hx : h.symm y ∈
        ⋃ (n : ℕ) (i : e6W n),
          Topology.RelCWComplex.map (C := (univ : Set X)) n i '' closedBall 0 1 := by
      change h.symm y ∈ ⋃ (n : ℕ) (i : Topology.RelCWComplex.cell (univ : Set X) n),
        Topology.CWComplex.closedCell n i
      rw [Topology.CWComplex.union]
      exact mem_univ _
    obtain ⟨n, i, z, hz, hzy⟩ := by
      simpa only [mem_iUnion, mem_image] using hx
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨(diV n).symm i, z, hz, ?_⟩⟩
    simpa only [d1l, PartialEquiv.coe_transEquiv, Homeomorph.coe_toEquiv,
      Function.comp_apply, Equiv.apply_symm_apply] using
      (congrArg h hzy).trans (h.apply_symm_apply y)
  let D := CWComplex.mkFinite (univ : Set Y) dv1 d1l fpT hfinite
    hsource afe yQ hdisjoint aph hcover
  refine ⟨D, ?_⟩
  let := D
  refine ⟨CWComplex.finite_mkFinite (univ : Set Y) dv1 d1l fpT hfinite
      hsource afe yQ hdisjoint aph hcover, ?_⟩
  intro n
  exact ⟨diV n⟩
end Poincare.Topology
end
section
open Set
open scoped Topology
namespace Poincare.Topology
theorem gI1
    {X : Type*} [Qa X] [Jg X]
    {O : Set X} (hO : IsOpen O) (p : X) :
    frontier (connectedComponentIn O p) ⊆ frontier O := by
  intro x hx
  refine ⟨closure_mono (connectedComponentIn_subset O p) hx.1, ?_⟩
  intro hxi
  have xQ : x ∈ O := interior_subset hxi
  have hV := hO.connectedComponentIn (x := x)
  have hxV := mem_connectedComponentIn xQ
  obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hx.1 _ hV hxV
  have hxC : x ∈ connectedComponentIn O p := by
    rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hzV]
    exact hxV
  exact hx.2 (hO.connectedComponentIn.interior_eq.symm ▸ hxC)
end Poincare.Topology
end
section
noncomputable section
open Set
namespace Poincare.Topology
theorem adTE
    {X : Type*} [Qa X] [T2Space X] [CompactSpace X]
    [Qp X] {K : Set X} (hK : IsClosed K) (kZ : K ≠ univ)
    {x : X} (hx : x ∈ K) :
    (connectedComponentIn K x ∩ frontier K).Nonempty := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  let z : K := ⟨x, hx⟩
  let B : Set K := Subtype.val ⁻¹' frontier K
  have hB : Qo B := (isClosed_frontier.preimage continuous_subtype_val).isCompact
  by_contra hnone
  have hdisj : B ∩ connectedComponent z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hyB, hyC⟩
    apply hnone
    refine ⟨y, ?_, hyB⟩
    rw [connectedComponentIn_eq_image hx]
    exact ⟨y, hyC, rfl⟩
  rw [connectedComponent_eq_iInter_isClopen] at hdisj
  obtain ⟨s, hs⟩ := hB.elim_finite_subfamily_closed
    (fun V : {V : Set K // IsClopen V ∧ z ∈ V} => (V : Set K))
    (fun V => V.property.1.isClosed) hdisj
  let V : Set K := ⋂ i ∈ s, (i : Set K)
  have hV : IsClopen V := isClopen_biInter_finset fun i _ => i.property.1
  have hzV : z ∈ V := mem_iInter₂.mpr fun i _ => i.property.2
  have csq : Subtype.val '' V ⊆ interior K := by
    rintro y ⟨w, hw, rfl⟩
    by_contra cib
    have hwB : w ∈ B := by
      change (w : X) ∈ frontier K
      rw [hK.frontier_eq]
      exact ⟨w.property, cib⟩
    exact (show (B ∩ V).Nonempty from ⟨w, hwB, hw⟩).ne_empty hs
  have hclosed : IsClosed (Subtype.val '' V : Set X) :=
    hK.isClosedEmbedding_subtypeVal.isClosedMap V hV.isClosed
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV.isOpen
  have heq : Subtype.val '' V = O ∩ interior K := by
    ext y
    constructor
    · intro hy
      have aB5 := csq hy
      rcases hy with ⟨w, hw, rfl⟩
      rw [← hOV] at hw
      exact ⟨hw, aB5⟩
    · rintro ⟨hyO, hyK⟩
      refine ⟨⟨y, interior_subset hyK⟩, ?_, rfl⟩
      rw [← hOV]
      exact hyO
  have hopen : IsOpen (Subtype.val '' V : Set X) := heq ▸ hO.inter isOpen_interior
  have hall : (Subtype.val '' V : Set X) = univ :=
    (show IsClopen (Subtype.val '' V : Set X) from ⟨hclosed, hopen⟩).eq_univ
      ⟨x, z, hzV, rfl⟩
  apply kZ
  apply eq_univ_of_univ_subset
  rw [← hall]
  exact csq.trans interior_subset
theorem qvD
    {X : Type*} [Qa X] [T2Space X]
    {C V : Set X} (hC : Qo C) (hconn : IsConnected C)
    (hV : IsOpen V) (nZ : (C ∩ V).Nonempty) {x : X} (hx : x ∈ C \ V) :
    (connectedComponentIn (C \ V) x ∩ frontier V).Nonempty := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : Qp C := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  let K : Set C := Subtype.val ⁻¹' Vᶜ
  have hK : IsClosed K := hV.isClosed_compl.preimage continuous_subtype_val
  have kZ : K ≠ univ := by
    intro hall
    obtain ⟨y, hyC, hyV⟩ := nZ
    have hmem : (⟨y, hyC⟩ : C) ∈ K := hall ▸ mem_univ _
    exact hmem hyV
  obtain ⟨y, hy, auv⟩ := adTE
    hK kZ (show (⟨x, hx.1⟩ : C) ∈ K from hx.2)
  refine ⟨y, ?_, ?_⟩
  · have hsub : Subtype.val '' connectedComponentIn K (⟨x, hx.1⟩ : C) ⊆ C \ V := by
      rintro z ⟨w, hw, rfl⟩
      exact ⟨w.property, connectedComponentIn_subset K _ hw⟩
    exact ((isPreconnected_connectedComponentIn.image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨⟨x, hx.1⟩, mem_connectedComponentIn hx.2, rfl⟩ hsub) ⟨y, hy, rfl⟩
  · have hh := continuous_subtype_val.frontier_preimage_subset Vᶜ auv
    rwa [frontier_compl] at hh
end Poincare.Topology
end
end
section
open Set
open scoped Topology
namespace Poincare.Topology
variable {X : Type*} [Qa X]
theorem beV
    {A D : Set X} (hA : IsPreconnected A) (cW : Disjoint A (frontier D))
    (nZ : (A ∩ interior D).Nonempty) : A ⊆ interior D := by
  have hcover : A ⊆ interior D ∪ interior Dᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact disjoint_left.mp cW
  apply hA.subset_left_of_subset_union isOpen_interior isOpen_interior _ hcover nZ
  exact disjoint_left.mpr fun x hx hx' => (interior_subset hx') (interior_subset hx)
theorem r54
    {K U : Set X} {p u : X} (hU : IsPreconnected U) (hUK : U ⊆ Kᶜ)
    (hu : u ∈ U) (hpK : p ∈ K) (hpU : p ∈ closure U) :
    p ∈ frontier (connectedComponentIn Kᶜ u) := by
  refine ⟨closure_mono (hU.subset_connectedComponentIn hu hUK) hpU, ?_⟩
  intro h
  exact connectedComponentIn_subset Kᶜ u (interior_subset h) hpK
theorem r35
    {K W U V : Set X} {p u v x : X} (hW : W ∈ 𝓝 p)
    (asY : W \ K = U ∪ V)
    (hU : IsPreconnected U) (hV : IsPreconnected V) (hu : u ∈ U) (hv : v ∈ V)
    (hp : p ∈ frontier (connectedComponentIn Kᶜ x)) :
    connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ u ∨
      connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ v := by
  have hUV : U ∪ V ⊆ Kᶜ := by
    rw [← asY]
    exact sdiff_subset_compl W K
  obtain ⟨z, hzW, hzC⟩ := mem_closure_iff.mp (frontier_subset_closure hp)
    (interior W) isOpen_interior (mem_interior_iff_mem_nhds.mpr hW)
  have i3o : z ∈ U ∪ V := by
    rw [← asY]
    exact ⟨interior_subset hzW, connectedComponentIn_subset Kᶜ x hzC⟩
  rcases i3o with hzU | hzV
  · exact Or.inl ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq
      (hU.subset_connectedComponentIn hu (subset_union_left.trans hUV) hzU)).symm)
  · exact Or.inr ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq
      (hV.subset_connectedComponentIn hv (subset_union_right.trans hUV) hzV)).symm)
theorem nxG
    {K W U V : Set X} {p u v x : X} (hW : W ∈ 𝓝 p)
    (asY : W \ K = U ∪ V)
    (hU : IsPreconnected U) (hV : IsPreconnected V) (hu : u ∈ U) (hv : v ∈ V)
    (hpK : p ∈ K) (hpU : p ∈ closure U) (hpV : p ∈ closure V) :
    p ∈ frontier (connectedComponentIn Kᶜ x) ↔
      connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ u ∨
        connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ v := by
  constructor
  · exact r35
      hW asY hU hV hu hv
  · have hUV : U ∪ V ⊆ Kᶜ := by
      rw [← asY]
      exact sdiff_subset_compl W K
    rintro (heq | heq)
    · rw [heq]
      exact r54
        hU (subset_union_left.trans hUV) hu hpK hpU
    · rw [heq]
      exact r54
        hV (subset_union_right.trans hUV) hv hpK hpV
end Poincare.Topology
end
section
open Set
namespace Poincare.Topology
theorem r52
    {X : Type*} [Qa X] {S C : Set X}
    (hS : IsPreconnected S)
    (cW : ∀ x ∈ S ∩ frontier C, S ⊆ C)
    (nZ : (S ∩ C).Nonempty) : S ⊆ C := by
  by_cases hne : (S ∩ frontier C).Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact cW x hx
  have hnot (x : X) (hx : x ∈ S) : x ∉ frontier C := fun h => hne ⟨x, hx, h⟩
  have hcover : S ⊆ interior C ∪ interior Cᶜ := by
    intro x hx
    rw [← compl_frontier_eq_union_interior]
    exact hnot x hx
  suffices hs : S ⊆ interior C from hs.trans interior_subset
  apply hS.subset_left_of_subset_union (u := interior C) (v := interior Cᶜ)
    isOpen_interior isOpen_interior
  · exact Set.disjoint_left.mpr fun x hx hy =>
      (show x ∉ C from interior_subset hy) (interior_subset hx)
  · exact hcover
  · obtain ⟨x, hx, hxC⟩ := nZ
    exact ⟨x, hx, (mem_interior_iff_notMem_frontier hxC).mpr (hnot x hx)⟩
theorem zV2
    {X Y : Type*} [Qa X] [Qp X] [Qa Y]
    (F : X × Real -> Y) {a b : Real}
    (hF : ∀ t ∈ Icc a b, Qh (fun x => F (x, t)))
    {C : Set Y} (hC : IsPreconnected C) {h : Y -> Real}
    (hh : Qj h C)
    (ju : ∀ x t, t ∈ Icc a b -> h (F (x, t)) = t)
    (hcover : C ⊆ F '' (univ ×ˢ Icc a b))
    (ha : a ∈ h '' C) (hb : b ∈ h '' C)
    (cW : ∀ t ∈ Icc a b, ∀ x, F (x, t) ∈ frontier C ->
      range (fun y => F (y, t)) ⊆ C) :
    C = F '' (univ ×ˢ Icc a b) := by
  apply Subset.antisymm hcover
  rintro y ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
  have bAn : t ∈ h '' C := (hC.image h hh).Icc_subset ha hb ht
  obtain ⟨p, hp, hpt⟩ := bAn
  obtain ⟨⟨q, u⟩, ⟨_, hu⟩, hqp⟩ := hcover hp
  have hut : u = t := (ju q u hu).symm.trans ((congrArg h hqp).trans hpt)
  subst u
  have hsub : range (fun z => F (z, t)) ⊆ C := by
    apply r52 (isPreconnected_range (hF t ht))
    · rintro z ⟨⟨w, rfl⟩, hz⟩
      exact cW t ht w hz
    · exact ⟨p, ⟨q, hqp⟩, hp⟩
  exact hsub (mem_range_self x)
theorem zWt
    {X Y : Type*} [Qa X] [Qp X] [Qa Y]
    (F : X × Real -> Y) {a b : Real}
    (hF : ∀ t ∈ Icc a b, Qh (fun x => F (x, t)))
    {C K : Set Y} (hC : IsPreconnected C) {h : Y -> Real}
    (hh : Qj h C)
    (ju : ∀ x t, t ∈ Icc a b -> h (F (x, t)) = t)
    (hKC : K ⊆ C) (hKh : ∀ p ∈ K, h p ≤ a)
    (acR : range (fun x => F (x, a)) ⊆ K)
    (hcover : C ⊆ K ∪ F '' (univ ×ˢ Icc a b))
    (ha : a ∈ h '' C) (hb : b ∈ h '' C)
    (cW : ∀ t ∈ Icc a b, ∀ x, F (x, t) ∈ frontier C ->
      range (fun y => F (y, t)) ⊆ C) :
    C = K ∪ F '' (univ ×ˢ Icc a b) := by
  apply Subset.antisymm hcover
  rintro y (hyK | ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩)
  · exact hKC hyK
  by_cases hta : t = a
  · subst t
    exact hKC (acR (mem_range_self x))
  have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
  obtain ⟨p, hp, hpt⟩ := (hC.image h hh).Icc_subset ha hb ht
  change h p = t at hpt
  have aSL : p ∉ K := fun hpK => hat.not_ge (hpt ▸ hKh p hpK)
  obtain ⟨⟨q, u⟩, ⟨_, hu⟩, hqp⟩ := (hcover hp).resolve_left aSL
  have hut : u = t := (ju q u hu).symm.trans ((congrArg h hqp).trans hpt)
  subst u
  have hsub : range (fun z => F (z, t)) ⊆ C := by
    apply r52 (isPreconnected_range (hF t ht))
    · rintro z ⟨⟨w, rfl⟩, hz⟩
      exact cW t ht w hz
    · exact ⟨p, ⟨q, hqp⟩, hp⟩
  exact hsub (mem_range_self x)
end Poincare.Topology
end
section
noncomputable section
open Set
open scoped BigOperators
namespace Poincare.Topology
theorem qvI
    {I X : Type*} {b : I → X} (hb : Function.Injective b) {C : Set X}
    {p q : X} (hpq : p ≠ q) (hinter : range b ∩ C = {p, q}) :
    Nat.card {i : I // b i ∈ C} = 2 := by
  change Nat.card (b ⁻¹' C) = 2
  rw [← Nat.card_image_of_injective hb, image_preimage_eq_inter_range, inter_comm,
    hinter]
  exact Set.ncard_pair hpq
theorem adTw
    {I J : Type*} [Finite I] (f : I → J) (hf : Function.Surjective f)
    (hI : Nat.card I = 4) (aiS : ∀ j, Nat.card {i // f i = j} = 2) :
    Nat.card J = 2 := by
  classical
  let : Finite J := Finite.of_surjective f hf
  let : Fintype J := Fintype.ofFinite J
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma, hI] at h
  simp only [aiS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    (show Nat.card J * 2 = 2 * 2 by simpa [Nat.card_eq_fintype_card] using h)
theorem gNZ
    {X : Type*} [Qa X] {K : Set X} (p q : K) :
    ConnectedComponents.mk p = ConnectedComponents.mk q ↔
      (p : X) ∈ connectedComponentIn K q := by
  rw [ConnectedComponents.coe_eq_coe', connectedComponentIn_eq_image q.property]
  constructor
  · exact fun hp => ⟨p, hp, rfl⟩
  · rintro ⟨r, hr, heq⟩
    have : r = p := Subtype.ext heq
    exact this ▸ hr
theorem qvG
    {X I : Type*} [Qa X] [Finite I] {K : Set X}
    (b : I → K) (hI : Nat.card I = 4)
    (aiS : ∀ q : K,
      Nat.card {i : I // (b i : X) ∈ connectedComponentIn K q} = 2) :
    Nat.card (ConnectedComponents K) = 2 := by
  let f : I → ConnectedComponents K := fun i => ConnectedComponents.mk (b i)
  have hcard (q : K) : Nat.card {i // f i = ConnectedComponents.mk q} = 2 := by
    have heq : {i : I | f i = ConnectedComponents.mk q} =
        {i : I | (b i : X) ∈ connectedComponentIn K q} := by
      ext i
      exact gNZ (b i) q
    change Nat.card {i : I | f i = ConnectedComponents.mk q} = 2
    rw [heq]
    exact aiS q
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    have hn : Nonempty {i // f i = ConnectedComponents.mk q} :=
      (Nat.card_ne_zero.mp (by rw [hcard]; decide)).1
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, hi⟩
  apply adTw f hsurj hI
  intro c
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  exact hcard q
theorem adTx
    {X I : Type*} [Qa X] [Finite I] {K : Set X}
    (b : I → K) (hI : Nat.card I = 4)
    (aiS : ∀ q : K,
      Nat.card {i : I // (b i : X) ∈ connectedComponentIn K q} = 2) :
    Nonempty (ConnectedComponents K ≃ Fin 2) := by
  have hc := qvG b hI aiS
  have hn : Nat.card (ConnectedComponents K) ≠ 0 := by rw [hc]; decide
  exact ⟨(Nat.equivFinOfCardPos hn).trans (finCongr hc)⟩
end Poincare.Topology
end
end
section
open Set
namespace Poincare.Topology
theorem adTF
    {X I : Type*} [Qa X] [Finite I] (U : I → Set X)
    (hconnected : ∀ i, IsPreconnected (U i)) (hcover : ⋃ i, U i = univ) :
    Finite (ConnectedComponents X) := by
  have hi (i : I) : (ConnectedComponents.mk '' U i).Subsingleton := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ConnectedComponents.coe_eq_coe'.mpr
      ((hconnected i).subset_connectedComponent hy hx)
  have hfinite := finite_iUnion (fun i => (hi i).finite)
  rw [← image_iUnion, hcover, image_univ, ConnectedComponents.range_coe] at hfinite
  exact finite_univ_iff.mp hfinite
theorem rZW
    {X I : Type*} [Qa X] [Finite I] {S : Set X} (U : I → Set X)
    (hconnected : ∀ i, IsPreconnected (U i)) (hcover : ⋃ i, U i = S) :
    Finite (ConnectedComponents S) := by
  apply adTF
    (fun i => (Subtype.val : S → X) ⁻¹' U i)
  · intro i
    apply _root_.Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range, Subtype.range_val,
      inter_eq_left.mpr (hcover ▸ subset_iUnion U i)]
    exact hconnected i
  · ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hcover.symm ▸ x.property)
private def r53 {X Y : Type*} [Qa X] [Qa Y]
    (f : X → Y) (hf : Qh f) : ConnectedComponents X → ConnectedComponents Y :=
  fun q => q.lift (fun x => ConnectedComponents.mk (f x)) (fun x y hxy => by
    apply ConnectedComponents.coe_eq_coe'.mpr
    exact hf.mapsTo_connectedComponent y (connectedComponent_eq_iff_mem.mp hxy))
theorem adTG
    {X Y : Type*} [Qa X] [Qa Y]
    [Finite (ConnectedComponents X)] {f : X → Y}
    (hf : Qh f) (hsurj : Function.Surjective f) :
    Finite (ConnectedComponents Y) := by
  apply Finite.of_surjective (r53 f hf)
  intro q
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨ConnectedComponents.mk x, rfl⟩
theorem adKW
    {X Y : Type*} [Qa X] [Qa Y]
    {S : Set X} [Finite (ConnectedComponents S)] {f : X → Y}
    (hf : Qj f S) : Finite (ConnectedComponents (f '' S)) := by
  let g : S → (f '' S) := fun x => ⟨f x, mem_image_of_mem f x.property⟩
  apply adTG
    (f := g) (hf.domRestrict.subtype_mk _)
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩
theorem adNi
    {X : Type*} [Qa X] {K : Set X} (hK : Qo K)
    (cW : ∀ x ∈ Kᶜ, (frontier (connectedComponentIn Kᶜ x) ∩ K).Nonempty)
    (hloc : ∀ x ∈ K, ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ Finite (ConnectedComponents ((U \ K) : Set X))) :
    Finite (ConnectedComponents (Kᶜ : Set X)) := by
  classical
  choose U hopen hmem hfinite using fun x : K => hloc x x.property
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  let D (p : s) : Set X := U p.val \ K
  let inclusion (p : s) : D p → (Kᶜ : Set X) := fun z => ⟨z.val, z.property.2⟩
  have hcont (p : s) : Qh (inclusion p) := continuous_subtype_val.subtype_mk _
  let F : (Σ p : s, ConnectedComponents (D p)) → ConnectedComponents (Kᶜ : Set X) :=
    fun q => r53 (inclusion q.1) (hcont q.1) q.2
  have (p : s) : Finite (ConnectedComponents (D p)) := hfinite p.val
  apply Finite.of_surjective F
  intro q
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨y, auv, hyK⟩ := cW x x.property
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hs hyK)
  obtain ⟨z, hzU, i1a⟩ :=
    mem_closure_iff.mp (frontier_subset_closure auv) _ (hopen p) hyp
  have hzK : z ∈ Kᶜ := connectedComponentIn_subset Kᶜ x i1a
  refine ⟨⟨⟨p, hp⟩, ConnectedComponents.mk ⟨z, hzU, hzK⟩⟩, ?_⟩
  change ConnectedComponents.mk (⟨z, hzK⟩ : (Kᶜ : Set X)) = ConnectedComponents.mk x
  apply ConnectedComponents.coe_eq_coe'.mpr
  rw [connectedComponentIn_eq_image x.property] at i1a
  obtain ⟨a, ha, rfl⟩ := i1a
  exact ha
end Poincare.Topology
end
section
open Set Function
namespace Poincare.Topology
theorem adTz
    {X ι : Type*} [Qa X] [Qp X] [Finite ι]
    {h : X → ℝ} (hh : Qh h) (U : ι → Set X)
    (hcover : ∀ x, ∃ i, x ∈ U i) {D : ℝ} (hD : 0 ≤ D)
    (aE5 : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, |h x - h y| ≤ D)
    (x y : X) : h y - h x ≤ Nat.card ι * D := by
  classical
  let N := Nat.card ι
  obtain ⟨i₀, _⟩ := hcover x
  let : Nonempty ι := ⟨i₀⟩
  have hN : 0 < N := Nat.card_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  by_contra! abo
  let r := (h y - h x) / N
  have hrD : D < r := by
    apply (lt_div_iff₀ hNr).mpr
    simpa only [mul_comm] using abo
  have hr : 0 < r := hD.trans_lt hrD
  have afFh : (N : ℝ) * r = h y - h x := by dsimp only [r]; field_simp
  have aAW (i : Fin (N + 1)) : ∃ z : X, h z = h x + (i.val : ℝ) * r := by
    have hi : (i.val : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have himem : h x + (i.val : ℝ) * r ∈ Icc (h x) (h y) := by
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr.le)
      · nlinarith
    obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value
      (mem_univ x) (mem_univ y) hh.continuousOn himem
    exact ⟨z, hz⟩
  choose z hz using aAW
  choose index hindex using fun i => hcover (z i)
  have hne (i j : Fin (N + 1)) (hlt : i.val < j.val) : index i ≠ index j := by
    intro hij
    have r50 := aE5 (index j) (z i) (hij ▸ hindex i) (z j) (hindex j)
    rw [hz i, hz j] at r50
    have hstep : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
    have hdiff : 0 ≤ h x + (j.val : ℝ) * r - (h x + (i.val : ℝ) * r) := by
      nlinarith
    rw [abs_sub_comm, abs_of_nonneg hdiff] at r50
    nlinarith
  have hinj : Injective index := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (hne i j hlt hij).elim
    · exact Fin.ext heq
    · exact (hne j i hgt hij.symm).elim
  have hcard := Nat.card_le_card_of_injective index hinj
  rw [Nat.card_fin] at hcard
  omega
theorem sxZ
    {X Y ι : Type*} [PseudoMetricSpace X] [Qp X]
    [PseudoMetricSpace Y] [Finite ι]
    (f : X → Y) (q : ι → Y) {r D : ℝ} (hD : 0 ≤ D)
    (hcover : ∀ x : X, ∃ i, dist (f x) (q i) < r)
    (hlocal : ∀ x y : X, dist (f x) (f y) < 2 * r → dist x y ≤ D)
    (x y : X) : dist x y ≤ Nat.card ι * D := by
  have aE5 : ∀ i, ∀ z ∈ f ⁻¹' Metric.ball (q i) r,
      ∀ w ∈ f ⁻¹' Metric.ball (q i) r, |dist x z - dist x w| ≤ D := by
    intro i z hz w hw
    have hrev : |dist x z - dist x w| ≤ dist z w := by
      simpa only [dist_comm] using abs_dist_sub_le z w x
    apply hrev.trans
    apply hlocal
    have htri := dist_triangle (f z) (q i) (f w)
    rw [dist_comm (q i) (f w)] at htri
    exact htri.trans_lt (by simpa only [two_mul] using add_lt_add hz hw)
  have h := adTz (h := dist x)
    (continuous_const.dist continuous_id) (fun i => f ⁻¹' Metric.ball (q i) r)
    hcover hD aE5 x y
  simpa only [dist_self, sub_zero] using h
end Poincare.Topology
end
section
namespace Poincare.Topology
set_option synthInstance.maxSize 256 in
theorem adTA
    (c : Fin 2 × Fin 2 → Fin 2)
    (hcard : ∀ j, (Finset.univ.filter (fun i => c i = j)).card = 2)
    (atY : c (0, 0) ≠ c (1, 1)) :
    (∀ i j, c i = c j ↔ i.1 = j.1) ∨
      (∀ i j, c i = c j ↔ i.2 = j.2) := by
  have h : ∀ c : Fin 2 × Fin 2 → Fin 2,
      (∀ j, (Finset.univ.filter (fun i => c i = j)).card = 2) →
      c (0, 0) ≠ c (1, 1) →
      (∀ i j, c i = c j ↔ i.1 = j.1) ∨
        (∀ i j, c i = c j ↔ i.2 = j.2) := by decide
  exact h c hcard atY
theorem adTB
    (c : Fin 2 × Fin 2 → Fin 2)
    (hcard : ∀ j, (Finset.univ.filter (fun i => c i = j)).card = 2)
    (atY : c (0, 0) = c (1, 1)) :
    c (0, 1) = c (1, 0) ∧ c (0, 0) ≠ c (0, 1) := by
  have h : ∀ c : Fin 2 × Fin 2 → Fin 2,
      (∀ j, (Finset.univ.filter (fun i => c i = j)).card = 2) →
      c (0, 0) = c (1, 1) →
      c (0, 1) = c (1, 0) ∧ c (0, 0) ≠ c (0, 1) := by decide
  exact h c hcard atY
end Poincare.Topology
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Poincare.Topology
variable {X : Type*} [Qa X]
private theorem r51
    {K L : Set X} {q : X} {g : ℝ → X} (hg : Qh g)
    (hL : range g ⊆ L) {t : ℝ} (ht : g t ∈ connectedComponentIn K q)
    (hlocal : ∃ W : Set X, IsOpen W ∧ g t ∈ W ∧ W ∩ L ⊆ K) :
    ∃ u v : ℝ, t ∈ Ioo u v ∧ g '' Ioo u v ⊆ connectedComponentIn K q := by
  obtain ⟨W, hW, htW, hWK⟩ := hlocal
  obtain ⟨u, v, htuv, huv⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hW.preimage hg).mem_nhds htW)
  refine ⟨u, v, htuv, ?_⟩
  have hc := (isPreconnected_Ioo.image g hg.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem g htuv) (show g '' Ioo u v ⊆ K from ?_)
  · rwa [← connectedComponentIn_eq ht] at hc
  · rintro x ⟨s, hs, rfl⟩
    exact hWK ⟨huv hs, hL (mem_range_self s)⟩
theorem qvL
    [T1Space X] {K L B : Set X} {q z : X} (hKL : K ⊆ L) (hz : z ∉ K)
    {g : ℝ → X} (hg : Topology.IsEmbedding g) {a b : ℝ} (hab : a < b)
    (xO : g '' Icc a b = connectedComponentIn K q)
    (hrange : range g = connectedComponentIn L q \ {z})
    (hlocal : ∀ x ∈ K \ B, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ∩ L ⊆ K)
    (kS : ∀ x ∈ B, ∃ d : ℝ, 0 < d ∧ ∃ f : ℝ → X,
      Qj f (Ioo (-d) d) ∧ f 0 = x ∧
      f '' Ioo (-d) d ⊆ L ∧ ∀ t ∈ Ioo (-d) d, f t ∈ K ↔ 0 ≤ t) :
    B ∩ connectedComponentIn K q = {g a, g b} := by
  have hL : range g ⊆ L := by
    rw [hrange]
    exact fun x hx => connectedComponentIn_subset L q hx.1
  have ha : g a ∈ connectedComponentIn K q := by
    rw [← xO]
    exact mem_image_of_mem g ⟨le_rfl, hab.le⟩
  have hb : g b ∈ connectedComponentIn K q := by
    rw [← xO]
    exact mem_image_of_mem g ⟨hab.le, le_rfl⟩
  have haB : g a ∈ B := by
    by_contra hn
    obtain ⟨u, v, huv, hsub⟩ := r51 hg.continuous
      hL ha (hlocal (g a) ⟨connectedComponentIn_subset K q ha, hn⟩)
    obtain ⟨s, hus, hsa⟩ := exists_between huv.1
    have hs := hsub (mem_image_of_mem g (show s ∈ Ioo u v from ⟨hus, hsa.trans huv.2⟩))
    rw [← xO] at hs
    obtain ⟨t, ht, heq⟩ := hs
    have hts := hg.injective heq
    exact (not_le_of_gt hsa) (hts ▸ ht.1)
  have hbB : g b ∈ B := by
    by_contra hn
    obtain ⟨u, v, huv, hsub⟩ := r51 hg.continuous
      hL hb (hlocal (g b) ⟨connectedComponentIn_subset K q hb, hn⟩)
    obtain ⟨s, hbs, hsv⟩ := exists_between huv.2
    have hs := hsub (mem_image_of_mem g (show s ∈ Ioo u v from ⟨huv.1.trans hbs, hsv⟩))
    rw [← xO] at hs
    obtain ⟨t, ht, heq⟩ := hs
    have hts := hg.injective heq
    exact (not_le_of_gt hbs) (hts ▸ ht.2)
  apply subset_antisymm
  · rintro x ⟨hxB, hx⟩
    obtain ⟨t, ht, rfl⟩ := xO.symm ▸ hx
    by_cases hta : t = a
    · simp [hta]
    by_cases htb : t = b
    · simp [htb]
    have hti : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),
      lt_of_le_of_ne ht.2 htb⟩
    obtain ⟨d, hd, f, hf, hf0, hfL, hfK⟩ := kS (g t) hxB
    have h0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_neg_of_pos hd, hd⟩
    have hft : f 0 ∈ connectedComponentIn L q := by
      rw [hf0]
      exact connectedComponentIn_mono q hKL hx
    have hfcomp : f '' Ioo (-d) d ⊆ connectedComponentIn L q := by
      have hh := (isPreconnected_Ioo.image f hf).subset_connectedComponentIn
        (mem_image_of_mem f h0) hfL
      rwa [← connectedComponentIn_eq hft] at hh
    obtain ⟨W, hW, hpre⟩ := hg.isInducing.isOpen_iff.mp (isOpen_Ioo : IsOpen (Ioo a b))
    have htW : g t ∈ W := by
      show t ∈ g ⁻¹' W
      rwa [hpre]
    have htz : g t ≠ z := by
      intro heq
      exact hz (heq ▸ connectedComponentIn_subset K q hx)
    have hfcont : ContinuousAt f 0 := hf.continuousAt (Ioo_mem_nhds h0.1 h0.2)
    have hn : {s : ℝ | s ∈ Ioo (-d) d ∧ f s ∈ W ∧ f s ≠ z} ∈ 𝓝 0 := by
      refine inter_mem (Ioo_mem_nhds h0.1 h0.2) ?_
      refine hfcont (inter_mem (hW.mem_nhds ?_) (isOpen_compl_singleton.mem_nhds ?_))
      · rwa [hf0]
      · simpa [hf0] using htz
    obtain ⟨u, v, huv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
    obtain ⟨s, hus, hs0⟩ := exists_between huv.1
    have hs := hsub (show s ∈ Ioo u v from ⟨hus, hs0.trans huv.2⟩)
    have dfw : f s ∈ range g := by
      rw [hrange]
      exact ⟨hfcomp (mem_image_of_mem f hs.1), hs.2.2⟩
    obtain ⟨r, hr⟩ := dfw
    have cld : r ∈ Ioo a b := by
      rw [← hpre]
      change g r ∈ W
      rw [hr]
      exact hs.2.1
    have hsK : f s ∈ K := by
      apply connectedComponentIn_subset K q
      rw [← xO]
      exact ⟨r, ⟨cld.1.le, cld.2.le⟩, hr⟩
    exact ((not_le_of_gt hs0) ((hfK s hs.1).mp hsK)).elim
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · exact ⟨haB, ha⟩
    · rcases mem_singleton_iff.mp hx with rfl
      exact ⟨hbB, hb⟩
end Poincare.Topology
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Poincare.Topology
private theorem r55 {a b : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Icc a b ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ Icc (a - d) (b + d) ⊆ U := by
  obtain ⟨l, u, hau, hleft⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hsub ⟨le_rfl, hab⟩))
  obtain ⟨v, w, hbw, hright⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hsub ⟨hab, le_rfl⟩))
  obtain ⟨d, hd, hdb⟩ := exists_between (lt_min (sub_pos.mpr hau.1) (sub_pos.mpr hbw.2))
  refine ⟨d, hd, ?_⟩
  intro x hx
  have hda := hdb.trans_le (min_le_left _ _)
  have hdd := hdb.trans_le (min_le_right _ _)
  by_cases hxa : x < a
  · exact hleft ⟨by linarith [hx.1], hxa.trans hau.2⟩
  by_cases hbx : b < x
  · exact hright ⟨hbw.1.trans hbx, by linarith [hx.2]⟩
  exact hsub ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩
theorem adTH
    {a b : ℝ} (hab : a ≤ b) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hsub : Icc a b ×ˢ ({0} : Set ℝ) ⊆ W) :
    ∃ d : ℝ, 0 < d ∧ Icc (a - d) (b + d) ×ˢ Icc (-d) d ⊆ W := by
  obtain ⟨U, V, hU, hV, hIU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hW hsub
  obtain ⟨d, hd, hdU⟩ := r55 hab hU hIU
  obtain ⟨t, ht, htV⟩ := r55 (le_refl (0 : ℝ)) hV
    (by simpa using h0V)
  refine ⟨min d t, lt_min hd ht, ?_⟩
  intro x hx
  apply hUV
  constructor
  · apply hdU
    exact ⟨by linarith [hx.1.1, min_le_left d t],
      by linarith [hx.1.2, min_le_left d t]⟩
  · apply htV
    exact ⟨by linarith [hx.2.1, min_le_right d t],
      by linarith [hx.2.2, min_le_right d t]⟩
theorem qZB
    {I X : Type*} [Finite I] [Qa X] [T2Space X]
    (K O : I → Set X) (hK : ∀ i, Qo (K i))
    (hdisj : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i) :
    ∃ U : I → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ U i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  classical
  have hsep (i : I) : SeparatedNhds (K i) (⋃ j : {j : I // j ≠ i}, K j) := by
    apply SeparatedNhds.of_isCompact_isCompact (hK i)
      (isCompact_iUnion (fun j : {j : I // j ≠ i} => hK j))
    apply disjoint_iUnion_right.mpr
    intro j
    exact hdisj j.property.symm
  choose A B hA hB hKA hKB hAB using hsep
  let U : I → Set X := fun i => O i ∩ A i ∩ ⋂ j : {j : I // j ≠ i}, B j
  refine ⟨U, ?_, ?_⟩
  · intro i
    refine ⟨((hO i).inter (hA i)).inter (isOpen_iInter_of_finite (fun j => hB j)), ?_, ?_⟩
    · intro x hx
      refine ⟨⟨hKO i hx, hKA i hx⟩, mem_iInter.mpr ?_⟩
      intro j
      exact hKB j (mem_iUnion.mpr ⟨⟨i, j.property.symm⟩, hx⟩)
    · exact fun x hx => hx.1.1
  · intro i j hij
    apply (hAB i).mono
    · exact fun x hx => hx.1.2
    · exact fun x hx => mem_iInter.mp hx.2 ⟨i, hij⟩
theorem mpD
    {I X : Type*} [Finite I] [Qa X] [T2Space X]
    (F : I → ℝ × ℝ → X) (a b : I → ℝ) (hab : ∀ i, a i ≤ b i)
    (W : I → Set (ℝ × ℝ)) (hW : ∀ i, IsOpen (W i))
    (hFW : ∀ i, Qj (F i) (W i))
    (agO : ∀ i, Icc (a i) (b i) ×ˢ ({0} : Set ℝ) ⊆ W i)
    (hdisj : Pairwise (fun i j =>
      Disjoint (F i '' (Icc (a i) (b i) ×ˢ ({0} : Set ℝ)))
        (F j '' (Icc (a j) (b j) ×ˢ ({0} : Set ℝ)))))
    (O : I → Set X) (hO : ∀ i, IsOpen (O i))
    (hFO : ∀ i, F i '' (Icc (a i) (b i) ×ˢ ({0} : Set ℝ)) ⊆ O i) :
    ∃ d : ℝ, 0 < d ∧ ∃ U : I → Set X,
      (∀ i, IsOpen (U i) ∧ U i ⊆ O i ∧
        F i '' (Icc (a i) (b i) ×ˢ ({0} : Set ℝ)) ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ i, Icc (a i - d) (b i + d) ×ˢ Icc (-d) d ⊆ W i ∧
        F i '' (Icc (a i - d) (b i + d) ×ˢ Icc (-d) d) ⊆ U i := by
  let K : I → Set X := fun i => F i '' (Icc (a i) (b i) ×ˢ ({0} : Set ℝ))
  have hK (i : I) : Qo (K i) :=
    (isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((hFW i).mono (agO i))
  obtain ⟨U, hU, eeC⟩ :=
    qZB K O hK hdisj hO hFO
  have afm (i : I) : ∃ d : ℝ, 0 < d ∧
      Icc (a i - d) (b i + d) ×ˢ Icc (-d) d ⊆ W i ∩ (F i) ⁻¹' U i := by
    apply adTH (hab i)
      ((hFW i).isOpen_inter_preimage (hW i) (hU i).1)
    intro x hx
    exact ⟨agO i hx, (hU i).2.1 (mem_image_of_mem (F i) hx)⟩
  choose d hd r56 using afm
  have hN : IsOpen (⋂ i, Iio (d i)) := isOpen_iInter_of_finite (fun _ => isOpen_Iio)
  have h0N : (0 : ℝ) ∈ ⋂ i, Iio (d i) := mem_iInter.mpr hd
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hN.mem_nhds h0N)
  obtain ⟨ε, hε, hεu⟩ := exists_between hlu.2
  have hεd (i : I) : ε < d i :=
    mem_iInter.mp (hsub ⟨hlu.1.trans hε, hεu⟩) i
  refine ⟨ε, hε, U, fun i => ⟨(hU i).1, (hU i).2.2, (hU i).2.1⟩, eeC, ?_⟩
  intro i
  have cQ : Icc (a i - ε) (b i + ε) ×ˢ Icc (-ε) ε ⊆
      Icc (a i - d i) (b i + d i) ×ˢ Icc (-d i) (d i) := by
    intro x hx
    exact ⟨⟨by linarith [(hεd i), hx.1.1], by linarith [(hεd i), hx.1.2]⟩,
      ⟨by linarith [(hεd i), hx.2.1], by linarith [(hεd i), hx.2.2]⟩⟩
  refine ⟨fun x hx => (r56 i (cQ hx)).1, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  exact (r56 i (cQ hy)).2
end Poincare.Topology
end
end
section
open Set Function
namespace Poincare.Topology
theorem sxT
    {X Y ι : Type*} [Qa X] [PseudoMetricSpace Y] [Finite ι]
    (f : X → Y) (q : ι → Y) {r : ℝ}
    (hcover : ∀ x : X, ∃ i, dist (f x) (q i) < r)
    (hlocal : ∀ x y : X, dist (f x) (f y) < 2 * r → x ∈ connectedComponent y) :
    Finite (ConnectedComponents X) ∧
      Nat.card (ConnectedComponents X) ≤ Nat.card ι := by
  classical
  choose rep hrep using (ConnectedComponents.surjective_coe (α := X))
  choose index hindex using fun c : ConnectedComponents X => hcover (rep c)
  have hinj : Injective index := by
    intro c d hcd
    have hdist : dist (f (rep c)) (f (rep d)) < 2 * r := by
      have htri := dist_triangle (f (rep c)) (q (index c)) (f (rep d))
      have hc := hindex c
      have hd := hindex d
      rw [hcd, dist_comm (q (index d)) (f (rep d))] at htri
      rw [hcd] at hc
      simpa only [two_mul] using htri.trans_lt (add_lt_add hc hd)
    have heq := ConnectedComponents.coe_eq_coe'.mpr (hlocal (rep c) (rep d) hdist)
    simpa only [hrep] using heq
  exact ⟨Finite.of_injective index hinj, Nat.card_le_card_of_injective index hinj⟩
end Poincare.Topology
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace Poincare.Topology
variable {X : Type*} [Qa X]
def jd9 (f : X → ℝ) (O : Set X) (a : ℝ) (x : X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
    IsPreconnected (V ∩ f ⁻¹' Iio a) ∧
    V ∩ f ⁻¹' Iic a ⊆ closure (V ∩ f ⁻¹' Iio a)
variable [Jg X]
theorem qw3
    {f : X → ℝ} {O : Set X} (hO : IsOpen O) (hf : Qj f O)
    {p : X} {a : ℝ} (hp : p ∈ O) (hpa : f p < a)
    (hclosure : closure (connectedComponentIn (O ∩ f ⁻¹' Iio a) p) ⊆ O)
    (hlocal : ∀ x ∈ O, f x = a →
      (∀ᶠ y in 𝓝 x, y ≠ x → f x < f y) ∨ jd9 f O a x) :
    connectedComponentIn (O ∩ f ⁻¹' Iic a) p =
      closure (connectedComponentIn (O ∩ f ⁻¹' Iio a) p) := by
  let C := connectedComponentIn (O ∩ f ⁻¹' Iio a) p
  let S := O ∩ f ⁻¹' Iic a
  have hpC : p ∈ C := mem_connectedComponentIn ⟨hp, hpa⟩
  have hCS : closure C ⊆ S := by
    intro x hx
    refine ⟨hclosure hx, ?_⟩
    by_contra hxa
    have hax : a < f x := lt_of_not_ge hxa
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff.mp hx (O ∩ f ⁻¹' Ioi a)
      (hf.isOpen_inter_preimage hO isOpen_Ioi) ⟨hclosure hx, hax⟩
    have hya : f y < a := (connectedComponentIn_subset _ _ hyC).2
    exact (not_lt_of_ge hya.le) (show a < f y from hy.2)
  have kH (x : X) (hx : x ∈ closure C) (V : Set X) (hV : IsOpen V)
      (hxV : x ∈ V) (hVO : V ⊆ O) (hconn : IsPreconnected (V ∩ f ⁻¹' Iio a)) :
      V ∩ f ⁻¹' Iio a ⊆ C := by
    obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hx V hV hxV
    have adTC : z ∈ V ∩ f ⁻¹' Iio a :=
      ⟨hzV, (connectedComponentIn_subset _ _ hzC).2⟩
    have hsub := hconn.subset_connectedComponentIn adTC
      (show V ∩ f ⁻¹' Iio a ⊆ O ∩ f ⁻¹' Iio a from fun y hy => ⟨hVO hy.1, hy.2⟩)
    rwa [← connectedComponentIn_eq hzC] at hsub
  have bkK : IsOpen ((Subtype.val : S → X) ⁻¹' closure C) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hxC : (x : X) ∈ closure C := hx
    suffices ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧ V ∩ S ⊆ closure C by
      obtain ⟨V, hV, hxV, hVK⟩ := this
      exact mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hxV)
        (fun y hy => hVK ⟨hy, y.2⟩)
    by_cases hxa : f x < a
    · let V := connectedComponentIn (O ∩ f ⁻¹' Iio a) x
      have hV : IsOpen V := (hf.isOpen_inter_preimage hO isOpen_Iio).connectedComponentIn
      have hxV : (x : X) ∈ V := mem_connectedComponentIn ⟨x.2.1, hxa⟩
      have hVO : V ⊆ O := fun y hy => (connectedComponentIn_subset _ _ hy).1
      have adTD : V ∩ f ⁻¹' Iio a = V := inter_eq_left.mpr
        (fun y hy => (connectedComponentIn_subset _ _ hy).2)
      have hVC := kH x hxC V hV hxV hVO
        (by rw [adTD]; exact isPreconnected_connectedComponentIn)
      refine ⟨V, hV, hxV, fun y hy => subset_closure ?_⟩
      exact hVC ⟨hy.1, (connectedComponentIn_subset _ _ hy.1).2⟩
    · have hxa : f x = a := le_antisymm x.2.2 (le_of_not_gt hxa)
      rcases hlocal x x.2.1 hxa with hmin | ⟨V, hV, hxV, hVO, hconn, hdense⟩
      · obtain ⟨V, asj, hV, hxV⟩ := mem_nhds_iff.mp hmin
        obtain ⟨y, hyV, hyC⟩ := mem_closure_iff.mp hxC V hV hxV
        have hya : f y < a := (connectedComponentIn_subset _ _ hyC).2
        have hyx : y ≠ (x : X) := by intro heq; simp [heq, hxa] at hya
        have hxy := asj hyV hyx
        exact (not_lt_of_ge (hxa ▸ hxy.le)) hya |>.elim
      · exact ⟨V, hV, hxV, fun y hy =>
          closure_mono (kH x hxC V hV hxV hVO hconn) (hdense ⟨hy.1, hy.2.2⟩)⟩
  have hclopen : IsClopen ((Subtype.val : S → X) ⁻¹' closure C) :=
    ⟨isClosed_closure.preimage continuous_subtype_val, bkK⟩
  apply subset_antisymm
  · intro x hx
    rw [connectedComponentIn_eq_image (show p ∈ S from ⟨hp, hpa.le⟩)] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hclopen.connectedComponent_subset (subset_closure hpC) hy
  · exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hpC) hCS
end Poincare.Topology
end
end
section
open Set
namespace Poincare.Topology
theorem aaVu
    {X : Type*} [Qa X] {W A : Set X} (hAW : A ⊆ W)
    (p : W) (hp : p.val ∈ A) :
    Subtype.val '' connectedComponentIn ((Subtype.val : W → X) ⁻¹' A) p =
      connectedComponentIn A p.val := by
  let C := connectedComponentIn A p.val
  have hCW : C ⊆ W := (connectedComponentIn_subset _ _).trans hAW
  have aHl : Subtype.val '' ((Subtype.val : W → X) ⁻¹' C) = C := by
    apply image_preimage_eq_of_subset
    intro x hx
    exact ⟨⟨x, hCW hx⟩, rfl⟩
  have hpre : IsPreconnected ((Subtype.val : W → X) ⁻¹' C) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [aHl]
    exact isPreconnected_connectedComponentIn
  apply subset_antisymm
  · apply (isPreconnected_connectedComponentIn.image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem Subtype.val (mem_connectedComponentIn hp))
    rintro _ ⟨x, hx, rfl⟩
    exact connectedComponentIn_subset ((Subtype.val : W → X) ⁻¹' A) p hx
  · intro x hx
    refine ⟨⟨x, hCW hx⟩, ?_, rfl⟩
    exact hpre.subset_connectedComponentIn (mem_connectedComponentIn hp)
      (fun y hy => connectedComponentIn_subset A p.val hy) hx
end Poincare.Topology
end
section
open Set Function Filter Topology
variable {X E B : Type*} [Qa X] [Qa E] [Qa B]
theorem IsLocalHomeomorph.wcc {p : E → B} (hp : IsLocalHomeomorph p)
    {f : X → E} (hf : Qh f) (hpf : IsOpenMap (p ∘ f)) : IsOpenMap f := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, hxe, rfl⟩ := hp (f x)
  let V := U ∩ f ⁻¹' e.source
  have hV : IsOpen V := hU.inter (e.open_source.preimage hf)
  have hsub : (e ∘ f) '' V ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_source hy.2
  have hopen : IsOpen (e.symm '' ((e ∘ f) '' V)) :=
    e.symm.isOpen_image_of_subset_source (hpf V hV) hsub
  have aIa : f x ∈ e.symm '' ((e ∘ f) '' V) := by
    exact ⟨e (f x), ⟨x, ⟨hx, hxe⟩, rfl⟩, e.left_inv hxe⟩
  apply mem_of_superset (hopen.mem_nhds aIa)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨y, hy.1, (e.left_inv hy.2).symm⟩
end
section
open Set Topology
variable {E X G : Type*} [Qa E] [Qa X]
  [Group G] [MulAction G E] {p : E → X}
namespace IsQuotientCoveringMap
theorem adzk [T2Space X] (hp : IsQuotientCoveringMap p G) :
    LocallyFinite (fun g : G => {z : E × E | g • z.1 = z.2}) := by
  let : ContinuousConstSMul G E := hp.toContinuousConstSMul
  rintro ⟨x, y⟩
  by_cases hxy : p y = p x
  · obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hxy
    obtain ⟨U, hxU, hU⟩ := hp.disjoint x
    refine ⟨U ×ˢ ((fun z : E => g⁻¹ • z) ⁻¹' U), ?_, ?_⟩
    · have hV : U ∈ 𝓝 (g⁻¹ • (g • x)) := by simpa using hxU
      exact prod_mem_nhds hxU
        ((continuous_const_smul g⁻¹).continuousAt.preimage_mem_nhds hV)
    · apply (finite_singleton g).subset
      rintro d ⟨⟨a, b⟩, hab, ha, hb⟩
      have hd : g⁻¹ * d = 1 := hU _ ⟨g⁻¹ • b, ⟨a, ha, by
        change (g⁻¹ * d) • a = g⁻¹ • b
        rw [mul_smul, hab]⟩, hb⟩
      exact (inv_mul_eq_one.mp hd).symm
  · obtain ⟨U, V, hU, hV, hxU, hyV, hdis⟩ := t2_separation (Ne.symm hxy)
    refine ⟨(p ⁻¹' U) ×ˢ (p ⁻¹' V),
      prod_mem_nhds (hp.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU))
        (hp.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hyV)), ?_⟩
    apply finite_empty.subset
    rintro d ⟨⟨a, b⟩, hab, ha, hb⟩
    change d • a = b at hab
    change p b ∈ V at hb
    exact (Set.disjoint_left.mp hdis ha (by
      simpa only [← hab, hp.map_smul] using hb)).elim
theorem aah7 [T2Space X] (hp : IsQuotientCoveringMap p G) :
    ProperlyDiscontinuousSMul G E := by
  constructor
  intro K L hK hL
  have hfin := hp.adzk.finite_nonempty_inter_compact (hK.prod hL)
  apply hfin.subset
  rintro d ⟨y, ⟨x, hx, rfl⟩, hy⟩
  exact ⟨(x, d • x), rfl, hx, hy⟩
end IsQuotientCoveringMap
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.Topology
variable {E X : Type*} [Qa E] [Qa X] {f : E → X}
theorem d2q
    [Qp E] [Nonempty E]
    [Qn X] [Qv X]
    (hf : IsCoveringMap f) : Function.Bijective f := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  obtain ⟨s, ⟨hs0, hsp⟩, -⟩ :=
    hf.existsUnique_continuousMap_lifts (ContinuousMap.id X) (f e₀) e₀ rfl
  have hfs : Function.RightInverse s f := by
    intro x
    simpa using congrFun hsp x
  refine ⟨?_, hfs.surjective⟩
  have hsf : (⇑s ∘ f) = id := by
    refine hf.eq_of_comp_eq (g₁ := ⇑s ∘ f) (g₂ := id)
      (s.continuous.comp hf.continuous) continuous_id ?_ e₀ ?_
    · funext e
      simp [Function.comp, hfs (f e)]
    · simp [Function.comp, hs0]
  exact (show Function.LeftInverse s f from fun e => congrFun hsf e).injective
end Poincare.Topology
end
end
section
set_option autoImplicit true
section
open CategoryTheory
namespace FundamentalGroupoid
end FundamentalGroupoid
namespace Poincare.Topology
variable {E X : Type*} [Qa E] [Qa X]
variable {A : Type*} [Qa A]
theorem FundamentalGroup.rYb {Y : Type*} [Qa Y] (f : C(X, Y)) (base : X)
    (q : Path base base) :
    _root_.FundamentalGroup.map f base (_root_.FundamentalGroup.fromPath ⟦q⟧) =
      _root_.FundamentalGroup.fromPath ⟦q.map f.continuous⟧ := by
  rfl
theorem FundamentalGroup.rYc {Y : Type*} [Qa Y] (f : C(X, Y))
    (base : X) :
    (_root_.FundamentalGroup.map f base).range = ⊥ ↔
      ∀ γ : Path base base, (γ.map f.continuous).Homotopic (Path.refl (f base)) := by
  rw [MonoidHom.range_eq_bot_iff]
  constructor
  · intro h γ
    have h_map : _root_.FundamentalGroup.fromPath ⟦γ.map f.continuous⟧ =
        _root_.FundamentalGroup.fromPath ⟦Path.refl (f base)⟧ := by
      rw [← FundamentalGroup.rYb f base γ, h]
      exact FundamentalGroupoid.id_eq_path_refl (FundamentalGroupoid.mk (f base))
    exact (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mp h_map
  · intro h
    ext p
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep (_root_.FundamentalGroup.toPath p)
    have aag : _root_.FundamentalGroup.fromPath ⟦γ.map f.continuous⟧ =
        _root_.FundamentalGroup.fromPath ⟦Path.refl (f base)⟧ :=
      (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mpr (h γ)
    rw [FundamentalGroup.rYb f base γ, aag]
    exact (FundamentalGroupoid.id_eq_path_refl (FundamentalGroupoid.mk (f base))).symm
@[simp]
theorem FundamentalGroup.afDI
    [Subsingleton (_root_.FundamentalGroup A a₀)] (f : C(A, X)) :
    (_root_.FundamentalGroup.map f a₀).range = ⊥ := by
  have : Subsingleton ((_root_.FundamentalGroup.map f a₀).range) :=
    (Set.subsingleton_coe _).mpr ((_root_.FundamentalGroup.map f a₀).subsingleton_coe_range)
  exact Subgroup.eq_bot_of_subsingleton _
@[simp]
theorem FundamentalGroup.afDJ
    [Subsingleton (_root_.FundamentalGroup A a₀)] (f : C(A, X)) {x : X} (h : f a₀ = x) :
    (_root_.FundamentalGroup.mapOfEq f h).range = ⊥ := by
  have : Subsingleton ((_root_.FundamentalGroup.mapOfEq f h).range) :=
    (Set.subsingleton_coe _).mpr ((_root_.FundamentalGroup.mapOfEq f h).subsingleton_coe_range)
  exact Subgroup.eq_bot_of_subsingleton _
end Poincare.Topology
end
end
section
set_option autoImplicit true
section
namespace Poincare.Topology
variable {E B : Type*} [Qa E] [Qa B]
theorem _root_.IsLocalHomeomorph.locallyPathConnectedSpace [Qv B]
    {p : E → B} (hp : IsLocalHomeomorph p) : Qv E := by
  constructor
  intro e
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨W, hWU, amu, heW⟩ := mem_nhds_iff.mp hU
  let φ := hp.localInverseAt e
  have ady6 : p e ∈ φ.source := hp.apply_self_mem_localInverseAt_source
  have hsource : IsOpen (φ.source ∩ φ ⁻¹' W) :=
    φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source amu
  have hpe : p e ∈ φ.source ∩ φ ⁻¹' W := by
    refine ⟨ady6, ?_⟩
    simpa only [Set.mem_preimage, φ, hp.localInverseAt_apply_self] using heW
  obtain ⟨V, ⟨hVopen, hpeV, cql⟩, asj⟩ :=
    (isOpen_isPathConnected_basis (p e)).mem_iff.mp (hsource.mem_nhds hpe)
  refine ⟨φ '' V, ?_, cql.image' (φ.continuousOn_toFun.mono fun _ hv => (asj hv).1), ?_⟩
  · exact (φ.isOpen_image_of_subset_source hVopen
      (asj.trans Set.inter_subset_left)).mem_nhds ⟨p e, hpeV, by simp [φ]⟩
  · rintro z ⟨y, hyV, rfl⟩
    exact hWU (asj hyV).2
end Poincare.Topology
end
end
section
set_option autoImplicit true
section
open scoped unitInterval
open Topology Set
namespace Path
variable {X : Type*} [Qa X]
def codRestrict {s : Set X} {x y : s} (γ : Path x.val y.val) (hmem : ∀ t, γ t ∈ s) :
    Path x y where
  toFun := s.codRestrict γ hmem
  continuous_toFun := γ.continuous.codRestrict hmem
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target
@[simp]
theorem afDE {s : Set X} {x y : s} (γ : Path x.val y.val) (hmem : ∀ t, γ t ∈ s) (t : I) :
    (γ.codRestrict hmem t : X) = γ t := by
  rfl
@[simp]
theorem map_codRestrict {s : Set X} {x y : s} (γ : Path x.val y.val) (hmem : ∀ t, γ t ∈ s) :
    (γ.codRestrict hmem).map continuous_subtype_val = γ := by
  ext t
  simp
@[simp]
theorem map_refl {Y : Type*} [Qa Y] {f : X → Y} (hf : Qh f) (a : X) :
    (Path.refl a).map hf = Path.refl (f a) :=
  rfl
theorem adxg {a b : X} (γ : Path a b) {t₀ t₁ : ℝ}
    (h : t₀ ≤ t₁) {U : Set X} (hU : Set.Icc t₀ t₁ ⊆ γ.extend ⁻¹' U) :
    Set.range (γ.truncateOfLE h) ⊆ U := by
  rintro _ ⟨s, rfl⟩
  dsimp [truncateOfLE, truncate]
  apply hU
  constructor
  · exact le_min (le_max_right _ _) h
  · exact min_le_right _ _
noncomputable def cNl {a b : X} (γ : Path a b) (t : I) :
    Path a (γ t) :=
  (γ.truncate 0 t).cast (by rw [min_eq_left t.2.1, γ.extend_zero]) (γ.extend_apply t.2).symm
theorem rXD {a b : X} (γ : Path a b) :
    Qh ↿(cNl γ) := by
  have hincl : Continuous (fun ts : I × I ↦ ((ts.1 : ℝ), ts.2) : I × I → ℝ × I) := by fun_prop
  have bTE : Qh (fun ts : I × I ↦ γ.truncate 0 ts.1 ts.2 : I × I → X) :=
    (γ.truncate_const_continuous_family 0).comp hincl
  simpa [cNl] using! bTE
@[simp] private theorem rXW {a b : X} (γ : Path a b) (t s : I) :
    cNl γ t s = γ.extend (min (s : ℝ) t) := by
  simp [cNl, Path.truncate, max_eq_left s.2.1]
@[simp] theorem ntT {a b : X} (γ : Path a b) :
    cNl γ 0 = (Path.refl a).cast rfl (by simp) := by
  ext s
  simp [rXW, γ.extend_zero, Path.refl, min_eq_right s.2.1]
  rfl
@[simp] theorem ntU {a b : X} (γ : Path a b) :
    cNl γ 1 = γ.cast rfl (by simp) := by
  ext s
  simp [rXW, min_eq_left s.2.2, γ.extend_apply s.2]
theorem adx3 {a b : X} {p q : Path a b} (K : I × I → X)
    (nt1 : Qh K) (nt2 : ∀ s, K (0, s) = p s) (nt3 : ∀ s, K (1, s) = q s)
    (adx5 : ∀ t, K (t, 0) = a) (adx6 : ∀ t, K (t, 1) = b) : p.Homotopic q :=
  ⟨{ toFun := K
     continuous_toFun := nt1
     map_zero_left := nt2
     map_one_left := nt3
     prop' := by
       intro t s hs
       rcases hs with rfl | hs
       · exact (adx5 t).trans p.source.symm
       · rw [Set.mem_singleton_iff] at hs
         subst hs
         exact (adx6 t).trans p.target.symm }⟩
end Path
namespace Path
variable {X : Type*} [Qa X] {x y : X}
namespace Homotopic.Quotient
instance instTopologicalSpace (x₀ x : X) :
    Qa (Path.Homotopic.Quotient x₀ x) :=
  inferInstanceAs (Qa (Quotient _))
theorem adx7 {x₀ x₁ : X} {S : Set (Path.Homotopic.Quotient x₀ x₁)} :
    IsOpen S ↔ IsOpen ((Path.Homotopic.Quotient.mk : Path x₀ x₁ →
      Path.Homotopic.Quotient x₀ x₁) ⁻¹' S) :=
  Iff.rfl
@[simp]
theorem kyK {x y : X} (p : Path x y) (a b c : unitInterval) :
    trans (mk (p.subpath a b)) (mk (p.subpath b c)) =
      mk (p.subpath a c) := by
  simp only [← mk_trans, eq]
  exact ⟨Path.Homotopy.subpathTransSubpath p a b c⟩
theorem subpath_self {x y : X} (p : Path x y) (a : unitInterval) :
    mk (p.subpath a a) = refl (p a) := by
  simp only [← mk_refl, eq]
  rw [Path.subpath_self]
theorem subpath_zero_one {x y : X} (p : Path x y) :
    mk (p.subpath 0 1) = (mk p).cast (by simp) (by simp) := by
  simp only [← mk_cast, eq]
  rw [Path.subpath_zero_one]
end Homotopic.Quotient
end Path
namespace Path.Homotopic
variable {X : Type*} [Qa X] {x₀ x₁ : X}
theorem nt4 {γ₀ : Path x₀ x₀} {γ₁ : Path x₀ x₁}
    (hγ₀ : γ₀.Homotopic (Path.refl x₀)) : (γ₀.trans γ₁).Homotopic γ₁ :=
  (hcomp hγ₀ (.refl γ₁)).trans (refl_trans γ₁)
theorem kyJ {γ₀ : Path x₀ x₁} {γ₁ : Path x₁ x₁}
    (hγ₁ : γ₁.Homotopic (Path.refl x₁)) : (γ₀.trans γ₁).Homotopic γ₀ :=
  (hcomp (.refl γ₀) hγ₁).trans (trans_refl γ₀)
theorem ksP {γ γ' : Path x₀ x₁}
    (h : (γ.trans γ'.symm).Homotopic (Path.refl x₀)) : γ.Homotopic γ' :=
  (trans_refl γ).symm |>.trans <|
  (hcomp (.refl γ) (symm_trans γ').symm) |>.trans <|
  (trans_assoc γ γ'.symm γ').symm |>.trans <|
  (hcomp h (.refl γ')) |>.trans <|
  refl_trans γ'
theorem adx8 {x₀ x₁ x₂ : X} {γ δ : Path x₀ x₁} {e : Path x₁ x₂}
    (h : (γ.trans e).Homotopic (δ.trans e)) : γ.Homotopic δ := by
  have hγ : ((γ.trans e).trans e.symm).Homotopic γ :=
    (trans_assoc γ e e.symm).trans (kyJ (trans_symm e))
  have hδ : ((δ.trans e).trans e.symm).Homotopic δ :=
    (trans_assoc δ e e.symm).trans (kyJ (trans_symm e))
  exact hγ.symm.trans ((h.hcomp (refl e.symm)).trans hδ)
theorem rXX {x₀ x₁ x₂ : X} {e : Path x₀ x₁} {γ δ : Path x₁ x₂}
    (h : (e.trans γ).Homotopic (e.trans δ)) : γ.Homotopic δ := by
  have hγ : (e.symm.trans (e.trans γ)).Homotopic γ :=
    (trans_assoc e.symm e γ).symm.trans (nt4 (symm_trans e))
  have hδ : (e.symm.trans (e.trans δ)).Homotopic δ :=
    (trans_assoc e.symm e δ).symm.trans (nt4 (symm_trans e))
  exact hγ.symm.trans (((refl e.symm).hcomp h).trans hδ)
theorem gR3 {Y : Type*} [Qa Y] {f : C(X, Y)}
    (hf : f.Nullhomotopic) {a : X} (γ : Path a a) :
    (γ.map (map_continuous f)).Homotopic (Path.refl (f a)) := by
  obtain ⟨c, ⟨F⟩⟩ := hf
  have key := Path.Homotopic.map_trans_evalAt F γ
  have hconst : γ.map (map_continuous (ContinuousMap.const X c)) = Path.refl c := by ext t; rfl
  rw [hconst] at key
  exact Path.Homotopic.adx8
    ((key.trans (Path.Homotopic.trans_refl _)).trans (Path.Homotopic.refl_trans _).symm)
theorem adx9 {s : Set X}
    (hs : (ContinuousMap.mk (Subtype.val : s → X) continuous_subtype_val).Nullhomotopic)
    {x : X} (γ : Path x x) (hγ : ∀ t, γ t ∈ s) : γ.Homotopic (Path.refl x) := by
  have hx : x ∈ s := γ.source ▸ hγ 0
  have hmap := gR3 hs
    (γ.codRestrict (x := ⟨x, hx⟩) (y := ⟨x, hx⟩) hγ)
  rwa [Path.map_codRestrict] at hmap
namespace Quotient
variable {x₀ x₁ : X}
@[simp, grind =]
theorem afDF {x y : X} (h : y = x) : (refl x).cast h h = refl y := by
  cases h; rfl
end Quotient
end Path.Homotopic
end
end
section
open Set Function Topology
namespace Poincare.Topology
variable {E X : Type*} [Qa E] [Qa X] {p : E → X}
theorem qY0 [T2Space E]
    (hp : IsLocalHomeomorph p) (kZ : IsProperMap p) : IsCoveringMap p := by
  intro x
  have abp : ∀ e ∈ p ⁻¹' {x},
      ∃ φ : Qd E X, e ∈ φ.source ∧ φ = p := by
    intro e _
    obtain ⟨φ, hφ, heq⟩ := hp e
    exact ⟨φ, hφ, heq.symm⟩
  exact kZ.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    ((kZ.isCompact_preimage isCompact_singleton).finite
      (IsDiscrete.of_openPartialHomeomorph p subset_rfl abp)) abp
theorem adx4 [Qp E]
    [Qn X] [Qv X]
    (hp : IsCoveringMap p) : Injective p := by
  intro a b hab
  obtain ⟨s, ⟨hsa, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨id, continuous_id⟩ (p a) a rfl
  have hsp : (s : X → E) ∘ p = id := hp.eq_of_comp_eq
    (s.continuous.comp hp.continuous) continuous_id
    (by funext e; exact congr_fun hs (p e)) a hsa
  calc
    a = s (p a) := (congr_fun hsp a).symm
    _ = s (p b) := congr_arg s hab
    _ = b := congr_fun hsp b
theorem aaWF [T2Space E] [ConnectedSpace E]
    [Qn X] [Qv X]
    (hp : IsLocalHomeomorph p) (kZ : IsProperMap p) : Bijective p := by
  have hcover := qY0 hp kZ
  refine ⟨adx4 hcover, ?_⟩
  rw [← range_eq_univ]
  exact (show IsClopen (range p) from
    ⟨kZ.isClosedMap.isClosed_range, hp.isOpenMap.isOpen_range⟩).eq_univ
      (range_nonempty p)
end Poincare.Topology
end
section
set_option autoImplicit true
open Set Topology
namespace Poincare
variable {X : Type*} [Qa X]
theorem qkB [Qp X]
    [Jg X] (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hmono : Monotone U) (hcover : ⋃ n, U n = univ) (base : X) :
    (⋃ n, connectedComponentIn (U n) base) = univ := by
  let V := ⋃ n, connectedComponentIn (U n) base
  have hopen : IsOpen V := isOpen_iUnion fun n => (hU n).connectedComponentIn
  have hclosed : IsClosed V := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hcover x
    refine mem_nhds_iff.mpr
      ⟨connectedComponentIn (U n) x, ?_, (hU n).connectedComponentIn,
        mem_connectedComponentIn hn⟩
    intro y hy hyV
    obtain ⟨m, hm⟩ := mem_iUnion.mp hyV
    have hym : y ∈ connectedComponentIn (U (max n m)) base :=
      connectedComponentIn_mono base (hmono (le_max_right n m)) hm
    have hsub : connectedComponentIn (U n) x ⊆
        connectedComponentIn (U (max n m)) y :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hy
        ((connectedComponentIn_subset _ _).trans (hmono (le_max_left n m)))
    have hxm := hsub (mem_connectedComponentIn hn)
    rw [← connectedComponentIn_eq hym] at hxm
    exact hx (mem_iUnion.mpr ⟨max n m, hxm⟩)
  apply (show IsClopen V from ⟨hclosed, hopen⟩).eq_univ
  obtain ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hcover base
  exact ⟨base, mem_iUnion.mpr ⟨n, mem_connectedComponentIn hn⟩⟩
theorem CompactExhaustion.jd0 [T2Space X]
    [Qp X] [Jg X] (K : CompactExhaustion X)
    (base : X) :
    ∃ U : ℕ → Set X,
      (∀ n, IsOpen (U n)) ∧
      (∀ n, IsConnected (U n)) ∧
      (∀ n, Qo (closure (U n))) ∧
      (∀ n, U n ⊆ U (n + 1)) ∧
      (⋃ n, U n = univ) ∧
      (∀ n, base ∈ U n) := by
  obtain ⟨b, hb⟩ := K.exists_mem base
  let V : ℕ → Set X := fun n => interior (K (n + (b + 1)))
  have hVmono : Monotone V := fun _ _ h => interior_mono (K.subset (Nat.add_le_add_right h _))
  have hbase : ∀ n, base ∈ V n := by
    intro n
    exact K.subset_interior (by omega) hb
  have hcover : ⋃ n, V n = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n, K.subset_interior (by omega) hn⟩
  refine ⟨fun n => connectedComponentIn (V n) base,
    fun _ => isOpen_interior.connectedComponentIn,
    fun n => isConnected_connectedComponentIn_iff.mpr (hbase n), ?_,
    fun n => connectedComponentIn_mono base (hVmono (Nat.le_succ n)),
    qkB V (fun _ => isOpen_interior) hVmono hcover base,
    fun n => mem_connectedComponentIn (hbase n)⟩
  intro n
  apply (K.isCompact (n + (b + 1))).of_isClosed_subset isClosed_closure
  exact closure_minimal
    ((connectedComponentIn_subset _ _).trans interior_subset) (K.isCompact _).isClosed
theorem jd0 [T2Space X] [Qp X]
    [Jg X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (base : X) :
    ∃ U : ℕ → Set X,
      (∀ n, IsOpen (U n)) ∧
      (∀ n, IsConnected (U n)) ∧
      (∀ n, Qo (closure (U n))) ∧
      (∀ n, U n ⊆ U (n + 1)) ∧
      (⋃ n, U n = univ) ∧
      (∀ n, base ∈ U n) :=
  CompactExhaustion.jd0 (CompactExhaustion.choice X) base
end Poincare
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace Poincare.Topology
theorem nQM
    {M : Type*} [Qa M] {p : M} {f : M → ℝ}
    (hf : Qh f) (hzero : f p = 0) (hpos : ∀ y, y ≠ p → 0 < f y)
    (hcompact : ∀ R : ℝ, Qo {y | f y ≤ R})
    {Φ : ℝ → M → M} (hΦ : Qh (Function.uncurry Φ))
    (hi : ∀ y, Φ 0 y = y) (hadd : ∀ s t y, Φ (s + t) y = Φ s (Φ t y))
    (hmono : ∀ y, y ≠ p → StrictMono (fun t => f (Φ t y)))
    {x : M} (hxp : x ≠ p) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, f (Φ t x) = r := by
  have sO (t : ℝ) : Qh (Φ t) := hΦ.comp (continuous_const.prodMk continuous_id)
  have aak : Qh (fun t => f (Φ t x)) :=
    hf.comp (hΦ.comp (continuous_id.prodMk continuous_const))
  have hclosed (R : ℝ) : IsClosed {y | f y ≤ R} := isClosed_le hf continuous_const
  have j4 : ∃ t : ℝ, r ≤ f (Φ t x) := by
    by_contra! aKA
    let K : Set M := closure (range (fun t => Φ t x))
    have hK : Qo K := (hcompact r).of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro y ⟨t, rfl⟩; exact (aKA t).le) (hclosed r))
    have hxK : x ∈ K := by
      apply subset_closure
      exact ⟨0, hi x⟩
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ hf.continuousOn
    have hnext : Φ 1 y ∈ K := map_mem_closure (sO 1) hy (by
      rintro z ⟨t, rfl⟩
      exact ⟨1 + t, hadd 1 t x⟩)
    have hyp : y ≠ p := by
      intro he
      have h := hmax hxK
      rw [he, hzero] at h
      exact (not_le_of_gt (hpos x hxp)) h
    have h := hmono y hyp (show (0 : ℝ) < 1 by norm_num)
    simp only [hi] at h
    exact (not_lt_of_ge (hmax hnext)) h
  have jG : ∃ t : ℝ, f (Φ t x) ≤ r := by
    by_contra! aKA
    let K : Set M := closure ((fun t => Φ t x) '' Iic (0 : ℝ))
    have hK : Qo K := (hcompact (f x)).of_isClosed_subset isClosed_closure
      (closure_minimal (by
        rintro y ⟨t, ht, rfl⟩
        change f (Φ t x) ≤ f x
        simpa only [hi] using (hmono x hxp).monotone ht) (hclosed (f x)))
    have hxK : x ∈ K := subset_closure ⟨0, mem_Iic.mpr le_rfl, hi x⟩
    have hbound : K ⊆ {y | r ≤ f y} :=
      closure_minimal (by rintro y ⟨t, _, rfl⟩; exact (aKA t).le)
        (isClosed_le continuous_const hf)
    obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨x, hxK⟩ hf.continuousOn
    have hyp : y ≠ p := by
      intro he
      have h := hbound hy
      change r ≤ f y at h
      rw [he, hzero] at h
      exact (not_le_of_gt hr) h
    have aeH : Φ (-1) y ∈ K := map_mem_closure (sO (-1)) hy (by
      rintro z ⟨t, ht, rfl⟩
      exact ⟨-1 + t, mem_Iic.mpr (by linarith [mem_Iic.mp ht]), hadd (-1) t x⟩)
    have h := hmono y hyp (show (-1 : ℝ) < 0 by norm_num)
    simp only [hi] at h
    exact (not_lt_of_ge (hmin aeH)) h
  obtain ⟨s, hs⟩ := jG
  obtain ⟨t, ht⟩ := j4
  exact intermediate_value_univ s t aak ⟨hs, ht⟩
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set Topology
namespace Poincare.Gluing
universe u v
structure avO {I : Type u} (P : I -> Type v)
    [forall i, Qa (P i)] where
  transition : forall i j, Qd (P i) (P j)
  self : forall i, transition i i = OpenPartialHomeomorph.refl (P i)
  inverse : forall i j, transition j i = (transition i j).symm
  ir0 : forall i j k x, x ∈ (transition i j).source ->
    transition i j x ∈ (transition j k).source -> x ∈ (transition i k).source
  comp_apply : forall i j k x, x ∈ (transition i j).source ->
    transition i j x ∈ (transition j k).source ->
    transition j k (transition i j x) = transition i k x
variable {I : Type u} {P : I -> Type v}
    [forall i, Qa (P i)]
def avO.Rel (D : avO P) (a b : Sigma P) : Prop :=
  a.2 ∈ (D.transition a.1 b.1).source ∧ D.transition a.1 b.1 a.2 = b.2
theorem avO.adHk (D : avO P) :
    Equivalence D.Rel := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, x⟩
    simp [Rel, D.self]
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨hx, hxy⟩
    dsimp only at hx hxy
    change y ∈ (D.transition j i).source ∧ D.transition j i y = x
    rw [D.inverse i j]
    constructor
    · simpa only [OpenPartialHomeomorph.symm_source, hxy] using
        (D.transition i j).map_source hx
    · exact (congrArg (D.transition i j).symm hxy.symm).trans
        ((D.transition i j).left_inv hx)
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨hx, hxy⟩ ⟨hy, hyz⟩
    dsimp only at hx hxy hy hyz
    change x ∈ (D.transition i k).source ∧ D.transition i k x = z
    have hy' : D.transition i j x ∈ (D.transition j k).source := by
      simpa only [hxy] using hy
    exact ⟨D.ir0 i j k x hx hy', (D.comp_apply i j k x hx hy').symm.trans
      ((congrArg (D.transition j k) hxy).trans hyz)⟩
def avO.setoid (D : avO P) : Setoid (Sigma P) where
  r := D.Rel
  iseqv := D.adHk
def avO.include (D : avO P) (i : I) (x : P i) :
    Quotient D.setoid := Quotient.mk D.setoid ⟨i, x⟩
theorem avO.bZv (D : avO P) (i j : I)
    (x : P i) (y : P j) :
    D.include i x = D.include j y ↔
      x ∈ (D.transition i j).source ∧ D.transition i j x = y :=
  Quotient.eq
theorem avO.qI2 (D : avO P) (i : I) :
    Function.Injective (D.include i) := by
  intro x y h
  have he := (D.bZv i i x y).mp h
  simpa [D.self] using he.2
theorem avO.yfj (D : avO P) (i j : I)
    (x : P i) :
    D.include i x ∈ Set.range (D.include j) ↔ x ∈ (D.transition i j).source := by
  constructor
  · rintro ⟨y, hy⟩
    exact ((D.bZv i j x y).mp hy.symm).1
  · intro hx
    exact ⟨D.transition i j x, ((D.bZv i j x _).mpr ⟨hx, rfl⟩).symm⟩
theorem avO.mnG (D : avO P)
    (i j : I) (s : Set (P i)) :
    D.include j ⁻¹' (D.include i '' s) =
      (D.transition j i).source ∩ D.transition j i ⁻¹' s := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    have h := (D.bZv j i y x).mp hxy.symm
    exact ⟨h.1, by change D.transition j i y ∈ s; rw [h.2]; exact hx⟩
  · rintro ⟨hy, hs⟩
    exact ⟨D.transition j i y, hs, ((D.bZv j i y _).mpr ⟨hy, rfl⟩).symm⟩
theorem avO.gM9 (D : avO P) (i : I) :
    IsOpenMap (D.include i) := by
  intro s hs
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  rw [isOpen_sigma_iff]
  intro j
  change IsOpen (D.include j ⁻¹' (D.include i '' s))
  rw [D.mnG]
  exact (D.transition j i).isOpen_inter_preimage hs
theorem avO.buM (D : avO P) (i : I) :
    IsOpenEmbedding (D.include i) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_quotient_mk'.comp continuous_sigmaMk
  · exact D.qI2 i
  · exact D.gM9 i
theorem avO.jTp (D : avO P) :
    (⋃ i, Set.range (D.include i)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact Set.mem_iUnion.mpr ⟨a.1, ⟨a.2, rfl⟩⟩
end Poincare.Gluing
end
section
open Set Topology
namespace Poincare.Gluing
theorem gJ3
    {ι : Type*} {X : ι → Type*} [∀ i, Qa (X i)]
    {Q Z : Type*} [Qa Q] [Qa Z]
    {q : ∀ i, X i → Q} (hq : ∀ i, IsOpenEmbedding (q i))
    {f : ∀ i, X i → Z} (hf : ∀ i, IsOpenEmbedding (f i))
    (hident : ∀ i j x y, f i x = f j y ↔ q i x = q j y) :
    ∃ F : (⋃ i, range (q i)) → Z, IsOpenEmbedding F ∧
      ∀ i x, F ⟨q i x, mem_iUnion.mpr ⟨i, mem_range_self x⟩⟩ = f i x := by
  classical
  let V := ⋃ i, range (q i)
  have hV : IsOpen V := isOpen_iUnion (fun i => (hq i).isOpen_range)
  have hrep (x : V) : ∃ i y, q i y = x := by
    simpa only [V, mem_iUnion, mem_range] using x.property
  choose a b hab using hrep
  let F : V → Z := fun x => f (a x) (b x)
  let qi (i : ι) : X i → V := fun x => ⟨q i x, mem_iUnion.mpr ⟨i, mem_range_self x⟩⟩
  have hqi (i : ι) : IsOpenEmbedding (qi i) :=
    hV.isOpenEmbedding_subtypeVal.of_comp (qi i) (hq i)
  have hFq (i : ι) (x : X i) : F (qi i x) = f i x :=
    (hident (a (qi i x)) i (b (qi i x)) x).mpr (hab (qi i x))
  have hcover (x : V) : qi (a x) (b x) = x := Subtype.ext (hab x)
  refine ⟨F, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, hFq⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    rw [← hcover x]
    apply (hqi (a x)).continuousAt_iff.mp
    simpa only [show F ∘ qi (a x) = f (a x) from funext (hFq (a x))] using
      (hf (a x)).continuous.continuousAt (x := b x)
  · intro x y hxy
    apply Subtype.ext
    exact (hab x).symm.trans (((hident (a x) (a y) (b x) (b y)).mp hxy).trans (hab y))
  · intro W hW
    have himage : F '' W = ⋃ i, f i '' ((qi i) ⁻¹' W) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_iUnion.mpr ⟨a x, b x, by simpa only [mem_preimage, hcover] using hx,
          (hFq (a x) (b x)).symm.trans (congrArg F (hcover x))⟩
      · intro hz
        obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hz
        exact ⟨qi i x, hx, hFq i x⟩
    rw [himage]
    exact isOpen_iUnion (fun i => (hf i).isOpenMap _ (hW.preimage (hqi i).continuous))
theorem adHl
    {X Y : Type*} [Qa X] [Qa Y]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {f : U → Y} {g : V → Y}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hident : ∀ x y, f x = g y ↔ (x : X) = y) :
    ∃ F : (U ∪ V : Set X) → Y, IsOpenEmbedding F ∧
      (∀ x : U, F ⟨x, Or.inl x.property⟩ = f x) ∧
      (∀ y : V, F ⟨y, Or.inr y.property⟩ = g y) := by
  classical
  let F : (U ∪ V : Set X) → Y := fun x =>
    if h : (x : X) ∈ U then f ⟨x, h⟩ else g ⟨x, x.property.resolve_left h⟩
  have hleft (x : U) : F ⟨x, Or.inl x.property⟩ = f x := by
    simp only [F, dif_pos x.property]
  have hright (y : V) : F ⟨y, Or.inr y.property⟩ = g y := by
    by_cases hy : (y : X) ∈ U
    · exact (dif_pos hy).trans ((hident ⟨y, hy⟩ y).mpr rfl)
    · exact dif_neg hy
  let u : U → (U ∪ V : Set X) := inclusion subset_union_left
  let v : V → (U ∪ V : Set X) := inclusion subset_union_right
  have hu : IsOpenEmbedding u := .inclusion _ (hU.preimage continuous_subtype_val)
  have hv : IsOpenEmbedding v := .inclusion _ (hV.preimage continuous_subtype_val)
  have hFu : F ∘ u = f := funext hleft
  have hFv : F ∘ v = g := funext hright
  refine ⟨F, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_, hleft, hright⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    rcases x.property with hx | hx
    · apply (hu.continuousAt_iff (x := (⟨x, hx⟩ : U))).mp
      rw [hFu]
      exact hf.continuous.continuousAt
    · apply (hv.continuousAt_iff (x := (⟨x, hx⟩ : V))).mp
      rw [hFv]
      exact hg.continuous.continuousAt
  · intro x y hxy
    apply Subtype.ext
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · have hfx : F x = f ⟨x, hx⟩ := hleft ⟨x, hx⟩
      have hfy : F y = f ⟨y, hy⟩ := hleft ⟨y, hy⟩
      exact congrArg (fun z : U => (z : X)) (hf.injective (hfx.symm.trans (hxy.trans hfy)))
    · exact (hident ⟨x, hx⟩ ⟨y, hy⟩).mp
        ((hleft ⟨x, hx⟩).symm.trans (hxy.trans (hright ⟨y, hy⟩)))
    · exact ((hident ⟨y, hy⟩ ⟨x, hx⟩).mp
        ((hleft ⟨y, hy⟩).symm.trans (hxy.symm.trans (hright ⟨x, hx⟩)))).symm
    · exact congrArg (fun z : V => (z : X)) (hg.injective
        ((hright ⟨x, hx⟩).symm.trans (hxy.trans (hright ⟨y, hy⟩))))
  · intro W hW
    have himage : F '' W = f '' (u ⁻¹' W) ∪ g '' (v ⁻¹' W) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases x.property with hxu | hxv
        · exact Or.inl ⟨⟨x, hxu⟩, hx, (hleft ⟨x, hxu⟩).symm⟩
        · exact Or.inr ⟨⟨x, hxv⟩, hx, (hright ⟨x, hxv⟩).symm⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨u x, hx, hleft x⟩
        · exact ⟨v x, hx, hright x⟩
    rw [himage]
    exact (hf.isOpenMap _ (hW.preimage hu.continuous)).union
      (hg.isOpenMap _ (hW.preimage hv.continuous))
theorem zoz
    {X Y Q Z : Type*} [Qa X] [Qa Y]
    [Qa Q] [Qa Z]
    {i : X → Q} {j : Y → Q} (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    {f : X → Z} {g : Y → Z} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hident : ∀ x y, f x = g y ↔ i x = j y) :
    ∃ F : (range i ∪ range j : Set Q) → Z, IsOpenEmbedding F ∧
      (∀ x, F ⟨i x, Or.inl (mem_range_self x)⟩ = f x) ∧
      (∀ y, F ⟨j y, Or.inr (mem_range_self y)⟩ = g y) := by
  let a := hi.isEmbedding.toHomeomorph
  let b := hj.isEmbedding.toHomeomorph
  have ha (x : range i) : i (a.symm x) = x :=
    congrArg Subtype.val (a.apply_symm_apply x)
  have hb (y : range j) : j (b.symm y) = y :=
    congrArg Subtype.val (b.apply_symm_apply y)
  obtain ⟨F, hF, hleft, hright⟩ := adHl hi.isOpen_range hj.isOpen_range
    (hf.comp a.symm.isOpenEmbedding) (hg.comp b.symm.isOpenEmbedding) (fun x y => by
      simpa only [Function.comp_apply, ha, hb] using hident (a.symm x) (b.symm y))
  refine ⟨F, hF, ?_, ?_⟩
  · intro x
    simpa only [Function.comp_apply, a, IsEmbedding.toHomeomorph_symm_apply] using
      hleft ⟨i x, mem_range_self x⟩
  · intro y
    simpa only [Function.comp_apply, b, IsEmbedding.toHomeomorph_symm_apply] using
      hright ⟨j y, mem_range_self y⟩
end Poincare.Gluing
end
section
open scoped Topology
namespace Poincare.Topology
theorem nyk (n : Nat) :
    Exists fun q : C((Fin n -> unitInterval), stdSimplex Real (Fin (n + 1))) =>
      And (forall t, q t 0 = ∏ k : Fin n, (1 - (t k : Real)))
        (forall t (j : Fin n), q t j.succ =
          (t j : Real) * ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1) := by
  let a (t : Fin n → unitInterval) : Fin (n + 1) → Real :=
    Fin.cases (∏ k : Fin n, (1 - (t k : Real)))
      (fun j => (t j : Real) * ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1)
  have ha (t : Fin n → unitInterval) : a t ∈ stdSimplex Real (Fin (n + 1)) := by
    constructor
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · change 0 ≤ ∏ k : Fin n, (1 - (t k : Real))
        exact Finset.prod_nonneg (fun k _ => sub_nonneg.mpr (t k).property.2)
      · apply mul_nonneg (t k).property.1
        apply Finset.prod_nonneg
        intro l _
        split_ifs
        · exact sub_nonneg.mpr (t l).property.2
        · exact zero_le_one
    · have hs := Finset.prod_one_sub_ordered (Finset.univ : Finset (OrderDual (Fin n)))
        (fun k => (t k : Real))
      simp only [Finset.prod_filter] at hs
      change (∏ k : Fin n, (1 - (t k : Real))) =
        1 - ∑ j : Fin n, (t j : Real) *
          ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1 at hs
      rw [Fin.sum_univ_succ]
      change (∏ k : Fin n, (1 - (t k : Real))) +
        (∑ j : Fin n, (t j : Real) *
          ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1) = 1
      rw [hs, sub_add_cancel]
  have hc : Qh a := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · change Qh (fun t : Fin n → unitInterval => ∏ k : Fin n, (1 - (t k : Real)))
      exact continuous_finsetProd _ (fun k _ =>
        continuous_const.sub (continuous_subtype_val.comp (continuous_apply k)))
    · apply (continuous_subtype_val.comp (continuous_apply k)).mul
      apply continuous_finsetProd
      intro l _
      by_cases hkl : k < l
      · simp only [if_pos hkl]
        exact continuous_const.sub (continuous_subtype_val.comp (continuous_apply l))
      · simp only [if_neg hkl]
        exact continuous_const
  exact ⟨⟨fun t => ⟨a t, ha t⟩, hc.subtype_mk ha⟩, fun _ => rfl, fun _ _ => rfl⟩
theorem i81 (n : Nat)
    (q : C((Fin n -> unitInterval), stdSimplex Real (Fin (n + 1))))
    (hq0 : forall t, q t 0 = ∏ k : Fin n, (1 - (t k : Real)))
    (hqs : forall t (j : Fin n), q t j.succ =
      (t j : Real) * ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1)
    (t : Fin n -> unitInterval) :
    (Exists fun j : Fin (n + 1) => q t j = 0) <-> t ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.cases with
    | zero =>
      rw [hq0] at hj
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hj
      exact ⟨k, Or.inr (Subtype.ext (sub_eq_zero.mp hk).symm)⟩
    | succ j =>
      rw [hqs] at hj
      rcases mul_eq_zero.mp hj with hj | hj
      · exact ⟨j, Or.inl (Subtype.ext hj)⟩
      · obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hj
        by_cases hjk : j < k
        · rw [if_pos hjk] at hk
          exact ⟨k, Or.inr (Subtype.ext (sub_eq_zero.mp hk).symm)⟩
        · rw [if_neg hjk] at hk
          exact False.elim (one_ne_zero hk)
  · rintro ⟨k, hk | hk⟩
    · refine ⟨k.succ, ?_⟩
      rw [hqs, hk]
      exact zero_mul _
    · refine ⟨0, ?_⟩
      rw [hq0]
      apply Finset.prod_eq_zero_iff.mpr
      refine ⟨k, Finset.mem_univ _, ?_⟩
      rw [hk]
      exact sub_self 1
theorem adS4 (n : Nat)
    (q : C((Fin n -> unitInterval), stdSimplex Real (Fin (n + 1))))
    (hqs : forall t (j : Fin n), q t j.succ =
      (t j : Real) * ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1) :
    Set.InjOn q (Set.compl (Cube.boundary (Fin n))) := by
  classical
  intro t ht u _ htu
  by_contra hne
  let s := Finset.univ.filter (fun k : Fin n => t k ≠ u k)
  have hs : s.Nonempty := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let j := s.max' hs
  have hj : t j ≠ u j := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have htail (k : Fin n) (hjk : j < k) : t k = u k := by
    by_contra hk
    have hks : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    exact (not_le_of_gt hjk) (s.le_max' k hks)
  have hp : (∏ k : Fin n, if j < k then 1 - (t k : Real) else 1) =
      ∏ k : Fin n, if j < k then 1 - (u k : Real) else 1 := by
    apply Finset.prod_congr rfl
    intro k _
    by_cases hjk : j < k
    · rw [if_pos hjk, if_pos hjk, htail k hjk]
    · rw [if_neg hjk, if_neg hjk]
  have hpos : 0 < ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1 := by
    apply Finset.prod_pos
    intro k _
    by_cases hjk : j < k
    · rw [if_pos hjk]
      apply sub_pos.mpr
      apply lt_of_le_of_ne (t k).property.2
      intro hk
      exact ht ⟨k, Or.inr (Subtype.ext hk)⟩
    · rw [if_neg hjk]
      exact zero_lt_one
  have heq := DFunLike.congr_fun htu j.succ
  rw [hqs, hqs, ← hp] at heq
  exact hj (Subtype.ext (mul_right_cancel₀ (ne_of_gt hpos) heq))
theorem adS3 (n : Nat)
    (q : C((Fin n -> unitInterval), stdSimplex Real (Fin (n + 1))))
    (hq0 : forall t, q t 0 = ∏ k : Fin n, (1 - (t k : Real)))
    (hqs : forall t (j : Fin n), q t j.succ =
      (t j : Real) * ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1) :
    Function.Surjective q := by
  induction n with
  | zero =>
    intro y
    refine ⟨fun j => j.elim0, Subtype.ext ?_⟩
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    change q (fun j => j.elim0) 0 = y 0
    rw [hq0]
    simp
  | succ n ih =>
    intro y
    let d : Real := y 0 + y 1
    let z : stdSimplex Real (Fin (n + 1)) :=
      ⟨Fin.cases d (fun j => y j.succ.succ), by
        constructor
        · intro j
          refine Fin.cases (add_nonneg (y.property.1 0) (y.property.1 1))
            (fun k => y.property.1 k.succ.succ) j
        · have hy := y.property.2
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hy
          rw [Fin.sum_univ_succ]
          change (y 0 + y 1) + (∑ j : Fin n, y j.succ.succ) = 1
          exact (add_assoc _ _ _).trans hy⟩
    obtain ⟨p, hp0, hps⟩ := nyk n
    obtain ⟨u, hu⟩ := ih p hp0 hps z
    have hu0 : (∏ k : Fin n, (1 - (u k : Real))) = d :=
      (hp0 u).symm.trans (DFunLike.congr_fun hu 0)
    have hus (j : Fin n) :
        (u j : Real) * (∏ k : Fin n, if j < k then 1 - (u k : Real) else 1) =
          y j.succ.succ :=
      (hps u j).symm.trans (DFunLike.congr_fun hu j.succ)
    obtain ⟨a, ha0, ha1⟩ : ∃ a : unitInterval,
        (1 - (a : Real)) * d = y 0 ∧ (a : Real) * d = y 1 := by
      by_cases hd : d = 0
      · have hz := (add_eq_zero_iff_of_nonneg (y.property.1 0) (y.property.1 1)).mp hd
        refine ⟨0, ?_, ?_⟩
        · change (1 - 0) * d = y 0
          rw [hd, mul_zero]
          exact hz.1.symm
        · change 0 * d = y 1
          rw [zero_mul]
          exact hz.2.symm
      · have akF : 0 < d :=
          lt_of_le_of_ne (add_nonneg (y.property.1 0) (y.property.1 1)) (Ne.symm hd)
        have hle : y 1 ≤ d := le_add_of_nonneg_left (y.property.1 0)
        let a : unitInterval :=
          ⟨y 1 / d, div_nonneg (y.property.1 1) akF.le, (div_le_one akF).mpr hle⟩
        have ha : (a : Real) * d = y 1 := div_mul_cancel₀ _ hd
        refine ⟨a, ?_, ha⟩
        rw [sub_mul, one_mul, ha]
        exact add_sub_cancel_right _ _
    refine ⟨Fin.cons a u, ?_⟩
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) j
    · change q (Fin.cons a u) 0 = y 0
      rw [hq0, Fin.prod_univ_succ]
      change (1 - (a : Real)) * (∏ k : Fin n, (1 - (u k : Real))) = y 0
      rw [hu0]
      exact ha0
    · change q (Fin.cons a u) (0 : Fin (n + 1)).succ = y 1
      rw [hqs, Fin.prod_univ_succ]
      change (a : Real) * ((if (0 : Fin (n + 1)) < 0 then 1 - (a : Real) else 1) *
        ∏ k : Fin n, if 0 < k.succ then 1 - (u k : Real) else 1) = y 1
      rw [if_neg (lt_irrefl _), one_mul]
      have hp : (∏ k : Fin n, if 0 < k.succ then 1 - (u k : Real) else 1) =
          ∏ k : Fin n, (1 - (u k : Real)) := by
        apply Finset.prod_congr rfl
        intro k _
        exact if_pos k.succ_pos
      rw [hp, hu0]
      exact ha1
    · change q (Fin.cons a u) l.succ.succ = y l.succ.succ
      rw [hqs, Fin.prod_univ_succ]
      change (u l : Real) * ((if l.succ < 0 then 1 - (a : Real) else 1) *
        ∏ k : Fin n, if l.succ < k.succ then 1 - (u k : Real) else 1) = y l.succ.succ
      rw [if_neg (Fin.not_lt_zero _), one_mul]
      have hp : (∏ k : Fin n, if l.succ < k.succ then 1 - (u k : Real) else 1) =
          ∏ k : Fin n, if l < k then 1 - (u k : Real) else 1 := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hlk : l < k
        · rw [if_pos (Fin.succ_lt_succ_iff.mpr hlk), if_pos hlk]
        · rw [if_neg (fun h => hlk (Fin.succ_lt_succ_iff.mp h)), if_neg hlk]
      rw [hp]
      exact hus l
end Poincare.Topology
end
section
open Set Metric Topology
open scoped unitInterval
namespace Poincare.Topology
theorem fAw {N : Type*} [Fintype N] :
    ∃ e : (I^N) ≃ₜ closedBall (0 : N → ℝ) 1,
      (∀ t i, (e t : N → ℝ) i = 2 * (t i : ℝ) - 1) ∧
      ∀ t, t ∈ Cube.boundary N ↔ ‖(e t : N → ℝ)‖ = 1 := by
  have hin (t : I^N) : (fun i => 2 * (t i : ℝ) - 1) ∈
      closedBall (0 : N → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(t i).property.1, (t i).property.2]
  have hout (z : closedBall (0 : N → ℝ) 1) (i : N) :
      ((z : N → ℝ) i + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
    have hz : ‖(z : N → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have hi := (norm_le_pi_norm (z : N → ℝ) i).trans hz
    rw [Real.norm_eq_abs, abs_le] at hi
    constructor <;> linarith [hi.1, hi.2]
  let e : (I^N) ≃ₜ closedBall (0 : N → ℝ) 1 := {
    toFun := fun t => ⟨fun i => 2 * (t i : ℝ) - 1, hin t⟩
    invFun := fun z i => ⟨((z : N → ℝ) i + 1) / 2, hout z i⟩
    left_inv := by
      intro t
      funext i
      apply Subtype.ext
      change (2 * (t i : ℝ) - 1 + 1) / 2 = (t i : ℝ)
      ring
    right_inv := by
      intro z
      apply Subtype.ext
      funext i
      change 2 * (((z : N → ℝ) i + 1) / 2) - 1 = (z : N → ℝ) i
      ring
    continuous_toFun := by fun_prop
    continuous_invFun := continuous_pi fun i =>
      ((((continuous_apply i).comp continuous_subtype_val).add
        continuous_const).div_const 2).subtype_mk _ }
  refine ⟨e, fun _ _ => rfl, ?_⟩
  intro t
  have hle : ‖(e t : N → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.mp (e t).property
  constructor
  · rintro ⟨i, hi⟩
    apply le_antisymm hle
    have hn := norm_le_pi_norm (e t : N → ℝ) i
    change ‖2 * (t i : ℝ) - 1‖ ≤ ‖(e t : N → ℝ)‖ at hn
    rcases hi with hi | hi <;> norm_num [hi] at hn ⊢ <;> exact hn
  · intro hn
    by_contra fq
    have hlt : ‖(e t : N → ℝ)‖ < 1 := by
      apply (pi_norm_lt_iff zero_lt_one).mpr
      intro i
      have hzero : (t i : ℝ) ≠ 0 := fun h =>
        fq ⟨i, Or.inl (Subtype.ext h)⟩
      have hone : (t i : ℝ) ≠ 1 := fun h =>
        fq ⟨i, Or.inr (Subtype.ext h)⟩
      have aBR := lt_of_le_of_ne (t i).property.1 hzero.symm
      have htone := lt_of_le_of_ne (t i).property.2 hone
      change ‖2 * (t i : ℝ) - 1‖ < 1
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    exact (ne_of_lt hlt) hn
theorem g2X
    {K : Type*} [Qa K] [T2Space K] [CompactSpace K]
    (U : Set K) (hU : IsOpen U) (hne : Uᶜ.Nonempty) :
    ∃ q : C(K, Jl U),
      (∀ u : U, q u = OnePoint.some u) ∧
      (∀ x ∉ U, q x = OnePoint.infty) ∧ IsQuotientMap q ∧
      ∀ x y, q x = q y ↔ x = y ∨ (x ∉ U ∧ y ∉ U) := by
  classical
  let q : K → Jl U := fun x =>
    if hx : x ∈ U then OnePoint.some ⟨x, hx⟩ else OnePoint.infty
  have bkF (u : U) : q u = OnePoint.some u := by simp [q, u.property]
  have bDc (x : K) (hx : x ∉ U) : q x = OnePoint.infty := by simp [q, hx]
  have afe : Qh q := by
    refine continuous_def.mpr fun V hV => ?_
    by_cases hinfty : OnePoint.infty ∈ V
    · have heq : q ⁻¹' V =
          (Subtype.val '' (((↑) : U → Jl U) ⁻¹' V)ᶜ)ᶜ := by
        ext x
        by_cases hx : x ∈ U
        · simp [q, hx]
        · simp [q, hx, hinfty]
      rw [heq]
      exact (((OnePoint.isOpen_def.mp hV).1 hinfty).image
        continuous_subtype_val).isClosed.isOpen_compl
    · have heq : q ⁻¹' V = Subtype.val '' (((↑) : U → Jl U) ⁻¹' V) := by
        ext x
        by_cases hx : x ∈ U
        · simp [q, hx]
        · simp [q, hx, hinfty]
      rw [heq]
      exact hU.isOpenMap_subtype_val _ (OnePoint.isOpen_def.mp hV).2
  have geF : Function.Surjective q := by
    intro y
    induction y using OnePoint.rec with
    | infty =>
      obtain ⟨z, hz⟩ := hne
      exact ⟨z, bDc z hz⟩
    | coe u => exact ⟨u, bkF u⟩
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  refine ⟨⟨q, afe⟩, bkF, bDc,
    IsQuotientMap.of_surjective_continuous geF afe, ?_⟩
  intro x y
  change q x = q y ↔ _
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · simp [q, hx, hy]
  · have hxy : x ≠ y := fun h => hy (h ▸ hx)
    simp [q, hx, hy, hxy]
  · have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
    simp [q, hx, hy, hxy]
  · simp [q, hx, hy]
theorem e67
    {N ι : Type*} [Fintype N] [Nonempty N] [Fintype ι]
    (hdim : Fintype.card N + 1 = Fintype.card ι) :
    ∃ q : C(I^N, sphere (0 : Qe ℝ ι) 1),
      IsQuotientMap q ∧
      ∀ x y, q x = q y ↔ x = y ∨
        (x ∈ Cube.boundary N ∧ y ∈ Cube.boundary N) := by
  let E := N → ℝ
  obtain ⟨e, _, he⟩ := fAw (N := N)
  let U : Set (closedBall (0 : E) 1) := {z | (z : E) ∈ ball 0 1}
  have hU : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  have fq (t : I^N) : e t ∉ U ↔ t ∈ Cube.boundary N := by
    have hle : ‖(e t : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp (e t).property
    change ¬ (e t : E) ∈ ball 0 1 ↔ _
    rw [mem_ball_zero_iff, not_lt, he t]
    exact ⟨fun h => le_antisymm hle h, fun h => h.ge⟩
  have hnonempty : Uᶜ.Nonempty := by
    refine ⟨e (fun _ => 0), (fq _).mpr ?_⟩
    exact ⟨Classical.choice (inferInstance : Nonempty N), Or.inl rfl⟩
  obtain ⟨q, _, _, hq, hfibers⟩ := g2X U hU hnonempty
  let eU : U ≃ₜ ball (0 : E) 1 := {
    toFun := fun z => ⟨z.val.val, z.property⟩
    invFun := fun z => ⟨⟨z.val, ball_subset_closedBall z.property⟩, z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let eE : U ≃ₜ E := eU.trans (Homeomorph.unitBall (E := E)).symm
  let eS : Jl U ≃ₜ sphere (0 : Qe ℝ ι) 1 :=
    eE.onePointCongr.trans
      (onePointEquivSphereOfFinrankEq (V := E) (by simpa [E] using hdim))
  let Q : C(I^N, sphere (0 : Qe ℝ ι) 1) :=
    ⟨fun t => eS (q (e t)), eS.continuous.comp (q.continuous.comp e.continuous)⟩
  refine ⟨Q, IsQuotientMap.of_surjective_continuous
    (eS.surjective.comp (hq.surjective.comp e.surjective)) Q.continuous, ?_⟩
  intro x y
  change eS (q (e x)) = eS (q (e y)) ↔ _
  rw [eS.injective.eq_iff, hfibers, e.injective.eq_iff, fq, fq]
theorem faB
    {N ι X : Type*} [Fintype N] [Nonempty N] [Fintype ι]
    [Qa X]
    (hdim : Fintype.card N + 1 = Fintype.card ι) (x : X) :
    ∃ (q : C(I^N, sphere (0 : Qe ℝ ι) 1))
      (b : sphere (0 : Qe ℝ ι) 1),
      IsQuotientMap q ∧
      (∀ t, q t = b ↔ t ∈ Cube.boundary N) ∧
      ∃ e : {f : C(sphere (0 : Qe ℝ ι) 1, X) // f b = x} ≃
          GenLoop N X x,
        (∀ f, (e f).val = f.val.comp q) ∧
        ∀ f g, GenLoop.Homotopic (e f) (e g) ↔
          f.val.HomotopicRel g.val {b} := by
  obtain ⟨q, hq, hfibers⟩ := e67 hdim
  let z : I^N := fun _ => 0
  have hz : z ∈ Cube.boundary N :=
    ⟨Classical.choice (inferInstance : Nonempty N), Or.inl rfl⟩
  let b := q z
  have fq (t : I^N) : q t = b ↔ t ∈ Cube.boundary N := by
    change q t = q z ↔ _
    rw [hfibers]
    exact ⟨fun h => h.elim (fun htz => htz ▸ hz) And.left,
      fun ht => Or.inr ⟨ht, hz⟩⟩
  let toLoop : {f : C(sphere (0 : Qe ℝ ι) 1, X) // f b = x} →
      GenLoop N X x := fun f => ⟨f.val.comp q, by
        intro t ht
        change f.val (q t) = x
        rw [(fq t).mpr ht]
        exact f.property⟩
  have xg (p : GenLoop N X x) : Function.FactorsThrough p.val q := by
    intro a c hac
    rcases (hfibers a c).mp hac with h | ⟨ha, hc⟩
    · exact congrArg p h
    · exact (GenLoop.boundary p a ha).trans (GenLoop.boundary p c hc).symm
  let fromLoop : GenLoop N X x →
      {f : C(sphere (0 : Qe ℝ ι) 1, X) // f b = x} := fun p =>
    ⟨hq.lift p.val (xg p), by
      have hp := ContinuousMap.congr_fun (hq.lift_comp p.val (xg p)) z
      exact hp.trans (GenLoop.boundary p z hz)⟩
  have c3y (p : GenLoop N X x) (t : I^N) : (fromLoop p).val (q t) = p t :=
    ContinuousMap.congr_fun (hq.lift_comp p.val (xg p)) t
  let e : {f : C(sphere (0 : Qe ℝ ι) 1, X) // f b = x} ≃
      GenLoop N X x := {
    toFun := toLoop
    invFun := fromLoop
    left_inv := by
      intro f
      apply Subtype.ext
      ext s
      obtain ⟨t, rfl⟩ := hq.surjective s
      exact c3y (toLoop f) t
    right_inv := by
      intro p
      apply GenLoop.ext
      intro t
      exact c3y p t }
  refine ⟨q, b, hq, fq, e, fun _ => rfl, ?_⟩
  intro f g
  constructor
  · rintro ⟨H⟩
    let Hc : C(I^N, C(unitInterval, X)) :=
      (H.toHomotopy.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
    have r5K : Function.FactorsThrough Hc q := by
      intro a c hac
      rcases (hfibers a c).mp hac with hac | ⟨ha, hc⟩
      · rw [hac]
      · ext t
        change H (t, a) = H (t, c)
        rw [H.eq_fst t ha, H.eq_fst t hc]
        exact (GenLoop.boundary (e f) a ha).trans (GenLoop.boundary (e f) c hc).symm
    let F := hq.lift Hc r5K
    have hF (t : I^N) : F (q t) = Hc t :=
      ContinuousMap.congr_fun (hq.lift_comp Hc r5K) t
    refine ⟨{
      toFun := fun p => F p.2 p.1
      continuous_toFun := (F.continuous.comp continuous_snd).eval continuous_fst
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro s
      obtain ⟨t, rfl⟩ := hq.surjective s
      change F (q t) 0 = f.val (q t)
      rw [hF]
      exact H.apply_zero t
    · intro s
      obtain ⟨t, rfl⟩ := hq.surjective s
      change F (q t) 1 = g.val (q t)
      rw [hF]
      exact H.apply_one t
    · intro t s hs
      have hsb : s = b := hs
      subst s
      change F (q z) t = f.val (q z)
      rw [hF]
      exact H.eq_fst t hz
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun p => H (p.1, q p.2)
      continuous_toFun := H.continuous.comp
        (continuous_fst.prodMk (q.continuous.comp continuous_snd))
      map_zero_left := fun t => H.apply_zero (q t)
      map_one_left := fun t => H.apply_one (q t)
      prop' := ?_ }⟩
    intro t a ha
    change H (t, q a) = f.val (q a)
    exact H.eq_fst t ((fq a).mpr ha)
end Poincare.Topology
end
section
open Set Metric Topology
open scoped unitInterval
namespace Poincare.Topology
theorem adR6
    {E : Type*} [Qb E] [Qc ℝ E] :
    ∃ r : C(unitInterval × closedBall (0 : E) 1, unitInterval × closedBall (0 : E) 1),
      (∀ z, (r z).1 = 0 ∨ ‖((r z).2 : E)‖ = 1) ∧
      ∀ z, z.1 = 0 ∨ ‖(z.2 : E)‖ = 1 → r z = z := by
  let D := unitInterval × closedBall (0 : E) 1
  let d : D → ℝ := fun z => max ‖(z.2 : E)‖ (1 - (z.1 : ℝ) / 2)
  have akF (z : D) : 0 < d z := by
    have ht := z.1.property.2
    have hle := le_max_right ‖(z.2 : E)‖ (1 - (z.1 : ℝ) / 2)
    dsimp [d]
    linarith
  have bOo (z : D) : d z ≤ 1 := by
    apply max_le
    · simpa only [mem_closedBall, dist_zero_right] using z.2.property
    · linarith [z.1.property.1]
  have hdnorm (z : D) : ‖(z.2 : E)‖ ≤ d z := le_max_left _ _
  have b5b (z : D) : 1 - (z.1 : ℝ) / 2 ≤ d z := le_max_right _ _
  have a6j : Qh d := by
    change Qh (fun z : unitInterval × closedBall (0 : E) 1 =>
      max ‖(z.2 : E)‖ (1 - (z.1 : ℝ) / 2))
    fun_prop
  let u : D → E := fun z => (d z)⁻¹ • (z.2 : E)
  let s : D → ℝ := fun z => (2 * d z + (z.1 : ℝ) - 2) / d z
  have gEZ (z : D) : ‖u z‖ = ‖(z.2 : E)‖ / d z := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (akF z)),
      div_eq_mul_inv]
    ring
  have hu (z : D) : u z ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right, gEZ]
    exact (div_le_iff₀ (akF z)).mpr (by simpa using hdnorm z)
  have hs (z : D) : s z ∈ Icc (0 : ℝ) 1 := by
    constructor
    · apply div_nonneg _ (akF z).le
      linarith [b5b z]
    · apply (div_le_iff₀ (akF z)).mpr
      linarith [bOo z, z.1.property.2]
  have c9V : Qh u := by
    exact (a6j.inv₀ (fun z => (akF z).ne')).smul
      (continuous_subtype_val.comp continuous_snd)
  have hNh : Qh s := by
    exact (((continuous_const.mul a6j).add continuous_fst.subtype_val).sub
      continuous_const).div a6j (fun z => (akF z).ne')
  let r : C(D, D) :=
    ⟨fun z => (⟨s z, hs z⟩, ⟨u z, hu z⟩),
      (hNh.subtype_mk hs).prodMk (c9V.subtype_mk hu)⟩
  refine ⟨r, ?_, ?_⟩
  · intro z
    by_cases hz : ‖(z.2 : E)‖ ≤ 1 - (z.1 : ℝ) / 2
    · left
      apply Subtype.ext
      change s z = 0
      have hdz : d z = 1 - (z.1 : ℝ) / 2 := max_eq_right hz
      dsimp [s]
      rw [hdz]
      have hnum : 2 * (1 - (z.1 : ℝ) / 2) + (z.1 : ℝ) - 2 = 0 := by ring
      rw [hnum, zero_div]
    · right
      change ‖u z‖ = 1
      rw [gEZ]
      have hdz : d z = ‖(z.2 : E)‖ := max_eq_left (le_of_not_ge hz)
      have hn : 0 < ‖(z.2 : E)‖ := hdz ▸ akF z
      rw [hdz, div_self hn.ne']
  · intro z hz
    have hdz : d z = 1 := by
      rcases hz with ht | hn
      · have ht' : (z.1 : ℝ) = 0 := congrArg Subtype.val ht
        dsimp [d]
        rw [ht']
        simpa only [zero_div, sub_zero] using
          (max_eq_right (show ‖(z.2 : E)‖ ≤ 1 from
            by simpa only [mem_closedBall, dist_zero_right] using z.2.property))
      · dsimp [d]
        rw [hn]
        exact max_eq_left (by linarith [z.1.property.1])
    apply Prod.ext
    · apply Subtype.ext
      change s z = (z.1 : ℝ)
      dsimp [s]
      rw [hdz]
      ring
    · apply Subtype.ext
      change u z = (z.2 : E)
      simp only [u, hdz, inv_one, one_smul]
theorem r5v
    {E X : Type*} [Qb E] [Qc ℝ E] [Qa X]
    (f : C(closedBall (0 : E) 1, X)) (h : C(unitInterval × sphere (0 : E) 1, X))
    (hh : ∀ x : sphere (0 : E) 1,
      h (0, x) = f ⟨x, sphere_subset_closedBall x.property⟩) :
    ∃ F : C(unitInterval × closedBall (0 : E) 1, X),
      (∀ x, F (0, x) = f x) ∧
      ∀ t (x : sphere (0 : E) 1), F (t, ⟨x, sphere_subset_closedBall x.property⟩) = h (t, x) := by
  classical
  let A : Set (unitInterval × closedBall (0 : E) 1) :=
    {z | z.1 = 0 ∨ ‖(z.2 : E)‖ = 1}
  let B : Set A := {z | z.1.1 = 0}
  let S : Set A := {z | ‖(z.1.2 : E)‖ = 1}
  let g : A → X := fun z =>
    if ht : z.1.1 = 0 then f z.1.2
    else h (z.1.1, ⟨z.1.2, mem_sphere_zero_iff_norm.mpr (z.property.resolve_left ht)⟩)
  have hgB (z : A) (hz : z ∈ B) : g z = f z.1.2 := by
    change z.1.1 = 0 at hz
    dsimp [g]
    rw [dif_pos hz]
  have hgS (z : A) (hz : z ∈ S) :
      g z = h (z.1.1, ⟨z.1.2, mem_sphere_zero_iff_norm.mpr hz⟩) := by
    dsimp [g]
    split_ifs with ht
    · simpa only [ht] using (hh ⟨z.1.2, mem_sphere_zero_iff_norm.mpr hz⟩).symm
    · rfl
  have bGO : IsClosed B := by
    change IsClosed {z : A | z.1.1 = 0}
    have hc : Continuous (fun z : A => z.1.1) := by fun_prop
    exact isClosed_eq hc continuous_const
  have aNE : IsClosed S := by
    change IsClosed {z : A | ‖(z.1.2 : E)‖ = 1}
    have hc : Continuous (fun z : A => ‖(z.1.2 : E)‖) := by fun_prop
    exact isClosed_singleton.preimage hc
  have hBS : B ∪ S = univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true]
    exact z.property
  have fYl : Qj g B := by
    apply (f.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
    exact hgB
  have adR7 : Qj g S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let k : S → unitInterval × sphere (0 : E) 1 := fun z =>
      (z.1.1.1, ⟨z.1.1.2, mem_sphere_zero_iff_norm.mpr z.property⟩)
    have hk : Qh k := by
      have ht : Continuous (fun z : S => z.1.1.1) := by fun_prop
      have hv : Continuous (fun z : S => (z.1.1.2 : E)) := by fun_prop
      exact ht.prodMk (hv.subtype_mk _)
    convert h.continuous.comp hk using 1
    funext z
    exact hgS z.1 z.property
  have bK4 : Qh g := by
    apply continuousOn_univ.mp
    rw [← hBS]
    exact fYl.union_of_isClosed adR7 bGO aNE
  obtain ⟨r, hrA, a2N⟩ := adR6 (E := E)
  let rA : C(unitInterval × closedBall (0 : E) 1, A) :=
    ⟨fun z => ⟨r z, hrA z⟩, r.continuous.subtype_mk hrA⟩
  refine ⟨(⟨g, bK4⟩ : C(A, X)).comp rA, ?_, ?_⟩
  · intro x
    change g ⟨r (0, x), hrA (0, x)⟩ = f x
    have hr0 := a2N (0, x) (Or.inl rfl)
    have hgb := hgB ⟨r (0, x), hrA (0, x)⟩ (by change (r (0, x)).1 = 0; rw [hr0])
    simpa only [hr0] using hgb
  · intro t x
    let xb : closedBall (0 : E) 1 := ⟨x, sphere_subset_closedBall x.property⟩
    change g ⟨r (t, xb), hrA (t, xb)⟩ = h (t, x)
    have hrx := a2N (t, xb) (Or.inr (mem_sphere_zero_iff_norm.mp x.property))
    have hgs := hgS ⟨r (t, xb), hrA (t, xb)⟩ (by
      change ‖((r (t, xb)).2 : E)‖ = 1
      rw [hrx]
      exact mem_sphere_zero_iff_norm.mp x.property)
    simpa only [hrx] using hgs
theorem kLA
    {E X : Type*} [Qb E] [Qc ℝ E] [Qa X]
    (p : C(sphere (0 : E) 1, X)) :
    p.Nullhomotopic ↔ ∃ F : C(closedBall (0 : E) 1, X),
      ∀ x : sphere (0 : E) 1, F ⟨x, sphere_subset_closedBall x.property⟩ = p x := by
  constructor
  · rintro ⟨x, ⟨H⟩⟩
    obtain ⟨F, _, hFS⟩ := r5v
      (ContinuousMap.const _ x) H.symm.toContinuousMap (fun z => H.symm.apply_zero z)
    refine ⟨F.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩, ?_⟩
    intro z
    exact (hFS 1 z).trans (H.symm.apply_one z)
  · rintro ⟨F, hF⟩
    let := contractibleSpace_closedBall (x := (0 : E)) (r := 1) zero_le_one
    let i : C(sphere (0 : E) 1, closedBall (0 : E) 1) :=
      ⟨fun z => ⟨z, sphere_subset_closedBall z.property⟩,
        continuous_subtype_val.subtype_mk _⟩
    have hN := ((id_nullhomotopic (closedBall (0 : E) 1)).comp_right F).comp_left i
    have hp : (F.comp (ContinuousMap.id _)).comp i = p := by
      ext z
      exact hF z
    rwa [hp] at hN
end Poincare.Topology
end
section
open scoped Topology unitInterval
namespace Poincare.Topology
def a2q {N X Y : Type*} [Qa X] [Qa Y]
    {x : X} {y : Y} (f : C(X, Y)) (hxy : f x = y) (p : GenLoop N X x) :
    GenLoop N Y y :=
  ⟨f.comp p.val, fun u hu => (congrArg f (GenLoop.boundary p u hu)).trans hxy⟩
theorem e66 {N X Y : Type*}
    [Qa X] [Qa Y] {x : X} {y : Y}
    (f : C(X, Y)) (hxy : f x = y) {p q : GenLoop N X x}
    (H : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (a2q f hxy p) (a2q f hxy q) := by
  exact ContinuousMap.HomotopicRel.comp_continuousMap H f
def beL (N : Type*) {X Y : Type*}
    [Qa X] [Qa Y] {x : X} {y : Y}
    (f : C(X, Y)) (hxy : f x = y) : Qr N X x → Qr N Y y :=
  Quotient.map' (a2q f hxy) (fun _ _ h => e66 f hxy h)
theorem g2K {N X Y : Type*}
    [Qa X] [Qa Y] {x : X} {y : Y}
    (f : C(X, Y)) (hxy : f x = y) (p : GenLoop N X x) :
    beL N f hxy ⟦p⟧ = ⟦a2q f hxy p⟧ := rfl
end Poincare.Topology
end
section
noncomputable section
universe u v
namespace Poincare.Topology
variable {X : Type u} {Y : Type v}
variable [Qa X] [Qa Y]
def bMP (n : Nat) (f : C(X, Y)) (x : X) :
    GenLoop (Fin (n + 1)) X x -> GenLoop (Fin (n + 1)) Y (f x) :=
  fun a => ⟨f.comp a.val, fun t ht => congrArg f (a.property t ht)⟩
def daY (n : Nat) (f : C(X, Y)) (x : X) :
    Qr (Fin (n + 1)) X x →*
      Qr (Fin (n + 1)) Y (f x) := by
  let F : Qr (Fin (n + 1)) X x ->
      Qr (Fin (n + 1)) Y (f x) :=
    Quotient.map (bMP n f x) (by
      intro a b h
      change a.val.HomotopicRel b.val (Cube.boundary (Fin (n + 1))) at h
      change (f.comp a.val).HomotopicRel (f.comp b.val) (Cube.boundary (Fin (n + 1)))
      exact h.comp_continuousMap f)
  refine { toFun := F, map_one' := ?_, map_mul' := ?_ }
  · rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    change (Quotient.mk _ (bMP n f x GenLoop.const) :
      Qr (Fin (n + 1)) Y (f x)) = Quotient.mk _ GenLoop.const
    apply congrArg (fun b : GenLoop (Fin (n + 1)) Y (f x) =>
      (Quotient.mk _ b : Qr (Fin (n + 1)) Y (f x)))
    apply GenLoop.ext
    intro t
    rfl
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q
    let p' : Qr (Fin (n + 1)) X x := Quotient.mk _ p
    let q' : Qr (Fin (n + 1)) X x := Quotient.mk _ q
    change F (p' * q') = F p' * F q'
    have hsource : p' * q' =
        (Quotient.mk _ (GenLoop.transAt 0 q p) :
          Qr (Fin (n + 1)) X x) :=
      HomotopyGroup.mul_spec (i := (0 : Fin (n + 1))) (p := p) (q := q)
    have htarget : F p' * F q' =
        (Quotient.mk _
          (GenLoop.transAt 0 (bMP n f x q) (bMP n f x p)) :
          Qr (Fin (n + 1)) Y (f x)) :=
      HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
        (p := bMP n f x p) (q := bMP n f x q)
    have ht : bMP n f x (GenLoop.transAt 0 q p) =
        GenLoop.transAt 0 (bMP n f x q) (bMP n f x p) := by
      apply GenLoop.ext
      intro t
      change f (GenLoop.transAt 0 q p t) =
        GenLoop.transAt 0 (bMP n f x q) (bMP n f x p) t
      simp only [GenLoop.transAt, GenLoop.coe_copy]
      split_ifs <;> rfl
    rw [hsource, htarget]
    change (Quotient.mk _ (bMP n f x (GenLoop.transAt 0 q p)) :
        Qr (Fin (n + 1)) Y (f x)) =
      Quotient.mk _
        (GenLoop.transAt 0 (bMP n f x q) (bMP n f x p))
    exact congrArg (fun c : GenLoop (Fin (n + 1)) Y (f x) =>
      (Quotient.mk _ c : Qr (Fin (n + 1)) Y (f x))) ht
end Poincare.Topology
end
end
section
universe u
theorem l6u
    (X : Type u) [Qa X] [PathConnectedSpace X]
    (h : ∀ x : X, Subsingleton (FundamentalGroup X x)) :
    Qn X := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, ?_⟩
  intro x p
  let := h x
  exact Path.Homotopic.Quotient.eq.mp
    (Subsingleton.elim (α := FundamentalGroup X x) ⟦p⟧ ⟦Path.refl x⟧)
end
section
open scoped unitInterval
namespace ContinuousMap
variable {X Y : Type*} [Qa X] [Qa Y]
theorem tQd {a b : ℝ}
    (family : Set.Icc a b → C(X, Y))
    (acg : Qh (fun p : Set.Icc a b × X => family p.1 p.2))
    (s t : Set.Icc a b) : (family s).Homotopic (family t) := by
  let time : I → Set.Icc a b := fun r =>
    ⟨(1 - (r : ℝ)) * s.1 + (r : ℝ) * t.1, by
      constructor
      · nlinarith [s.2.1, t.2.1, r.2.1, r.2.2,
          mul_nonneg (sub_nonneg.mpr r.2.2) (sub_nonneg.mpr s.2.1),
          mul_nonneg r.2.1 (sub_nonneg.mpr t.2.1)]
      · nlinarith [s.2.2, t.2.2, r.2.1, r.2.2,
          mul_nonneg (sub_nonneg.mpr r.2.2) (sub_nonneg.mpr s.2.2),
          mul_nonneg r.2.1 (sub_nonneg.mpr t.2.2)]⟩
  have htime : Continuous time := by fun_prop
  refine ⟨{
    toFun := fun p => family (time p.1) p.2
    continuous_toFun := acg.comp ((htime.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    have hzero : time 0 = s := by ext; simp [time]
    rw [hzero]
  · intro x
    have hone : time 1 = t := by ext; simp [time]
    rw [hone]
end ContinuousMap
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.LoopSpace
variable {E H M : Type*} [Qb E] [Qc ℝ E]
  [Qa H] (I : Qg ℝ E H)
  [Qa M] [Qi H M]
noncomputable def e68 (c : M) (v : ℝ × (M × M)) : M :=
  (extChartAt I c).symm
    ((1 - v.1) • extChartAt I c v.2.2 + v.1 • extChartAt I c v.2.1)
theorem r5s (c p q : M) (hq : q ∈ (extChartAt I c).source) :
    e68 I c (0, p, q) = q := by
  simpa [e68] using (extChartAt I c).left_inv hq
theorem adRL (c p q : M) (hp : p ∈ (extChartAt I c).source) :
    e68 I c (1, p, q) = p := by
  simpa [e68] using (extChartAt I c).left_inv hp
theorem adRM (c p : M) (hp : p ∈ (extChartAt I c).source)
    (t : ℝ) : e68 I c (t, p, p) = p := by
  simp only [e68, ← add_smul, sub_add_cancel, one_smul]
  exact (extChartAt I c).left_inv hp
variable [I.Boundaryless] [Qt I ∞ M]
theorem adRN (c : M) (v : ℝ × (M × M))
    (hp : v.2.1 ∈ (extChartAt I c).source)
    (hq : v.2.2 ∈ (extChartAt I c).source)
    (hv : (1 - v.1) • extChartAt I c v.2.2 + v.1 • extChartAt I c v.2.1 ∈
      (extChartAt I c).target) :
    Ql (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞ (e68 I c) v := by
  have hp' : Ql (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, E) ∞
      (fun w : ℝ × (M × M) => extChartAt I c w.2.1) v :=
    (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)).comp v
      (contMDiffAt_fst.comp v contMDiffAt_snd)
  have hq' : Ql (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, E) ∞
      (fun w : ℝ × (M × M) => extChartAt I c w.2.2) v :=
    (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hq)).comp v
      (contMDiffAt_snd.comp v contMDiffAt_snd)
  have jU : Ql (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, E) ∞
      (fun w : ℝ × (M × M) =>
        (1 - w.1) • extChartAt I c w.2.2 + w.1 • extChartAt I c w.2.1) v :=
    ((contMDiffAt_const.sub contMDiffAt_fst).smul hq').add (contMDiffAt_fst.smul hp')
  exact ((contMDiffOn_extChartAt_symm c).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds hv)).comp v jU
theorem adRO (c p : M)
    (hp : p ∈ (extChartAt I c).source) (t : ℝ) :
    Ql (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞ (e68 I c) (t, p, p) := by
  apply adRN I c (t, p, p) hp hp
  simp only [← add_smul, sub_add_cancel, one_smul]
  exact (extChartAt I c).map_source hp
end PoincareMT.LoopSpace
end
section
open Set Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.LoopSpace
variable {𝕜 : Type*} [Qw 𝕜]
  {E H M E' H' N : Type*}
  [Qb E] [Qc 𝕜 E] [Qa H]
  {I : Qg 𝕜 E H} [Qa M] [Qi H M]
  [Qt I 1 M]
  [Qb E'] [Qc 𝕜 E'] [Qa H']
  {J : Qg 𝕜 E' H'} [Qa N] [Qi H' N]
  [Qt J 1 N]
theorem c7z {f : M → N}
    {v : TangentBundle I M} (hf : Ql I J 1 f v.proj) :
    ContinuousAt (tangentMap I J f) v := by
  let s : Set M := {x | Ql I J 1 f x}
  have hs : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hx
  have hfs : Qf I J 1 f s := fun _ hx => hx.contMDiffWithinAt
  have hv : v ∈ (π E (Ji I) ⁻¹' s) := hf
  have hopen : IsOpen (π E (Ji I) ⁻¹' s) :=
    hs.preimage (FiberBundle.continuous_proj E (Ji I))
  have hcont := (hfs.continuousOn_tangentMapWithin le_rfl hs.uniqueMDiffOn) v hv
  apply (hcont.continuousAt (hopen.mem_nhds hv)).congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hv] with w hw
  exact (tangentMapWithin_eq_tangentMap (hs.uniqueMDiffOn _ hw)
    (hw.mdifferentiableAt one_ne_zero)).symm
end PoincareMT.LoopSpace
end
section
open scoped ContDiff RealInnerProductSpace
namespace PoincareMT.LoopSpace
variable {E : Type*} [Qb E] [Qy ℝ E]
noncomputable def aCW (x : E) : E := ‖x‖⁻¹ • x
theorem dj2 {x : E} (hx : x ≠ 0) :
    ‖aCW x‖ = 1 := by
  simp [aCW, norm_smul, norm_inv, norm_ne_zero_iff.mpr hx]
theorem cYc {x : E} (hx : ‖x‖ = 1) :
    aCW x = x := by
  simp [aCW, hx]
theorem faC {x : E} (hx : x ≠ 0) :
    Jb ℝ ∞ aCW x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
theorem kMs {x v : E}
    (hx : ‖x‖ = 1) (hv : ⟪x, v⟫ = 0) :
    fderiv ℝ aCW x v = v := by
  have hnorm : Jk (fun y : E => ‖y‖) (innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by rw [hx]; norm_num)
    simp only [Real.sqrt_sq_eq_abs, abs_norm] at h
    convert h using 1
    ext y
    simp [hx]
  have hinv := (hasDerivAt_inv (by rw [hx]; exact one_ne_zero)).comp_hasFDerivAt x hnorm
  have hrad : Jk (fun y : E => ‖y‖⁻¹ • y) _ x :=
    hinv.smul (hasFDerivAt_id x)
  change fderiv ℝ (fun y : E => ‖y‖⁻¹ • y) x v = v
  rw [hrad.fderiv]
  simp [hx, hv]
end PoincareMT.LoopSpace
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.Topology
open Set unitInterval
universe u v
variable {X : Type u} [Qa X]
abbrev Loop (x : X) := Path x x
def b32 (A : Set X) {x y : X} (p : Path x y) : Prop :=
  Set.range p ⊆ A
theorem adRb {A : Set X} {x y : X} {p : Path x y}
    (hp : b32 A p) : b32 A p.symm := by
  intro z hz
  apply hp
  rwa [Path.symm_range] at hz
theorem r5g {A : Set X} {x y z : X}
    {p : Path x y} {q : Path y z} (hp : b32 A p) (hq : b32 A q) :
    b32 A (p.trans q) := by
  intro z hz
  rw [Path.trans_range] at hz
  exact hz.elim (fun hpz => hp hpz) (fun hqz => hq hqz)
theorem adRc
    {x₀ x₁ x₂ : X}
    (p : Path x₀ x₁) (q : Path x₁ x₂) (g : Path x₀ x₁) :
    (p.trans q).Homotopic ((p.trans g.symm).trans (g.trans q)) := by
  have hinner : (g.symm.trans (g.trans q)).Homotopic q := by
    have h₁ : (g.symm.trans (g.trans q)).Homotopic ((g.symm.trans g).trans q) :=
      (Path.Homotopic.trans_assoc g.symm g q).symm
    have h₂ : ((g.symm.trans g).trans q).Homotopic
        ((Path.refl x₁).trans q) :=
      Path.Homotopic.hcomp (Path.Homotopic.symm_trans g)
        (Path.Homotopic.refl q)
    exact h₁.trans (h₂.trans (Path.Homotopic.refl_trans q))
  have ad7 : ((p.trans g.symm).trans (g.trans q)).Homotopic
      (p.trans q) := by
    have adRd : ((p.trans g.symm).trans (g.trans q)).Homotopic
        (p.trans (g.symm.trans (g.trans q))) :=
      Path.Homotopic.trans_assoc p g.symm (g.trans q)
    exact adRd.trans (Path.Homotopic.hcomp (Path.Homotopic.refl p) hinner)
  exact ad7.symm
abbrev cXz (x₀ : X) :=
  Σ A : Set X, {p : Loop x₀ // b32 A p}
namespace cXz
def path {x₀ : X} (p : cXz x₀) : Loop x₀ :=
  p.2.1
theorem adRe {x₀ : X} (p : cXz x₀) : b32 p.1 p.path :=
  p.2.2
end cXz
def bnQ (x₀ : X) : List (cXz x₀) → Loop x₀
  | [] => Path.refl x₀
  | p :: ps => p.path.trans (bnQ x₀ ps)
theorem adRf
    {x₀ : X} (ps qs : List (cXz x₀)) :
    (bnQ x₀ (ps ++ qs)).Homotopic
      ((bnQ x₀ ps).trans (bnQ x₀ qs)) := by
  induction ps with
  | nil =>
      exact (Path.Homotopic.refl_trans (bnQ x₀ qs)).symm
  | cons p ps ih =>
      have h₁ : (p.path.trans (bnQ x₀ (ps ++ qs))).Homotopic
          (p.path.trans
            ((bnQ x₀ ps).trans (bnQ x₀ qs))) :=
        Path.Homotopic.hcomp (Path.Homotopic.refl p.path) ih
      have h₂ : ((p.path.trans (bnQ x₀ ps)).trans
          (bnQ x₀ qs)).Homotopic
          (p.path.trans
            ((bnQ x₀ ps).trans (bnQ x₀ qs))) :=
        Path.Homotopic.trans_assoc p.path (bnQ x₀ ps)
          (bnQ x₀ qs)
      exact h₁.trans h₂.symm
theorem r5h
    {x₀ : X} (ps : List (cXz x₀)) (p : cXz x₀) :
    (bnQ x₀ (ps ++ [p])).Homotopic
      ((bnQ x₀ ps).trans p.path) := by
  have htail : (bnQ x₀ [p]).Homotopic p.path := by
    exact Path.Homotopic.trans_refl p.path
  exact (adRf ps [p]).trans
    (Path.Homotopic.hcomp (Path.Homotopic.refl (bnQ x₀ ps)) htail)
inductive b33 (x₀ : X) : Set X → X → Type u
  | single {A : Set X} {y : X}
      (p : Path x₀ y) (hp : b32 A p) : b33 x₀ A y
  | extend {A B : Set X} {y z : X}
      (c : b33 x₀ A y)
      (p : Path y z) (hp : b32 B p)
      (g : Path x₀ y) (hg : b32 (A ∩ B) g) :
      b33 x₀ B z
namespace b33
def toPath {x₀ : X} {A : Set X} {y : X}
    (c : b33 x₀ A y) : Path x₀ y :=
  match c with
  | .single p _ => p
  | .extend c p _ _ _ => c.toPath.trans p
structure adRg
    {x₀ : X} {A : Set X} {y : X} (c : b33 x₀ A y) where
  loops : List (cXz x₀)
  boundary : Path x₀ y
  kAp : b32 A boundary
  homotopic : c.toPath.Homotopic
    ((bnQ x₀ loops).trans boundary)
def kAq
    {x₀ : X} {A : Set X} {y : X} (c : b33 x₀ A y) :
    adRg c := by
  induction c with
  | single p hp =>
      exact
        { loops := []
          boundary := p
          kAp := hp
          homotopic := (Path.Homotopic.refl_trans p).symm }
  | @extend A B y z c p hp g hg ih =>
      have hgA : b32 A g := fun w hw => (hg hw).1
      have hgB : b32 B g := fun w hw => (hg hw).2
      have hnew : b32 A (ih.boundary.trans g.symm) :=
        r5g ih.kAp (adRb hgA)
      let i8X : cXz x₀ :=
        ⟨A, ⟨ih.boundary.trans g.symm, hnew⟩⟩
      have fq : b32 B (g.trans p) :=
        r5g hgB hp
      refine
        { loops := ih.loops ++ [i8X]
          boundary := g.trans p
          kAp := fq
          homotopic := ?_ }
      have h₀ : (c.toPath.trans p).Homotopic
          (((bnQ x₀ ih.loops).trans ih.boundary).trans p) :=
        Path.Homotopic.hcomp ih.homotopic (Path.Homotopic.refl p)
      have h₁ : (((bnQ x₀ ih.loops).trans ih.boundary).trans p).Homotopic
          ((bnQ x₀ ih.loops).trans (ih.boundary.trans p)) :=
        Path.Homotopic.trans_assoc (bnQ x₀ ih.loops) ih.boundary p
      have h₂ : ((bnQ x₀ ih.loops).trans
          (ih.boundary.trans p)).Homotopic
          ((bnQ x₀ ih.loops).trans
            ((ih.boundary.trans g.symm).trans (g.trans p))) :=
        Path.Homotopic.hcomp
          (Path.Homotopic.refl (bnQ x₀ ih.loops))
          (adRc ih.boundary p g)
      have h₃ : ((bnQ x₀ ih.loops).trans
          ((ih.boundary.trans g.symm).trans (g.trans p))).Homotopic
          (((bnQ x₀ ih.loops).trans
            (ih.boundary.trans g.symm)).trans (g.trans p)) :=
        (Path.Homotopic.trans_assoc (bnQ x₀ ih.loops)
          (ih.boundary.trans g.symm) (g.trans p)).symm
      have happend : (bnQ x₀ (ih.loops ++ [i8X])).Homotopic
          ((bnQ x₀ ih.loops).trans (ih.boundary.trans g.symm)) := by
        simpa [i8X, cXz.path] using
          r5h ih.loops i8X
      have h₄ : (((bnQ x₀ ih.loops).trans
          (ih.boundary.trans g.symm)).trans (g.trans p)).Homotopic
          ((bnQ x₀ (ih.loops ++ [i8X])).trans (g.trans p)) :=
        Path.Homotopic.hcomp happend.symm (Path.Homotopic.refl (g.trans p))
      exact h₀.trans (h₁.trans (h₂.trans (h₃.trans h₄)))
end b33
structure nye (x₀ : X) (ι : Type v) where
  carrier : ι → Set X
  isOpen : ∀ i, IsOpen (carrier i)
  cover : (Set.univ : Set X) ⊆ ⋃ i, carrier i
  aKG : ∀ i, x₀ ∈ carrier i
  mPU : ∀ i, IsPathConnected (carrier i)
  r5i : ∀ i j, IsPathConnected (carrier i ∩ carrier j)
def b33.elh {x₀ : X} {A : Set X} {y : X}
    (c : b33 x₀ A y) : Set (Set X) :=
  match c with
  | .single _ _ => {A}
  | .extend c _ _ _ _ => insert A c.elh
theorem b33.r5j
    {x₀ : X} {A : Set X} {y : X} (c : b33 x₀ A y) :
    A ∈ c.elh := by
  induction c with
  | single => simp [b33.elh]
  | extend c _ _ _ _ ih =>
      simp [b33.elh]
theorem b33.adRh
    {x₀ : X} {A : Set X} {y : X} (c : b33 x₀ A y) :
    ∀ p ∈ c.kAq.loops, p.1 ∈ c.elh := by
  induction c with
  | single => simp [kAq]
  | @extend A B y z c p hp g hg ih =>
      intro q hq
      simp only [kAq, List.mem_append, List.mem_singleton] at hq
      simp only [b33.elh, Set.mem_insert_iff]
      rcases hq with hq | rfl
      · exact Or.inr (ih q hq)
      · exact Or.inr c.r5j
theorem b33.adRi
    {x₀ : X} {A : Set X} (c : b33 x₀ A x₀) :
    ∃ loops : List (cXz x₀),
      c.toPath.Homotopic (bnQ x₀ loops) ∧
      ∀ p ∈ loops, p.1 ∈ c.elh := by
  let d := c.kAq
  let kAr : cXz x₀ := ⟨A, ⟨d.boundary, d.kAp⟩⟩
  refine ⟨d.loops ++ [kAr], ?_, ?_⟩
  · have happend : (bnQ x₀ (d.loops ++ [kAr])).Homotopic
        ((bnQ x₀ d.loops).trans d.boundary) := by
      simpa [kAr, cXz.path] using
        r5h d.loops kAr
    exact d.homotopic.trans happend.symm
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact c.adRh p hp
    · exact c.r5j
theorem b33.adRj
    {x₀ y : X} {A : Set X} (c : b33 x₀ A y) (hy : y = x₀) :
    ∃ loops : List (cXz x₀),
      (c.toPath.cast rfl hy.symm).Homotopic (bnQ x₀ loops) ∧
      ∀ p ∈ loops, p.1 ∈ c.elh := by
  subst y
  simpa using c.adRi
theorem r5k
    {x y : X} (γ : Path x y) (s t : I) (hst : s ≤ t)
    {A : Set X} (hA : Set.Icc s t ⊆ γ ⁻¹' A) :
    b32 A (γ.subpath s t) := by
  intro z hz
  rw [Path.range_subpath_of_le γ s t hst] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact hA hr
structure adRk
    {x₀ : X} {ι : Type v} (A : ι → Set X) (γ : Loop x₀)
    (t : ℕ → I) (index : ℕ → ι) (hstart : γ (t 0) = x₀) (n : ℕ) where
  chain : b33 x₀ (A (index n)) (γ (t (n + 1)))
  homotopic : chain.toPath.Homotopic
    ((γ.subpath (t 0) (t (n + 1))).cast hstart.symm rfl)
  elh_subset : chain.elh ⊆ Set.range A
def adRl
    {x₀ : X} {ι : Type v} (A : ι → Set X)
    (hbase : ∀ i, x₀ ∈ A i)
    (hinter : ∀ i j, IsPathConnected (A i ∩ A j))
    (γ : Loop x₀) (t : ℕ → I) (index : ℕ → ι)
    (hstart : γ (t 0) = x₀) (hmono : Monotone t)
    (hsub : ∀ n, Set.Icc (t n) (t (n + 1)) ⊆ γ ⁻¹' A (index n))
    (n : ℕ) : adRk A γ t index hstart n := by
  induction n with
  | zero =>
      have hp0 : b32 (A (index 0)) (γ.subpath (t 0) (t 1)) :=
        r5k γ (t 0) (t 1)
          (hmono (Nat.zero_le 1)) (hsub 0)
      let p : Path x₀ (γ (t 1)) :=
        (γ.subpath (t 0) (t 1)).cast hstart.symm rfl
      have hp : b32 (A (index 0)) p := by
        simpa [p, b32] using hp0
      refine ⟨.single p hp, Path.Homotopic.refl p, ?_⟩
      intro S hS
      simp only [b33.elh, Set.mem_singleton_iff] at hS
      exact ⟨index 0, hS.symm⟩
  | succ n ih =>
      have hp : b32 (A (index (n + 1)))
          (γ.subpath (t (n + 1)) (t (n + 2))) :=
        r5k γ _ _
          (hmono (Nat.le_succ (n + 1))) (hsub (n + 1))
      have adRm : γ (t (n + 1)) ∈ A (index n) :=
        hsub n ⟨hmono (Nat.le_succ n), le_rfl⟩
      have adRn : γ (t (n + 1)) ∈ A (index (n + 1)) :=
        hsub (n + 1) ⟨le_rfl, hmono (Nat.le_succ (n + 1))⟩
      let joined := (hinter (index n) (index (n + 1))).joinedIn
        x₀ ⟨hbase (index n), hbase (index (n + 1))⟩
        (γ (t (n + 1))) ⟨adRm, adRn⟩
      let g : Path x₀ (γ (t (n + 1))) := joined.somePath
      have hg : b32 (A (index n) ∩ A (index (n + 1))) g := by
        intro z hz
        obtain ⟨s, rfl⟩ := hz
        exact joined.somePath_mem s
      let c := b33.extend ih.chain
        (γ.subpath (t (n + 1)) (t (n + 2))) hp g hg
      refine ⟨c, ?_, ?_⟩
      have h₁ : c.toPath.Homotopic
          (((γ.subpath (t 0) (t (n + 1))).cast hstart.symm rfl).trans
            (γ.subpath (t (n + 1)) (t (n + 2)))) := by
        exact Path.Homotopic.hcomp ih.homotopic
          (Path.Homotopic.refl (γ.subpath (t (n + 1)) (t (n + 2))))
      have hstep : ((γ.subpath (t 0) (t (n + 1))).trans
          (γ.subpath (t (n + 1)) (t (n + 2)))).Homotopic
          (γ.subpath (t 0) (t (n + 2))) :=
        ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t (n + 1)) (t (n + 2))⟩
      have h₂ := hstep.pathCast hstart.symm rfl
      · simpa [c] using h₁.trans h₂
      · intro S hS
        simp only [c, b33.elh, Set.mem_insert_iff] at hS
        rcases hS with hS | hS
        · exact ⟨index (n + 1), hS.symm⟩
        · exact ih.elh_subset hS
theorem adRa
    {x₀ : X} {ι : Type v} (cover : nye x₀ ι)
    (γ : Loop x₀) :
    ∃ loops : List (cXz x₀),
      γ.Homotopic (bnQ x₀ loops) ∧
      ∀ p ∈ loops, ∃ i, b32 (cover.carrier i) p.path := by
  have hopen : ∀ i, IsOpen (γ ⁻¹' cover.carrier i) := fun i =>
    (cover.isOpen i).preimage γ.continuous
  have hcover : (Set.univ : Set I) ⊆ ⋃ i, γ ⁻¹' cover.carrier i := by
    intro s _
    rcases Set.mem_iUnion.1 (cover.cover (Set.mem_univ (γ s))) with ⟨i, hi⟩
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨t, ht0, dMq, ⟨m, htm⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hopen hcover
  choose index hindex using hsub
  have htend : t (m + 1) = 1 := htm (m + 1) (Nat.le_succ m)
  have hstart : γ (t 0) = x₀ := (congrArg γ ht0).trans γ.source
  let pref := adRl cover.carrier cover.aKG
    cover.r5i γ t index hstart dMq hindex m
  have j6 : γ (t (m + 1)) = x₀ := (congrArg γ htend).trans γ.target
  have oL :
      (((γ.subpath (t 0) (t (m + 1))).cast hstart.symm rfl).cast
        rfl j6.symm) = γ := by
    ext s
    simp [Path.subpath, ht0, htend]
  have hγ : γ.Homotopic (pref.chain.toPath.cast rfl j6.symm) := by
    have hleft := (pref.homotopic.pathCast rfl j6.symm).symm
    simpa only [oL] using hleft
  obtain ⟨loops, hloops, adRo⟩ :=
    pref.chain.adRj j6
  refine ⟨loops, hγ.trans hloops, ?_⟩
  intro p hp
  rcases pref.elh_subset (adRo p hp) with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [hi]
  exact p.adRe
end Poincare.Topology
end
end
section
noncomputable section
namespace Poincare.Topology
theorem gCz
    {X Y : Type*} [Qa X] [Qa Y]
    [ContractibleSpace Y] [Qn X] :
    Qn (X × Y) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv Y Unit
  let h := ((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
    (Homeomorph.prodUnique X Unit).toHomotopyEquiv
  exact h.simplyConnectedSpace
theorem adRz
    {X Y : Type*} [Qa X] [Qa Y]
    [ContractibleSpace Y] [Qn (X × Y)] :
    Qn X := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv Y Unit
  let h := ((ContinuousMap.HomotopyEquiv.refl X).prodCongr e).trans
    (Homeomorph.prodUnique X Unit).toHomotopyEquiv
  exact h.symm.simplyConnectedSpace
theorem wa1
    {X M : Type*} [Qa X] [Qa M]
    [Qn M] (e : (X × ℝ) ≃ₜ M) :
    Qn X := by
  let : SimplyConnectedSpace (X × ℝ) := e.toHomotopyEquiv.simplyConnectedSpace
  exact adRz (X := X) (Y := ℝ)
end Poincare.Topology
end
end
section
open Set Metric Topology
open scoped BigOperators
universe u
namespace Poincare.Topology
theorem adHg {E : Type u} [Qb E]
    [Qc ℝ E] [FiniteDimensional ℝ E] (s : Finset E) (hne : s.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : s → E)) :
    ∃ e : PartialEquiv (Fin (s.card - 1) → ℝ) E,
      e.source = ball 0 1 ∧
      e.target = intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∧
      Qh e ∧ Qj e.symm e.target ∧
      e '' closedBall 0 1 = convexHull ℝ (s : Set E) ∧
      e '' sphere 0 1 = intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  classical
  let A := affineSpan ℝ (s : Set E)
  obtain ⟨p, hp⟩ := hne
  let origin : A := ⟨p, subset_affineSpan ℝ (s : Set E) hp⟩
  let : Nonempty A := ⟨origin⟩
  have hdim : Module.finrank ℝ A.direction = s.card - 1 := by
    have hc : Fintype.card s = (s.card - 1) + 1 := by
      rw [Fintype.card_coe, Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨p, hp⟩)]
    have hr : range (Subtype.val : s → E) = (s : Set E) := by ext x; simp
    have h := hi.finrank_vectorSpan hc
    rw [hr] at h
    change Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction = _
    rw [direction_affineSpan]
    exact h
  let coordinates : (Fin (s.card - 1) → ℝ) ≃ₗ[ℝ] A.direction :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hdim])
  let chart := coordinates.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ origin)
  let elj := chart.toContinuousAffineEquiv.toHomeomorph
  let embedding : (Fin (s.card - 1) → ℝ) →ᵃ[ℝ] E := A.subtype.comp chart.toAffineMap
  let body := embedding ⁻¹' convexHull ℝ (s : Set E)
  have he : IsEmbedding embedding := IsEmbedding.subtypeVal.comp elj.isEmbedding
  have hcover : convexHull ℝ (s : Set E) ⊆ range embedding := by
    intro x hx
    let y : A := ⟨x, convexHull_subset_affineSpan (s : Set E) hx⟩
    refine ⟨chart.symm y, ?_⟩
    change (chart (chart.symm y) : E) = x
    rw [chart.apply_symm_apply]
  have hc : Qo body :=
    he.isInducing.isCompact_preimage' (s.finite_toSet.isCompact_convexHull ℝ) hcover
  have kAz : embedding '' interior body =
      intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    rw [intrinsicInterior, affineSpan_convexHull]
    exact image_interior_preimage_comp elj elj.isHomeomorph
      (Subtype.val : A → E) (convexHull ℝ (s : Set E))
  have nyo : embedding '' frontier body =
      intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [intrinsicFrontier, affineSpan_convexHull]
    exact image_frontier_preimage_comp elj elj.isHomeomorph
      (Subtype.val : A → E) (convexHull ℝ (s : Set E))
  have nyp : embedding '' closure body = convexHull ℝ (s : Set E) := by
    rw [hc.isClosed.closure_eq]
    exact image_preimage_eq_of_subset hcover
  have nyq : (interior body).Nonempty := by
    rw [← image_nonempty (f := embedding), kAz]
    exact Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
      ⟨p, subset_convexHull ℝ (s : Set E) hp⟩
  obtain ⟨rescale, hball, hclosed, aaW⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      ((convex_convexHull ℝ (s : Set E)).affine_preimage embedding) nyq hc.isBounded
  have bkM : rescale.symm '' ball 0 1 = interior body := by
    rw [← hball]
    exact rescale.toEquiv.symm_image_image _
  have cTi : rescale.symm '' closedBall 0 1 = closure body := by
    rw [← hclosed]
    exact rescale.toEquiv.symm_image_image _
  have iyW : rescale.symm '' sphere 0 1 = frontier body := by
    rw [← aaW]
    exact rescale.toEquiv.symm_image_image _
  let f := embedding ∘ rescale.symm
  have hf : IsEmbedding f := he.comp rescale.symm.isEmbedding
  let e := hf.injective.injOn.toPartialEquiv f (ball 0 1)
  refine ⟨e, rfl, ?_, hf.continuous, ?_, ?_, ?_⟩
  · change (embedding ∘ rescale.symm) '' ball 0 1 = _
    rw [image_comp, bkM, kAz]
  · change Qj e.symm (f '' ball 0 1)
    apply hf.isInducing.continuousOn_image_iff.mpr
    exact continuousOn_id.congr (fun x hx => e.left_inv hx)
  · change (embedding ∘ rescale.symm) '' closedBall 0 1 = _
    rw [image_comp, cTi, nyp]
  · change (embedding ∘ rescale.symm) '' sphere 0 1 = _
    rw [image_comp, iyW, nyo]
open scoped Classical in
theorem nww {E : Type u} [Qb E]
    [Qc ℝ E] (s : Finset E) (hne : s.Nonempty)
    (hi : AffineIndependent ℝ ((↑) : s → E)) :
    intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) =
      ⋃ i : s, convexHull ℝ (s.erase (i : E) : Set E) := by
  classical
  let A := affineSpan ℝ (s : Set E)
  obtain ⟨p, hp⟩ := hne
  let pA : A := ⟨p, subset_affineSpan ℝ (s : Set E) hp⟩
  let : Nonempty A := ⟨pA⟩
  let : Nonempty (s : Set E) := ⟨⟨p, hp⟩⟩
  let translate : A ≃ᵃⁱ[ℝ] A.direction := AffineIsometryEquiv.constVSub ℝ pA
  let vertices : s → A := fun i => ⟨i, subset_affineSpan ℝ (s : Set E) i.property⟩
  have hind : AffineIndependent ℝ vertices := by
    apply AffineIndependent.of_comp A.subtype
    exact hi
  have hspan : affineSpan ℝ (range vertices) = ⊤ := by
    have hr : range vertices = (Subtype.val : A → E) ⁻¹' (s : Set E) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact i.property
      · intro hx
        exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
    rw [hr]
    exact affineSpan_coe_preimage_eq_top (s : Set E)
  let b : AffineBasis s ℝ A.direction := {
    toFun := translate ∘ vertices
    ind' := hind.map' translate.toAffineEquiv.toAffineMap translate.injective
    tot' := by
      rw [range_comp]
      exact translate.toAffineEquiv.toAffineMap.span_eq_top_of_surjective
        translate.surjective hspan }
  let inclusion : A.direction →ᵃⁱ[ℝ] E :=
    A.subtypeₐᵢ.comp translate.symm.toAffineIsometry
  have agu (i : s) : inclusion (b i) = (i : E) := by
    change (translate.symm (translate (vertices i)) : E) = (i : E)
    rw [translate.symm_apply_apply]
  have n8 (i : s) : convexHull ℝ (b '' {j | j ≠ i}) =
      {x | (∀ j, 0 ≤ b.coord j x) ∧ b.coord i x = 0} := by
    ext x
    constructor
    · intro hx
      have kL : x ∈ convexHull ℝ (range b) :=
        convexHull_mono (image_subset_range _ _) hx
      refine ⟨by simpa only [b.convexHull_eq_nonneg_coord, mem_ofPred_eq] using kL, ?_⟩
      have hz : convexHull ℝ (b '' {j | j ≠ i}) ⊆ (b.coord i) ⁻¹' ({0} : Set ℝ) := by
        apply convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage (b.coord i))
        rintro _ ⟨j, hj, rfl⟩
        exact b.coord_apply_ne hj.symm
      exact hz hx
    · rintro ⟨hpos, hzero⟩
      let J := Finset.univ.erase i
      have hz (j : s) (hj : j ∉ J) : b.coord j x = 0 := by
        have hji : j = i := by simpa [J] using hj
        simpa [hji] using hzero
      have hsum : ∑ j ∈ J, b.coord j x = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => hz j hj)]
        exact b.sum_coord_apply_eq_one x
      have hpoint : ∑ j ∈ J, b.coord j x • b j = x := by
        calc
          _ = ∑ j, b.coord j x • b j := by
            apply Finset.sum_subset (Finset.subset_univ J)
            intro j _ hj
            rw [hz j hj, zero_smul]
          _ = x := b.linear_combination_coord_eq_self x
      have hmem := J.centerMass_mem_convexHull (fun j _ => hpos j)
        (show 0 < ∑ j ∈ J, b.coord j x by rw [hsum]; exact zero_lt_one)
        (fun j hj => mem_image_of_mem b
          (show j ∈ {j : s | j ≠ i} from (Finset.mem_erase.mp hj).1))
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum, hpoint] at hmem
  have fq : frontier (convexHull ℝ (range b)) =
      ⋃ i : s, convexHull ℝ (b '' {j | j ≠ i}) := by
    ext x
    rw [← closure_sdiff_interior, ((finite_range b).isCompact_convexHull ℝ).isClosed.closure_eq,
      b.interior_convexHull, b.convexHull_eq_nonneg_coord]
    simp_rw [n8]
    constructor
    · rintro ⟨hx, hnot⟩
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      exact mem_iUnion.mpr ⟨i, hx, le_antisymm (not_lt.mp hi) (hx i)⟩
    · intro hx
      obtain ⟨i, hpos, hzero⟩ := mem_iUnion.mp hx
      exact ⟨hpos, fun h => (ne_of_gt (h i)) hzero⟩
  have htop : affineSpan ℝ (convexHull ℝ (range b)) = ⊤ := by
    rw [affineSpan_convexHull, b.tot]
  have cHh : intrinsicFrontier ℝ (convexHull ℝ (range b)) =
      frontier (convexHull ℝ (range b)) := by
    let B := affineSpan ℝ (convexHull ℝ (range b))
    have hzero : (0 : A.direction) ∈ B := by rw [show B = ⊤ from htop]; trivial
    let : Nonempty B := ⟨⟨0, hzero⟩⟩
    let e : B ≃ᵃⁱ[ℝ] A.direction := AffineIsometryEquiv.ofTop B htop
    change e.toHomeomorph '' frontier (e.toHomeomorph ⁻¹' convexHull ℝ (range b)) = _
    rw [e.toHomeomorph.image_frontier, e.toHomeomorph.image_preimage]
  have himage : inclusion '' convexHull ℝ (range b) = convexHull ℝ (s : Set E) := by
    change inclusion.toAffineMap '' convexHull ℝ (range b) = _
    rw [inclusion.toAffineMap.image_convexHull]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      change inclusion (b i) ∈ s
      rw [agu]
      exact i.property
    · intro hx
      exact ⟨b ⟨x, hx⟩, mem_range_self _, agu ⟨x, hx⟩⟩
  rw [← himage, inclusion.intrinsicFrontier_image, cHh, fq, image_iUnion]
  apply iUnion_congr
  intro i
  change inclusion.toAffineMap '' convexHull ℝ (b '' {j | j ≠ i}) = _
  rw [inclusion.toAffineMap.image_convexHull, image_image]
  congr 1
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    change inclusion (b j) ∈ s.erase (i : E)
    rw [agu]
    exact Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h), j.property⟩
  · intro hx
    obtain ⟨hxi, hxs⟩ := Finset.mem_erase.mp hx
    exact ⟨⟨x, hxs⟩, fun h => hxi (congrArg Subtype.val h), agu ⟨x, hxs⟩⟩
theorem r0Z {E : Type u}
    [Qb E] [Qc ℝ E] (s t : Finset E)
    (hne : s.Nonempty) (hi : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊂ s) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
      (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨i, his, hit⟩ := Finset.exists_of_ssubset ht
  have hsub : t ⊆ s.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun h => hit (h ▸ hj), ht.subset hj⟩
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hf : x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [nww s hne hi]
    exact mem_iUnion.mpr ⟨⟨i, his⟩, convexHull_mono hsub hy⟩
  rw [← intrinsicClosure_sdiff_intrinsicInterior] at hf
  exact hf.2 hx
end Poincare.Topology
end
section
open scoped Topology
universe u
namespace Poincare.Topology
theorem adTv (n : Nat) (i : Fin (n + 2)) :
    ∃ r : C(stdSimplex Real (Fin (n + 2)),
      {p : stdSimplex Real (Fin (n + 2)) // ∃ j : Fin (n + 2), j ≠ i ∧ p j = 0}),
      ∀ y : {p : stdSimplex Real (Fin (n + 2)) //
        ∃ j : Fin (n + 2), j ≠ i ∧ p j = 0}, r y.val = y := by
  classical
  let S := stdSimplex Real (Fin (n + 2))
  let m (z : S) : Real :=
    Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) => z (i.succAbove k))
  have hm0 (z : S) : 0 ≤ m z :=
    Finset.le_inf' Finset.univ_nonempty _ (fun k _ => z.property.1 _)
  have eCe (z : S) (j : Fin (n + 2)) (hji : j ≠ i) : m z ≤ z j := by
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    exact Finset.inf'_le _ (Finset.mem_univ k)
  have iIm : Qh m :=
    Continuous.finset_inf'_apply Finset.univ_nonempty
      (fun k _ => (continuous_apply (i.succAbove k)).comp continuous_subtype_val)
  let f (z : S) (j : Fin (n + 2)) : Real :=
    if j = i then z i + ((n + 1 : Nat) : Real) * m z else z j - m z
  have hsum (z : S) : Finset.univ.sum (f z) = 1 := by
    rw [Fin.sum_univ_succAbove (f z) i]
    have hfi : f z i = z i + ((n + 1 : Nat) : Real) * m z := if_pos rfl
    have q7 :
        Finset.univ.sum (fun k : Fin (n + 1) => f z (i.succAbove k)) =
          Finset.univ.sum (fun k : Fin (n + 1) => z (i.succAbove k) - m z) := by
      apply Finset.sum_congr rfl
      intro k _
      exact if_neg (Fin.succAbove_ne i k)
    rw [hfi, q7, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hz : Finset.univ.sum (fun j : Fin (n + 2) => z j) = 1 := z.property.2
    rw [Fin.sum_univ_succAbove (fun j => z j) i] at hz
    convert hz using 1
    ring
  have hmem (z : S) : f z ∈ stdSimplex Real (Fin (n + 2)) := by
    refine ⟨?_, hsum z⟩
    intro j
    by_cases hji : j = i
    · simp only [f, if_pos hji]
      exact add_nonneg (z.property.1 i) (mul_nonneg (Nat.cast_nonneg _) (hm0 z))
    · simp only [f, if_neg hji]
      exact sub_nonneg.mpr (eCe z j hji)
  have cTB (z : S) : ∃ j : Fin (n + 2), j ≠ i ∧ f z j = 0 := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k : Fin (n + 1) => z (i.succAbove k))
    refine ⟨i.succAbove k, Fin.succAbove_ne _ _, ?_⟩
    change (if i.succAbove k = i then _ else _) = 0
    rw [if_neg (Fin.succAbove_ne _ _)]
    exact sub_eq_zero.mpr hk.symm
  have hfcont : Qh f := by
    apply continuous_pi
    intro j
    by_cases hji : j = i
    · simp only [f, if_pos hji]
      exact ((continuous_apply i).comp continuous_subtype_val).add
        (continuous_const.mul iIm)
    · simp only [f, if_neg hji]
      exact ((continuous_apply j).comp continuous_subtype_val).sub iIm
  let r : C(S, {p : S // ∃ j : Fin (n + 2), j ≠ i ∧ p j = 0}) :=
    ⟨fun z => ⟨⟨f z, hmem z⟩, cTB z⟩,
      (hfcont.subtype_mk hmem).subtype_mk cTB⟩
  refine ⟨r, ?_⟩
  intro y
  obtain ⟨j, hji, hj⟩ := y.property
  have hmy : m y.val = 0 := by
    have h := eCe y.val j hji
    rw [hj] at h
    exact le_antisymm h (hm0 y.val)
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change f y.val k = y.val k
  by_cases hki : k = i
  · subst k
    simp only [f, if_pos rfl, hmy, mul_zero, add_zero]
  · simp only [f, if_neg hki, hmy, sub_zero]
theorem adTu
    {X : Type u} [Qa X] (n : Nat) (i : Fin (n + 2))
    (g : C({p : stdSimplex Real (Fin (n + 2)) //
      ∃ j : Fin (n + 2), j ≠ i ∧ p j = 0}, X)) :
    ∃ f : C(stdSimplex Real (Fin (n + 2)), X),
      ∀ y : {p : stdSimplex Real (Fin (n + 2)) //
        ∃ j : Fin (n + 2), j ≠ i ∧ p j = 0}, f y.val = g y := by
  obtain ⟨r, hr⟩ := adTv n i
  refine ⟨g.comp r, ?_⟩
  intro y
  change g (r y.val) = g y
  rw [hr y]
end Poincare.Topology
end
section
open CategoryTheory Simplicial
universe u
namespace Poincare.Topology
theorem r5E (X : SSet.{u}) (n : Nat)
    (x : X.obj (Opposite.op (SimplexCategory.mk 0)))
    (F : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 1))) ⟶ X)
    (hF : forall j : Fin (n + 2), SSet.stdSimplex.δ j ≫ F = SSet.const x) :
    Exists fun f : X.PtSimplex (n + 1) x => f.map = F := by
  refine ⟨{ map := F, comm := ?_ }, rfl⟩
  apply SSet.boundary.hom_ext
  intro j
  rw [← Category.assoc, SSet.boundary.ι_ι, hF]
  rfl
theorem adSy (X : SSet.{u}) (n : Nat)
    (x : X.obj (Opposite.op (SimplexCategory.mk 0))) (i : Fin (n + 3))
    (f : forall j : Fin (n + 3), Ne j i -> X.PtSimplex (n + 1) x) :
    SSet.horn.IsCompatible (fun j hj => (f j hj).map) := by
  intro j k hj hk hjk
  rw [SSet.PtSimplex.δ_map, SSet.PtSimplex.δ_map]
theorem kAt (X : SSet.{u}) [SSet.KanComplex X]
    (n : Nat) (x : X.obj (Opposite.op (SimplexCategory.mk 0))) (i : Fin (n + 3))
    (f : forall j : Fin (n + 3), Ne j i -> X.PtSimplex (n + 1) x) :
    Exists fun F : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 2))) ⟶ X =>
      Exists fun g : X.PtSimplex (n + 1) x =>
        And (SSet.stdSimplex.δ i ≫ F = g.map)
          (forall (j : Fin (n + 3)) (hj : Ne j i), SSet.stdSimplex.δ j ≫ F = (f j hj).map) := by
  obtain ⟨F, hF⟩ := (adSy X n x i f).exists_lift_of_kanComplex
  have hi (l : Fin (n + 2)) :
      SSet.stdSimplex.δ l ≫ SSet.stdSimplex.δ i ≫ F = SSet.const x := by
    by_cases hli : l.castSucc < i
    · rw [CosimplicialObject.δ_comp_δ'_assoc SSet.stdSimplex hli,
        hF l.castSucc (ne_of_lt hli), SSet.PtSimplex.δ_map]
    · have hil : i ≤ l.castSucc := le_of_not_gt hli
      have his : i < l.succ :=
        lt_of_le_of_lt hil (Fin.castSucc_lt_succ_iff.mpr le_rfl)
      rw [← CosimplicialObject.δ_comp_δ''_assoc SSet.stdSimplex hil,
        hF l.succ (ne_of_gt his), SSet.PtSimplex.δ_map]
  obtain ⟨g, hg⟩ := r5E X n x
    (SSet.stdSimplex.δ i ≫ F) hi
  exact ⟨F, g, hg.symm, hF⟩
theorem adSg (X : SSet.{u}) [SSet.KanComplex X] (n : Nat)
    (x : X.obj (Opposite.op (SimplexCategory.mk 0)))
    (f g : X.PtSimplex (n + 1) x) (i : Fin (n + 1)) :
    Exists fun fg : X.PtSimplex (n + 1) x => Nonempty (SSet.PtSimplex.MulStruct f g fg i) := by
  let L : Fin (n + 3) := i.castSucc.castSucc
  let C : Fin (n + 3) := i.castSucc.succ
  let U : Fin (n + 3) := i.succ.succ
  have hLC : L < C := Fin.castSucc_lt_succ_iff.mpr le_rfl
  have hCU : C < U := by
    change i.val + 1 < i.val + 1 + 1
    exact Nat.lt_succ_self _
  let family (j : Fin (n + 3)) (_ : j ≠ C) : X.PtSimplex (n + 1) x :=
    if j = L then g else if j = U then f else SSet.RelativeMorphism.const
  obtain ⟨F, fg, hfg, hF⟩ := kAt X n x C family
  refine ⟨fg, ⟨{ map := F
                 δ_castSucc_castSucc_map := ?_
                 δ_succ_castSucc_map := hfg
                 δ_succ_succ_map := ?_
                 δ_map_of_lt := ?_
                 δ_map_of_gt := ?_ }⟩⟩
  · have h := hF L (ne_of_lt hLC)
    dsimp only [family] at h
    rw [if_pos rfl] at h
    exact h
  · have h := hF U (ne_of_gt hCU)
    dsimp only [family] at h
    rw [if_neg (ne_of_gt (hLC.trans hCU)), if_pos rfl] at h
    exact h
  · intro j hj
    have hjL : j ≠ L := ne_of_lt hj
    have hjC : j ≠ C := ne_of_lt (hj.trans hLC)
    have hjU : j ≠ U := ne_of_lt ((hj.trans hLC).trans hCU)
    have h := hF j hjC
    dsimp only [family] at h
    rw [if_neg hjL, if_neg hjU] at h
    exact h
  · intro j hj
    have hjU : j ≠ U := ne_of_gt hj
    have hjC : j ≠ C := ne_of_gt (hCU.trans hj)
    have hjL : j ≠ L := ne_of_gt (hLC.trans (hCU.trans hj))
    have h := hF j hjC
    dsimp only [family] at h
    rw [if_neg hjL, if_neg hjU] at h
    exact h
end Poincare.Topology
end
section
open CategoryTheory Limits Simplicial
universe u
namespace Poincare.Topology
theorem adSD
    (X : SSet.{u}) (n : Nat) (A : Type u) [AddCommGroup A]
    (v : X.obj (Opposite.op (SimplexCategory.mk (n + 1))) -> A)
    (hv : forall f : X.obj (Opposite.op (SimplexCategory.mk (n + 2))),
      (∑ j : Fin (n + 3), ((-1 : Int) ^ j.val) • v (X.δ j f)) = 0)
    (s t c : X.obj (Opposite.op (SimplexCategory.mk (n + 1))))
    (z w : ModuleCat.of Int (ULift.{u} Int) ⟶
      (X.chainComplex (ModuleCat.of Int (ULift.{u} Int))).cycles (n + 1))
    (hz : z ≫ (X.chainComplex (ModuleCat.of Int (ULift.{u} Int))).iCycles (n + 1) =
      X.ιChainComplex s - X.ιChainComplex c)
    (hw : w ≫ (X.chainComplex (ModuleCat.of Int (ULift.{u} Int))).iCycles (n + 1) =
      X.ιChainComplex t - X.ιChainComplex c)
    (heq : z ≫ (X.chainComplex (ModuleCat.of Int (ULift.{u} Int))).homologyπ (n + 1) =
      w ≫ (X.chainComplex (ModuleCat.of Int (ULift.{u} Int))).homologyπ (n + 1)) :
    v s = v t := by
  let R := ModuleCat.of Int (ULift.{u} Int)
  let G := ModuleCat.of Int A
  let K := X.chainComplex R
  let l (a : X.obj (Opposite.op (SimplexCategory.mk (n + 1)))) : R ⟶ G :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton Int A (v a)).comp
      (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap)
  have hl (a : X.obj (Opposite.op (SimplexCategory.mk (n + 1)))) (q : ULift.{u} Int) :
      (l a).hom q = q.down • v a := rfl
  let D : K.X (n + 1) ⟶ G := Sigma.desc l
  have hD (a : X.obj (Opposite.op (SimplexCategory.mk (n + 1)))) :
      X.ιChainComplex a ≫ D = l a := Sigma.ι_desc _ _
  have hd : K.d (n + 2) (n + 1) ≫ D = 0 := by
    apply SSet.chainComplex_hom_ext
    intro f
    rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, hD, comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, ModuleCat.hom_zero,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, hl]
    calc
      (∑ j : Fin (n + 3), ((-1 : Int) ^ j.val) • (q.down • v (X.δ j f))) =
          ∑ j : Fin (n + 3), q.down • (((-1 : Int) ^ j.val) • v (X.δ j f)) :=
        Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)
      _ = q.down • (∑ j : Fin (n + 3), ((-1 : Int) ^ j.val) • v (X.δ j f)) :=
        Finset.smul_sum.symm
      _ = 0 := by rw [hv, smul_zero]
  have hk : K.toCycles (n + 2) (n + 1) ≫ (K.iCycles (n + 1) ≫ D) = 0 := by
    rw [← Category.assoc, HomologicalComplex.toCycles_i]
    exact hd
  let r5F := K.homologyIsCokernel (n + 2) (n + 1) (by simp)
  let E : K.homology (n + 1) ⟶ G :=
    r5F.desc (CokernelCofork.ofπ (K.iCycles (n + 1) ≫ D) hk)
  have hE : K.homologyπ (n + 1) ≫ E = K.iCycles (n + 1) ≫ D :=
    Cofork.IsColimit.π_desc r5F
  have hzE : (z ≫ K.homologyπ (n + 1)) ≫ E =
      (X.ιChainComplex s - X.ιChainComplex c) ≫ D := by
    rw [Category.assoc, hE, ← Category.assoc, hz]
  have hwE : (w ≫ K.homologyπ (n + 1)) ≫ E =
      (X.ιChainComplex t - X.ιChainComplex c) ≫ D := by
    rw [Category.assoc, hE, ← Category.assoc, hw]
  have ae5 := hzE.symm.trans
    ((congrArg (fun f : R ⟶ K.homology (n + 1) => f ≫ E) heq).trans hwE)
  rw [Preadditive.sub_comp, Preadditive.sub_comp, hD, hD, hD] at ae5
  have hdiff : v s - v c = v t - v c := by
    simpa only [ModuleCat.hom_sub, LinearMap.sub_apply, hl, one_smul] using
      congrArg (fun f : R ⟶ G => f.hom (ULift.up 1)) ae5
  exact sub_left_inj.mp hdiff
end Poincare.Topology
end
section
open scoped Manifold ContDiff
open Metric Set
noncomputable section
namespace Poincare.Topology
local instance (n : ℕ) :
    Fact (Module.finrank ℝ (Qe ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
abbrev bNY (n : ℕ) := sphere (0 : Qe ℝ (Fin (n + 1))) 1
def ciD {n : ℕ} (x : bNY n × ℝ) :
    Qe ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons x.2 x.1.val)
theorem adSj {n : ℕ} (x : bNY n × ℝ) :
    ‖ciD x‖ ^ 2 = 1 + x.2 ^ 2 := by
  have hx : ‖x.1.val‖ = 1 := by simp
  have hs : ∑ i, (x.1.val i) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x.1.val
    rw [hx] at h
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h.symm
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [ciD, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ,
    Real.norm_eq_abs, sq_abs]
  rw [hs]
  ring
theorem g2L {n : ℕ} (x : bNY n × ℝ) :
    0 < ‖ciD x‖ := by
  have h := adSj x
  have := sq_nonneg x.2
  nlinarith [norm_nonneg (ciD x)]
def aOF {n : ℕ} (x : bNY n × ℝ) : bNY (n + 1) :=
  ⟨‖ciD x‖⁻¹ • ciD x, by
    simp only [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (ne_of_gt (g2L x))⟩
theorem adSk {n : ℕ} (x : bNY n × ℝ) :
    ciD (-x.1, -x.2) = -ciD x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl
theorem jRg {n : ℕ} (x : bNY n × ℝ) :
    aOF (-x.1, -x.2) = -aOF x := by
  apply Subtype.ext
  change ‖ciD (-x.1, -x.2)‖⁻¹ • ciD (-x.1, -x.2) = _
  rw [adSk, norm_neg, smul_neg]
  rfl
def bUt {n : ℕ} (x : bNY (n + 1)) :
    Qe ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i => x.val i.succ)
theorem r5x {n : ℕ} :
    Qh (ciD : bNY n × ℝ → _) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_snd
  · exact (PiLp.continuous_apply 2 _ j).comp
      (continuous_subtype_val.comp continuous_fst)
theorem kAu {n : ℕ} :
    Qh (bUt : bNY (n + 1) → _) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i =>
    (PiLp.continuous_apply 2 _ i.succ).comp continuous_subtype_val
def cg3 (n : ℕ) : TopologicalSpace.Opens (bNY (n + 1)) :=
  ⟨{x | bUt x ≠ 0},
    isOpen_ne.preimage kAu⟩
theorem r5y {n : ℕ} (x : bNY n × ℝ) :
    bUt (aOF x) = ‖ciD x‖⁻¹ • x.1.val := by
  ext i
  rfl
theorem nyi {n : ℕ} (x : bNY n × ℝ) :
    ‖bUt (aOF x)‖ = ‖ciD x‖⁻¹ := by
  rw [r5y, norm_smul, norm_inv, norm_norm]
  have hx : ‖x.1.val‖ = 1 := by simp
  rw [hx, mul_one]
theorem gMY {n : ℕ} (x : bNY n × ℝ) :
    aOF x ∈ cg3 n := by
  intro h
  have := nyi x
  rw [h, norm_zero] at this
  exact (inv_ne_zero (ne_of_gt (g2L x))) this.symm
def dV0 {n : ℕ} (x : cg3 n) : bNY n × ℝ :=
  (⟨‖bUt x.val‖⁻¹ • bUt x.val, by
    simp only [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)⟩,
    x.val.val 0 / ‖bUt x.val‖)
theorem r5z {n : ℕ} (x : bNY n × ℝ) :
    dV0 ⟨aOF x, gMY x⟩ = x := by
  have h := ne_of_gt (g2L x)
  apply Prod.ext
  · apply Subtype.ext
    change ‖bUt (aOF x)‖⁻¹ •
      bUt (aOF x) = x.1.val
    rw [nyi, r5y, inv_inv, smul_smul,
      mul_inv_cancel₀ h, one_smul]
  · change (‖ciD x‖⁻¹ * x.2) /
      ‖bUt (aOF x)‖ = x.2
    rw [nyi]
    field_simp
theorem adSl {n : ℕ} (x : cg3 n) :
    ciD (dV0 x) =
      ‖bUt x.val‖⁻¹ • x.val.val := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change x.val.val 0 / ‖bUt x.val‖ =
      ‖bUt x.val‖⁻¹ * x.val.val 0
    exact div_eq_inv_mul _ _
  · rfl
theorem inA {n : ℕ} (x : cg3 n) :
    aOF (dV0 x) = x.val := by
  have hx : ‖x.val.val‖ = 1 := by simp
  have h := norm_ne_zero_iff.mpr x.property
  apply Subtype.ext
  change ‖ciD (dV0 x)‖⁻¹ •
      ciD (dV0 x) = x.val.val
  rw [adSl, norm_smul, norm_inv, norm_norm, hx, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ h, one_smul]
def qhJ (n : ℕ) : (bNY n × ℝ) ≃ₜ cg3 n where
  toFun x := ⟨aOF x, gMY x⟩
  invFun := dV0
  left_inv := r5z
  right_inv x := Subtype.ext (inA x)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (r5x.norm.inv₀
      (fun x => ne_of_gt (g2L x))).smul
      r5x
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((kAu.comp continuous_subtype_val).norm.inv₀
        (fun x => norm_ne_zero_iff.mpr x.property)).smul
        (kAu.comp continuous_subtype_val)
    · exact ((PiLp.continuous_apply 2 _ 0).comp
        (continuous_subtype_val.comp continuous_subtype_val)).div
        ((kAu.comp continuous_subtype_val).norm)
        (fun x => norm_ne_zero_iff.mpr x.property)
theorem r5A {n : ℕ} :
    Qk ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 2)) ∞
      (ciD : bNY n × ℝ → _) := by
  apply (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contMDiff_snd
  · have h : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun x : bNY n => x.val j) :=
      (ContinuousLinearMap.proj j).contMDiff.comp
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).contDiff.contMDiff.comp
        (contMDiff_coe_sphere (n := n)))
    exact h.comp contMDiff_fst
theorem qHV {n : ℕ} :
    Qk (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (bUt : bNY (n + 1) → _) := by
  apply (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.contDiff.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro i
  exact (ContinuousLinearMap.proj i.succ).contMDiff.comp
    ((EuclideanSpace.equiv (Fin (n + 2)) ℝ).contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := n + 1)))
theorem adSm {n : ℕ} :
    Qk ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞
      (aOF : bNY n × ℝ → _) := by
  apply ContMDiff.codRestrict_sphere
  have hn : Qk ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun x : bNY n × ℝ => ‖ciD x‖) := by
    intro x
    exact ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp
      (ne_of_gt (g2L x)))).contMDiffAt).comp x
      (r5A x)
  exact (hn.inv₀ (fun x => ne_of_gt (g2L x))).smul
    r5A
theorem adSn {n : ℕ} :
    Qk (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (dV0 : cg3 n → _) := by
  have ht : Qk (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (fun x : cg3 n => bUt x.val) :=
    qHV.comp contMDiff_subtype_val
  have hn : Qk (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun x : cg3 n => ‖bUt x.val‖) := by
    intro x
    exact ((contDiffAt_norm ℝ x.property).contMDiffAt).comp x (ht x)
  have hi := hn.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)
  apply ContMDiff.prodMk
  · exact (hi.smul ht).codRestrict_sphere _
  · have hz : Qk (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun x : cg3 n => x.val.val 0) :=
      (ContinuousLinearMap.proj 0).contMDiff.comp
        ((EuclideanSpace.equiv (Fin (n + 2)) ℝ).contDiff.contMDiff.comp
          ((contMDiff_coe_sphere (n := n + 1)).comp contMDiff_subtype_val))
    convert hi.smul hz using 1
    ext x
    simp [div_eq_mul_inv, mul_comm]
def cKI (n : ℕ) : bNY (n + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩
theorem r5B (n : ℕ) :
    bUt (cKI n) = 0 := by
  ext i
  simp [bUt, cKI]
theorem adSo {n : ℕ} (x : bNY (n + 1)) :
    bUt (-x) = -bUt x := by
  ext i
  rfl
theorem mmr {n : ℕ} (x : bNY (n + 1)) :
    bUt x = 0 ↔ x = cKI n ∨ x = -cKI n := by
  constructor
  · intro h
    have hi (i : Fin (n + 1)) : x.val i.succ = 0 := by
      exact congrArg (fun y : Qe ℝ (Fin (n + 1)) => y i) h
    have hn : ‖x.val‖ = 1 := by simp
    have hs := EuclideanSpace.norm_sq_eq x.val
    rw [hn, Fin.sum_univ_succ] at hs
    simp only [hi, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      add_zero, Real.norm_eq_abs, sq_abs, one_pow] at hs
    have hz : x.val 0 = 1 ∨ x.val 0 = -1 := by
      exact sq_eq_one_iff.mp hs.symm
    rcases hz with hz | hz
    · left
      apply Subtype.ext
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [cKI] using hz
      · simpa [cKI] using hi j
    · right
      apply Subtype.ext
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [cKI] using hz
      · simpa [cKI] using hi j
  · rintro (rfl | rfl)
    · exact r5B n
    · rw [adSo, r5B, neg_zero]
def dpb (n : ℕ) (x : bNY (n + 1)) :
    bNY n × ℝ := by
  classical
  exact if hx : x ∈ cg3 n then dV0 ⟨x, hx⟩
    else (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
@[simp]
theorem lDW {n : ℕ} (x : cg3 n) :
    dpb n x.val = dV0 x := by
  simp [dpb, x.property]
def jKM (n : ℕ) :
    PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (bNY n × ℝ) (bNY (n + 1)) ∞ where
  toFun := aOF
  invFun := dpb n
  source := Set.univ
  target := cg3 n
  map_source' := fun {_} _ => gMY _
  map_target' := fun {_} _ => Set.mem_univ _
  left_inv' := by
    intro x _
    simp only [dpb, dif_pos (gMY x)]
    exact r5z x
  right_inv' := by
    intro x hx
    change x ∈ cg3 n at hx
    simp only [dpb, dif_pos hx]
    exact inA ⟨x, hx⟩
  open_source := isOpen_univ
  open_target := (cg3 n).isOpen
  contMDiffOn_toFun := adSm.contMDiffOn
  contMDiffOn_invFun := by
    intro x hx
    have h : Ql (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (dpb n ∘ Subtype.val) (⟨x, hx⟩ : cg3 n) := by
      simpa only [Function.comp_def, lDW] using
        (adSn (⟨x, hx⟩ : cg3 n))
    exact (contMDiffAt_subtype_iff.mp h).contMDiffWithinAt
end Poincare.Topology
end
end
section
open Set Metric Topology
open scoped unitInterval ContDiff
namespace Poincare.Topology
theorem rdC
    {V E : Type*} [Qb V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qb E] [Qc ℝ E]
    {f : V → E} (hf : Qh f) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : V → E, Jd ℝ ∞ h ∧ (∀ z, dist (h z) (f z) < ε) ∧
      ∀ z, f z = x → h z = x := by
  have hf' : Qh (fun z => f z - x) := hf.sub continuous_const
  obtain ⟨g, hg, hdist, hsupp⟩ := hf'.exists_contDiff_approx (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  refine ⟨fun z => g z + x, hg.add contDiff_const, ?_, ?_⟩
  · intro z
    calc
      dist (g z + x) (f z) = dist (g z + x) ((f z - x) + x) := by
        rw [sub_add_cancel]
      _ = dist (g z) (f z - x) := dist_add_right _ _ _
      _ < ε := hdist z
  · intro z hz
    have hgz : g z = 0 := by
      by_contra hne
      have hmem := hsupp (show z ∈ Function.support g from hne)
      exact hmem (sub_eq_zero.mpr hz)
    simp only [hgz, zero_add]
theorem rdD
    {V E : Type*} [Qb V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] (h : V → E) (hh : Jd ℝ 1 h)
    (hdim : Module.finrank ℝ V + 1 < Module.finrank ℝ E) :
    ∃ v : sphere (0 : E) 1, ∀ z, NormedSpace.normalize (h z) ≠ (v : E) := by
  let F : ℝ × V → E := fun z => z.1 • h z.2
  have hF : Jd ℝ 1 F := contDiff_fst.smul (hh.comp contDiff_snd)
  have bsr : Module.finrank ℝ (ℝ × V) < Module.finrank ℝ E := by
    simpa only [Module.finrank_prod, Module.finrank_self, Nat.add_comm 1] using hdim
  obtain ⟨w, hw⟩ := (hF.dense_compl_range_of_finrank_lt_finrank bsr).nonempty
  have ara : w ≠ 0 := by
    intro hzero
    apply hw
    exact ⟨(0, 0), by simp only [F, zero_smul, hzero]⟩
  refine ⟨⟨NormedSpace.normalize w, ?_⟩, ?_⟩
  · exact mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize ara)
  · intro z hz
    apply hw
    refine ⟨(‖w‖ * ‖h z‖⁻¹, z), ?_⟩
    change (‖w‖ * ‖h z‖⁻¹) • h z = w
    calc
      (‖w‖ * ‖h z‖⁻¹) • h z = ‖w‖ • NormedSpace.normalize (h z) := by
        rw [NormedSpace.normalize, mul_smul]
      _ = ‖w‖ • NormedSpace.normalize w := congrArg (fun a => ‖w‖ • a) hz
      _ = w := NormedSpace.norm_smul_normalize w
theorem rdE
    {N E : Type*} [Qb E] [Qy ℝ E]
    {x : sphere (0 : E) 1} (v : sphere (0 : E) 1) (hx : x ≠ v)
    (p : GenLoop N (sphere (0 : E) 1) x) (hp : ∀ t, p t ≠ v) :
    GenLoop.Homotopic p GenLoop.const := by
  let e := stereographic (norm_eq_of_mem_sphere v)
  have htarget : e.target = univ := stereographic_target _
  have ax7 : x ∈ e.source := by
    simpa only [e, stereographic_source, mem_compl_iff, mem_singleton_iff] using hx
  have fuy (t : I^N) : p t ∈ e.source := by
    simpa only [e, stereographic_source, mem_compl_iff, mem_singleton_iff] using hp t
  let f : C(I^N, (ℝ ∙ (v : E))ᗮ) :=
    ⟨fun t => e (p t), e.continuousOn.comp_continuous p.val.continuous fuy⟩
  let H := ContinuousMap.Homotopy.affine f (ContinuousMap.const _ (e x))
  have yQ : Qh e.symm := by
    have he := e.continuousOn_symm
    rw [htarget] at he
    exact continuousOn_univ.mp he
  refine ⟨{
    toFun := fun z => e.symm (H z)
    continuous_toFun := yQ.comp H.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    change e.symm (H (0, t)) = p t
    rw [H.apply_zero]
    exact e.left_inv (fuy t)
  · intro t
    change e.symm (H (1, t)) = x
    rw [H.apply_one]
    exact e.left_inv ax7
  · intro t a ha
    change e.symm (AffineMap.lineMap (e (p a)) (e x) (t : ℝ)) = p a
    rw [GenLoop.boundary p a ha, AffineMap.lineMap_same_apply]
    exact e.left_inv ax7
theorem m0z
    {N E : Type*} [Fintype N] [Nonempty N]
    [Qb E] [Qy ℝ E] [FiniteDimensional ℝ E]
    (hdim : Fintype.card N + 1 < Module.finrank ℝ E)
    {x : sphere (0 : E) 1} (p : GenLoop N (sphere (0 : E) 1) x) :
    GenLoop.Homotopic p GenLoop.const := by
  let r : (N → ℝ) → I^N := fun z i => projIcc 0 1 zero_le_one (z i)
  have hr : Qh r :=
    continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  have hret (t : I^N) : r (fun i => (t i : ℝ)) = t := by
    funext i
    exact projIcc_val zero_le_one (t i)
  let f : (N → ℝ) → E := fun z => p (r z)
  have hf : Qh f := continuous_subtype_val.comp (p.val.continuous.comp hr)
  obtain ⟨h, hh, hdist, hfix⟩ :=
    rdC hf (x : E) (ε := 1 / 2) (by norm_num)
  let hc : C(I^N, E) :=
    ⟨fun t => h (fun i => (t i : ℝ)),
      hh.continuous.comp (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i))⟩
  have fq (t : I^N) (ht : t ∈ Cube.boundary N) : hc t = (x : E) := by
    apply hfix
    change (p (r (fun i => (t i : ℝ))) : E) = (x : E)
    rw [hret, GenLoop.boundary p t ht]
  have lZ (t : I^N) : dist (hc t) (p t : E) < 1 := by
    have hd := hdist (fun i => (t i : ℝ))
    change dist (hc t) (p (r (fun i => (t i : ℝ))) : E) < 1 / 2 at hd
    rw [hret] at hd
    exact hd.trans (by norm_num)
  let pE : C(I^N, E) :=
    ⟨fun t => (p t : E), continuous_subtype_val.comp p.val.continuous⟩
  let H := ContinuousMap.Homotopy.affine pE hc
  have hH (z : unitInterval × I^N) : H z ≠ 0 := by
    have hd : dist (H z) (p z.2 : E) < 1 := by
      change dist (AffineMap.lineMap (p z.2 : E) (hc z.2) (z.1 : ℝ)) (p z.2 : E) < 1
      rw [dist_lineMap_left, Real.norm_of_nonneg z.1.2.1, dist_comm (p z.2 : E) (hc z.2)]
      exact (mul_le_of_le_one_left dist_nonneg z.1.2.2).trans_lt (lZ z.2)
    intro hzero
    simp only [hzero, dist_zero_left, norm_eq_of_mem_sphere, lt_self_iff_false] at hd
  have hhc (t : I^N) : hc t ≠ 0 := by
    simpa only [H.apply_one] using hH (1, t)
  have hunit (t : I^N) : NormedSpace.normalize (hc t) ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hhc t))
  have r5C (z : unitInterval × I^N) :
      NormedSpace.normalize (H z) ∈ sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hH z))
  have hcont : Qh (fun t => NormedSpace.normalize (hc t)) :=
    (hc.continuous.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (hhc t))).smul hc.continuous
  have adSs : Qh (fun z => NormedSpace.normalize (H z)) :=
    (H.continuous.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hH z))).smul H.continuous
  let q : GenLoop N (sphere (0 : E) 1) x :=
    ⟨⟨fun t => ⟨NormedSpace.normalize (hc t), hunit t⟩, hcont.subtype_mk hunit⟩, by
      intro t ht
      apply Subtype.ext
      change NormedSpace.normalize (hc t) = (x : E)
      rw [fq t ht]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)⟩
  have hpq : GenLoop.Homotopic p q := by
    refine ⟨{
      toFun := fun z => ⟨NormedSpace.normalize (H z), r5C z⟩
      continuous_toFun := adSs.subtype_mk r5C
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro t
      apply Subtype.ext
      change NormedSpace.normalize (H (0, t)) = (p t : E)
      rw [H.apply_zero]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere (p t))
    · intro t
      apply Subtype.ext
      change NormedSpace.normalize (H (1, t)) = NormedSpace.normalize (hc t)
      rw [H.apply_one]
    · intro t a ha
      apply Subtype.ext
      change NormedSpace.normalize (AffineMap.lineMap (p a : E) (hc a) (t : ℝ)) = (p a : E)
      rw [fq a ha, GenLoop.boundary p a ha, AffineMap.lineMap_same_apply]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)
  obtain ⟨v, hv⟩ := rdD h (hh.of_le (by simp))
    (by simpa only [Module.finrank_fintype_fun_eq_card] using hdim)
  have kO (t : I^N) : q t ≠ v := by
    intro heq
    exact hv (fun i => (t i : ℝ)) (congrArg Subtype.val heq)
  have hx : x ≠ v := by
    intro heq
    apply kO (fun _ => 0)
    exact (GenLoop.boundary q _
      ⟨Classical.choice (inferInstance : Nonempty N), Or.inl rfl⟩).trans heq
  exact hpq.trans (rdE v hx q kO)
theorem fZx
    {N E : Type*} [Fintype N] [Nonempty N]
    [Qb E] [Qy ℝ E] [FiniteDimensional ℝ E]
    (hdim : Fintype.card N + 1 < Module.finrank ℝ E)
    (x : sphere (0 : E) 1) :
    Subsingleton (Qr N (sphere (0 : E) 1) x) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b ?_⟩
  intro p q
  exact Quotient.sound ((m0z hdim p).trans
    (m0z hdim q).symm)
theorem c2N
    {E : Type*} [Qb E] [Qy ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E) :
    Qn (sphere (0 : E) 1) := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨?_, ?_⟩
  · exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by omega)) (0 : E) zero_le_one)
  · intro x p
    let : Subsingleton (HomotopyGroup.Pi 1 (sphere (0 : E) 1) x) :=
      fZx (N := Fin 1)
        (by simpa only [Fintype.card_fin] using hdim) x
    let e := HomotopyGroup.pi1EquivFundamentalGroup (X := sphere (0 : E) 1) (x := x)
    have heq : (⟦p⟧ : FundamentalGroup (sphere (0 : E) 1) x) = ⟦Path.refl x⟧ :=
      e.symm.injective (Subsingleton.elim _ _)
    exact Quotient.exact heq
end Poincare.Topology
end
section
open Set Metric
open scoped Topology unitInterval
universe u v
namespace Poincare.Topology
noncomputable section
theorem edG (n : Nat) :
    ∃ e : (Fin n → unitInterval) ≃ₜ closedBall (0 : Fin n → ℝ) 1,
      ∀ t, t ∈ Cube.boundary (Fin n) ↔ ‖(e t : Fin n → ℝ)‖ = 1 := by
  let a (t : Fin n → unitInterval) : Fin n → ℝ := fun i => 2 * (t i : ℝ) - 1
  have ha (t : Fin n → unitInterval) : a t ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> dsimp [a] <;> linarith [(t i).property.1, (t i).property.2]
  have hb (z : closedBall (0 : Fin n → ℝ) 1) (i : Fin n) :
      ((z.val i + 1) / 2) ∈ Icc (0 : ℝ) 1 := by
    have hzi := (norm_le_pi_norm z.val i).trans (mem_closedBall_zero_iff.mp z.property)
    rw [Real.norm_eq_abs, abs_le] at hzi
    constructor <;> linarith [hzi.1, hzi.2]
  let e : (Fin n → unitInterval) ≃ₜ closedBall (0 : Fin n → ℝ) 1 :=
    { toFun := fun t => ⟨a t, ha t⟩
      invFun := fun z i => ⟨(z.val i + 1) / 2, hb z i⟩
      left_inv := by intro t; funext i; apply Subtype.ext; dsimp [a]; ring
      right_inv := by intro z; apply Subtype.ext; funext i; dsimp [a]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_pi fun i =>
        ((((continuous_apply i).comp continuous_subtype_val).add
          continuous_const).div_const 2).subtype_mk _ }
  refine ⟨e, fun t => ?_⟩
  have hle : ‖(e t : Fin n → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.mp (e t).property
  constructor
  · rintro ⟨i, hi | hi⟩ <;> apply le_antisymm hle
    · have h := norm_le_pi_norm (e t : Fin n → ℝ) i
      change ‖2 * (t i : ℝ) - 1‖ ≤ _ at h
      simpa [hi] using h
    · have h := norm_le_pi_norm (e t : Fin n → ℝ) i
      change ‖2 * (t i : ℝ) - 1‖ ≤ _ at h
      norm_num [hi] at h ⊢
      exact h
  · intro hnorm
    by_contra h
    have hlt : ‖(e t : Fin n → ℝ)‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      intro i
      have h0 : (t i : ℝ) ≠ 0 := fun hi => h ⟨i, Or.inl (Subtype.ext hi)⟩
      have h1 : (t i : ℝ) ≠ 1 := fun hi => h ⟨i, Or.inr (Subtype.ext hi)⟩
      change ‖2 * (t i : ℝ) - 1‖ < 1
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [lt_of_le_of_ne (t i).property.1 h0.symm,
        lt_of_le_of_ne (t i).property.2 h1]
    exact hlt.ne hnorm
theorem gbb
    {K : Type u} [Qa K] [T2Space K] [CompactSpace K]
    (U : Set K) (hU : IsOpen U) (hne : Uᶜ.Nonempty) :
    ∃ q : C(K, Jl U), _root_.Topology.IsQuotientMap q ∧
      ∀ a b, q a = q b ↔ a = b ∨ (a ∉ U ∧ b ∉ U) := by
  classical
  let q (x : K) : Jl U := if h : x ∈ U then (⟨x, h⟩ : U) else OnePoint.infty
  have hcont : Qh q := by
    apply continuous_def.mpr
    intro V hV
    by_cases hv : OnePoint.infty ∈ V
    · have heq : q ⁻¹' V = (Subtype.val '' (((↑) : U → Jl U) ⁻¹' V)ᶜ)ᶜ := by
        ext x
        by_cases hx : x ∈ U <;> simp [q, hx, hv]
      rw [heq]
      exact (((OnePoint.isOpen_def.mp hV).1 hv).image continuous_subtype_val).isClosed.isOpen_compl
    · have heq : q ⁻¹' V = Subtype.val '' (((↑) : U → Jl U) ⁻¹' V) := by
        ext x
        by_cases hx : x ∈ U <;> simp [q, hx, hv]
      rw [heq]
      exact hU.isOpenMap_subtype_val _ (OnePoint.isOpen_def.mp hV).2
  have hsurj : Function.Surjective q := by
    intro z
    induction z using OnePoint.rec with
    | infty => obtain ⟨x, hx⟩ := hne; exact ⟨x, by simp [q, show x ∉ U from hx]⟩
    | coe x => exact ⟨x.val, by simp [q, x.property]⟩
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  refine ⟨⟨q, hcont⟩, .of_surjective_continuous hsurj hcont, ?_⟩
  intro a b
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · simp [q, ha, hb]
  · have hab : a ≠ b := fun h => hb (h ▸ ha)
    simp [q, ha, hb, hab]
  · have hab : a ≠ b := fun h => ha (h.symm ▸ hb)
    simp [q, ha, hb, hab]
  · simp [q, ha, hb]
theorem eyu (n : Nat) :
    ∃ q : C((Fin (n + 1) → unitInterval),
        sphere (0 : Qe ℝ (Fin (n + 2))) 1),
      _root_.Topology.IsQuotientMap q ∧
      ∀ a b, q a = q b ↔ a = b ∨
        (a ∈ Cube.boundary (Fin (n + 1)) ∧ b ∈ Cube.boundary (Fin (n + 1))) := by
  let E := Fin (n + 1) → ℝ
  obtain ⟨e, he⟩ := edG (n + 1)
  let U : Set (closedBall (0 : E) 1) := {z | (z : E) ∈ ball 0 1}
  have hU : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  have fq (t : Fin (n + 1) → unitInterval) : e t ∉ U ↔ t ∈ Cube.boundary _ := by
    change ¬ (e t : E) ∈ ball 0 1 ↔ _
    rw [mem_ball_zero_iff]
    rw [not_lt, he t]
    exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.mp (e t).property) h,
      fun h => h.ge⟩
  have hne : Uᶜ.Nonempty :=
    ⟨e (fun _ => 0), (fq _).mpr ⟨0, Or.inl rfl⟩⟩
  obtain ⟨q, hq, aiS⟩ := gbb U hU hne
  let hball : U ≃ₜ ball (0 : E) 1 :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, ball_subset_closedBall z.property⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let oD : U ≃ₜ E := hball.trans (Homeomorph.unitBall (E := E)).symm
  let aaW : Jl U ≃ₜ sphere (0 : Qe ℝ (Fin (n + 2))) 1 :=
    oD.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp [E]))
  let Q : C((Fin (n + 1) → unitInterval),
      sphere (0 : Qe ℝ (Fin (n + 2))) 1) :=
    (aaW : C(_, _)).comp (q.comp (e : C(_, _)))
  refine ⟨Q, .of_surjective_continuous
    (aaW.surjective.comp (hq.surjective.comp e.surjective)) Q.continuous, ?_⟩
  intro a b
  change aaW (q (e a)) = aaW (q (e b)) ↔ _
  rw [aaW.injective.eq_iff, aiS, e.injective.eq_iff, fq, fq]
theorem fos
    {Y : Type v} [Qa Y] (n : Nat)
    (hpi : ∀ y : Y, Subsingleton (HomotopyGroup.Pi (n + 1) Y y))
    (f : C(sphere (0 : Qe ℝ (Fin (n + 2))) 1, Y)) :
    f.Nullhomotopic := by
  obtain ⟨q, hq, aiS⟩ := eyu n
  let zero : Fin (n + 1) → unitInterval := fun _ => 0
  have hz : zero ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  let y := f (q zero)
  let p : GenLoop (Fin (n + 1)) Y y :=
    ⟨f.comp q, fun z h => congrArg f ((aiS z zero).mpr (Or.inr ⟨h, hz⟩))⟩
  obtain ⟨H⟩ : GenLoop.Homotopic p (GenLoop.const : GenLoop (Fin (n + 1)) Y y) :=
    Quotient.exact ((hpi y).elim (⟦p⟧ : HomotopyGroup.Pi (n + 1) Y y) ⟦GenLoop.const⟧)
  let Q : C(unitInterval × (Fin (n + 1) → unitInterval),
      unitInterval × sphere (0 : Qe ℝ (Fin (n + 2))) 1) :=
    ⟨fun z => (z.1, q z.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hQ : _root_.Topology.IsQuotientMap Q := by
    apply _root_.Topology.IsQuotientMap.of_surjective_continuous _ Q.continuous
    rintro ⟨t, x⟩
    obtain ⟨z, rfl⟩ := hq.surjective x
    exact ⟨(t, z), rfl⟩
  have xg : Function.FactorsThrough H.toHomotopy.toContinuousMap Q := by
    rintro ⟨t, a⟩ ⟨s, b⟩ h
    have htime : t = s := congrArg Prod.fst h
    have hab : q a = q b := congrArg Prod.snd h
    subst s
    rcases (aiS a b).mp hab with rfl | ⟨ha, hb⟩
    · rfl
    · exact (H.eq_fst t ha).trans ((GenLoop.boundary p a ha).trans
        ((GenLoop.boundary p b hb).symm.trans (H.eq_fst t hb).symm))
  let G := hQ.lift H.toHomotopy.toContinuousMap xg
  have hG (t : unitInterval) (a : Fin (n + 1) → unitInterval) : G (t, q a) = H (t, a) :=
    DFunLike.congr_fun (hQ.lift_comp H.toHomotopy.toContinuousMap xg) (t, a)
  refine ⟨y, ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_ }⟩⟩
  · intro x
    obtain ⟨a, rfl⟩ := hq.surjective x
    exact (hG 0 a).trans (H.apply_zero a)
  · intro x
    obtain ⟨a, rfl⟩ := hq.surjective x
    exact (hG 1 a).trans (H.apply_one a)
def b8J
    {E : Type u} [Qb E] [Qc ℝ E]
    {F : Type v} [Qb F] [Qc ℝ F]
    (e : E ≃L[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 := by
  have hn (x : sphere (0 : E) 1) : ‖e x‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, e.map_eq_zero_iff]
    exact ne_zero_of_mem_sphere one_ne_zero x
  have hm (x : sphere (0 : F) 1) : ‖e.symm x‖ ≠ 0 := by
    rw [norm_ne_zero_iff, ne_eq, e.symm.map_eq_zero_iff]
    exact ne_zero_of_mem_sphere one_ne_zero x
  refine
    { toFun := fun x => ⟨‖e x‖⁻¹ • e x, ?_⟩
      invFun := fun x => ⟨‖e.symm x‖⁻¹ • e.symm x, ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · simp [norm_smul, hn x]
  · simp [norm_smul, hm x]
  · intro x
    apply Subtype.ext
    simp [map_smul, norm_smul, smul_smul, mem_sphere_zero_iff_norm.mp x.property, hn x]
  · intro x
    apply Subtype.ext
    simp [map_smul, norm_smul, smul_smul, mem_sphere_zero_iff_norm.mp x.property, hm x]
  · apply Continuous.subtype_mk
    exact ((e.continuous.comp continuous_subtype_val).norm.inv₀ hn).smul
      (e.continuous.comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    exact ((e.symm.continuous.comp continuous_subtype_val).norm.inv₀ hm).smul
      (e.symm.continuous.comp continuous_subtype_val)
theorem fwJ
    {E : Type u} [Qb E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {Y : Type v} [Qa Y]
    (f : C(sphere (0 : E) 1, Y)) (hf : f.Nullhomotopic) :
    ∃ F : C(closedBall (0 : E) 1, Y),
      ∀ x : sphere (0 : E) 1, F ⟨x.val, sphere_subset_closedBall x.property⟩ = f x := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  let Q : C(unitInterval × sphere (0 : E) 1, closedBall (0 : E) 1) :=
    ⟨fun z => ⟨(z.1 : ℝ) • z.2.val, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.property.1,
        mem_sphere_zero_iff_norm.mp z.2.property, mul_one]
      exact z.1.property.2⟩, by fun_prop⟩
  have hnorm (z : unitInterval × sphere (0 : E) 1) : ‖(Q z : E)‖ = z.1 := by
    simp only [Q, ContinuousMap.coe_mk, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg z.1.property.1, mem_sphere_zero_iff_norm.mp z.2.property, mul_one]
  have hsurj : Function.Surjective Q := by
    intro z
    by_cases hz : (z : E) = 0
    · obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (E := E).mpr zero_le_one
      refine ⟨(0, ⟨x, hx⟩), Subtype.ext ?_⟩
      simpa [Q] using hz.symm
    · have hn : ‖(z : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      let t : unitInterval := ⟨‖(z : E)‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
      let x : sphere (0 : E) 1 := ⟨‖(z : E)‖⁻¹ • z.val, by
        simp [norm_smul, hn]⟩
      refine ⟨(t, x), Subtype.ext ?_⟩
      simp [Q, t, x, smul_smul, hn]
  have hQ : _root_.Topology.IsQuotientMap Q :=
    .of_surjective_continuous hsurj Q.continuous
  have xg : Function.FactorsThrough H.symm.toContinuousMap Q := by
    rintro ⟨t, a⟩ ⟨s, b⟩ hab
    have htime : t = s := Subtype.ext
      ((hnorm (t, a)).symm.trans ((congrArg (fun z : closedBall (0 : E) 1 => ‖z.val‖) hab).trans
        (hnorm (s, b))))
    subst s
    by_cases ht : (t : ℝ) = 0
    · have ht' : t = 0 := Subtype.ext ht
      subst t
      exact (H.symm.apply_zero a).trans (H.symm.apply_zero b).symm
    · have hsmul : (t : ℝ) • a.val = (t : ℝ) • b.val := congrArg Subtype.val hab
      have heq : a = b := Subtype.ext ((smul_right_injective E ht) hsmul)
      subst b
      rfl
  let F := hQ.lift H.symm.toContinuousMap xg
  refine ⟨F, fun x => ?_⟩
  have h := DFunLike.congr_fun (hQ.lift_comp H.symm.toContinuousMap xg) (1, x)
  change F (Q (1, x)) = H.symm (1, x) at h
  have hx : Q (1, x) = ⟨x.val, sphere_subset_closedBall x.property⟩ :=
    Subtype.ext (by simp [Q])
  rw [hx] at h
  exact h.trans (H.symm.apply_one x)
theorem gbc
    {Y : Type v} [Qa Y] (n : Nat)
    (hpi : ∀ y : Y, Subsingleton (HomotopyGroup.Pi (n + 1) Y y))
    (f : C(sphere (0 : Fin (n + 2) → ℝ) 1, Y)) :
    ∃ F : C(closedBall (0 : Fin (n + 2) → ℝ) 1, Y),
      ∀ x : sphere (0 : Fin (n + 2) → ℝ) 1,
        F ⟨x.val, sphere_subset_closedBall x.property⟩ = f x := by
  let e : sphere (0 : Qe ℝ (Fin (n + 2))) 1 ≃ₜ
      sphere (0 : Fin (n + 2) → ℝ) 1 := b8J
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 2) => ℝ))
  have hf := fos n hpi (f.comp (e : C(_, _)))
  let einv : C(sphere (0 : Fin (n + 2) → ℝ) 1,
      sphere (0 : Qe ℝ (Fin (n + 2))) 1) := ⟨e.symm, e.symm.continuous⟩
  have h := hf.comp_left einv
  have heq : (f.comp (e : C(_, _))).comp einv = f := by
    ext x
    exact congrArg f (e.apply_symm_apply x)
  rw [heq] at h
  exact fwJ f h
end
end Poincare.Topology
end
section
noncomputable section
open Set Metric
open scoped Topology ContinuousMap unitInterval
universe u
namespace Poincare.Topology
def e6K
    (E : Type u) [Qb E] [Qc Real E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : Real :=
    (1 - (z.1 : Real)) * ‖z.2.val‖⁻¹ + (z.1 : Real)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : Real) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : Real) :=
        sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.property.1
  have hc : Qh c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left x := by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x
    change ‖x.val‖⁻¹ • x.val = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]
theorem i5c
    {E : Type u} [Qb E] [Qy Real E]
    [FiniteDimensional Real E] (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ Qe Real (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere Real v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ Qe Real (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']
theorem kAv (n : Nat) :
    ∃ A B : Set (sphere (0 : Qe Real (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : Qe Real (Fin (n + 1))) 1) := by
  let E := Qe Real (Fin (n + 2))
  let S := sphere (0 : E) 1
  let : Fact (Module.finrank Real E = (n + 1) + 1) := ⟨by simp [E]⟩
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv⟩ := hSne
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere Real p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := i5c (n + 1) p
  obtain ⟨hB, _⟩ := i5c (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
    · exact Or.inl hx
  let H : ↥(A ∩ B) ≃ₜ {x : A | x.val ≠ -p} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hzero (x : A) : x.val ≠ -p ↔ hA x ≠ 0 := by
    rw [← hz, hA.injective.ne_iff]
    constructor
    · intro hx h
      exact hx (congrArg Subtype.val h)
    · intro hx h
      exact hx (Subtype.ext h)
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : Qe Real (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (e6K (Qe Real (Fin (n + 1))))⟩
end Poincare.Topology
end
end
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace Poincare.Topology.Manifold
private abbrev E (n : ℕ) := Qe ℝ (Fin (n + 2))
private theorem g54 {X : Type*} [Qa X]
    [Qp X] {S : Set X} (hS : Dense S)
    (hlocal : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ IsPreconnected (U ∩ S)) :
    IsPreconnected S := by
  apply isPreconnected_closed_iff.mpr
  intro A B hA hB hcover f2w eX5
  by_contra hnone
  have hsep : ∀ x ∈ S, x ∈ A → x ∈ B → False :=
    fun x hx ha hb => hnone ⟨x, hx, ha, hb⟩
  have f2x (p : X) : p ∈ interior A ∪ interior B := by
    obtain ⟨U, hU, hpU, hconn⟩ := hlocal p
    have kH : U ∩ S ⊆ A ∨ U ∩ S ⊆ B := by
      by_cases nZ : (U ∩ S ∩ A).Nonempty
      · left
        intro x hx
        rcases hcover hx.2 with ha | hb
        · exact ha
        · obtain ⟨y, hy, hya, hyb⟩ := isPreconnected_closed_iff.mp hconn A B hA hB
            (fun z hz => hcover hz.2) nZ ⟨x, hx, hb⟩
          exact (hsep y hy.2 hya hyb).elim
      · right
        intro x hx
        exact (hcover hx.2).resolve_left (fun ha => nZ ⟨x, hx, ha⟩)
    have hclosure : U ⊆ closure (U ∩ S) := by
      intro x hx
      apply _root_.mem_closure_iff.mpr
      intro W hW hxW
      obtain ⟨y, ⟨hyW, hyU⟩, hyS⟩ :=
        hS.inter_open_nonempty (W ∩ U) (hW.inter hU) ⟨x, hxW, hx⟩
      exact ⟨y, hyW, hyU, hyS⟩
    rcases kH with ha | hb
    · exact Or.inl (interior_maximal (hclosure.trans (closure_minimal ha hA)) hU hpU)
    · exact Or.inr (interior_maximal (hclosure.trans (closure_minimal hb hB)) hU hpU)
  have hinter : (interior A ∩ interior B).Nonempty := by
    apply nonempty_inter isOpen_interior isOpen_interior
    · exact eq_univ_of_forall f2x
    · obtain ⟨x, hxS, hxA⟩ := f2w
      exact ⟨x, (f2x x).resolve_right (fun hxB => hsep x hxS hxA (interior_subset hxB))⟩
    · obtain ⟨x, hxS, hxB⟩ := eX5
      exact ⟨x, (f2x x).resolve_left (fun hxA => hsep x hxS (interior_subset hxA) hxB)⟩
  obtain ⟨x, ⟨hxA, hxB⟩, hxS⟩ :=
    hS.inter_open_nonempty _ (isOpen_interior.inter isOpen_interior) hinter
  exact hsep x hxS (interior_subset hxA) (interior_subset hxB)
variable {n : ℕ} {M : Type*} [Qa M] [hM : Qi (E n) M]
include hM
theorem qnc {C : Set M} (hC : C.Countable) : Dense Cᶜ := by
  apply dense_iff_inter_open.mpr
  intro U hU ⟨p, hp⟩
  let c := chartAt (E n) p
  have hpc : p ∈ c.source := mem_chart_source _ p
  have hO : IsOpen (c.target ∩ c.symm ⁻¹' U) := c.symm.isOpen_inter_preimage hU
  have hpO : c p ∈ c.target ∩ c.symm ⁻¹' U := by
    exact ⟨c.map_source hpc, by simpa only [mem_preimage, c.left_inv hpc] using hp⟩
  obtain ⟨z, hzO, hzC⟩ := ((hC.image c).dense_compl (𝕜 := ℝ)).inter_open_nonempty
    _ hO ⟨c p, hpO⟩
  refine ⟨c.symm z, hzO.2, ?_⟩
  intro hz
  exact hzC ⟨c.symm z, hz, c.right_inv hzO.1⟩
theorem zt6 (p : M) {r : ℝ} (hr : 0 < r)
    (htarget : ball (chartAt (E n) p p) r ⊆ (chartAt (E n) p).target)
    {C : Set M} (hC : C.Countable) :
    IsPathConnected (((chartAt (E n) p).symm '' ball (chartAt (E n) p p) r) \ C) := by
  let c := chartAt (E n) p
  let B : Qd (E n) (E n) := OpenPartialHomeomorph.univBall (c p) r
  have bBJ : B.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have eyV : B.target = ball (c p) r := OpenPartialHomeomorph.univBall_target _ hr
  have a5y (z : E n) : B z ∈ ball (c p) r := by
    rw [← eyV]
    exact B.map_source (bBJ ▸ mem_univ z)
  let g : E n → M := c.symm ∘ B
  have hg : Qh g := c.continuousOn_symm.comp_continuous
    (OpenPartialHomeomorph.continuous_univBall _ _) (fun z => htarget (a5y z))
  have hginj : Function.Injective g := by
    intro z w h
    apply B.injOn (bBJ ▸ mem_univ z) (bBJ ▸ mem_univ w)
    exact c.symm.injOn (htarget (a5y z)) (htarget (a5y w)) h
  have hpre : (g ⁻¹' C).Countable := hC.preimage hginj
  have hrank : 1 < Module.rank ℝ (E n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n + 2 by omega)
  have hconn := (hpre.isPathConnected_compl_of_one_lt_rank hrank).image hg
  have himage : g '' (g ⁻¹' C)ᶜ = (c.symm '' ball (c p) r) \ C := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨B z, a5y z, rfl⟩, hz⟩
    · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
      obtain ⟨w, _, hw⟩ := B.surjOn (eyV.symm ▸ hz)
      refine ⟨w, ?_, ?_⟩
      · change c.symm (B w) ∉ C
        simpa only [hw] using hnot
      · simp only [g, Function.comp_apply, hw]
  rwa [himage] at hconn
theorem zt7 [Qp M]
    {C : Set M} (hC : C.Countable) : IsPreconnected Cᶜ := by
  apply g54 (qnc (n := n) hC)
  intro p
  let c := chartAt (E n) p
  obtain ⟨r, hr, htarget⟩ := Metric.mem_nhds_iff.mp
    (c.open_target.mem_nhds (c.map_source (mem_chart_source _ p)))
  refine ⟨c.symm '' ball (c p) r, c.isOpen_image_symm_of_subset_target isOpen_ball htarget,
    ⟨c p, mem_ball_self hr, c.left_inv (mem_chart_source _ p)⟩, ?_⟩
  exact (zt6 p hr htarget hC).isConnected.isPreconnected
theorem zt8 [ConnectedSpace M]
    {C : Set M} (hC : C.Countable) : IsConnected Cᶜ :=
  ⟨(qnc (n := n) hC).nonempty, zt7 (n := n) hC⟩
end Poincare.Topology.Manifold
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace OpenPartialHomeomorph
section mxU
variable {M N P : Type*} [Qa M] [Qa N] [Qa P]
theorem qBI
    (e₀ e₁ : Qd M P) (c₀ c₁ : Qd N P)
    (adx : EqOnSource (e₀.symm.trans e₁) (c₀.symm.trans c₁)) :
    EqOn (c₀.symm ∘ e₀) (c₁.symm ∘ e₁) (e₀.source ∩ e₁.source) := by
  intro x hx
  have he : e₀ x ∈ (e₀.symm.trans e₁).source := by
    rw [trans_source, symm_source]
    refine ⟨e₀.map_source hx.1, ?_⟩
    change e₀.symm (e₀ x) ∈ e₁.source
    rw [e₀.left_inv hx.1]
    exact hx.2
  have hc : e₀ x ∈ (c₀.symm.trans c₁).source := adx.source_eq ▸ he
  rw [trans_source, symm_source] at hc
  have h := adx.eqOn he
  change e₁ (e₀.symm (e₀ x)) = c₁ (c₀.symm (e₀ x)) at h
  rw [e₀.left_inv hx.1] at h
  change c₀.symm (e₀ x) = c₁.symm (e₁ x)
  rw [h, c₁.left_inv hc.2]
end mxU
section mxV
variable {𝕜 : Type*} [Qw 𝕜]
  {E F G : Type*}
  [Qb E] [Qc 𝕜 E]
  [Qb F] [Qc 𝕜 F]
  [Qb G] [Qc 𝕜 G]
  {H H' H'' : Type*} [Qa H] [Qa H'] [Qa H'']
  {I : Qg 𝕜 E H} {J : Qg 𝕜 F H'}
  {K : Qg 𝕜 G H''}
  {M N P : Type*} [Qa M] [Qi H M]
  [Qa N] [Qi H' N]
  [Qa P] [Qi H'' P] {n : ℕ∞ω}
theorem z03
    (e₀ e₁ : Qd M N)
    (hsource : e₀.source ∪ e₁.source = univ)
    (htarget : e₀.target ∪ e₁.target = univ)
    (he₀ : Qf I J n e₀ e₀.source)
    (he₁ : Qf I J n e₁ e₁.source)
    (hi₀ : Qf J I n e₀.symm e₀.target)
    (hi₁ : Qf J I n e₁.symm e₁.target)
    (yI : EqOn e₀ e₁ (e₀.source ∩ e₁.source))
    (yQ : EqOn e₀.symm e₁.symm (e₀.target ∩ e₁.target)) :
    ∃ d : Qm I J M N n,
      EqOn d e₀ e₀.source ∧ EqOn d e₁ e₁.source ∧
      EqOn d.symm e₀.symm e₀.target ∧ EqOn d.symm e₁.symm e₁.target := by
  classical
  let f : M → N := fun x => if x ∈ e₀.source then e₀ x else e₁ x
  let g : N → M := fun y => if y ∈ e₀.target then e₀.symm y else e₁.symm y
  have hf₀ : EqOn f e₀ e₀.source := fun x hx => if_pos hx
  have hf₁ : EqOn f e₁ e₁.source := by
    intro x hx
    by_cases hx₀ : x ∈ e₀.source
    · exact (if_pos hx₀).trans (yI ⟨hx₀, hx⟩)
    · exact if_neg hx₀
  have hg₀ : EqOn g e₀.symm e₀.target := fun y hy => if_pos hy
  have hg₁ : EqOn g e₁.symm e₁.target := by
    intro y hy
    by_cases hy₀ : y ∈ e₀.target
    · exact (if_pos hy₀).trans (yQ ⟨hy₀, hy⟩)
    · exact if_neg hy₀
  have hleft : Function.LeftInverse g f := by
    intro x
    have hx : x ∈ e₀.source ∪ e₁.source := hsource.symm ▸ mem_univ x
    rcases hx with hx | hx
    · rw [hf₀ hx, hg₀ (e₀.map_source hx), e₀.left_inv hx]
    · rw [hf₁ hx, hg₁ (e₁.map_source hx), e₁.left_inv hx]
  have hright : Function.RightInverse g f := by
    intro y
    have hy : y ∈ e₀.target ∪ e₁.target := htarget.symm ▸ mem_univ y
    rcases hy with hy | hy
    · rw [hg₀ hy, hf₀ (e₀.map_target hy), e₀.right_inv hy]
    · rw [hg₁ hy, hf₁ (e₁.map_target hy), e₁.right_inv hy]
  let d : Qm I J M N n :=
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := contMDiff_of_contMDiffOn_union_of_isOpen
        (he₀.congr hf₀) (he₁.congr hf₁) hsource e₀.open_source e₁.open_source
      contMDiff_invFun := contMDiff_of_contMDiffOn_union_of_isOpen
        (hi₀.congr hg₀) (hi₁.congr hg₁) htarget e₀.open_target e₁.open_target }
  exact ⟨d, hf₀, hf₁, hg₀, hg₁⟩
theorem z04
    (e₀ e₁ : Qd M P) (c₀ c₁ : Qd N P)
    (hsource : e₀.source ∪ e₁.source = univ)
    (hcover : c₀.source ∪ c₁.source = univ)
    (f4p : e₀.target = c₀.target) (dQB : e₁.target = c₁.target)
    (he₀ : Qf I K n e₀ e₀.source)
    (he₁ : Qf I K n e₁ e₁.source)
    (drr : Qf K I n e₀.symm e₀.target)
    (ckT : Qf K I n e₁.symm e₁.target)
    (hc₀ : Qf J K n c₀ c₀.source)
    (hc₁ : Qf J K n c₁ c₁.source)
    (cUH : Qf K J n c₀.symm c₀.target)
    (efv : Qf K J n c₁.symm c₁.target)
    (adx : EqOnSource (e₀.symm.trans e₁) (c₀.symm.trans c₁)) :
    ∃ d : Qm I J M N n,
      EqOn d (c₀.symm ∘ e₀) e₀.source ∧ EqOn d (c₁.symm ∘ e₁) e₁.source ∧
      EqOn d.symm (e₀.symm ∘ c₀) c₀.source ∧
      EqOn d.symm (e₁.symm ∘ c₁) c₁.source := by
  let g₀ := e₀.trans' c₀.symm f4p
  let g₁ := e₁.trans' c₁.symm dQB
  have hg₀ : Qf I J n g₀ g₀.source :=
    cUH.comp he₀ (fun x hx => f4p ▸ e₀.map_source hx)
  have hg₁ : Qf I J n g₁ g₁.source :=
    efv.comp he₁ (fun x hx => dQB ▸ e₁.map_source hx)
  have mxW : Qf J I n g₀.symm g₀.target :=
    drr.comp hc₀ (fun x hx => f4p.symm ▸ c₀.map_source hx)
  have f4q : Qf J I n g₁.symm g₁.target :=
    ckT.comp hc₁ (fun x hx => dQB.symm ▸ c₁.map_source hx)
  have ano : EqOnSource (c₀.symm.trans c₁) (e₀.symm.trans e₁) :=
    ⟨adx.source_eq.symm, fun x hx => (adx.eqOn (adx.source_eq.symm ▸ hx)).symm⟩
  exact z03 g₀ g₁ hsource hcover hg₀ hg₁ mxW f4q
    (qBI e₀ e₁ c₀ c₁ adx)
    (qBI c₀ c₁ e₀ e₁ ano)
end mxV
end OpenPartialHomeomorph
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter Classical
open scoped Manifold ContDiff Topology
namespace Poincare
variable {E H M : Type*} [Qb E] [Qc ℝ E]
  [Qa H] [Qa M] [Qi H M]
  {I : Qg ℝ E H}
theorem z0X
    (U V : Opens M) {K : Set M} (hK : IsClosed K)
    (hKU : K ⊆ U) (hKV : K ⊆ V)
    (e : Qd M M)
    (hUs : (U : Set M) \ K ⊆ e.source)
    (hVt : (V : Set M) \ K ⊆ e.target)
    (hsU : e.source ⊆ U) (htV : e.target ⊆ V)
    (he : Qf I I ∞ e e.source)
    (hei : Qf I I ∞ e.symm e.target)
    (kH : ∀ x ∈ e.source, e x ∈ K ↔ x ∈ K)
    (hfix : ∀ x ∈ frontier K, e =ᶠ[𝓝 x] id)
    (dsE : ∀ x ∈ frontier K, e.symm =ᶠ[𝓝 x] id) :
    ∃ D : Qm I I U V ∞,
      (∀ x : U, (D x : M) = if (x : M) ∈ K then (x : M) else e x) ∧
      (∀ y : V, (D.symm y : M) = if (y : M) ∈ K then (y : M) else e.symm y) ∧
      ∀ x : U, (x : M) ∈ K → (D x : M) = x := by
  classical
  let f : M → M := fun x => if x ∈ K then x else e x
  let g : M → M := fun y => if y ∈ K then y else e.symm y
  have mxS (y : M) (hy : y ∈ e.target) : e.symm y ∈ K ↔ y ∈ K := by
    simpa only [e.right_inv hy] using (kH (e.symm y) (e.map_target hy)).symm
  have hfmem {x : M} (hx : x ∈ U) : f x ∈ (V : Set M) := by
    by_cases hxK : x ∈ K
    · simpa only [f, if_pos hxK] using hKV hxK
    · simpa only [f, if_neg hxK] using htV (e.map_source (hUs ⟨hx, hxK⟩))
  have hgmem {y : M} (hy : y ∈ V) : g y ∈ (U : Set M) := by
    by_cases hyK : y ∈ K
    · simpa only [g, if_pos hyK] using hKU hyK
    · simpa only [g, if_neg hyK] using hsU (e.map_target (hVt ⟨hy, hyK⟩))
  have hleft {x : M} (hx : x ∈ U) : g (f x) = x := by
    by_cases hxK : x ∈ K
    · simp only [f, g, if_pos hxK]
    · have hxs := hUs ⟨hx, hxK⟩
      have heK : e x ∉ K := fun h => hxK ((kH x hxs).mp h)
      simp only [f, g, if_neg hxK, if_neg heK, e.left_inv hxs]
  have hright {y : M} (hy : y ∈ V) : f (g y) = y := by
    by_cases hyK : y ∈ K
    · simp only [f, g, if_pos hyK]
    · have hyt := hVt ⟨hy, hyK⟩
      have hiK : e.symm y ∉ K := fun h => hyK ((mxS y hyt).mp h)
      simp only [f, g, if_neg hyK, if_neg hiK, e.right_inv hyt]
  have hsmooth (A : Opens M) (j : M → M) {O : Set M}
      (hO : IsOpen O) (hAO : (A : Set M) \ K ⊆ O)
      (hj : Qf I I ∞ j O)
      (z0Y : ∀ x ∈ frontier K, j =ᶠ[𝓝 x] id) :
      Qk I I ∞ (fun x : A => if (x : M) ∈ K then (x : M) else j x) := by
    intro x
    by_cases hxK : (x : M) ∈ K
    · apply contMDiff_subtype_val.contMDiffAt.congr_of_eventuallyEq
      by_cases hxi : (x : M) ∈ interior K
      · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hxi)] with y hy
        exact if_pos (interior_subset hy)
      · have hxf : (x : M) ∈ frontier K := hK.frontier_eq.symm ▸ ⟨hxK, hxi⟩
        filter_upwards [continuous_subtype_val.continuousAt.eventually (z0Y x hxf)] with y hy
        by_cases hyK : (y : M) ∈ K
        · exact if_pos hyK
        · exact (if_neg hyK).trans hy
    · have hjx := hj.contMDiffAt (hO.mem_nhds (hAO ⟨x.property, hxK⟩))
      apply (hjx.comp x contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds hxK)] with y hy
      exact if_neg hy
  let F : U → V := fun x => ⟨f x, hfmem x.property⟩
  let G : V → U := fun y => ⟨g y, hgmem y.property⟩
  have hF : Qk I I ∞ F := by
    apply (ContMDiff.subtypeVal_comp_iff V F).mp
    exact hsmooth U e e.open_source hUs he hfix
  have hG : Qk I I ∞ G := by
    apply (ContMDiff.subtypeVal_comp_iff U G).mp
    exact hsmooth V e.symm e.open_target hVt hei dsE
  let D : Qm I I U V ∞ :=
    ⟨⟨F, G, fun x => Subtype.ext (hleft x.property),
      fun y => Subtype.ext (hright y.property)⟩, hF, hG⟩
  exact ⟨D, fun _ => rfl, fun _ => rfl, fun _ hx => if_pos hx⟩
end Poincare
end
end
section
open Set
open scoped Manifold ContDiff
namespace Diffeomorph
variable {E H M : Type*} [Qb E] [Qc Real E]
  [Qa H] [Qa M] [Qi H M]
  {I : Qg Real E H}
theorem z00 (D : Qm I I M M ∞) {U : Set M}
    (hfix : ∀ x, x ∉ U → D x = x) : MapsTo D U U := by
  intro x hx
  by_contra hDx
  have heq : D x = x := D.injective (hfix (D x) hDx)
  exact hDx (heq.symm ▸ hx)
theorem z02 (D F : Qm I I M M ∞)
    {U V : Set M} (hUV : Disjoint U V)
    (hD : ∀ x, x ∉ U → D x = x) (hF : ∀ x, x ∉ V → F x = x) :
    EqOn (D.trans F) D U ∧ EqOn (D.trans F) F V := by
  constructor
  · intro x hx
    change F (D x) = D x
    apply hF
    exact fun hin => disjoint_left.mp hUV (D.z00 hD hx) hin
  · intro x hx
    change F (D x) = F x
    rw [hD x (fun hin => disjoint_left.mp hUV hin hx)]
theorem zMk {A : Type*} (D F : Qm I I M M ∞)
    (h : M → A) (hD : ∀ x, h (D x) = h x) (hF : ∀ x, h (F x) = h x)
    (x : M) : h ((D.trans F) x) = h x :=
  (hF (D x)).trans (hD x)
theorem zMj
    (D : Fin 2 → Qm I I M M ∞) (K U : Fin 2 → Set M)
    (hK : ∀ i, Qo (K i)) (hKU : ∀ i, K i ⊆ U i)
    (hU : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hfix : ∀ i x, x ∉ K i → D i x = x) :
    Qo (K 0 ∪ K 1) ∧ K 0 ∪ K 1 ⊆ U 0 ∪ U 1 ∧
      (∀ x, x ∉ K 0 ∪ K 1 → ((D 0).trans (D 1)) x = x) ∧
      ∀ i, EqOn ((D 0).trans (D 1)) (D i) (U i) := by
  have eYo (i : Fin 2) (x : M) (hx : x ∉ U i) : D i x = x :=
    hfix i x (fun hin => hx (hKU i hin))
  have hagree := (D 0).z02 (D 1)
    (hU (by decide : (0 : Fin 2) ≠ 1)) (eYo 0) (eYo 1)
  refine ⟨(hK 0).union (hK 1), union_subset_union (hKU 0) (hKU 1), ?_, ?_⟩
  · intro x hx
    change D 1 (D 0 x) = x
    rw [hfix 0 x (fun hin => hx (Or.inl hin)),
      hfix 1 x (fun hin => hx (Or.inr hin))]
  · intro i
    fin_cases i
    · exact hagree.1
    · exact hagree.2
end Diffeomorph
end
section
open Set
namespace Poincare.Topology
theorem z07
    {X : Type*} [Qa X] [T2Space X]
    {o : X} {K A B : Set X} (hK : Qo K)
    (hinner : (interior K).Nonempty) (fq : o ∉ frontier K)
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hcover : A ∪ B = {o}ᶜ \ frontier K)
    (alQ : ∀ L : Set X, Qo L → L ⊆ {o}ᶜ →
      ¬ A ⊆ L ∧ ¬ B ⊆ L) : o ∈ interior K := by
  have hsplit : interior K ∪ Kᶜ = (frontier K)ᶜ := by
    rw [compl_frontier_eq_union_interior, hK.isClosed.isOpen_compl.interior_eq]
  have hdis : Disjoint (interior K) Kᶜ :=
    disjoint_left.mpr fun _ hx hx' => hx' (interior_subset hx)
  have kH {V : Set X} (hc : IsPreconnected V) (hV : V ⊆ A ∪ B)
      (nZ : (V ∩ interior K).Nonempty) : V ⊆ K := by
    apply Subset.trans _ interior_subset
    apply hc.subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl hdis
    · rw [hsplit]
      intro x hx
      exact (hcover ▸ hV hx).2
    · exact nZ
  have ho : o ∈ K := by
    by_contra ho
    have gzo : K ⊆ {o}ᶜ := by
      intro x hx hxo
      exact ho ((mem_singleton_iff.mp hxo) ▸ hx)
    obtain ⟨x, hx⟩ := hinner
    have bci : x ∈ A ∪ B := by
      rw [hcover]
      refine ⟨gzo (interior_subset hx), ?_⟩
      exact fun h => h.2 hx
    rcases bci with hxA | hxB
    · exact (alQ K hK gzo).1
        (kH hA subset_union_left ⟨x, hxA, hx⟩)
    · exact (alQ K hK gzo).2
        (kH hB subset_union_right ⟨x, hxB, hx⟩)
  by_contra hi
  exact fq ⟨subset_closure ho, hi⟩
end Poincare.Topology
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
def a4O : Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
def bBi :
    Qm CylModel (𝓡 3) (S2 × ℝ) a4O ∞ := by
  letI : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  let f : S2 × ℝ → a4O := fun p =>
    ⟨Real.exp p.2 • (p.1 : E3),
      smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere p.1)⟩
  let g : a4O → S2 × ℝ := fun x =>
    (⟨‖(x : E3)‖⁻¹ • (x : E3), by
      have hx : (x : E3) ≠ 0 := x.property
      simp [norm_smul, norm_ne_zero_iff.mpr hx]⟩,
      Real.log ‖(x : E3)‖)
  have hnorm (q : S2) : ‖(q : E3)‖ = 1 := by
    simp
  have hleft : Function.LeftInverse g f := by
    rintro ⟨q, t⟩
    apply Prod.ext
    · apply Subtype.ext
      simp [g, f, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
        hnorm, smul_smul, Real.exp_ne_zero]
    · simp [g, f, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), hnorm]
  have hright : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    have hx : (x : E3) ≠ 0 := x.property
    simp [f, g, Real.exp_log (norm_pos_iff.mpr hx), smul_smul,
      norm_ne_zero_iff.mpr hx]
  have hf : Qk CylModel (𝓡 3) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff a4O f).mp
    exact (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)
  have hg : Qk (𝓡 3) CylModel ∞ g := by
    have hv : Qk (𝓡 3) (𝓡 3) ∞ (fun x : a4O => (x : E3)) :=
      contMDiff_subtype_val
    have hn : Qk (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x : a4O => ‖(x : E3)‖) := by
      intro x
      exact ((contDiffAt_norm ℝ (show (x : E3) ≠ 0 from x.property)).contMDiffAt).comp
        x hv.contMDiffAt
    apply ContMDiff.prodMk
    · apply ContMDiff.codRestrict_sphere
      exact (hn.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul hv
    · intro x
      exact (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr x.property)).contMDiffAt.comp
        x hn.contMDiffAt
  exact ⟨⟨f, g, hleft, hright⟩, hf, hg⟩
@[simp] theorem j85 (p : S2 × ℝ) :
    (bBi p : E3) = Real.exp p.2 • (p.1 : E3) := rfl
@[simp] theorem iJU (q : S2) :
    (bBi (q, 0) : E3) = q := by
  simp
end Poincare
end
end
section
set_option autoImplicit true
open Set TopologicalSpace Topology
open scoped ContDiff Manifold
namespace Poincare
variable {E E' H H' X Y : Type*}
  [Qb E] [Qc ℝ E]
  [Qb E'] [Qc ℝ E']
  [Qa H] [Qa H']
  {I : Qg ℝ E H} {I' : Qg ℝ E' H'}
  [Qa X] [Qi H X]
  [Qa Y] [Qi H' Y]
theorem z0Z
    (U : ℕ → Opens X) (V : ℕ → Opens Y)
    (e : ∀ n, Qm I I' (U n) (V n) ∞)
    (hmono : Monotone U) (hcover : ∀ x, ∃ n, x ∈ U n)
    (hagree : ∀ (n m : ℕ) (x : U n) (y : U m),
      (x : X) = y → (e n x : Y) = e m y) :
    ∃ F : Qm I I' X ↥(⨆ n, V n) ∞,
      (∀ (n : ℕ) (x : U n), (F x : Y) = e n x) ∧
      (∀ (n : ℕ) (y : V n),
        F.symm ⟨y, Opens.mem_iSup.mpr ⟨n, y.property⟩⟩ = (e n).symm y) ∧
      range (fun x => (F x : Y)) = ⋃ n, (V n : Set Y) := by
  classical
  let W : Opens Y := ⨆ n, V n
  let f : X → Y := fun x => e (hcover x).choose ⟨x, (hcover x).choose_spec⟩
  have hf (n : ℕ) (x : U n) : f x = e n x := hagree _ n _ x rfl
  have hsmooth : Qk I I' ∞ f := by
    intro x
    obtain ⟨n, hn⟩ := hcover x
    apply (contMDiffAt_subtype_iff (x := (⟨x, hn⟩ : U n))).mp
    have heq : (fun z : U n => f z) = (fun z => (e n z : Y)) := funext (hf n)
    rw [heq]
    exact (contMDiff_subtype_val.comp (e n).contMDiff).contMDiffAt
  have hinj : Function.Injective f := by
    intro x y h
    obtain ⟨n, hn⟩ := hcover x
    obtain ⟨m, hm⟩ := hcover y
    let x' : U (max n m) := ⟨x, hmono (le_max_left n m) hn⟩
    let y' : U (max n m) := ⟨y, hmono (le_max_right n m) hm⟩
    have heq : e (max n m) x' = e (max n m) y' := by
      apply Subtype.ext
      simpa only [← hf] using h
    exact congrArg Subtype.val ((e (max n m)).injective heq)
  have hrange : range f = (W : Set Y) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := hcover x
      apply Opens.mem_iSup.mpr
      refine ⟨n, ?_⟩
      rw [hf n ⟨x, hn⟩]
      exact (e n ⟨x, hn⟩).property
    · intro hy
      obtain ⟨n, hn⟩ := Opens.mem_iSup.mp hy
      refine ⟨(e n).symm ⟨y, hn⟩, ?_⟩
      rw [hf]
      exact congrArg Subtype.val ((e n).apply_symm_apply ⟨y, hn⟩)
  let g : W → X := fun y =>
    let h := Opens.mem_iSup.mp y.property
    (e h.choose).symm ⟨y, h.choose_spec⟩
  have hfg (y : W) : f (g y) = y := by
    dsimp [g]
    rw [hf]
    exact congrArg Subtype.val ((e _).apply_symm_apply _)
  have hg (n : ℕ) (y : V n) :
      g ⟨y, Opens.mem_iSup.mpr ⟨n, y.property⟩⟩ = (e n).symm y := by
    apply hinj
    rw [hfg, hf]
    exact (congrArg Subtype.val ((e n).apply_symm_apply y)).symm
  have bR6 : Qk I' I ∞ g := by
    intro y
    obtain ⟨n, hn⟩ := Opens.mem_iSup.mp y.property
    let P : Opens W :=
      ⟨{z | (z : Y) ∈ V n}, (V n).isOpen.preimage continuous_subtype_val⟩
    let y' : P := ⟨y, hn⟩
    apply (contMDiffAt_subtype_iff (x := y')).mp
    let mxT : P → V n := fun z => ⟨z.1.1, z.property⟩
    have hlocal : Qk I' I' ∞ mxT := by
      rw [← ContMDiff.subtypeVal_comp_iff (V n)]
      change Qk I' I' ∞ (fun z : P => (z.1.1 : Y))
      exact (contMDiff_subtype_val (U := W)).comp
        (contMDiff_subtype_val (U := P))
    have heq : (fun z : P => g z) =
        (fun z => ((e n).symm (mxT z) : X)) := by
      funext z
      exact hg n (mxT z)
    rw [heq]
    exact (contMDiff_subtype_val.comp ((e n).symm.contMDiff.comp hlocal)).contMDiffAt
  let F : Qm I I' X W ∞ :=
    { toFun := fun x => ⟨f x, hrange.subset (mem_range_self x)⟩
      invFun := g
      left_inv := fun _ => hinj (hfg _)
      right_inv := fun y => Subtype.ext (hfg y)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff W _).mp hsmooth
      contMDiff_invFun := bR6 }
  exact ⟨F, hf, hg, hrange.trans (Opens.coe_iSup V)⟩
end Poincare
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Manifold.dsF
theorem z1v (a M : ℝ) (hM : 0 ≤ M) :
    ∃ (η : ℝ → ℝ) (b : ℝ), a < b ∧ Jd ℝ ∞ η ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, x ≤ a → η x = 0) ∧ (∀ x, b ≤ x → η x = 1) ∧
      ∀ x, |deriv η x| * M < 1 / 2 := by
  have hθ : Jd ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hθd : Jd ℝ ∞ (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp hθ).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθd.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  let N : ℝ := max C 0
  have hN : 0 ≤ N := le_max_right _ _
  have hbound (x : ℝ) : |deriv Real.smoothTransition x| ≤ N := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hcx : |deriv Real.smoothTransition x| ≤ C := by
        simpa only [Real.norm_eq_abs] using hC x hx
      exact hcx.trans (le_max_left _ _)
    · have hzero : deriv Real.smoothTransition x = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with hx | hx
        · have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [eventually_lt_nhds hx] with y hy
            exact Real.smoothTransition.zero_of_nonpos hy.le
          exact heq.deriv_eq.trans (deriv_const x 0)
        · have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [eventually_gt_nhds hx] with y hy
            exact Real.smoothTransition.one_of_one_le hy.le
          exact heq.deriv_eq.trans (deriv_const x 1)
      simpa only [hzero, abs_zero] using hN
  let w : ℝ := 2 * (M + 1) * (N + 1)
  have hw : 0 < w := by dsimp only [w]; positivity
  let η : ℝ → ℝ := fun x => Real.smoothTransition ((x - a) / w)
  have hη : Jd ℝ ∞ η := hθ.comp ((contDiff_id.sub contDiff_const).div_const w)
  have fhZ (x : ℝ) :
      deriv η x = deriv Real.smoothTransition ((x - a) / w) / w := by
    have hd := ((hθ.differentiable (by simp)) ((x - a) / w)).hasDerivAt.comp x
      (((hasDerivAt_id x).sub_const a).div_const w)
    simpa only [η, Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using hd.deriv
  refine ⟨η, a + w, by linarith, hη,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) hw.le)
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hw).mpr (by linarith)
  · intro x
    rw [fhZ, abs_div, abs_of_pos hw]
    calc
      |deriv Real.smoothTransition ((x - a) / w)| / w * M ≤ N / w * M :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hbound _) hw.le) hM
      _ < 1 / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hw]
        dsimp only [w]
        nlinarith
end Poincare.Manifold.dsF
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology
open Classical
namespace Poincare
variable {E H M : Type*} [Qb E] [Qc ℝ E]
  [Qa H] [Qa M] [Qi H M] [T2Space M]
  {I : Qg ℝ E H}
theorem z2W
    (U V O : Opens M) (e : Qd M M)
    (hes : e.source = (U : Set M) ∩ O) (het : e.target = (V : Set M) ∩ O)
    (he : Qf I I ∞ e e.source)
    (hei : Qf I I ∞ e.symm e.target)
    {K : Set M} (hK : Qo K) (hKO : K ⊆ O)
    (hout : ∀ x : M, x ∉ O → (x ∈ U ↔ x ∈ V))
    (hfix : ∀ x ∈ e.source, x ∉ K → e x = x)
    (dsE : ∀ x ∈ e.target, x ∉ K → e.symm x = x) :
    ∃ D : Qm I I U V ∞,
      (∀ x : U, (D x : M) = if (x : M) ∈ O then e x else x) ∧
      (∀ y : V, (D.symm y : M) = if (y : M) ∈ O then e.symm y else y) ∧
      ∀ x : U, (x : M) ∉ K → (D x : M) = x := by
  classical
  let f : M → M := fun x => if x ∈ O then e x else x
  let g : M → M := fun x => if x ∈ O then e.symm x else x
  have hfmem {x : M} (hx : x ∈ U) : f x ∈ V := by
    by_cases xQ : x ∈ O
    · have hx' : x ∈ e.source := hes.symm ▸ (show x ∈ (U : Set M) ∩ O from ⟨hx, xQ⟩)
      rw [show f x = e x from if_pos xQ]
      exact (het.subset (e.map_source hx')).1
    · simpa only [f, if_neg xQ] using (hout x xQ).mp hx
  have hgmem {y : M} (hy : y ∈ V) : g y ∈ U := by
    by_cases hyO : y ∈ O
    · have hy' : y ∈ e.target := het.symm ▸ (show y ∈ (V : Set M) ∩ O from ⟨hy, hyO⟩)
      rw [show g y = e.symm y from if_pos hyO]
      exact (hes.subset (e.map_target hy')).1
    · simpa only [g, if_neg hyO] using (hout y hyO).mpr hy
  have hfs {x : M} (hx : x ∈ U) (xQ : x ∈ O) : f x = e x := if_pos xQ
  have hgs {x : M} (hx : x ∈ V) (xQ : x ∈ O) : g x = e.symm x := if_pos xQ
  have byU {x : M} (hx : x ∈ U) (hxK : x ∉ K) : f x = x := by
    by_cases xQ : x ∈ O
    · exact (if_pos xQ).trans (hfix x (hes.symm ▸ ⟨hx, xQ⟩) hxK)
    · exact if_neg xQ
  have a5W {x : M} (hx : x ∈ V) (hxK : x ∉ K) : g x = x := by
    by_cases xQ : x ∈ O
    · exact (if_pos xQ).trans (dsE x (het.symm ▸ ⟨hx, xQ⟩) hxK)
    · exact if_neg xQ
  have hleft {x : M} (hx : x ∈ U) : g (f x) = x := by
    by_cases xQ : x ∈ O
    · have hxs := hes.symm ▸ (show x ∈ (U : Set M) ∩ O from ⟨hx, xQ⟩)
      have eAR := het ▸ e.map_source hxs
      rw [hfs hx xQ, hgs eAR.1 eAR.2, e.left_inv hxs]
    · simp only [f, g, if_neg xQ]
  have hright {y : M} (hy : y ∈ V) : f (g y) = y := by
    by_cases hyO : y ∈ O
    · have hyt := het.symm ▸ (show y ∈ (V : Set M) ∩ O from ⟨hy, hyO⟩)
      have hes' := hes ▸ e.map_target hyt
      rw [hgs hy hyO, hfs hes'.1 hes'.2, e.right_inv hyt]
    · simp only [f, g, if_neg hyO]
  let F : U → V := fun x => ⟨f x, hfmem x.property⟩
  let G : V → U := fun y => ⟨g y, hgmem y.property⟩
  have hsmooth
      (A : Opens M) (j k : M → M) (hj : Qf I I ∞ j ((A : Set M) ∩ O))
      (hkO : ∀ x ∈ A, x ∈ O → k x = j x)
      (hkK : ∀ x ∈ A, x ∉ K → k x = x) :
      Qk I I ∞ (fun x : A => k x) := by
    intro x
    by_cases xQ : (x : M) ∈ O
    · have hjx : Ql I I ∞ j (x : M) :=
        hj.contMDiffAt ((A.isOpen.inter O.isOpen).mem_nhds ⟨x.property, xQ⟩)
      have hlocal : (fun y : A => k y) =ᶠ[𝓝 x] (fun y : A => j y) := by
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (O.isOpen.mem_nhds xQ)] with y hy
        exact hkO y y.property hy
      exact (hjx.comp x contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq hlocal
    · have hxK : (x : M) ∉ K := fun h => xQ (hKO h)
      have hlocal : (fun y : A => k y) =ᶠ[𝓝 x] (fun y : A => (y : M)) := by
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (hK.isClosed.isOpen_compl.mem_nhds hxK)] with y hy
        exact hkK y y.property hy
      exact contMDiff_subtype_val.contMDiffAt.congr_of_eventuallyEq hlocal
  have hF : Qk I I ∞ F := by
    apply (ContMDiff.subtypeVal_comp_iff V F).mp
    exact hsmooth U e f (hes ▸ he) (fun _ hx xQ => hfs hx xQ)
      (fun _ hx hxK => byU hx hxK)
  have hG : Qk I I ∞ G := by
    apply (ContMDiff.subtypeVal_comp_iff U G).mp
    exact hsmooth V e.symm g (het ▸ hei) (fun _ hy hyO => hgs hy hyO)
      (fun _ hy hyK => a5W hy hyK)
  let D : Qm I I U V ∞ :=
    ⟨⟨F, G, fun x => Subtype.ext (hleft x.property),
      fun y => Subtype.ext (hright y.property)⟩, hF, hG⟩
  exact ⟨D, fun _ => rfl, fun _ => rfl, fun x hx => byU x.property hx⟩
end Poincare
end
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace Diffeomorph
variable {𝕜 : Type*} [Qw 𝕜]
  {E : Type*} [Qb E] [Qc 𝕜 E]
  {H : Type*} [Qa H] {I : Qg 𝕜 E H}
  {M : Type*} [Qa M] [Qi H M]
  {E' : Type*} [Qb E'] [Qc 𝕜 E']
  {H' : Type*} [Qa H'] {I' : Qg 𝕜 E' H'}
  {M' : Type*} [Qa M'] [Qi H' M']
def f24 (D : Qm I I' M M' ∞) (U : Opens M) (V : Opens M')
    (hmem : ∀ x : M, D x ∈ V ↔ x ∈ U) : Qm I I' U V ∞ where
  toFun x := ⟨D x, (hmem x).mpr x.property⟩
  invFun y := ⟨D.symm y, (hmem (D.symm y)).mp (by simp)⟩
  left_inv x := Subtype.ext (D.symm_apply_apply x)
  right_inv y := Subtype.ext (D.apply_symm_apply y)
  contMDiff_toFun := by
    rw [← ContMDiff.subtypeVal_comp_iff V]
    exact D.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [← ContMDiff.subtypeVal_comp_iff U]
    exact D.symm.contMDiff.comp contMDiff_subtype_val
@[simp] theorem afwb (D : Diffeomorph I I' M M' ∞)
    (U : Opens M) (V : Opens M') (hmem : ∀ x : M, D x ∈ V ↔ x ∈ U) (x : U) :
    (D.f24 U V hmem x : M') = D x := rfl
@[simp] theorem afwc (D : Diffeomorph I I' M M' ∞)
    (U : Opens M) (V : Opens M') (hmem : ∀ x : M, D x ∈ V ↔ x ∈ U) (y : V) :
    ((D.f24 U V hmem).symm y : M) = D.symm y := rfl
theorem jKn (D : Qm I I M M ∞) {S U : Set M}
    (hSU : S ⊆ U) (nT : ∀ x ∉ S, D x = x) (x : M) : D x ∈ U ↔ x ∈ U := by
  by_cases hx : x ∈ U
  · refine ⟨fun _ => hx, fun _ => ?_⟩
    by_contra hDx
    have hDD : D (D x) = D x := nT _ (fun hS => hDx (hSU hS))
    have heq : D x = x := D.injective hDD
    exact hDx (heq.symm ▸ hx)
  · rw [nT x (fun hS => hx (hSU hS))]
def izi (D : Qm I I M M ∞) (U : Opens M)
    {S : Set M} (hSU : S ⊆ U) (nT : ∀ x ∉ S, D x = x) :
    Qm I I U U ∞ :=
  D.f24 U U (D.jKn hSU nT)
@[simp] theorem afwd (D : Diffeomorph I I M M ∞)
    (U : Opens M) {S : Set M} (hSU : S ⊆ U) (nT : ∀ x ∉ S, D x = x) (x : U) :
    (D.izi U hSU nT x : M) = D x := rfl
end Diffeomorph
end
section
noncomputable section
open InnerProductSpace
namespace Poincare.Manifold.dfz
private theorem z3M {n : ℕ}
    {E : Type*} [Qb E] [Qy ℝ E]
    (f : Fin n → E) (hf : LinearIndependent ℝ f) (i : Fin n) :
    0 < inner ℝ (gramSchmidtNormed ℝ f i) (f i) := by
  have hn : 0 < ‖gramSchmidt ℝ f i‖ :=
    norm_pos_iff.mpr (gramSchmidt_ne_zero i hf)
  have hinner : inner ℝ (gramSchmidt ℝ f i) (f i) = ‖gramSchmidt ℝ f i‖ ^ 2 := by
    calc
      inner ℝ (gramSchmidt ℝ f i) (f i) =
          inner ℝ (gramSchmidt ℝ f i)
            (gramSchmidt ℝ f i + ∑ j ∈ Finset.Iio i,
              (inner ℝ (gramSchmidt ℝ f j) (f i) / ‖gramSchmidt ℝ f j‖ ^ 2) •
                gramSchmidt ℝ f j) :=
        congrArg (inner ℝ (gramSchmidt ℝ f i)) (gramSchmidt_def'' ℝ f i)
      _ = ‖gramSchmidt ℝ f i‖ ^ 2 := by
        rw [inner_add_right, inner_sum]
        have hz : ∑ j ∈ Finset.Iio i,
            inner ℝ (gramSchmidt ℝ f i)
              ((inner ℝ (gramSchmidt ℝ f j) (f i) / ‖gramSchmidt ℝ f j‖ ^ 2) •
                gramSchmidt ℝ f j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp only [inner_smul_right,
            gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hj).ne', mul_zero]
        rw [hz, add_zero, real_inner_self_eq_norm_sq]
  rw [gramSchmidtNormed, real_inner_smul_left, hinner]
  exact mul_pos (inv_pos.mpr hn) (sq_pos_of_pos hn)
theorem z3E {n : ℕ}
    (L : Qe ℝ (Fin n) ≃L[ℝ] Qe ℝ (Fin n)) :
    ∃ Q : Qe ℝ (Fin n) ≃ₗᵢ[ℝ] Qe ℝ (Fin n),
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Function.Bijective
          ((1 - t) • L.toContinuousLinearMap +
            t • Q.toContinuousLinearEquiv.toContinuousLinearMap) := by
  classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let f : Fin n → Qe ℝ (Fin n) := fun i => L (b i)
  have hf : LinearIndependent ℝ f := (b.toBasis.map L.toLinearEquiv).linearIndependent
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let c := gramSchmidtOrthonormalBasis hdim f
  let Q := b.equiv c (Equiv.refl (Fin n))
  have hQ (i : Fin n) : Q (b i) = c i := by simp [Q]
  have hc (i : Fin n) : 0 < inner ℝ (c i) (f i) := by
    have hn : gramSchmidtNormed ℝ f i ≠ 0 := by
      intro hz
      have := gramSchmidtNormed_unit_length i hf
      rw [hz, norm_zero] at this
      exact zero_ne_one this
    rw [show c i = gramSchmidtNormed ℝ f i from
      gramSchmidtOrthonormalBasis_apply hdim hn]
    exact z3M f hf i
  refine ⟨Q, fun t ht => ?_⟩
  let A := (1 - t) • L.toContinuousLinearMap +
    t • Q.toContinuousLinearEquiv.toContinuousLinearMap
  let M := LinearMap.toMatrix b.toBasis c.toBasis A.toLinearMap
  have hM (i j : Fin n) : M i j =
      (1 - t) * inner ℝ (c i) (f j) + t * inner ℝ (c i) (c j) := by
    simp [M, A, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, hQ, f, orthonormal_iff_ite.mp c.orthonormal]
  have htri : M.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have hz : inner ℝ (c i) (f j) = 0 :=
      gramSchmidtOrthonormalBasis_inv_triangular hdim f hji
    rw [hM, hz, c.orthonormal.2 hji.ne', mul_zero, mul_zero, add_zero]
  have hdiag (i : Fin n) : 0 < M i i := by
    rw [hM, real_inner_self_eq_norm_sq, c.orthonormal.1 i, one_pow, mul_one]
    have hnonneg : 0 ≤ (1 - t) * inner ℝ (c i) (f i) :=
      mul_nonneg (sub_nonneg.mpr ht.2) (hc i).le
    rcases ht.1.eq_or_lt with hzero | hpos
    · rw [← hzero]
      simpa using hc i
    · exact add_pos_of_nonneg_of_pos hnonneg hpos
  have hdet : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hdiag i).ne'
  exact (LinearEquiv.ofIsUnitDet hdet).bijective
end Poincare.Manifold.dfz
end
end
section
open Set Metric
open scoped Topology
namespace OpenPartialHomeomorph
theorem ac6k
    {X E : Type*} [Qa X] [Qb E]
    (e : Qd X (E × ℝ)) (h0 : (0 : E × ℝ) ∈ e.target) :
    ∃ r : ℝ, 0 < r ∧ closedBall (0 : E) r ×ˢ Icc (-r) r ⊆ e.target := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds h0)
  refine ⟨r, hr, ?_⟩
  rwa [← Real.closedBall_zero_eq_Icc, closedBall_prod_same]
end OpenPartialHomeomorph
end
section
open Set Topology
open scoped Manifold ContDiff
noncomputable section
namespace Manifold.IsImmersionAtOfComplement
variable {𝕜 : Type*} [Qw 𝕜]
  {E E' F : Type*} [Qb E] [Qc 𝕜 E]
  [Qb E'] [Qc 𝕜 E']
  [Qb F] [Qc 𝕜 F]
  {M N : Type*} [Qa M] [Qi E M]
  [Qa N] [Qi E' N]
  {n : ℕ∞ω} {f : M → N} {x : M}
theorem kwf
    (h : IsImmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E') n f x)
    {z : M} (hz : z ∈ h.domChart.source) :
    h.codChart (f z) = h.equiv (h.domChart z, 0) := by
  have ht : h.domChart z ∈ (h.domChart.extend 𝓘(𝕜, E)).target := by
    simpa [OpenPartialHomeomorph.extend_target] using h.domChart.map_source hz
  have he := h.writtenInCharts ht
  simpa [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    h.domChart.left_inv hz] using he
theorem rOD
    (h : IsImmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E') n f x)
    (hf : IsEmbedding f) :
    ∃ V : Set N, IsOpen V ∧ f x ∈ V ∧ V ⊆ h.codChart.source ∧
      ∀ y ∈ V, y ∈ range f ↔ (h.equiv.symm (h.codChart y)).2 = 0 := by
  obtain ⟨W, hW, hpre⟩ := hf.isInducing.isOpen_iff.mp h.domChart.open_source
  let q : N → E := fun y => (h.equiv.symm (h.codChart y)).1
  have hq : Qj q h.codChart.source :=
    (h.equiv.symm.continuous.comp_continuousOn h.codChart.continuousOn).fst
  let V := W ∩ (h.codChart.source ∩ q ⁻¹' h.domChart.target)
  have hV : IsOpen V :=
    hW.inter (hq.isOpen_inter_preimage h.codChart.open_source h.domChart.open_target)
  have hxW : f x ∈ W := by
    change x ∈ f ⁻¹' W
    rw [hpre]
    exact h.mem_domChart_source
  have hqx : q (f x) = h.domChart x := by
    dsimp [q]
    rw [h.kwf h.mem_domChart_source, h.equiv.symm_apply_apply]
  refine ⟨V, hV, ⟨hxW, h.mem_codChart_source, ?_⟩, fun _ hy => hy.2.1, ?_⟩
  · change q (f x) ∈ h.domChart.target
    rw [hqx]
    exact h.domChart.map_source h.mem_domChart_source
  · intro y hy
    constructor
    · rintro ⟨z, rfl⟩
      have hz : z ∈ h.domChart.source := by
        rw [← hpre]
        exact hy.1
      rw [h.kwf hz, h.equiv.symm_apply_apply]
    · intro hyzero
      have hyt : q y ∈ h.domChart.target := hy.2.2
      have hz : h.domChart.symm (q y) ∈ h.domChart.source :=
        h.domChart.map_target hyt
      refine ⟨h.domChart.symm (q y), ?_⟩
      apply h.codChart.injOn (h.source_subset_preimage_source hz) hy.2.1
      rw [h.kwf hz, h.domChart.right_inv hyt]
      have heq : (q y, (0 : F)) = h.equiv.symm (h.codChart y) := by
        apply Prod.ext
        · rfl
        · exact hyzero.symm
      rw [heq, h.equiv.apply_symm_apply]
end Manifold.IsImmersionAtOfComplement
end
end
section
noncomputable section
open Set Topology
namespace OpenPartialHomeomorph
variable {X E : Type*} [Qa X] [Qa E]
  (e : Qd X (E × ℝ))
def kwd : Set E := {u | (u, (0 : ℝ)) ∈ e.target}
theorem ac5U : IsOpen e.kwd :=
  e.open_target.preimage (continuous_id.prodMk continuous_const)
variable (S : Set X) (hS : ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0)
def gWk : e.kwd ≃ₜ
    ((Subtype.val : S → X) ⁻¹' e.source) where
  toFun u := ⟨⟨e.symm (u.val, 0), (hS _ (e.map_target u.property)).mpr (by
    rw [e.right_inv u.property])⟩, e.map_target u.property⟩
  invFun s := ⟨(e s.val.val).1, by
    have hz := (hS _ s.property).mp s.val.property
    have hp : ((e s.val.val).1, (0 : ℝ)) = e s.val.val := by
      exact Prod.ext rfl hz.symm
    change ((e s.val.val).1, (0 : ℝ)) ∈ e.target
    rw [hp]
    exact e.map_source s.property⟩
  left_inv u := by
    apply Subtype.ext
    change (e (e.symm (u.val, 0))).1 = u.val
    rw [e.right_inv u.property]
  right_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    change e.symm ((e s.val.val).1, 0) = s.val.val
    have hz := (hS _ s.property).mp s.val.property
    have hp : ((e s.val.val).1, (0 : ℝ)) = e s.val.val := Prod.ext rfl hz.symm
    rw [hp, e.left_inv s.property]
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact e.symm.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun u => u.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (e.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun s => s.property)).fst
def nmR : C(e.kwd, S) :=
  (⟨Subtype.val, continuous_subtype_val⟩ :
      C((Subtype.val : S → X) ⁻¹' e.source, S)).comp (e.gWk S hS)
theorem ac5X : IsOpenEmbedding (e.nmR S hS) := by
  have hopen : IsOpen ((Subtype.val : S → X) ⁻¹' e.source) :=
    e.open_source.preimage continuous_subtype_val
  exact hopen.isOpenEmbedding_subtypeVal.comp (e.gWk S hS).isOpenEmbedding
theorem ac5W (s : S) :
    s ∈ range (e.nmR S hS) ↔ s.val ∈ e.source := by
  constructor
  · rintro ⟨u, rfl⟩
    exact (e.gWk S hS u).property
  · intro hs
    obtain ⟨u, hu⟩ := (e.gWk S hS).surjective ⟨s, hs⟩
    exact ⟨u, congrArg Subtype.val hu⟩
end OpenPartialHomeomorph
end
end
section
open CategoryTheory Limits AlgebraicTopology
universe w v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{w} C] [CategoryWithHomology C]
namespace AlgebraicTopology
theorem ac51 (R : C) {X Y : TopCat.{w}} (y : Y)
    (n : Nat) (hn : n ≠ 0) :
    ((singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let a : X ⟶ TopCat.of PUnit.{w + 1} :=
    TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let b : TopCat.of PUnit.{w + 1} ⟶ Y :=
    TopCat.ofHom (ContinuousMap.const PUnit y)
  have xg : TopCat.ofHom (ContinuousMap.const X y) = a ≫ b := rfl
  have hzero := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    C n R (TopCat.of PUnit.{w + 1}) hn
  rw [xg, Functor.map_comp,
    hzero.eq_of_tgt (((singularHomologyFunctor C n).obj R).map a) 0, zero_comp]
end AlgebraicTopology
namespace TopCat.Homotopy
theorem ac52
    {X Y : TopCat.{w}} {f : X ⟶ Y} {y : Y}
    (H : TopCat.Homotopy f (TopCat.ofHom (ContinuousMap.const X y)))
    (R : C) (n : Nat) (hn : n ≠ 0) :
    ((singularHomologyFunctor C n).obj R).map f = 0 := by
  change HomologicalComplex.homologyMap
    (((singularChainComplexFunctor C).obj R).map f) n = 0
  rw [H.congr_homologyMap_singularChainComplexFunctor R n]
  exact ac51 R y n hn
end TopCat.Homotopy
end
section
namespace AddEquiv
theorem ekB {A B : Type*} [AddMonoid A] [AddMonoid B]
    (e : A ≃+ B) (a : A) : Even (e a) ↔ Even a := by
  constructor
  · intro h
    simpa using h.map e.symm
  · exact fun h => h.map e
end AddEquiv
end
section
set_option autoImplicit true
open Function Set Topology
namespace Poincare.Topology
variable {A E X : Type*} [Qa A] [Qa E]
  [Qa X] {p : E → X}
theorem aake [Qn A] [Qv A]
    (hp : IsCoveringMap p) {f : A → X} (hf : IsOpenEmbedding f)
    (a : A) (e : E) (he : p e = f a) :
    ∃ F : C(A, E), F a = e ∧ p ∘ F = f ∧ IsOpenEmbedding F := by
  obtain ⟨F, ⟨hFa, hF⟩, _⟩ := hp.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ a e he
  refine ⟨F, hFa, hF, hp.isLocalHomeomorph.isOpenEmbedding_of_comp ?_ F.continuous⟩
  rwa [hF]
end Poincare.Topology
end
section
open Set
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
theorem adcd (a b : ℝ) (hbp : b ≤ a + p) :
    ∃ e : Qd ℝ (AddCircle p),
      e.source = Ioo a b ∧ e.target = ((↑) : ℝ → AddCircle p) '' Ioo a b ∧
      ∀ s : ℝ, e s = (s : AddCircle p) := by
  let e := (openPartialHomeomorphCoe p a).restr (Ioo a b)
  have hsource : e.source = Ioo a b := by
    rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_Ioo]
    apply inter_eq_right.mpr
    intro x hx
    exact ⟨hx.1, hx.2.trans_le hbp⟩
  have hfun : (e : ℝ → AddCircle p) = (↑) := rfl
  refine ⟨e, hsource, ?_, fun _ => rfl⟩
  rw [← e.image_source_eq_target, hsource, hfun]
end AddCircle
namespace Circle
end Circle
namespace AddCircle
end AddCircle
end
section
open Set
universe u
theorem ContinuousOn.rQE
    {X : Type u} [Qa X]
    {gamma : ℝ → X} {U K : Set X} {a b : ℝ}
    (hcont : Qj gamma (Set.uIcc a b))
    (hU : IsOpen U) (hK : IsClosed K)
    (hstart : gamma a ∈ U)
    (anG : K ∩ gamma '' Set.uIcc a b ⊆ U)
    (crW : ∀ t ∈ Set.uIcc a b,
      Set.MapsTo gamma (Set.uIcc a t) U → gamma t ∈ K) :
    Set.MapsTo gamma (Set.uIcc a b) U := by
  classical
  let I : Set ℝ := uIcc a b
  let E : Set ℝ := I ∩ gamma ⁻¹' Uᶜ
  let Z : Set ℝ := I ∩ gamma ⁻¹' K
  have rQF : IsClosed I := isClosed_Icc
  have dG5 : IsClosed E :=
    hcont.preimage_isClosed_of_isClosed rQF hU.isClosed_compl
  have b4N : IsClosed Z :=
    hcont.preimage_isClosed_of_isClosed rQF hK
  have dQq : Qo E :=
    (show IsCompact I from isCompact_uIcc).of_isClosed_subset dG5 inter_subset_left
  by_cases hE : E.Nonempty
  · exfalso
    rcases le_total a b with hab | hba
    · obtain ⟨t, ht⟩ := dQq.exists_isLeast hE
      have htI : t ∈ uIcc a b := ht.1.1
      have htab : t ∈ Icc a b := by
        simpa only [uIcc_of_le hab] using htI
      have hat : a < t := by
        apply lt_of_le_of_ne htab.1
        intro h
        exact ht.1.2 (by simpa only [h] using hstart)
      have hprefix : Ico a t ⊆ Z := by
        intro r hr
        have hrI : r ∈ uIcc a b := by
          rw [uIcc_of_le hab]
          exact ⟨hr.1, hr.2.le.trans htab.2⟩
        refine ⟨hrI, crW r hrI ?_⟩
        intro v hv
        have hvr : v ∈ Icc a r := by
          simpa only [uIcc_of_le hr.1] using hv
        by_contra ejP
        have hvI : v ∈ I := by
          change v ∈ uIcc a b
          rw [uIcc_of_le hab]
          exact ⟨hvr.1, hvr.2.trans (hr.2.le.trans htab.2)⟩
        have hvE : v ∈ E := ⟨hvI, ejP⟩
        exact (not_le_of_gt (hvr.2.trans_lt hr.2)) (ht.2 hvE)
      have bWK : t ∈ closure (Ico a t) := by
        rw [closure_Ico hat.ne]
        exact ⟨hat.le, le_rfl⟩
      have htZ : t ∈ Z := closure_minimal hprefix b4N bWK
      exact ht.1.2 (anG ⟨htZ.2, ⟨t, htI, rfl⟩⟩)
    · obtain ⟨t, ht⟩ := dQq.exists_isGreatest hE
      have htI : t ∈ uIcc a b := ht.1.1
      have npq : t ∈ Icc b a := by
        simpa only [uIcc_of_ge hba] using htI
      have hta : t < a := by
        apply lt_of_le_of_ne npq.2
        intro h
        exact ht.1.2 (by simpa only [h] using hstart)
      have hprefix : Ioc t a ⊆ Z := by
        intro r hr
        have hrI : r ∈ uIcc a b := by
          rw [uIcc_of_ge hba]
          exact ⟨npq.1.trans hr.1.le, hr.2⟩
        refine ⟨hrI, crW r hrI ?_⟩
        intro v hv
        have hvr : v ∈ Icc r a := by
          simpa only [uIcc_of_ge hr.2] using hv
        by_contra ejP
        have hvI : v ∈ I := by
          change v ∈ uIcc a b
          rw [uIcc_of_ge hba]
          exact ⟨(npq.1.trans hr.1.le).trans hvr.1, hvr.2⟩
        have hvE : v ∈ E := ⟨hvI, ejP⟩
        exact (not_le_of_gt (hr.1.trans_le hvr.1)) (ht.2 hvE)
      have bWK : t ∈ closure (Ioc t a) := by
        rw [closure_Ioc hta.ne]
        exact ⟨le_rfl, hta.le⟩
      have htZ : t ∈ Z := closure_minimal hprefix b4N bWK
      exact ht.1.2 (anG ⟨htZ.2, ⟨t, htI, rfl⟩⟩)
  · intro t ht
    by_contra hout
    exact hE ⟨t, ht, hout⟩
end
section
open Set
theorem IsCompact.rQ0
    {X : Type*} [MetricSpace X]
    (aFo : ¬ Bornology.IsBounded (univ : Set X))
    {K B : Set X} (hK : Qo K) (hB : Qo B)
    (lU : IsPreconnected (interior B))
    (abY : IsPreconnected Bᶜ)
    (hne : (interior K).Nonempty)
    (cW : frontier K = frontier B) : K = B := by
  have hdis : Disjoint (interior K) Kᶜ :=
    disjoint_left.mpr fun _ hx hy => hy (interior_subset hx)
  have hcover {T : Set X} (kO : Disjoint T (frontier K)) :
      T ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hxi : x ∈ interior K
    · exact Or.inl hxi
    · exact Or.inr fun hxK => disjoint_left.mp kO hx ⟨subset_closure hxK, hxi⟩
  have kO : Disjoint Bᶜ (frontier K) := by
    rw [cW]
    exact disjoint_left.mpr fun _ hx hy => hx (hB.isClosed.frontier_subset hy)
  have hKB : K ⊆ B := by
    rcases abY.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
        hdis (hcover kO) with hin | hout
    · exfalso
      apply aFo
      apply (hB.isBounded.union hK.isBounded).subset
      intro x _
      by_cases hx : x ∈ B
      · exact Or.inl hx
      · exact Or.inr (interior_subset (hin hx))
    · intro x hx
      by_contra hxB
      exact hout hxB hx
  have bqC : Disjoint (interior B) (frontier K) := by
    rw [cW]
    exact disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hBi : interior B ⊆ interior K := by
    rcases lU.subset_or_subset isOpen_interior hK.isClosed.isOpen_compl
        hdis (hcover bqC) with hin | hout
    · exact hin
    · obtain ⟨x, hx⟩ := hne
      exact False.elim (hout (interior_mono hKB hx) (interior_subset hx))
  apply Subset.antisymm hKB
  intro x hx
  have heq : B = interior B ∪ frontier B := by
    rw [← closure_eq_interior_union_frontier, hB.isClosed.closure_eq]
  rcases heq ▸ hx with hxi | hxf
  · exact interior_subset (hBi hxi)
  · exact hK.isClosed.frontier_subset (cW.symm ▸ hxf)
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace OpenPartialHomeomorph
section mxU
variable {M N P : Type*} [Qa M] [Qa N] [Qa P]
theorem rQG
    (e₀ e₁ : Qd M P) (c₀ c₁ : Qd N P)
    (adx : EqOnSource (e₀.symm.trans e₁) (c₀.symm.trans c₁)) :
    EqOn (c₀.symm ∘ e₀) (c₁.symm ∘ e₁) (e₀.source ∩ e₁.source) := by
  intro x hx
  have he : e₀ x ∈ (e₀.symm.trans e₁).source := by
    rw [trans_source, symm_source]
    refine ⟨e₀.map_source hx.1, ?_⟩
    change e₀.symm (e₀ x) ∈ e₁.source
    rw [e₀.left_inv hx.1]
    exact hx.2
  have hc : e₀ x ∈ (c₀.symm.trans c₁).source := adx.source_eq ▸ he
  rw [trans_source, symm_source] at hc
  have h := adx.eqOn he
  change e₁ (e₀.symm (e₀ x)) = c₁ (c₀.symm (e₀ x)) at h
  rw [e₀.left_inv hx.1] at h
  change c₀.symm (e₀ x) = c₁.symm (e₁ x)
  rw [h, c₁.left_inv hc.2]
end mxU
section mxV
variable {𝕜 : Type*} [Qw 𝕜]
  {E F G : Type*}
  [Qb E] [Qc 𝕜 E]
  [Qb F] [Qc 𝕜 F]
  [Qb G] [Qc 𝕜 G]
  {H H' H'' : Type*} [Qa H] [Qa H'] [Qa H'']
  {I : Qg 𝕜 E H} {J : Qg 𝕜 F H'}
  {K : Qg 𝕜 G H''}
  {M N P : Type*} [Qa M] [Qi H M]
  [Qa N] [Qi H' N]
  [Qa P] [Qi H'' P] {n : ℕ∞ω}
theorem rQH
    (e₀ e₁ : Qd M N)
    (hsource : e₀.source ∪ e₁.source = univ)
    (htarget : e₀.target ∪ e₁.target = univ)
    (he₀ : Qf I J n e₀ e₀.source)
    (he₁ : Qf I J n e₁ e₁.source)
    (hi₀ : Qf J I n e₀.symm e₀.target)
    (hi₁ : Qf J I n e₁.symm e₁.target)
    (yI : EqOn e₀ e₁ (e₀.source ∩ e₁.source))
    (yQ : EqOn e₀.symm e₁.symm (e₀.target ∩ e₁.target)) :
    ∃ d : Qm I J M N n,
      EqOn d e₀ e₀.source ∧ EqOn d e₁ e₁.source ∧
      EqOn d.symm e₀.symm e₀.target ∧ EqOn d.symm e₁.symm e₁.target := by
  classical
  let f : M → N := fun x => if x ∈ e₀.source then e₀ x else e₁ x
  let g : N → M := fun y => if y ∈ e₀.target then e₀.symm y else e₁.symm y
  have hf₀ : EqOn f e₀ e₀.source := fun x hx => if_pos hx
  have hf₁ : EqOn f e₁ e₁.source := by
    intro x hx
    by_cases hx₀ : x ∈ e₀.source
    · exact (if_pos hx₀).trans (yI ⟨hx₀, hx⟩)
    · exact if_neg hx₀
  have hg₀ : EqOn g e₀.symm e₀.target := fun y hy => if_pos hy
  have hg₁ : EqOn g e₁.symm e₁.target := by
    intro y hy
    by_cases hy₀ : y ∈ e₀.target
    · exact (if_pos hy₀).trans (yQ ⟨hy₀, hy⟩)
    · exact if_neg hy₀
  have hleft : Function.LeftInverse g f := by
    intro x
    have hx : x ∈ e₀.source ∪ e₁.source := hsource.symm ▸ mem_univ x
    rcases hx with hx | hx
    · rw [hf₀ hx, hg₀ (e₀.map_source hx), e₀.left_inv hx]
    · rw [hf₁ hx, hg₁ (e₁.map_source hx), e₁.left_inv hx]
  have hright : Function.RightInverse g f := by
    intro y
    have hy : y ∈ e₀.target ∪ e₁.target := htarget.symm ▸ mem_univ y
    rcases hy with hy | hy
    · rw [hg₀ hy, hf₀ (e₀.map_target hy), e₀.right_inv hy]
    · rw [hg₁ hy, hf₁ (e₁.map_target hy), e₁.right_inv hy]
  let d : Qm I J M N n :=
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := contMDiff_of_contMDiffOn_union_of_isOpen
        (he₀.congr hf₀) (he₁.congr hf₁) hsource e₀.open_source e₁.open_source
      contMDiff_invFun := contMDiff_of_contMDiffOn_union_of_isOpen
        (hi₀.congr hg₀) (hi₁.congr hg₁) htarget e₀.open_target e₁.open_target }
  exact ⟨d, hf₀, hf₁, hg₀, hg₁⟩
theorem rPs
    (e₀ e₁ : Qd M P) (c₀ c₁ : Qd N P)
    (hsource : e₀.source ∪ e₁.source = univ)
    (hcover : c₀.source ∪ c₁.source = univ)
    (f4p : e₀.target = c₀.target) (dQB : e₁.target = c₁.target)
    (he₀ : Qf I K n e₀ e₀.source)
    (he₁ : Qf I K n e₁ e₁.source)
    (drr : Qf K I n e₀.symm e₀.target)
    (ckT : Qf K I n e₁.symm e₁.target)
    (hc₀ : Qf J K n c₀ c₀.source)
    (hc₁ : Qf J K n c₁ c₁.source)
    (cUH : Qf K J n c₀.symm c₀.target)
    (efv : Qf K J n c₁.symm c₁.target)
    (adx : EqOnSource (e₀.symm.trans e₁) (c₀.symm.trans c₁)) :
    ∃ d : Qm I J M N n,
      EqOn d (c₀.symm ∘ e₀) e₀.source ∧ EqOn d (c₁.symm ∘ e₁) e₁.source ∧
      EqOn d.symm (e₀.symm ∘ c₀) c₀.source ∧
      EqOn d.symm (e₁.symm ∘ c₁) c₁.source := by
  let g₀ := e₀.trans' c₀.symm f4p
  let g₁ := e₁.trans' c₁.symm dQB
  have hg₀ : Qf I J n g₀ g₀.source :=
    cUH.comp he₀ (fun x hx => f4p ▸ e₀.map_source hx)
  have hg₁ : Qf I J n g₁ g₁.source :=
    efv.comp he₁ (fun x hx => dQB ▸ e₁.map_source hx)
  have mxW : Qf J I n g₀.symm g₀.target :=
    drr.comp hc₀ (fun x hx => f4p.symm ▸ c₀.map_source hx)
  have f4q : Qf J I n g₁.symm g₁.target :=
    ckT.comp hc₁ (fun x hx => dQB.symm ▸ c₁.map_source hx)
  have ano : EqOnSource (c₀.symm.trans c₁) (e₀.symm.trans e₁) :=
    ⟨adx.source_eq.symm, fun x hx => (adx.eqOn (adx.source_eq.symm ▸ hx)).symm⟩
  exact rQH g₀ g₁ hsource hcover hg₀ hg₁ mxW f4q
    (rQG e₀ e₁ c₀ c₁ adx)
    (rQG c₀ c₁ e₀ e₁ ano)
end mxV
end OpenPartialHomeomorph
end
section
open Set
variable {X : Type*} [Qa X] {S : Set X} {B : X → ℝ} {η : ℝ}
theorem IsPreconnected.adc1 (hS : IsPreconnected S)
    (hB : Qj B S) (hη : η ≤ 1)
    (hpoint : ∀ x ∈ S, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |1 - σ * B x| < η) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ S, |1 - σ * B x| < η := by
  have hzero (x : X) (hx : x ∈ S) : B x ≠ 0 := by
    obtain ⟨σ, _, hσ⟩ := hpoint x hx
    intro hz
    rw [hz, mul_zero, sub_zero, abs_one] at hσ
    linarith
  rcases hS.mapsTo_Ioi_or_Iio hB hzero with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro x hx
    obtain ⟨σ, hσ, lZ⟩ := hpoint x hx
    rcases hσ with rfl | rfl
    · exact lZ
    · have h := hpos hx
      have habs := le_abs_self (1 - (-1) * B x)
      change 0 < B x at h
      linarith
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro x hx
    obtain ⟨σ, hσ, lZ⟩ := hpoint x hx
    rcases hσ with rfl | rfl
    · have h := hneg hx
      have habs := le_abs_self (1 - (1 : ℝ) * B x)
      change B x < 0 at h
      linarith
    · exact lZ
end
section
open Set
namespace OpenPartialHomeomorph
variable {K W : Type*} [Qa K] [Qa W]
def aJZ (e : Qd (K × ℝ) W) (b d : ℝ) : Set W :=
  e '' (univ ×ˢ Ioo d b)
def bMG (e : Qd (K × ℝ) W) (d : ℝ) : Set W :=
  e '' (univ ×ˢ {d})
def kwV (e : Qd (K × ℝ) W) (d u : ℝ) : Set W :=
  e '' (univ ×ˢ Icc d u)
variable (e : Qd (K × ℝ) W) {a b d u : ℝ}
theorem adb6 (b : ℝ) : Antitone (e.aJZ b) := by
  intro d u hdu
  exact image_mono (prod_mono Subset.rfl (Ioo_subset_Ioo_left hdu))
theorem adb7 (b d u : ℝ) :
    e.aJZ b d ⊆ e.kwV d u ∪ e.aJZ b u := by
  rintro x ⟨z, hz, rfl⟩
  by_cases hzu : z.2 ≤ u
  · exact Or.inl ⟨z, ⟨hz.1, hz.2.1.le, hzu⟩, rfl⟩
  · exact Or.inr ⟨z, ⟨hz.1, lt_of_not_ge hzu, hz.2.2⟩, rfl⟩
theorem g05
    (hsource : e.source = univ ×ˢ Ioo a b) (ha : a < d) :
    univ ×ˢ Ioo d b ⊆ e.source := by
  rw [hsource]
  exact prod_mono Subset.rfl (Ioo_subset_Ioo_left ha.le)
theorem g06
    (hsource : e.source = univ ×ˢ Ioo a b) (ha : a < d) :
    e.aJZ b d ⊆ e.target := by
  rintro x ⟨z, hz, rfl⟩
  exact e.map_source (e.g05 hsource ha hz)
theorem ggm
    (hsource : e.source = univ ×ˢ Ioo a b) (ha : a < d) (x : W) :
    x ∈ e.aJZ b d ↔ x ∈ e.target ∧ (e.symm x).2 ∈ Ioo d b := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzs := e.g05 hsource ha hz
    refine ⟨e.map_source hzs, ?_⟩
    rw [e.left_inv hzs]
    exact hz.2
  · rintro ⟨hx, ht⟩
    exact ⟨e.symm x, ⟨mem_univ _, ht⟩, e.right_inv hx⟩
theorem rQD
    (hsource : e.source = univ ×ˢ Ioo a b) (ha : a < d) :
    IsOpen (e.aJZ b d) :=
  e.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
    (e.g05 hsource ha)
theorem npp [ConnectedSpace K]
    (hsource : e.source = univ ×ˢ Ioo a b) (hd : d ∈ Ioo a b) :
    IsConnected (e.aJZ b d) :=
  (isConnected_univ.prod (isConnected_Ioo hd.2)).image e
    (e.continuousOn.mono (e.g05 hsource hd.1))
theorem adb8
    (hsource : e.source = univ ×ˢ Ioo a b) {Q : Set W}
    (hQ : Qo Q) (hQt : Q ⊆ e.target) (hd : d ∈ Ioo a b) :
    ∃ u ∈ Ioo d b, ∀ x ∈ Q, (e.symm x).2 < u := by
  rcases Q.eq_empty_or_nonempty with rfl | bb6
  · obtain ⟨u, hdu, hub⟩ := exists_between hd.2
    exact ⟨u, ⟨hdu, hub⟩, fun _ hx => hx.elim⟩
  · obtain ⟨x, hx, hmax⟩ := hQ.exists_isMaxOn bb6
      (e.continuousOn_symm.snd.mono hQt)
    have hxb : (e.symm x).2 < b := by
      have hxs := e.map_target (hQt hx)
      rw [hsource] at hxs
      exact hxs.2.2
    obtain ⟨u, hu, hub⟩ := exists_between (max_lt hd.2 hxb)
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hu, hub⟩,
      fun y hy => (hmax hy).trans_lt ((le_max_right _ _).trans_lt hu)⟩
theorem adb9
    (hsource : e.source = univ ×ˢ Ioo a b) (hd : d ∈ Ioo a b) :
    e.target ∩ frontier (e.aJZ b d) = e.bMG d := by
  have himage : e.IsImage (univ ×ˢ Ioo d b) (e.aJZ b d) := by
    apply IsImage.of_image_eq
    rw [inter_eq_right.mpr (e.g05 hsource hd.1),
      inter_eq_right.mpr (e.g06 hsource hd.1)]
    rfl
  have afW : e.source ∩ frontier (univ ×ˢ Ioo d b) = univ ×ˢ {d} := by
    rw [hsource, frontier_univ_prod_eq, frontier_Ioo hd.2]
    ext z
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ioo,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz, hzd | hzb⟩
      · exact hzd
      · exact (hz.2.ne hzb).elim
    · intro hzd
      subst hzd
      exact ⟨hd, Or.inl rfl⟩
  rw [← himage.frontier.image_eq, afW]
  rfl
theorem adca
    (hsource : e.source = univ ×ˢ Ioo a b) (ha : a < d) (hb : u < b) :
    e.kwV d u ⊆ e.target := by
  rintro x ⟨z, hz, rfl⟩
  apply e.map_source
  rw [hsource]
  exact ⟨hz.1, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
theorem adcc [CompactSpace K]
    (hsource : e.source = univ ×ˢ Ioo a b) (ha : a < d) (hb : u < b) :
    Qo (e.kwV d u) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply e.continuousOn.mono
  intro z hz
  rw [hsource]
  exact ⟨hz.1, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
end OpenPartialHomeomorph
end
section
open Set
open scoped Manifold ContDiff
universe uK uE uF uH uH' uM uN
namespace Diffeomorph
variable {𝕜 : Type uK} [Qw 𝕜]
  {E : Type uE} [Qb E] [Qc 𝕜 E]
  {F : Type uF} [Qb F] [Qc 𝕜 F]
  {H : Type uH} [Qa H]
  {H' : Type uH'} [Qa H']
  {I : Qg 𝕜 E H} {J : Qg 𝕜 F H'}
  {M : Type uM} [Qa M] [Qi H M]
  {N : Type uN} [Qa N] [Qi H' N]
  {n : ℕ∞ω}
theorem ac8E
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (d : Qm I J U V n) (hU : Nonempty U) :
    ∃ e : Qd M N,
      e.source = (U : Set M) ∧ e.target = (V : Set N) ∧
      Qf I J n e e.source ∧
      Qf J I n e.symm e.target ∧
      (∀ (x : M) (hx : x ∈ (U : Set M)), e x = (d ⟨x, hx⟩).val) ∧
      (∀ (y : N) (hy : y ∈ (V : Set N)), e.symm y = (d.symm ⟨y, hy⟩).val) := by
  classical
  let hV : Nonempty V := hU.map d
  let eU := U.openPartialHomeomorphSubtypeCoe hU
  let eV := V.openPartialHomeomorphSubtypeCoe hV
  let eD := d.toHomeomorph.toOpenPartialHomeomorph
  let e := (eU.symm.trans eD).trans eV
  have hs : e.source = (U : Set M) := by
    simp only [e, OpenPartialHomeomorph.trans_source, eU, eV, eD,
      OpenPartialHomeomorph.symm_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  have ht : e.target = (V : Set N) := by
    simp only [e, OpenPartialHomeomorph.trans_target, eU, eV, eD,
      OpenPartialHomeomorph.symm_target,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
      Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
  have hUi (x : M) (hx : x ∈ (U : Set M)) : eU.symm x = ⟨x, hx⟩ := by
    apply Subtype.ext
    exact eU.right_inv ((U.openPartialHomeomorphSubtypeCoe_target hU).symm ▸ hx)
  have hVi (y : N) (hy : y ∈ (V : Set N)) : eV.symm y = ⟨y, hy⟩ := by
    apply Subtype.ext
    exact eV.right_inv ((V.openPartialHomeomorphSubtypeCoe_target hV).symm ▸ hy)
  have hf (x : M) (hx : x ∈ (U : Set M)) : e x = (d ⟨x, hx⟩).val := by
    change (d (eU.symm x)).val = (d ⟨x, hx⟩).val
    rw [hUi x hx]
  have hi (y : N) (hy : y ∈ (V : Set N)) :
      e.symm y = (d.symm ⟨y, hy⟩).val := by
    change (d.symm (eV.symm y)).val = (d.symm ⟨y, hy⟩).val
    rw [hVi y hy]
  have npA : Qk I J n (fun x : U => e x.val) := by
    have h := (contMDiff_subtype_val (I := J) (U := V) (n := n)).comp d.contMDiff
    exact h.congr (fun x => hf x.val x.property)
  have f2m : Qk J I n (fun y : V => e.symm y.val) := by
    have h := (contMDiff_subtype_val (I := I) (U := U) (n := n)).comp d.symm.contMDiff
    exact h.congr (fun y => hi y.val y.property)
  refine ⟨e, hs, ht, ?_, ?_, hf, hi⟩
  · intro x hx
    have hxU : x ∈ (U : Set M) := hs ▸ hx
    have hAt : Ql I J n e x :=
      (contMDiffAt_subtype_iff (U := U) (f := (e : M → N))
        (x := ⟨x, hxU⟩)).mp npA.contMDiffAt
    exact hAt.contMDiffWithinAt
  · intro y hy
    have hyV : y ∈ (V : Set N) := ht ▸ hy
    have hAt : Ql J I n e.symm y :=
      (contMDiffAt_subtype_iff (U := V) (f := (e.symm : N → M))
        (x := ⟨y, hyV⟩)).mp f2m.contMDiffAt
    exact hAt.contMDiffWithinAt
end Diffeomorph
end
section
open Set
open scoped ContDiff
theorem StrictMonoOn.rQJ
    {f : ℝ → ℝ} {a b : ℝ}
    (hmono : StrictMonoOn f (Icc a b))
    (hab : a < b)
    (hf : Qz ℝ ∞ f (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, 0 < deriv f s) :
    ∃ e : Qd ℝ ℝ,
      e.source = Ioo a b ∧
      e.target = Ioo (f a) (f b) ∧
      (e : ℝ → ℝ) = f ∧
      Qz ℝ ∞ (e : ℝ → ℝ) e.source ∧
      Qz ℝ ∞ e.symm e.target ∧
      (∀ r ∈ e.target,
        0 < deriv (e.symm : ℝ → ℝ) r ∧
        deriv (e.symm : ℝ → ℝ) r =
          (deriv f (e.symm r))⁻¹) := by
  classical
  have hf' : Qz ℝ ∞ f (Ioo a b) := hf.mono Ioo_subset_Icc_self
  have diK : StrictMonoOn f (Ioo a b) := hmono.mono Ioo_subset_Icc_self
  have himage : f '' Ioo a b = Ioo (f a) (f b) :=
    hf.continuousOn.image_Ioo_of_strictMonoOn hab.le hmono
  have hstrict : StrictMono ((Ioo a b).domRestrict f) :=
    fun x y hxy => diK x.property y.property hxy
  have hrange : range ((Ioo a b).domRestrict f) = Ioo (f a) (f b) := by
    rw [range_domRestrict, himage]
  have hemb := hstrict.isEmbedding_of_ordConnected (by rw [hrange]; infer_instance)
  have hopen : Topology.IsOpenEmbedding ((Ioo a b).domRestrict f) :=
    ⟨hemb, by rw [hrange]; exact isOpen_Ioo⟩
  let pe := Set.InjOn.toPartialEquiv f (Ioo a b) diK.injOn
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict pe
    hf'.continuousOn hopen.isOpenMap isOpen_Ioo
  refine ⟨e, rfl, himage, rfl, hf', ?_, ?_⟩
  · intro y hy
    have hx : e.symm y ∈ Ioo a b := e.map_target hy
    have hF : Jb ℝ ∞ (e : ℝ → ℝ) (e.symm y) :=
      hf'.contDiffAt (isOpen_Ioo.mem_nhds hx)
    exact (e.contDiffAt_symm_deriv (hderiv _ hx).ne' hy
      (hF.differentiableAt (by simp)).hasDerivAt hF).contDiffWithinAt
  · intro y hy
    have hx : e.symm y ∈ Ioo a b := e.map_target hy
    have hF : Jb ℝ ∞ (e : ℝ → ℝ) (e.symm y) :=
      hf'.contDiffAt (isOpen_Ioo.mem_nhds hx)
    have hd := e.hasDerivAt_symm hy (hderiv _ hx).ne'
      (hF.differentiableAt (by simp)).hasDerivAt
    exact ⟨hd.deriv.symm ▸ inv_pos.mpr (hderiv _ hx), hd.deriv⟩
end
section
open Set
theorem Real.rQZ
    {f : ℝ → ℝ} {a b c k : ℝ}
    (hcont : Qj f (Set.uIcc a b))
    (hk : 0 ≤ k)
    (hcap : ∀ t ∈ Set.uIcc a b, f t ≤ c)
    (hderiv : ∀ t ∈ Set.uIoo a b, f t < c →
      Qu ℝ f t ∧ |deriv f t| ≤ k) :
    |f b - f a| ≤ k * |b - a| := by
  classical
  have aj4 (x y : ℝ) (hxy : x ≤ y)
      (hc : Qj f (Icc x y))
      (hbound : ∀ t ∈ Icc x y, f t ≤ c)
      (hd : ∀ t ∈ Ioo x y, f t < c →
        Qu ℝ f t ∧ |deriv f t| ≤ k) :
      |f y - f x| ≤ k * (y - x) := by
    by_cases heq : x = y
    · subst y
      simp only [sub_self, abs_zero, mul_zero, le_refl]
    have adcR : x < y := lt_of_le_of_ne hxy heq
    have ahG (u v : ℝ) (hu : x ≤ u) (hv : v ≤ y) (huv : u < v)
        (hbelow : ∀ t ∈ Ioo u v, f t < c) :
        |f v - f u| ≤ k * (v - u) := by
      have hsub : Icc u v ⊆ Icc x y :=
        fun _ ht => ⟨hu.trans ht.1, ht.2.trans hv⟩
      have hdiff : DifferentiableOn ℝ f (Ioo u v) := by
        intro t ht
        exact (hd t ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩
          (hbelow t ht)).1.differentiableWithinAt
      obtain ⟨t, ht, hdt⟩ := exists_deriv_eq_slope f huv (hc.mono hsub) hdiff
      have adcS := (hd t ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩ (hbelow t ht)).2
      have hmul : f v - f u = deriv f t * (v - u) := by
        rw [hdt, div_mul_cancel₀ _ (sub_pos.mpr huv).ne']
      calc
        |f v - f u| = |deriv f t * (v - u)| := congrArg abs hmul
        _ = |deriv f t| * (v - u) := by
          rw [abs_mul, abs_of_pos (sub_pos.mpr huv)]
        _ ≤ k * (v - u) :=
          mul_le_mul_of_nonneg_right adcS (sub_nonneg.mpr huv.le)
    let S : Set ℝ := Icc x y ∩ f ⁻¹' {c}
    have aNE : IsClosed S :=
      hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hScompact : Qo S :=
      isCompact_Icc.of_isClosed_subset aNE inter_subset_left
    by_cases hS : S.Nonempty
    · rcases lt_trichotomy (f x) (f y) with hinc | ayt | hdec
      · have hfx : f x < c := hinc.trans_le (hbound y ⟨hxy, le_rfl⟩)
        obtain ⟨t, ht⟩ := hScompact.exists_isLeast hS
        have hft : f t = c := mem_singleton_iff.mp ht.1.2
        have hxt : x < t := by
          apply lt_of_le_of_ne ht.1.1.1
          intro h
          subst t
          exact hfx.ne hft
        have hbelow (r : ℝ) (hr : r ∈ Ioo x t) : f r < c := by
          have dAz : r ∈ Icc x y := ⟨hr.1.le, hr.2.le.trans ht.1.1.2⟩
          apply lt_of_le_of_ne (hbound r dAz)
          intro hrc
          have hrS : r ∈ S := ⟨dAz, hrc⟩
          exact (not_le_of_gt hr.2) (ht.2 hrS)
        have fO := ahG x t le_rfl ht.1.1.2 hxt hbelow
        rw [hft, abs_of_pos (sub_pos.mpr hfx)] at fO
        rw [abs_of_pos (sub_pos.mpr hinc)]
        calc
          f y - f x ≤ c - f x := sub_le_sub_right (hbound y ⟨hxy, le_rfl⟩) _
          _ ≤ k * (t - x) := fO
          _ ≤ k * (y - x) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1.1.2 x) hk
      · rw [ayt, sub_self, abs_zero]
        exact mul_nonneg hk (sub_nonneg.mpr hxy)
      · have hfy : f y < c := hdec.trans_le (hbound x ⟨le_rfl, hxy⟩)
        obtain ⟨t, ht⟩ := hScompact.exists_isGreatest hS
        have hft : f t = c := mem_singleton_iff.mp ht.1.2
        have hty : t < y := by
          apply lt_of_le_of_ne ht.1.1.2
          intro h
          subst t
          exact hfy.ne hft
        have hbelow (r : ℝ) (hr : r ∈ Ioo t y) : f r < c := by
          have dAz : r ∈ Icc x y := ⟨ht.1.1.1.trans hr.1.le, hr.2.le⟩
          apply lt_of_le_of_ne (hbound r dAz)
          intro hrc
          have hrS : r ∈ S := ⟨dAz, hrc⟩
          exact (not_le_of_gt hr.1) (ht.2 hrS)
        have hlast := ahG t y ht.1.1.1 le_rfl hty hbelow
        rw [hft, abs_sub_comm, abs_of_pos (sub_pos.mpr hfy)] at hlast
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hdec)]
        calc
          f x - f y ≤ c - f y := sub_le_sub_right (hbound x ⟨le_rfl, hxy⟩) _
          _ ≤ k * (y - t) := hlast
          _ ≤ k * (y - x) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1.1.1 y) hk
    · apply ahG x y le_rfl le_rfl adcR
      intro t ht
      apply lt_of_le_of_ne (hbound t ⟨ht.1.le, ht.2.le⟩)
      intro htc
      exact hS ⟨t, ⟨ht.1.le, ht.2.le⟩, htc⟩
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact aj4 a b hab
      (by simpa only [uIcc_of_le hab] using hcont)
      (by simpa only [uIcc_of_le hab] using hcap)
      (by simpa only [uIoo_of_le hab] using hderiv)
  · rw [abs_sub_comm (f b) (f a), abs_sub_comm b a,
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact aj4 b a hba
      (by simpa only [uIcc_of_ge hba] using hcont)
      (by simpa only [uIcc_of_ge hba] using hcap)
      (by simpa only [uIoo_of_ge hba] using hderiv)
end
section
open scoped Manifold ContDiff
variable {E : Type*} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {I : Qg ℝ E H}
  {X : Type*} [Qa X] [Qi H X] [Qt I ∞ X]
  {F : X × ℝ → ℝ} {z : X × ℝ}
theorem ContMDiffAt.rQU
    (hF : Ql (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F z) :
    Ql (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : X × ℝ => deriv (fun r => F (p.1, r)) p.2) z := by
  let f : (X × ℝ) → ℝ → ℝ := fun p r => F (p.1, r)
  have hf : Ql ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) (z, z.2) :=
    hF.comp (z, z.2) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
  have hd := ContMDiffAt.mfderiv_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
    (m := ∞) f Prod.snd id (fun _ : X × ℝ => (1 : ℝ)) hf contMDiffAt_snd
      contMDiffAt_id contMDiffAt_const (by simp)
  simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv,
    fderiv_apply_one_eq_deriv, id_eq, f] using hd
end
section
open Set Filter
open scoped Topology ContDiff
namespace ContDiffOn
section Derivative
variable {𝕜 : Type*} [Qw 𝕜]
  {E F : Type*} [Qb E] [Qc 𝕜 E]
  [Qb F] [Qc 𝕜 F]
  {n : ℕ∞ω} {f : E → F} {g : F → E} {s : Set E}
theorem adcf
    (hf : Qz 𝕜 n f s) (hg : Qz 𝕜 n g (f '' s))
    (hs : IsOpen s) (hleft : LeftInvOn g f s) (hn : n ≠ 0)
    {x : E} (hx : x ∈ s) : Function.Injective (fderiv 𝕜 f x) := by
  have hfx := (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt hn
  have hgx := (hg (f x) (mem_image_of_mem f hx)).differentiableWithinAt hn
  have hmaps : ∀ᶠ y in 𝓝 x, f y ∈ f '' s := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact mem_image_of_mem f hy
  have hcomp := hgx.hasFDerivWithinAt.comp_hasFDerivAt x hfx.hasFDerivAt hmaps
  have hid : Jk (g ∘ f) (ContinuousLinearMap.id 𝕜 E) x := by
    apply (hasFDerivAt_id x).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx] with y hy
    exact hleft hy
  have hlin := hcomp.unique hid
  have adcg : Function.LeftInverse (fderivWithin 𝕜 g (f '' s) (f x))
      (fderiv 𝕜 f x) := by
    intro v
    have hv := congrArg (fun L : E →L[𝕜] E => L v) hlin
    simpa using hv
  exact adcg.injective
end Derivative
section adch
variable {𝕜 : Type*} [RCLike 𝕜]
  {E F : Type*} [Qb E] [Qc 𝕜 E]
  [Qb F] [Qc 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
  {n : ℕ∞ω} {f : E → F} {g : F → E} {s : Set E}
theorem adci
    (hf : Qz 𝕜 n f s) (hg : Qz 𝕜 n g (f '' s))
    (hs : IsOpen s) (hleft : LeftInvOn g f s) (hn : n ≠ 0)
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F) : IsOpen (f '' s) := by
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  let : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hinj := hf.adcf hg hs hleft hn hx
  have hsurj : Function.Surjective (fderiv 𝕜 f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let A : E ≃L[𝕜] F := ContinuousLinearEquiv.ofBijective (fderiv 𝕜 f x)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have hfx := hf.contDiffAt (hs.mem_nhds hx)
  have hderiv : Jk f A.toContinuousLinearMap x :=
    (hfx.differentiableAt hn).hasFDerivAt
  rw [← (hfx.hasStrictFDerivAt' hderiv hn).map_nhds_eq_of_equiv]
  exact image_mem_map (hs.mem_nhds hx)
theorem adcj
    (hf : Qz 𝕜 n f s) (hg : Qz 𝕜 n g (f '' s))
    (hs : IsOpen s) (hleft : LeftInvOn g f s) (hn : n ≠ 0)
    (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F) :
    ∃ e : Qd E F,
      e.source = s ∧ e.target = f '' s ∧ (e : E → F) = f ∧
      (e.symm : F → E) = g ∧ Qz 𝕜 n e e.source ∧
      Qz 𝕜 n e.symm e.target := by
  let e : Qd E F := {
    toFun := f
    invFun := g
    source := s
    target := f '' s
    map_source' := fun _ hx => mem_image_of_mem f hx
    map_target' := by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [hleft hx] using hx
    left_inv' := hleft
    right_inv' := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hleft hx]
    open_source := hs
    open_target := hf.adci hg hs hleft hn hdim
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hg.continuousOn }
  exact ⟨e, rfl, rfl, rfl, rfl, hf, hg⟩
end adch
end ContDiffOn
end
