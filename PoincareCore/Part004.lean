/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Data.ENNReal.Real
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Separation.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContinuousOn
local notation:max "Qe" => HasDerivAt
local notation:max "Qf" => DifferentiableAt
local notation:max "Qg" => IntervalIntegrable
local notation:max "Qh" => ContDiffOn
local notation:max "Qi" => HasDerivWithinAt
local notation:max "Qj" => InnerProductSpace
local notation:max "Ql" => ContDiffAt
local notation:max "Qm" => IsCompact
local notation:max "Qn" => ContDiff
local notation:max "Qo" => HasFTaylorSeriesUpToOn
local notation:max "Qp" => OpenPartialHomeomorph
local notation:max "Qq" => EuclideanSpace
local notation:max "Qr" => HasFDerivAt
local notation:max "Qs" => Continuous
local notation:max "Qt" => CompleteSpace
local notation:max "Qu" => ContinuousAt
local notation:max "Qv" => FormalMultilinearSeries
local notation:max "Qw" => ChartedSpace
local notation:max "Qx" => TangentSpace
local notation:max "Qy" => OrthonormalBasis
local notation:max "Qz" => ModelWithCorners
local notation:max "Ja" => PreconnectedSpace
local notation:max "Jb" => MeasurableSpace
local notation:max "Jc" => HasCompactSupport
local notation:max "Jd" => LocallyCompactSpace
local notation:max "Je" => ContMDiffOn
local notation:max "Jf" => IsContinuousRiemannianBundle
local notation:max "Jg" => MetricSpace
local notation:max "Jh" => ContDiffBump
local notation:max "Ji" => TendstoUniformlyOn
local notation:max "Jj" => MeasurableSet
local notation:max "Jk" => LocallyPathConnectedSpace
local notation:max "Jl" => Orthonormal
local notation:max "Jm" => LipschitzOnWith
local notation:max "Jn" => SeminormedAddCommGroup
local notation:max "Jo" => IsLocalMin
local notation:max "Jp" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
open Set MeasureTheory intervalIntegral
open scoped ContDiff
noncomputable section
namespace Poincare.ioF
def cutoff (L scale t : ℝ) : ℝ :=
  (1 - Real.exp (-scale * t)) * (1 - Real.exp (-scale * (L - t)))
theorem jLS (L scale : ℝ) : Qn ℝ ∞ (cutoff L scale) := by
  unfold cutoff
  fun_prop
@[simp] theorem ph3 (L scale : ℝ) : cutoff L scale 0 = 0 := by
  simp [cutoff]
@[simp] theorem ae6V (L scale : ℝ) : cutoff L scale L = 0 := by
  simp [cutoff]
theorem woe (L scale t : ℝ) :
    Qe (cutoff L scale)
      (scale * (Real.exp (-scale * t) - Real.exp (-scale * (L - t)))) t := by
  have hA := ((hasDerivAt_id t).const_mul (-scale)).exp
  have hB := (((hasDerivAt_id t).const_sub L).const_mul (-scale)).exp
  convert (hA.const_sub 1).mul (hB.const_sub 1) using 1 <;>
    first | rfl | (simp only [id_eq]; ring)
theorem ph4 {L scale t : ℝ} (jg : 0 ≤ scale) (ht : t ∈ Icc 0 L) :
    cutoff L scale t ∈ Icc 0 1 := by
  have hA : Real.exp (-scale * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hB : Real.exp (-scale * (L - t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.2])
  have hA0 := (Real.exp_pos (-scale * t)).le
  have hB0 := (Real.exp_pos (-scale * (L - t))).le
  constructor
  · exact mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)
  · exact (mul_le_mul (show 1 - Real.exp (-scale * t) ≤ 1 by linarith)
      (show 1 - Real.exp (-scale * (L - t)) ≤ 1 by linarith)
      (sub_nonneg.mpr hB) zero_le_one).trans_eq (one_mul 1)
theorem ph5 {L scale t : ℝ} (jg : 0 ≤ scale) (ht : t ∈ Icc 0 L) :
    1 - cutoff L scale t ^ 2 ≤
      2 * (Real.exp (-scale * t) + Real.exp (-scale * (L - t))) := by
  have jw := ph4 jg ht
  have hAB := mul_nonneg (Real.exp_pos (-scale * t)).le
    (Real.exp_pos (-scale * (L - t))).le
  have hlo : 1 - Real.exp (-scale * t) - Real.exp (-scale * (L - t)) ≤ cutoff L scale t := by
    dsimp [cutoff]
    nlinarith
  nlinarith [sq_nonneg (1 - cutoff L scale t)]
private theorem ioG {L scale : ℝ} (jg : 0 < scale) :
    (∫ t : ℝ in 0..L, Real.exp (-scale * t)) ≤ 1 / scale := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr jg.ne')]
  simp only [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul]
  have hpos := (Real.exp_pos (-(scale * L))).le
  apply (mul_le_mul_iff_of_pos_left jg).mp
  field_simp
  nlinarith
private theorem ph6 {L scale : ℝ} (jg : 0 < scale) :
    (∫ t : ℝ in 0..L, Real.exp (-scale * (L - t))) ≤ 1 / scale := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => Real.exp (-scale * t)) L]
  simpa using (ioG (L := L) jg)
theorem wof {L scale : ℝ} (hL : 0 ≤ L) (jg : 0 < scale) :
    (∫ t : ℝ in 0..L, 1 - cutoff L scale t ^ 2) ≤ 4 / scale := by
  have hA : Continuous (fun t : ℝ => Real.exp (-scale * t)) := by fun_prop
  have hB : Continuous (fun t : ℝ => Real.exp (-scale * (L - t))) := by fun_prop
  have hc := (jLS L scale).continuous
  calc
    (∫ t : ℝ in 0..L, 1 - cutoff L scale t ^ 2) ≤
        ∫ t : ℝ in 0..L, 2 * (Real.exp (-scale * t) + Real.exp (-scale * (L - t))) :=
      intervalIntegral.integral_mono_on hL
        ((continuous_const.sub (hc.pow 2)).intervalIntegrable 0 L)
        (((hA.add hB).const_mul 2).intervalIntegrable 0 L)
        (fun t ht => ph5 jg.le ht)
    _ = 2 * ((∫ t : ℝ in 0..L, Real.exp (-scale * t)) +
        ∫ t : ℝ in 0..L, Real.exp (-scale * (L - t))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hA.intervalIntegrable 0 L) (hB.intervalIntegrable 0 L)]
    _ ≤ 2 * (1 / scale + 1 / scale) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (ioG jg) (ph6 jg))
        (by norm_num)
    _ = 4 / scale := by ring
theorem wog (L scale t : ℝ) :
    deriv (cutoff L scale) t ^ 2 ≤
      2 * scale ^ 2 * (Real.exp (-(2 * scale) * t) + Real.exp (-(2 * scale) * (L - t))) := by
  rw [(woe L scale t).deriv]
  have hA : Real.exp (-(2 * scale) * t) = Real.exp (-scale * t) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hB : Real.exp (-(2 * scale) * (L - t)) = Real.exp (-scale * (L - t)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hA, hB]
  nlinarith [sq_nonneg (scale * (Real.exp (-scale * t) + Real.exp (-scale * (L - t))))]
theorem woh {L scale : ℝ} (hL : 0 ≤ L) (jg : 0 < scale) :
    (∫ t : ℝ in 0..L, deriv (cutoff L scale) t ^ 2) ≤ 2 * scale := by
  have hA : Continuous (fun t : ℝ => Real.exp (-(2 * scale) * t)) := by fun_prop
  have hB : Continuous (fun t : ℝ => Real.exp (-(2 * scale) * (L - t))) := by fun_prop
  have hd := (jLS L scale).continuous_deriv (by simp)
  have ph7 : 0 < 2 * scale := by positivity
  calc
    (∫ t : ℝ in 0..L, deriv (cutoff L scale) t ^ 2) ≤
        ∫ t : ℝ in 0..L,
          2 * scale ^ 2 * (Real.exp (-(2 * scale) * t) + Real.exp (-(2 * scale) * (L - t))) :=
      intervalIntegral.integral_mono_on hL ((hd.pow 2).intervalIntegrable 0 L)
        (((hA.add hB).const_mul (2 * scale ^ 2)).intervalIntegrable 0 L)
        (fun t _ => wog L scale t)
    _ = 2 * scale ^ 2 * ((∫ t : ℝ in 0..L, Real.exp (-(2 * scale) * t)) +
        ∫ t : ℝ in 0..L, Real.exp (-(2 * scale) * (L - t))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hA.intervalIntegrable 0 L) (hB.intervalIntegrable 0 L)]
    _ ≤ 2 * scale ^ 2 * (1 / (2 * scale) + 1 / (2 * scale)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (ioG ph7) (ph6 ph7))
        (by positivity)
    _ = 2 * scale := by field_simp; ring
end Poincare.ioF
end
end
section
set_option maxHeartbeats 1600000
open scoped BigOperators Matrix
noncomputable section
namespace PoincareMT.anS
variable {V F ι κ : Type*} [Qa V] [Qj ℝ V]
  [Qa F] [Qb ℝ F]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
theorem o9B
    (e : Qy κ ℝ V) (b : Module.Basis ι ℝ V) (i j : ι) :
    (∑ r, b.repr (e r) i * b.repr (e r) j) = (Matrix.gram ℝ b)⁻¹ i j := by
  let C : Matrix κ ι ℝ := e.toBasis.toMatrix b
  let D : Matrix ι κ ℝ := b.toMatrix e.toBasis
  have hCD : C * D = 1 := e.toBasis.toMatrix_mul_toMatrix_flip b
  have hDC : D * C = 1 := b.toMatrix_mul_toMatrix_flip e.toBasis
  have hC : (Matrix.of fun r a => e.repr (b a) r) = C := by
    ext r a
    simp only [Matrix.of_apply, C, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply]
  have hG : Matrix.gram ℝ b = Cᵀ * C := by
    simpa only [hC, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.gram_eq_conjTranspose_mul e b)
  have hleft : (D * Dᵀ) * Matrix.gram ℝ b = 1 := by
    calc
      (D * Dᵀ) * Matrix.gram ℝ b = (D * Dᵀ) * (Cᵀ * C) := by rw [hG]
      _ = D * (Dᵀ * Cᵀ) * C := by simp only [Matrix.mul_assoc]
      _ = D * (C * D)ᵀ * C := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hCD, Matrix.transpose_one, Matrix.mul_one, hDC]
  have hinv : (Matrix.gram ℝ b)⁻¹ = D * Dᵀ := Matrix.inv_eq_left_inv hleft
  have hentry := congrArg (fun A : Matrix ι ι ℝ => A i j) hinv
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, D, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis] using hentry.symm
theorem o8l
    (e : Qy κ ℝ V) (b : Module.Basis ι ℝ V)
    (A : V →L[ℝ] V →L[ℝ] F) :
    (∑ r, A (e r) (e r)) =
      ∑ i, ∑ j, (Matrix.gram ℝ b)⁻¹ i j • A (b i) (b j) := by
  have hexpand (v w : V) :
      A v w = ∑ i, ∑ j, (b.repr v i * b.repr w j) • A (b i) (b j) := by
    calc
      A v w = A (∑ i, b.repr v i • b i) (∑ j, b.repr w j • b j) := by
        rw [b.sum_repr, b.sum_repr]
      _ = _ := by
        simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
          ContinuousLinearMap.smul_apply, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  calc
    (∑ r, A (e r) (e r)) =
        ∑ r, ∑ i, ∑ j, (b.repr (e r) i * b.repr (e r) j) • A (b i) (b j) := by
      exact Finset.sum_congr rfl fun r _ => hexpand (e r) (e r)
    _ = ∑ i, ∑ j, (∑ r, b.repr (e r) i * b.repr (e r) j) • A (b i) (b j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_smul.symm
    _ = _ := by
      simp only [o9B e b]
end PoincareMT.anS
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace PoincareMT.csk
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
theorem vRG {k : ℕ∞ω} {f : E → F}
    {p : E → Qv ℝ E F} {s t : Set E}
    (hs : IsClosed s) (ht : IsClosed t)
    (hfs : Qo k f p s)
    (hft : Qo k f p t) :
    Qo k f p (s ∪ t) := by
  classical
  constructor
  · intro x hx
    exact hx.elim (hfs.zero_eq x) (hft.zero_eq x)
  · intro m hm x _
    apply HasFDerivWithinAt.union
    · by_cases hx : x ∈ s
      · exact hfs.fderivWithin m hm x hx
      · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [hs.closure_eq] using hx)
    · by_cases hx : x ∈ t
      · exact hft.fderivWithin m hm x hx
      · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [ht.closure_eq] using hx)
  · intro m hm
    exact (hfs.cont m hm).union_of_isClosed (hft.cont m hm) hs ht
theorem vRH {k : ℕ∞ω} {ι : Type*} (u : Finset ι)
    {f : ι → E → F} {p : ι → E → Qv ℝ E F} {s : Set E}
    (hf : ∀ i ∈ u, Qo k (f i) (p i) s) :
    Qo k (fun x => ∑ i ∈ u, f i x)
      (fun x m => ∑ i ∈ u, p i x m) s := by
  constructor
  · intro x hx
    simp only [ContinuousMultilinearMap.curry0_apply, ContinuousMultilinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun i hi => (hf i hi).zero_eq x hx)
  · intro m hm x hx
    have hder : HasFDerivWithinAt (fun y => ∑ i ∈ u, p i y m)
        (∑ i ∈ u, (p i x m.succ).curryLeft) s x :=
      HasFDerivWithinAt.fun_sum (fun i hi => (hf i hi).fderivWithin m hm x hx)
    apply hder.congr_fderiv
    ext v w
    simp only [ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.sum_apply,
      ContinuousLinearMap.sum_apply]
  · intro m hm
    exact continuousOn_finsetSum u (fun i hi => (hf i hi).cont m hm)
theorem vRI {k : ℕ∞ω} {f : E → F}
    {p : E → Qv ℝ E F} {s : Set E}
    (hf : Qo k f p s) (c : ℝ) :
    Qo k (fun x => c • f x) (fun x m => c • p x m) s := by
  constructor
  · intro x hx
    simpa only [ContinuousMultilinearMap.curry0_apply, ContinuousMultilinearMap.smul_apply] using
      congrArg (fun v : F => c • v) (hf.zero_eq x hx)
  · intro m hm x hx
    have hder : HasFDerivWithinAt (fun y => c • p y m)
        (c • (p x m.succ).curryLeft) s x :=
      (hf.fderivWithin m hm x hx).const_smul c
    apply hder.congr_fderiv
    ext v w
    simp only [ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.smul_apply,
      ContinuousLinearMap.smul_apply]
  · intro m hm
    exact (hf.cont m hm).const_smul c
theorem vRJ {k : ℕ∞} {f g : E → F}
    {p q : E → Qv ℝ E F} {s t : Set E}
    [DecidablePred (· ∈ s)]
    (hs : IsClosed s) (ht : IsClosed t) (hcover : s ∪ t = univ)
    (hf : Qo k f p s) (hg : Qo k g q t)
    (hmatch : ∀ x ∈ s ∩ t, ∀ m : ℕ, m ≤ k → p x m = q x m) :
    Qn ℝ k (s.piecewise f g) := by
  classical
  let r : E → Qv ℝ E F := s.piecewise p q
  have hvalue (x : E) (hx : x ∈ s ∩ t) : f x = g x := by
    rw [← hf.zero_eq x hx.1, ← hg.zero_eq x hx.2, hmatch x hx 0 (by simp)]
  have hf' : Qo k (s.piecewise f g) r s := by
    apply (hf.congr (fun x hx => by simp [hx])).congr_series
    intro m hm x hx
    simp [r, hx]
  have hg' : Qo k (s.piecewise f g) r t := by
    have d6f : Qo k (s.piecewise f g) q t := by
      apply hg.congr
      intro x hx
      by_cases hxs : x ∈ s
      · simpa only [Set.piecewise_eq_of_mem s f g hxs] using hvalue x ⟨hxs, hx⟩
      · simp [hxs]
    apply d6f.congr_series
    intro m hm x hx
    by_cases hxs : x ∈ s
    · simpa only [r, Set.piecewise_eq_of_mem s p q hxs] using
        (hmatch x ⟨hxs, hx⟩ m (by exact_mod_cast hm)).symm
    · simp [r, hxs]
  have ahv := vRG hs ht hf' hg'
  rw [hcover] at ahv
  exact contDiffOn_univ.mp ahv.contDiffOn
def boO (k : ℕ) (j : Fin (k + 1)) : ℝ := -((j : ℕ) + 1 : ℝ)
theorem lzt (k : ℕ) (j : Fin (k + 1)) : boO k j < 0 := by
  dsimp [boO]
  apply neg_lt_zero.mpr
  positivity
theorem vRK (k : ℕ) : Function.Injective (boO k) := by
  intro i j hij
  apply Fin.ext
  dsimp [boO] at hij
  have hcast : (i : ℝ) = (j : ℝ) := by linarith
  exact_mod_cast hcast
theorem jqU (k : ℕ) :
    ∃ c : Fin (k + 1) → ℝ, ∀ m : Fin (k + 1),
      ∑ j, c j * boO k j ^ (m : ℕ) = 1 := by
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    (Matrix.vandermonde (boO k)).transpose
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (vRK k)
  let c : Fin (k + 1) → ℝ := A⁻¹ *ᵥ fun _ => 1
  have hc : A *ᵥ c = fun _ => 1 := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  refine ⟨c, fun m => ?_⟩
  simpa only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.vandermonde_apply, mul_comm] using congrFun hc m
def b1J (a : ℝ) : (ℝ × E) →L[ℝ] ℝ × E :=
  (a • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)
@[simp] theorem ojj (a : ℝ) (x : ℝ × E) :
    b1J a x = (a * x.1, x.2) := rfl
@[simp] theorem vRL (a : ℝ) (x : E) :
    b1J a (0, x) = (0, x) := by simp
theorem vRM {m : ℕ}
    (A : (ℝ × E) [×m]→L[ℝ] F) (a : ℝ) (v : Fin m → ℝ × E) :
    A (fun i => b1J a (v i)) =
      ∑ s : Finset (Fin m), a ^ s.card •
        A (s.piecewise (fun i => ((v i).1, (0 : E))) (fun i => (0, (v i).2))) := by
  classical
  let vt : Fin m → ℝ × E := fun i => ((v i).1, 0)
  let vx : Fin m → ℝ × E := fun i => (0, (v i).2)
  have hsplit : (fun i => b1J a (v i)) = (fun i => a • vt i) + vx := by
    funext i
    ext <;> simp [vt, vx]
  rw [hsplit, A.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have aqP : s.piecewise (fun i => a • vt i) vx =
      fun i => (if i ∈ s then a else 1) • s.piecewise vt vx i := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [aqP, A.map_smul_univ]
  congr 1
  simp
theorem vRN {k m : ℕ} (hm : m ≤ k)
    (c : Fin (k + 1) → ℝ)
    (hc : ∀ l : Fin (k + 1), ∑ j, c j * boO k j ^ (l : ℕ) = 1)
    (A : (ℝ × E) [×m]→L[ℝ] F) :
    (∑ j, c j • A.compContinuousLinearMap (fun _ => b1J (boO k j))) = A := by
  classical
  ext v
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp_rw [vRM, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have b0k (s : Finset (Fin m)) : ∑ j, c j * boO k j ^ s.card = 1 := by
    have hcard : s.card ≤ m := by simpa using s.card_le_univ
    exact hc ⟨s.card, Nat.lt_succ_of_le (hcard.trans hm)⟩
  simp_rw [b0k, one_smul]
  rw [← A.map_add_univ]
  congr 1
  funext i
  ext <;> simp
def cR5 (E : Type*) : Set (ℝ × E) := Ici 0 ×ˢ univ
def jHI (E : Type*) : Set (ℝ × E) := Iic 0 ×ˢ univ
theorem vRO : cR5 E ∪ jHI E = univ := by
  ext x
  simp only [cR5, jHI, mem_union, mem_prod, mem_Ici, mem_Iic,
    mem_univ, and_true, iff_true]
  exact le_total 0 x.1
def bWe {k : ℕ} (c : Fin (k + 1) → ℝ) (f : ℝ × E → F) : ℝ × E → F := by
  classical
  exact (cR5 E).piecewise f
    (fun x => ∑ j, c j • f (b1J (boO k j) x))
theorem eLL {k : ℕ} (c : Fin (k + 1) → ℝ) (f : ℝ × E → F) :
    EqOn (bWe c f) f (cR5 E) := by
  classical
  intro x hx
  simp [bWe, hx]
theorem fdb {k : ℕ} (c : Fin (k + 1) → ℝ)
    (f : ℝ × E → F) {x : ℝ × E} (hx : x.1 < 0) :
    bWe c f x = ∑ j, c j • f (b1J (boO k j) x) := by
  classical
  have hx' : x ∉ cR5 E := by
    simpa only [cR5, mem_prod, mem_Ici, mem_univ, and_true] using not_le.mpr hx
  simp [bWe, hx']
theorem o4H (k : ℕ) (c : Fin (k + 1) → ℝ)
    (hc : ∀ m : Fin (k + 1), ∑ j, c j * boO k j ^ (m : ℕ) = 1)
    (f : ℝ × E → F)
    (hf : Qh ℝ k f (cR5 E)) :
    Qn ℝ k (bWe c f) := by
  classical
  let p : (ℝ × E) → Qv ℝ (ℝ × E) F :=
    ftaylorSeriesWithin ℝ f (cR5 E)
  have hp : Qo k f p (cR5 E) :=
    hf.ftaylorSeriesWithin ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)
  let g : ℝ × E → F := fun x => ∑ j, c j • f (b1J (boO k j) x)
  let q : (ℝ × E) → Qv ℝ (ℝ × E) F := fun x m =>
    ∑ j, c j • (p (b1J (boO k j) x) m).compContinuousLinearMap
      (fun _ => b1J (boO k j))
  have hq : Qo k g q (jHI E) := by
    apply vRH Finset.univ
    intro j _
    apply (vRI
      (hp.compContinuousLinearMap (b1J (boO k j))) (c j)).mono
    intro x hx
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (lzt k j).le hx.1, mem_univ _⟩
  have hmatch : ∀ x ∈ cR5 E ∩ jHI E,
      ∀ m : ℕ, m ≤ (k : ℕ∞) → p x m = q x m := by
    intro x hx m hm
    have htime : x.1 = 0 := le_antisymm hx.2.1 hx.1.1
    have jg (j : Fin (k + 1)) : b1J (boO k j) x = x := by
      ext <;> simp [htime]
    change p x m = ∑ j, c j • (p (b1J (boO k j) x) m).compContinuousLinearMap
      (fun _ => b1J (boO k j))
    simp_rw [jg]
    exact (vRN (by exact_mod_cast hm) c hc (p x m)).symm
  exact vRJ (isClosed_Ici.prod isClosed_univ)
    (isClosed_Iic.prod isClosed_univ) vRO hp hq hmatch
theorem vRP (k : ℕ) (f : ℝ × E → F)
    (hf : Qh ℝ k f (cR5 E)) :
    ∃ g : ℝ × E → F, Qn ℝ k g ∧ EqOn g f (cR5 E) := by
  obtain ⟨c, hc⟩ := jqU k
  exact ⟨bWe c f, o4H k c hc f hf,
    eLL c f⟩
theorem vRQ [FiniteDimensional ℝ E]
    (k : ℕ) (f : ℝ × E → F) {V : Set (ℝ × E)} (hV : IsOpen V)
    (hf : Qh ℝ k f (cR5 E ∩ V)) (p : E) (hp : (0, p) ∈ V) :
    ∃ g : ℝ × E → F, Qn ℝ k g ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ), p), 0 ≤ z.1 → g z = f z := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hp)
  let β : Jh ((0 : ℝ), p) :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hβV : tsupport β ⊆ V := by
    rw [β.tsupport_eq]
    intro z hz
    apply hsub
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by dsimp [β]; linarith)
  let H : ℝ × E → F := fun z => β z • f z
  have hH : Qh ℝ k H (cR5 E) := by
    intro z hz
    by_cases hzβ : z ∈ tsupport β
    · have hlocal : ContDiffWithinAt ℝ k f (cR5 E) z :=
        (contDiffWithinAt_inter (hV.mem_nhds (hβV hzβ))).mp (hf z ⟨hz, hβV hzβ⟩)
      exact β.contDiffAt.contDiffWithinAt.smul hlocal
    · have hzero : Ql ℝ k H z := by
        apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hzβ] with y hy
        simp only [H, hy, Pi.zero_apply, zero_smul]
      exact hzero.contDiffWithinAt
  obtain ⟨g, hg, hgeq⟩ := vRP k H hH
  refine ⟨g, hg, ?_⟩
  filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), p) β.rIn_pos] with z hz htime
  rw [hgeq ⟨htime, mem_univ _⟩]
  change β z • f z = f z
  rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_smul]
theorem vRR {k : ℕ}
    (c : Fin (k + 1) → ℝ) {f g : ℝ × E → F} {p : E}
    (hfg : ∀ᶠ z in 𝓝 ((0 : ℝ), p), 0 ≤ z.1 → f z = g z) :
    bWe c f =ᶠ[𝓝 ((0 : ℝ), p)] bWe c g := by
  classical
  have abK : ∀ j : Fin (k + 1), ∀ᶠ z in 𝓝 ((0 : ℝ), p),
      0 ≤ (b1J (boO k j) z).1 →
        f (b1J (boO k j) z) =
          g (b1J (boO k j) z) := by
    intro j
    have ht : Tendsto (b1J (boO k j) : ℝ × E → ℝ × E)
        (𝓝 ((0 : ℝ), p)) (𝓝 ((0 : ℝ), p)) := by
      have hcont : Qu (b1J (boO k j) : ℝ × E → ℝ × E)
          ((0 : ℝ), p) := (b1J (boO k j)).continuous.continuousAt
      simpa only [vRL] using hcont.tendsto
    exact ht.eventually hfg
  filter_upwards [hfg, Filter.eventually_all.mpr abK] with z hz hzs
  by_cases htime : 0 ≤ z.1
  · rw [eLL c f ⟨htime, mem_univ _⟩,
      eLL c g ⟨htime, mem_univ _⟩]
    exact hz htime
  · have hneg : z.1 < 0 := lt_of_not_ge htime
    rw [fdb c f hneg, fdb c g hneg]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun v : F => c j • v)
      (hzs j (mul_nonneg_of_nonpos_of_nonpos (lzt k j).le hneg.le))
theorem vRS [FiniteDimensional ℝ E]
    (k : ℕ) (c : Fin (k + 1) → ℝ)
    (hc : ∀ m : Fin (k + 1), ∑ j, c j * boO k j ^ (m : ℕ) = 1)
    (f : ℝ × E → F) {V : Set (ℝ × E)} (hV : IsOpen V)
    (hf : Qh ℝ k f (cR5 E ∩ V)) (p : E) (hp : (0, p) ∈ V) :
    Ql ℝ k (bWe c f) (0, p) := by
  obtain ⟨g, hg, hgeq⟩ := vRQ k f hV hf p hp
  apply (o4H k c hc g hg.contDiffOn).contDiffAt.congr_of_eventuallyEq
  exact vRR c
    (hgeq.mono (fun _ h htime => (h htime).symm))
theorem k0n [FiniteDimensional ℝ E]
    (k : ℕ) (c : Fin (k + 1) → ℝ)
    (hc : ∀ m : Fin (k + 1), ∑ j, c j * boO k j ^ (m : ℕ) = 1)
    (f : ℝ × E → F) {T : ℝ} (hT : 0 < T) {A : Set E} (hA : IsOpen A)
    (hf : Qh ℝ k f (Ico 0 T ×ˢ A)) :
    Qh ℝ k (bWe c f)
      (Ioo (-T / ((k : ℝ) + 1)) T ×ˢ A) := by
  classical
  apply (isOpen_Ioo.prod hA).contDiffOn_iff.mpr
  intro ⟨t, x⟩ ht
  rcases lt_trichotomy t 0 with hneg | hzero | hpos
  · have hkpos : 0 < (k : ℝ) + 1 := by positivity
    have hbound : ((k : ℝ) + 1) * (-t) < T := by
      have h := (div_lt_iff₀ hkpos).mp ht.1.1
      nlinarith
    have abK (j : Fin (k + 1)) : b1J (boO k j) (t, x) ∈
        Ioo 0 T ×ˢ A := by
      have hj : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_of_lt j.is_lt
      refine ⟨⟨mul_pos_of_neg_of_neg (lzt k j) hneg, ?_⟩, ht.2⟩
      calc
        boO k j * t = ((j : ℝ) + 1) * (-t) := by
          dsimp [boO]
          ring
        _ ≤ ((k : ℝ) + 1) * (-t) :=
          mul_le_mul_of_nonneg_right hj (neg_nonneg.mpr hneg.le)
        _ < T := hbound
    have hsum : Ql ℝ k
        (fun z : ℝ × E => ∑ j, c j • f (b1J (boO k j) z)) (t, x) := by
      apply ContDiffAt.sum
      intro j _
      have hfj : Ql ℝ k f (b1J (boO k j) (t, x)) :=
        hf.contDiffAt (prod_mem_nhds (Ico_mem_nhds_iff.mpr (abK j).1)
          (hA.mem_nhds (abK j).2))
      have vRT : Qn ℝ k
          (b1J (boO k j) : (ℝ × E) → ℝ × E) :=
        (b1J (boO k j) : (ℝ × E) →L[ℝ] ℝ × E).contDiff
      exact (hfj.comp (t, x) vRT.contDiffAt).const_smul (c j)
    apply hsum.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hneg] with z hz
    exact fdb c f hz
  · subst t
    have hf0 : Qh ℝ k f (cR5 E ∩ (Iio T ×ˢ A)) :=
      hf.mono (fun _ hz => ⟨⟨hz.1.1, hz.2.1⟩, hz.2.2⟩)
    exact vRS k c hc f
      (isOpen_Iio.prod hA) hf0 x ⟨hT, ht.2⟩
  · have hft : Ql ℝ k f (t, x) :=
      hf.contDiffAt (prod_mem_nhds (Ico_mem_nhds_iff.mpr ⟨hpos, ht.1.2⟩)
        (hA.mem_nhds ht.2))
    apply hft.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hpos] with z hz
    exact eLL c f ⟨hz.le, mem_univ _⟩
theorem tMy [FiniteDimensional ℝ E]
    (k : ℕ) (c : Fin (k + 1) → ℝ)
    (hc : ∀ m : Fin (k + 1), ∑ j, c j * boO k j ^ (m : ℕ) = 1)
    (f : ℝ × E → F) {T : ℝ} (hT : 0 < T)
    (hf : Qh ℝ k f (Ico 0 T ×ˢ univ)) :
    Qh ℝ k (bWe c f)
      (Ioo (-T / ((k : ℝ) + 1)) T ×ˢ univ) :=
  k0n k c hc f hT isOpen_univ hf
end PoincareMT.csk
end
end
section
set_option autoImplicit true
namespace Poincare.aPh
open Set
noncomputable def bhM (t x : ℝ) : ℝ :=
  x * (Real.log x + Real.log (1 + t) - 3)
theorem qaG (t : ℝ) : Qs (bhM t) := by
  convert! Real.continuous_mul_log.add
    (continuous_id.mul_const (Real.log (1 + t) - 3)) using 1
  ext x
  dsimp [bhM]
  ring
theorem j1u (t : ℝ) :
    StrictConvexOn ℝ (Ici 0) (bhM t) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := Real.strictConvexOn_mul_log.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, bhM] at *
  nlinarith
theorem yT9 (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Qe (bhM t) (Real.log x + Real.log (1 + t) - 2) x := by
  convert! (Real.hasDerivAt_mul_log hx).add
    ((hasDerivAt_id x).mul_const (Real.log (1 + t) - 3)) using 1
  · ext y
    dsimp [bhM]
    ring
  · ring
theorem qaH :
    ∃ x : ℝ, Real.exp 2 < x ∧ bhM 0 x = -3 := by
  have he : (3 : ℝ) < Real.exp 2 := by
    convert Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num) using 1
    norm_num
  have hab : Real.exp (2 : ℝ) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
  have hmem : (-3 : ℝ) ∈ Icc (bhM 0 (Real.exp 2))
      (bhM 0 (Real.exp 3)) := by
    simp only [bhM, Real.log_exp, add_zero, Real.log_one]
    constructor <;> linarith
  obtain ⟨x, hx, hroot⟩ :=
    intermediate_value_Icc hab (qaG 0).continuousOn hmem
  refine ⟨x, ?_, hroot⟩
  have hne : Real.exp 2 ≠ x := by
    rintro rfl
    simp only [bhM, Real.log_exp, add_zero, Real.log_one] at hroot
    linarith
  exact lt_of_le_of_ne hx.1 hne
noncomputable def gL1 : ℝ := Classical.choose qaH
theorem j1v : Real.exp 2 < gL1 ∧ bhM 0 gL1 = -3 :=
  Classical.choose_spec qaH
theorem j1w : 0 < gL1 :=
  (Real.exp_pos 2).trans j1v.1
noncomputable def cutoff (t : ℝ) : ℝ := gL1 / (1 + t)
theorem mhm {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    bhM t (x / (1 + t)) = bhM 0 x / (1 + t) := by
  have hc : 0 < 1 + t := by linarith
  simp only [bhM, Real.log_div hx.ne' hc.ne', add_zero, Real.log_one]
  ring
theorem ed3 {t : ℝ} (ht : 0 ≤ t) : 0 < cutoff t :=
  div_pos j1w (by linarith)
theorem qaI {t : ℝ} (ht : 0 ≤ t) : 1 / (1 + t) < cutoff t := by
  have hbase : (1 : ℝ) < gL1 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith [j1v.1]
  exact (div_lt_div_iff_of_pos_right (by linarith : 0 < 1 + t)).mpr hbase
theorem fpN {t : ℝ} (ht : 0 ≤ t) :
    bhM t (cutoff t) = -3 / (1 + t) := by
  rw [cutoff, mhm ht j1w, j1v.2]
theorem mhn {t : ℝ} (ht : 0 ≤ t) :
    bhM t (1 / (1 + t)) = -3 / (1 + t) := by
  rw [mhm ht (by norm_num : (0 : ℝ) < 1)]
  norm_num [bhM]
theorem gKi {t : ℝ} (ht : 0 ≤ t) :
    1 / (1 + t) < cutoff t ∧
      bhM t (cutoff t) = -3 / (1 + t) ∧
      ∀ x : ℝ, 1 / (1 + t) < x →
        bhM t x = -3 / (1 + t) → x = cutoff t := by
  refine ⟨qaI ht, fpN ht, ?_⟩
  intro x hx hroot
  have fO : 0 < 1 / (1 + t) := by positivity
  have hc := qaI ht
  rcases lt_trichotomy x (cutoff t) with hlt | heq | hgt
  · have h := (j1u t).lt_on_openSegment
      fO.le (ed3 ht).le hc.ne
      (show x ∈ openSegment ℝ (1 / (1 + t)) (cutoff t) by
        rw [openSegment_eq_Ioo hc]
        exact ⟨hx, hlt⟩)
    rw [hroot, mhn ht, fpN ht, max_self] at h
    exact (lt_irrefl _ h).elim
  · exact heq
  · have h := (j1u t).lt_on_openSegment
      fO.le (fO.trans hx).le hx.ne
      (show cutoff t ∈ openSegment ℝ (1 / (1 + t)) x by
        rw [openSegment_eq_Ioo hx]
        exact ⟨hc, hgt⟩)
    rw [fpN ht, mhn ht, hroot, max_self] at h
    exact (lt_irrefl _ h).elim
theorem mho {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (bhM t) (Ici (cutoff t)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (qaG t).continuousOn
  intro x hx
  have j8 : cutoff t ≤ x := interior_subset hx
  have hxpos : 0 < x := (ed3 ht).trans_le j8
  rw [(yT9 t hxpos.ne').deriv]
  have hlog : 2 < Real.log gL1 := by
    have := Real.log_lt_log (Real.exp_pos 2) j1v.1
    simpa only [Real.log_exp] using this
  have hle := Real.log_le_log (ed3 ht) j8
  rw [cutoff, Real.log_div j1w.ne' (by linarith : 1 + t ≠ 0)] at hle
  linarith
def b2C (t : ℝ) : Set (ℝ × ℝ) :=
  {p | -3 / (1 + t) ≤ p.1 ∧ (cutoff t ≤ p.2 → bhM t p.2 ≤ p.1)}
noncomputable def cT1 (t X : ℝ) : ℝ :=
  bhM t (max (cutoff t) X)
theorem yUa {t : ℝ} (ht : 0 ≤ t) :
    Monotone (cT1 t) := by
  intro x y hxy
  exact (mho ht).monotoneOn
    (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
    (max_le_max_left _ hxy)
theorem yUb {t : ℝ} (ht : 0 ≤ t) :
    ConvexOn ℝ univ (cT1 t) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have hcx := le_max_left (cutoff t) x
  have hcy := le_max_left (cutoff t) y
  have yUc := le_max_right (cutoff t) x
  have yUd := le_max_right (cutoff t) y
  have aPp : cutoff t ≤ a * max (cutoff t) x + b * max (cutoff t) y := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hcx ha)
      (mul_le_mul_of_nonneg_left hcy hb)
    rwa [← add_mul, hab, one_mul] at h
  have hmax : max (cutoff t) (a * x + b * y) ≤
      a * max (cutoff t) x + b * max (cutoff t) y := by
    apply max_le aPp
    exact add_le_add (mul_le_mul_of_nonneg_left yUc ha)
      (mul_le_mul_of_nonneg_left yUd hb)
  change bhM t (max (cutoff t) (a * x + b * y)) ≤
    a * bhM t (max (cutoff t) x) + b * bhM t (max (cutoff t) y)
  calc
    _ ≤ bhM t (a * max (cutoff t) x + b * max (cutoff t) y) :=
      (mho ht).monotoneOn
        (mem_Ici.mpr (le_max_left _ _)) aPp hmax
    _ ≤ _ := (j1u t).convexOn.2
      ((ed3 ht).le.trans hcx) ((ed3 ht).le.trans hcy) ha hb hab
theorem eyW {t S X : ℝ} (ht : 0 ≤ t) :
    (S, X) ∈ b2C t ↔ cT1 t X ≤ S := by
  change (-3 / (1 + t) ≤ S ∧ (cutoff t ≤ X → bhM t X ≤ S)) ↔
    bhM t (max (cutoff t) X) ≤ S
  by_cases hX : cutoff t ≤ X
  · rw [max_eq_right hX]
    constructor
    · exact fun h => h.2 hX
    · intro h
      refine ⟨?_, fun _ => h⟩
      rw [← fpN ht]
      exact ((mho ht).monotoneOn (mem_Ici.mpr (le_refl _)) hX hX).trans h
  · rw [max_eq_left (le_of_not_ge hX), fpN ht]
    simp only [hX, false_implies, and_true]
theorem yUe {t : ℝ} (ht : 0 ≤ t) :
    Convex ℝ (b2C t) := by
  intro p hp q hq a b ha hb hab
  rw [eyW ht] at hp hq
  apply (eyW ht).mpr
  change cT1 t (a * p.2 + b * q.2) ≤ a * p.1 + b * q.1
  exact ((yUb ht).2 (mem_univ _) (mem_univ _) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))
theorem qaJ {t S X Y : ℝ} (ht : 0 ≤ t)
    (h : (S, X) ∈ b2C t) (hYX : Y ≤ X) :
    (S, Y) ∈ b2C t := by
  rw [eyW ht] at h ⊢
  exact (yUa ht hYX).trans h
end Poincare.aPh
end
section
set_option autoImplicit true
namespace Poincare
theorem yUR {R X t : ℝ}
    (ht : 0 ≤ t)
    (ab5 : 0 < X → 2 * X * (Real.log X + Real.log (1 + t) - 3) ≤ R) :
    X ≤ max R (Real.exp 4) := by
  by_cases hX : X ≤ Real.exp 4
  · exact hX.trans (le_max_right _ _)
  have cBf : 0 < X := (Real.exp_pos 4).trans (lt_of_not_ge hX)
  have afpi : 4 ≤ Real.log X := by
    simpa using (Real.log_le_log_iff (Real.exp_pos 4) cBf).mpr
      (le_of_not_ge hX)
  have kWL : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hR : X ≤ R := by
    have := ab5 cBf
    nlinarith
  exact hR.trans (le_max_left _ _)
theorem p72 {k1 k2 k3 N R R₀ K : ℝ}
    (h12 : k2 ≤ k1) (h23 : k3 ≤ k2)
    (hscalar : R = 2 * (k1 + k2 + k3))
    (hnorm : N ^ 2 = 4 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2))
    (hR : R ≤ R₀) (hR₀ : R₀ ≤ K) (hK : 0 ≤ K) (hk3 : -K ≤ k3) :
    N ≤ 13 * K := by
  have h1 : -3 * K ≤ k1 ∧ k1 ≤ 3 * K := by constructor <;> linarith
  have h2 : -3 * K ≤ k2 ∧ k2 ≤ 3 * K := by constructor <;> linarith
  have h3 : -3 * K ≤ k3 ∧ k3 ≤ 3 * K := by constructor <;> linarith
  have nSg := mul_nonneg (sub_nonneg.mpr h1.2) (by linarith : 0 ≤ 3 * K + k1)
  have hsq2 := mul_nonneg (sub_nonneg.mpr h2.2) (by linarith : 0 ≤ 3 * K + k2)
  have hsq3 := mul_nonneg (sub_nonneg.mpr h3.2) (by linarith : 0 ≤ 3 * K + k3)
  nlinarith [sq_nonneg (N - 13 * K)]
theorem jOH {k1 k2 k3 N R R₀ t : ℝ}
    (ht : 0 ≤ t) (h12 : k2 ≤ k1) (h23 : k3 ≤ k2)
    (hscalar : R = 2 * (k1 + k2 + k3))
    (hnorm : N ^ 2 = 4 * (k1 ^ 2 + k2 ^ 2 + k3 ^ 2))
    (hR : R ≤ R₀)
    (ab5 : 0 < max (-k3) 0 →
      2 * max (-k3) 0 * (Real.log (max (-k3) 0) + Real.log (1 + t) - 3) ≤ R) :
    N ≤ 13 * max R₀ (Real.exp 4) := by
  have hX := yUR ht ab5
  have hK : 0 ≤ max R₀ (Real.exp 4) :=
    (Real.exp_pos 4).le.trans (le_max_right _ _)
  have hneg : -k3 ≤ max R₀ (Real.exp 4) :=
    (le_max_left _ _).trans (hX.trans (max_le_max_right _ hR))
  exact p72 h12 h23 hscalar hnorm hR
    (le_max_left _ _) hK (by linarith)
end Poincare
end
section
set_option autoImplicit true
namespace Poincare
section yT3
variable {E : Type*} [Qa E] [Qj ℝ E]
  [FiniteDimensional ℝ E]
theorem lom
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
  {n : ℕ} (hn : Module.finrank ℝ E = n) (v : E) :
    inner ℝ v (T v) =
      ∑ i, hT.eigenvalues hn i * (inner ℝ ((hT.eigenvectorBasis hn) i) v) ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map v (T v)]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial,
    hT.eigenvectorBasis_apply_self_apply hn]
  simp only [(hT.eigenvectorBasis hn).repr_apply_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring
theorem yT4
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) {v : E} (hv : ‖v‖ = 1) :
    ∑ i, (inner ℝ ((hT.eigenvectorBasis hn) i) v) ^ 2 = 1 := by
  simpa [hv] using (hT.eigenvectorBasis hn).sum_sq_inner_right v
theorem szo
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) :
    (∑ i, ‖T ((hT.eigenvectorBasis hn) i)‖ ^ 2) =
      ∑ i, (hT.eigenvalues hn i) ^ 2 := by
  simp_rw [hT.apply_eigenvectorBasis hn, norm_smul]
  simp
theorem nO5
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = 3) {v : E} (hv : ‖v‖ = 1) :
    hT.eigenvalues hn 2 ≤ inner ℝ v (T v) := by
  have hsq := yT4 hT hn hv
  rw [lom hT hn]
  calc
    hT.eigenvalues hn 2 =
        ∑ i, hT.eigenvalues hn 2 * (inner ℝ ((hT.eigenvectorBasis hn) i) v) ^ 2 := by
      rw [← Finset.mul_sum, hsq, mul_one]
    _ ≤ ∑ i, hT.eigenvalues hn i * (inner ℝ ((hT.eigenvectorBasis hn) i) v) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right
        (hT.eigenvalues_antitone hn (by omega)) (sq_nonneg _)
theorem nO6
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = 3) :
    ∃ v : E, ‖v‖ = 1 ∧ inner ℝ v (T v) = hT.eigenvalues hn 2 := by
  refine ⟨hT.eigenvectorBasis hn 2, (hT.eigenvectorBasis hn).orthonormal.1 2, ?_⟩
  rw [hT.apply_eigenvectorBasis hn 2, inner_smul_right]
  simp [(hT.eigenvectorBasis hn).orthonormal.1 2]
end yT3
end Poincare
end
section
open Set Topology Filter
universe u
namespace PoincareMT.aaH
theorem ljB
    {M : Type u} [Qc M] [ConnectedSpace M]
    {a b : ℝ} (hab : a < b) (f : ℝ → M → ℝ)
    (hf : ∀ t ∈ Icc a b, Qs (f t))
    (hlocal : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → ∀ y ∈ U, ∀ z ∈ U,
        0 < f s y → 0 < f t z)
    (p : M) (hp : 0 < f a p) : ∀ x : M, 0 < f b x := by
  let S : Set M := {x | ∃ t ∈ Ioo a b, 0 < f t x}
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨t, ht, htx⟩ := hx
    apply mem_of_superset ((isOpen_lt continuous_const (hf t ⟨ht.1.le, ht.2.le⟩)).mem_nhds htx)
    intro y hy
    exact ⟨t, ht, hy⟩
  have hSne : S.Nonempty := by
    obtain ⟨U, _, hpU, aE3⟩ := hlocal p
    refine ⟨p, (a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact aE3 a ((a + b) / 2) le_rfl (by linarith) (by linarith) p hpU p hpU hp
  have hSc : IsClosed S := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨U, hU, hxU, aE3⟩ := hlocal x
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff_nhds.mp hx U (hU.mem_nhds hxU)
    obtain ⟨t, ht, hty⟩ := hyS
    refine ⟨(t + b) / 2, ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, ?_⟩
    exact aE3 t ((t + b) / 2) ht.1.le (by linarith [ht.2]) (by linarith [ht.2])
      y hyU x hxU hty
  have fMR : S = univ := (show IsClopen S from ⟨hSc, hSo⟩).eq_univ hSne
  intro x
  have hxS : x ∈ S := by rw [fMR]; exact mem_univ x
  obtain ⟨t, ht, htx⟩ := hxS
  obtain ⟨U, _, hxU, aE3⟩ := hlocal x
  exact aE3 t b ht.1.le ht.2 le_rfl x hxU x hxU htx
end PoincareMT.aaH
end
section
open Set Topology Filter Polynomial
open scoped BigOperators
universe u
namespace PoincareMT.aaH
theorem ljF (s : ℝ) :
    deriv expNegInvGlue s = s⁻¹ ^ 2 * expNegInvGlue s := by
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) s).deriv
  simpa using h
theorem oLP (s : ℝ) :
    deriv (deriv expNegInvGlue) s =
      (s⁻¹ ^ 4 - 2 * s⁻¹ ^ 3) * expNegInvGlue s := by
  rw [show deriv expNegInvGlue = (fun x ↦ x⁻¹ ^ 2 * expNegInvGlue x) by
    funext x; exact ljF x]
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ 2 : ℝ[X]) s).deriv
  simp only [eval_X_pow, eval_mul, eval_sub, derivative_X_pow, eval_C] at h
  convert h using 1 <;> ring
set_option maxHeartbeats 1000000 in
theorem uZj
    {X : Type u} [Qc X] {K : Set X} (hK : Qm K)
    {q L G : X → ℝ} (hq : Qd q K) (hL : Qd L K)
    (hG : Qd G K) (hzero : ∀ x ∈ K, q x = 0 → 0 < G x) (b : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ K,
      (b - L x) * deriv expNegInvGlue (q x) -
          G x * deriv (deriv expNegInvGlue) (q x) ≤
        A * expNegInvGlue (q x) := by
  let P : X → ℝ := fun x ↦ (b - L x) * q x ^ 2 -
    (1 - 2 * q x) * G x
  let U : ℝ → Set K := fun A ↦ {x | q x < 0 ∨ P x < A * q x ^ 4}
  have hP : Qd P K := by
    have hcoef : Qd (fun x : X ↦ (1 : ℝ) - 2 * q x) K :=
      continuousOn_const.sub (continuousOn_const.mul hq)
    exact ((continuousOn_const.sub hL).mul (hq.pow 2)).sub
      (hcoef.mul hG)
  have hUo (A : ℝ) (hA : 0 < A) : IsOpen (U A) := by
    change IsOpen ({x : K | q x < 0} ∪ {x : K | P x < A * q x ^ 4})
    exact (isOpen_lt hq.domRestrict continuous_const).union
      (isOpen_lt hP.domRestrict ((continuousOn_const.mul (hq.pow 4)).domRestrict))
  have hcover : (Set.univ : Set K) ⊆ ⋃ A : {a : ℝ // 0 < a}, U A := by
    intro x _
    by_cases hx : q x < 0
    · exact mem_iUnion.2 ⟨⟨1, zero_lt_one⟩, Or.inl hx⟩
    by_cases hq0 : q x = 0
    · have hneg : P x < 0 := by
        simpa [P, hq0] using (neg_lt_zero.mpr (hzero x x.property hq0))
      exact mem_iUnion.2 ⟨⟨1, zero_lt_one⟩, Or.inr (by simpa [hq0] using hneg)⟩
    · have hqpos : 0 < q x := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hq0)
      let c : ℝ := max 1 (P x / q x ^ 4 + 1)
      have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hratio : P x < c * q x ^ 4 := by
        have hq4 : 0 < q x ^ 4 := pow_pos hqpos 4
        have hc' : P x / q x ^ 4 < c := lt_of_lt_of_le
          (by nlinarith [show (0 : ℝ) < 1 from zero_lt_one])
          (le_max_right _ _)
        exact (div_lt_iff₀ hq4).mp hc'
      exact mem_iUnion.2 ⟨⟨c, hc⟩, Or.inr hratio⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨A, hAK⟩ := (isCompact_univ : Qm (Set.univ : Set K)).elim_directed_cover
    (fun a : {a : ℝ // 0 < a} ↦ U a)
    (fun a ↦ hUo a a.property)
    hcover
    (by
      intro a b
      let c : {a : ℝ // 0 < a} := ⟨max (a : ℝ) (b : ℝ),
        lt_of_lt_of_le a.property (le_max_left _ _)⟩
      refine ⟨c, ?_, ?_⟩
      · intro x hx
        rcases hx with hxq | hxP
        · exact Or.inl hxq
        · exact Or.inr (hxP.trans_le (mul_le_mul_of_nonneg_right
            (le_max_left _ _) (by positivity)))
      · intro x hx
        rcases hx with hxq | hxP
        · exact Or.inl hxq
        · exact Or.inr (hxP.trans_le (mul_le_mul_of_nonneg_right
            (le_max_right _ _) (by positivity))))
  refine ⟨A, A.property, ?_⟩
  intro x hx
  by_cases hqx : q x ≤ 0
  · have hz : expNegInvGlue (q x) = 0 := expNegInvGlue.zero_of_nonpos hqx
    have hdz : deriv expNegInvGlue (q x) = 0 := by simp [ljF, hz]
    have uZk : deriv (deriv expNegInvGlue) (q x) = 0 := by
      simp [oLP, hz]
    simp [hz, hdz, uZk]
  · have jzs : 0 < q x := lt_of_not_ge hqx
    have hmem : (⟨x, hx⟩ : K) ∈ U A := hAK (Set.mem_univ _)
    change q x < 0 ∨ P x < A * q x ^ 4 at hmem
    have uZl : P x < A * q x ^ 4 :=
      hmem.resolve_left (not_lt_of_ge (le_of_lt jzs))
    rw [ljF, oLP]
    have hψ : 0 < expNegInvGlue (q x) := expNegInvGlue.pos_of_pos jzs
    have hq0 : q x ≠ 0 := ne_of_gt jzs
    have hcoeff : (b - L x) * (q x)⁻¹ ^ 2 -
        G x * ((q x)⁻¹ ^ 4 - 2 * (q x)⁻¹ ^ 3) ≤ A := by
      apply (le_of_mul_le_mul_right ?_ (pow_pos jzs 4))
      calc
        ((b - L x) * (q x)⁻¹ ^ 2 -
            G x * ((q x)⁻¹ ^ 4 - 2 * (q x)⁻¹ ^ 3)) * q x ^ 4 = P x := by
              field_simp [hq0]
              ring
        _ ≤ A * q x ^ 4 := uZl.le
    calc
      _ = ((b - L x) * (q x)⁻¹ ^ 2 -
          G x * ((q x)⁻¹ ^ 4 - 2 * (q x)⁻¹ ^ 3)) * expNegInvGlue (q x) := by
            ring
      _ ≤ A * expNegInvGlue (q x) := mul_le_mul_of_nonneg_right hcoeff hψ.le
end PoincareMT.aaH
end
section
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ContDiff
universe yZp
namespace PoincareMT.acL
variable {E : Type yZp} [Qa E] [Qb ℝ E]
theorem qcN (L : ℝ → E →L[ℝ] E) {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) {f g : ℝ → E}
    (hf : ∀ s ∈ Icc a c, Qi f (L s (f s)) (Icc a c) s)
    (hg : ∀ s ∈ Icc c b, Qi g (L s (g s)) (Icc c b) s)
    (hfg : f c = g c) :
    ∀ s ∈ Icc a b, Qi ((Iic c).piecewise f g)
      (L s ((Iic c).piecewise f g s)) (Icc a b) s := by
  classical
  let z := (Iic c).piecewise f g
  have hleft (s : ℝ) (hs : s ≤ c) : z s = f s :=
    piecewise_eq_of_mem (Iic c) f g hs
  have hright (s : ℝ) (hs : c ≤ s) : z s = g s := by
    by_cases hsc : s ≤ c
    · have iEW : s = c := le_antisymm hsc hs
      rw [iEW, hleft c le_rfl, hfg]
    · exact piecewise_eq_of_notMem (Iic c) f g hsc
  have cNY (s : ℝ) (hs : s ∈ Icc a c) :
      Qi z (L s (z s)) (Icc a c) s := by
    rw [hleft s hs.2]
    exact (hf s hs).congr_of_mem (fun r hr ↦ hleft r hr.2) hs
  have cqI (s : ℝ) (hs : s ∈ Icc c b) :
      Qi z (L s (z s)) (Icc c b) s := by
    rw [hright s hs.1]
    exact (hg s hs).congr_of_mem (fun r hr ↦ hright r hr.1) hs
  intro s hs
  change Qi z (L s (z s)) (Icc a b) s
  rcases lt_trichotomy s c with hsc | rfl | hcs
  · apply (cNY s ⟨hs.1, hsc.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsc)]
      with r hr hrc
    exact ⟨hr.1, hrc.le⟩
  · simpa only [Icc_union_Icc_eq_Icc hac hcb] using
      (cNY s ⟨hac, le_rfl⟩).union (cqI s ⟨le_rfl, hcb⟩)
  · apply (cqI s ⟨hcs.le, hs.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hcs)]
      with r hr hcr
    exact ⟨hcr.le, hr.2⟩
theorem lvR (L : ℝ → E →L[ℝ] E) {a b t₀ : ℝ}
    (hL : Qd L (Icc a b)) (ht₀ : t₀ ∈ Icc a b) {f g : ℝ → E}
    (hf : ∀ s ∈ Icc a b, Qi f (L s (f s)) (Icc a b) s)
    (hg : ∀ s ∈ Icc a b, Qi g (L s (g s)) (Icc a b) s)
    (heq : f t₀ = g t₀) : EqOn f g (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hlip (s : ℝ) (hs : s ∈ Icc a b) : Jm K (L s) (univ : Set E) :=
    ((L s).lipschitzWith_of_opNorm_le ((hC s hs).trans (le_max_left _ _))).lipschitzOnWith
  have hfc : Qd f (Icc a b) := HasDerivWithinAt.continuousOn hf
  have hgc : Qd g (Icc a b) := HasDerivWithinAt.continuousOn hg
  have hleft : EqOn f g (Icc a t₀) := by
    apply ODE_solution_unique_of_mem_Icc_left (s := fun _ ↦ univ) (K := K)
      (fun s hs ↦ hlip s ⟨hs.1.le, hs.2.trans ht₀.2⟩)
      (hfc.mono (Icc_subset_Icc_right ht₀.2))
      (fun s hs ↦ (hf s ⟨hs.1.le, hs.2.trans ht₀.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hs.1, hs.2.trans ht₀.2⟩))
      (fun _ _ ↦ mem_univ _) (hgc.mono (Icc_subset_Icc_right ht₀.2))
      (fun s hs ↦ (hg s ⟨hs.1.le, hs.2.trans ht₀.2⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨hs.1, hs.2.trans ht₀.2⟩))
      (fun _ _ ↦ mem_univ _) heq
  have hright : EqOn f g (Icc t₀ b) := by
    apply ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ univ) (K := K)
      (fun s hs ↦ hlip s ⟨ht₀.1.trans hs.1, hs.2.le⟩)
      (hfc.mono (Icc_subset_Icc_left ht₀.1))
      (fun s hs ↦ (hf s ⟨ht₀.1.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hs.1, hs.2⟩))
      (fun _ _ ↦ mem_univ _) (hgc.mono (Icc_subset_Icc_left ht₀.1))
      (fun s hs ↦ (hg s ⟨ht₀.1.trans hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hs.1, hs.2⟩))
      (fun _ _ ↦ mem_univ _) heq
  intro s hs
  rcases le_total s t₀ with h | h
  · exact hleft ⟨hs.1, h⟩
  · exact hright ⟨h, hs.2⟩
variable [Qt E]
theorem qcO (L : ℝ → E →L[ℝ] E)
    {a b t₀ K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hstep : 2 * K * δ ≤ 1)
    (hL : Qd L (Icc a b)) (ht₀ : t₀ ∈ Icc a b)
    (hbound : ∀ s ∈ Icc a b, ‖L s‖ ≤ K)
    (hlen : max (b - t₀) (t₀ - a) ≤ δ) (z₀ : E) :
    ∃ z : ℝ → E, z t₀ = z₀ ∧
      ∀ s ∈ Icc a b, Qi z (L s (z s)) (Icc a b) s := by
  let A := ‖z₀‖ + 1
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let Ar : ℝ≥0 := ⟨A, hA⟩
  let B : ℝ≥0 := ⟨2 * K * A, by positivity⟩
  let Kr : ℝ≥0 := ⟨K, hK⟩
  have hpl : IsPicardLindelof (fun s z ↦ L s z) ⟨t₀, ht₀⟩ z₀ Ar 0 B Kr := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      exact ((L s).lipschitzWith_of_opNorm_le (K := Kr) (hbound s hs)).lipschitzOnWith
    · intro z _
      exact hL.clm_apply continuousOn_const
    · intro s hs z hz
      have hdist : ‖z - z₀‖ ≤ A := by
        change dist z z₀ ≤ A at hz
        rwa [dist_eq_norm] at hz
      have bXe : ‖z‖ ≤ 2 * A := by
        have := norm_le_norm_sub_add z z₀
        dsimp only [A] at *
        linarith
      change ‖L s z‖ ≤ 2 * K * A
      calc
        ‖L s z‖ ≤ ‖L s‖ * ‖z‖ := (L s).le_opNorm z
        _ ≤ K * (2 * A) := mul_le_mul (hbound s hs) bXe (norm_nonneg _) hK
        _ = 2 * K * A := by ring
    · change (2 * K * A) * max (b - t₀) (t₀ - a) ≤ A - 0
      rw [sub_zero]
      calc
        (2 * K * A) * max (b - t₀) (t₀ - a) ≤ (2 * K * A) * δ :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = A * (2 * K * δ) := by ring
        _ ≤ A * 1 := mul_le_mul_of_nonneg_left hstep hA
        _ = A := mul_one A
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
theorem yZq (L : ℝ → E →L[ℝ] E)
    (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ) (hstep : 2 * K * δ ≤ 1) :
    ∀ (N : ℕ) {a b : ℝ}, a ≤ b → b - a ≤ (N : ℝ) * δ →
      Qd L (Icc a b) → (∀ s ∈ Icc a b, ‖L s‖ ≤ K) →
      ∀ z₀ : E, ∃ z : ℝ → E, z a = z₀ ∧
        ∀ s ∈ Icc a b, Qi z (L s (z s)) (Icc a b) s := by
  intro N
  induction N with
  | zero =>
    intro a b hab hlen hL hbound z₀
    apply qcO L hK hδ.le hstep hL
      ⟨le_rfl, hab⟩ hbound ?_ z₀
    rw [sub_self, max_eq_left (sub_nonneg.mpr hab)]
    simp only [Nat.cast_zero, zero_mul] at hlen
    exact hlen.trans hδ.le
  | succ N ih =>
    intro a b hab hlen hL hbound z₀
    let c := min b (a + δ)
    have hac : a ≤ c := le_min hab (le_add_of_nonneg_right hδ.le)
    have hcb : c ≤ b := min_le_left _ _
    have yZr : c - a ≤ δ := by
      have h := min_le_right b (a + δ)
      change c ≤ a + δ at h
      linarith
    have qcP : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hcb
    obtain ⟨f, hfa, hfd⟩ := qcO L hK hδ.le hstep
      (hL.mono qcP) ⟨le_rfl, hac⟩ (fun s hs ↦ hbound s (qcP hs))
      (by simpa only [sub_self, max_eq_left (sub_nonneg.mpr hac)] using yZr) z₀
    have iEX : b - c ≤ (N : ℝ) * δ := by
      by_cases hb : b ≤ a + δ
      · rw [show c = b from min_eq_left hb, sub_self]
        exact mul_nonneg (Nat.cast_nonneg _) hδ.le
      · rw [show c = a + δ from min_eq_right (le_of_not_ge hb)]
        simp only [Nat.cast_succ, add_mul, one_mul] at hlen
        linarith
    have qcQ : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac
    obtain ⟨g, hgc, hgd⟩ := ih hcb iEX (hL.mono qcQ)
      (fun s hs ↦ hbound s (qcQ hs)) (f c)
    refine ⟨(Iic c).piecewise f g, ?_, qcN L hac hcb hfd hgd hgc.symm⟩
    rw [piecewise_eq_of_mem (Iic c) f g hac]
    exact hfa
theorem qcR (L : ℝ → E →L[ℝ] E)
    {a b : ℝ} (hab : a ≤ b) (hL : Qd L (Icc a b)) (z₀ : E) :
    ∃ z : ℝ → E, z a = z₀ ∧
      ∀ s ∈ Icc a b, Qi z (L s (z s)) (Icc a b) s := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  let δ := 1 / (2 * (K + 1))
  have hden : 0 < 2 * (K + 1) := by positivity
  have hδ : 0 < δ := one_div_pos.mpr hden
  have hstep : 2 * K * δ ≤ 1 := by
    dsimp only [δ]
    rw [mul_one_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - a) / δ)
  exact yZq L K δ hK hδ hstep N hab
    ((div_le_iff₀ hδ).mp hN) hL (fun s hs ↦ (hC s hs).trans (le_max_left _ _)) z₀
theorem jFg (L : ℝ → E →L[ℝ] E)
    {a b t₀ : ℝ} (hL : Qd L (Icc a b)) (ht₀ : t₀ ∈ Icc a b) (z₀ : E) :
    ∃ z : ℝ → E, z t₀ = z₀ ∧
      ∀ s ∈ Icc a b, Qi z (L s (z s)) (Icc a b) s := by
  obtain ⟨f, hf₀, hfd⟩ := qcR L ht₀.2
    (hL.mono (Icc_subset_Icc_left ht₀.1)) z₀
  let mjD : ℝ → E →L[ℝ] E := fun s ↦ -L (-s)
  have yZs : MapsTo Neg.neg (Icc (-t₀) (-a)) (Icc a t₀) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have yZt : Qd mjD (Icc (-t₀) (-a)) :=
    ((hL.mono (Icc_subset_Icc_right ht₀.2)).comp continuous_neg.continuousOn yZs).neg
  obtain ⟨q, hq₀, hqd⟩ := qcR mjD
    (neg_le_neg ht₀.1) yZt z₀
  let g := q ∘ Neg.neg
  have hg₀ : g t₀ = z₀ := hq₀
  have wL : MapsTo Neg.neg (Icc a t₀) (Icc (-t₀) (-a)) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hgd (s : ℝ) (hs : s ∈ Icc a t₀) :
      Qi g (L s (g s)) (Icc a t₀) s := by
    have h := (hqd (-s) (wL hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt wL
    simpa [g, mjD] using h
  refine ⟨(Iic t₀).piecewise g f, ?_,
    qcN L ht₀.1 ht₀.2 hgd hfd (hg₀.trans hf₀.symm)⟩
  rw [piecewise_eq_of_mem (Iic t₀) g f (show t₀ ∈ Iic t₀ from le_refl t₀)]
  exact hg₀
theorem jFh (L : ℝ → E →L[ℝ] E) {a b : ℝ}
    (hL : Qh ℝ ∞ L (Icc a b)) {z : ℝ → E}
    (hz : ∀ s ∈ Icc a b, Qi z (L s (z s)) (Icc a b) s) :
    Qh ℝ ∞ z (Icc a b) := by
  have aaL : Qh ℝ ∞ (fun p : ℝ × E ↦ L p.1 p.2) (Icc a b ×ˢ univ) :=
    (hL.comp contDiffOn_fst (fun p hp ↦ hp.1)).clm_apply contDiffOn_snd
  exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤)
    (f := fun s z ↦ L s z) (u := univ) aaL hz
    (fun _ _ ↦ mem_univ _)
end PoincareMT.acL
end
end
section
open Set Filter Topology
namespace PoincareMT.acL
theorem eue {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (lP : Icc c d ⊆ U) :
    ∃ l r : ℝ, a ≤ l ∧ l < r ∧ r ≤ b ∧ l ≤ c ∧ d ≤ r ∧ Icc l r ⊆ U ∧
      ∀ s ∈ Icc c d, Icc l r ∈ 𝓝[Icc a b] s := by
  obtain ⟨l₀, u₀, ⟨hlc, hcu⟩, hleft⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (lP ⟨le_rfl, hcd⟩))
  obtain ⟨l₁, u₁, ⟨hld, hdu⟩, hright⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (lP ⟨hcd, le_rfl⟩))
  let l' := (l₀ + c) / 2
  let r' := (d + u₁) / 2
  have hll : l₀ < l' := by dsimp only [l']; linarith
  have hlc' : l' < c := by dsimp only [l']; linarith
  have hdr' : d < r' := by dsimp only [r']; linarith
  have hrr : r' < u₁ := by dsimp only [r']; linarith
  have yZw : Icc l' r' ⊆ U := by
    intro s hs
    rcases le_total s c with hsc | hcs
    · exact hleft ⟨hll.trans_le hs.1, hsc.trans_lt hcu⟩
    · rcases le_total d s with hds | hsd
      · exact hright ⟨hld.trans_le hds, hs.2.trans_lt hrr⟩
      · exact lP ⟨hcs, hsd⟩
  let l := max a l'
  let r := min b r'
  have hlr : l < r := max_lt
    (lt_min hab ((hac.trans hcd).trans_lt hdr'))
    (lt_min ((hlc'.trans_le hcd).trans_le hdb) ((hlc'.trans_le hcd).trans hdr'))
  refine ⟨l, r, le_max_left _ _, hlr, min_le_left _ _, max_le hac hlc'.le,
    le_min hdb hdr'.le, ?_, ?_⟩
  · exact (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)).trans yZw
  · intro s hs
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨Ioo l' r', Ioo_mem_nhds (hlc'.trans_le hs.1) (hs.2.trans_lt hdr'), ?_⟩
    intro t ht
    exact ⟨max_le ht.2.1 ht.1.1.le, le_min ht.2.2 ht.1.2.le⟩
theorem ii2 {ι : Type*} (U : ι → Set ℝ)
    (hU : ∀ i, IsOpen (U i)) {a b : ℝ} (hab : a < b)
    (hcover : Icc a b ⊆ ⋃ i, U i) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (c : Fin m → ι) (l r : Fin m → ℝ),
      0 < m ∧ Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      ∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ l i ≤ t i.castSucc ∧
        t i.succ ≤ r i ∧ Icc (l i) (r i) ⊆ U (c i) ∧
          ∀ s ∈ Icc (t i.castSucc) (t i.succ), Icc (l i) (r i) ∈ 𝓝[Icc a b] s := by
  classical
  let V : ι → Set (Icc a b) := fun i ↦ (Subtype.val : Icc a b → ℝ) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i ↦ (hU i).preimage continuous_subtype_val
  have bV6 : (univ : Set (Icc a b)) ⊆ ⋃ i, V i := by
    intro s _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover s.property)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨u, hua, cYj, ⟨k, huk⟩, aiE⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab.le hV bV6
  let m := k + 1
  let t : Fin (m + 1) → ℝ := fun i ↦ u i
  have htm : Monotone t := fun i j hij ↦ cYj hij
  have hta : t 0 = a := hua
  have htb : t (Fin.last m) = b := huk m (Nat.le_succ k)
  choose c hc using fun i : Fin m ↦ aiE i.1
  have lP (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ U (c i) := by
    intro s hs
    have hsab : s ∈ Icc a b :=
      ⟨(u i.1).property.1.trans hs.1, hs.2.trans (u (i.1 + 1)).property.2⟩
    exact hc i (show (⟨s, hsab⟩ : Icc a b) ∈ Icc (u i.1) (u (i.1 + 1)) from hs)
  choose l r hl using fun i : Fin m ↦ eue hab
    (u i.1).property.1 (cYj (Nat.le_succ i.1)) (u (i.1 + 1)).property.2
      (hU (c i)) (lP i)
  exact ⟨m, t, c, l, r, Nat.succ_pos k, htm, hta, htb, hl⟩
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open Filter Topology
namespace PoincareMT.acL
theorem mi1 {H : Type*} [Qa H]
    [Qj ℝ H] [Qt H] [TopologicalSpace.SeparableSpace H]
    (v : ℕ → H) (C : ℝ) (hbound : ∀ k, ‖v k‖ ≤ C) :
    ∃ w : H, ∃ φ : ℕ → ℕ, ‖w‖ ≤ C ∧ StrictMono φ ∧
      ∀ l : H →L[ℝ] ℝ,
        Tendsto (fun k ↦ l (v (φ k))) atTop (𝓝 (l w)) := by
  let ξ : ℕ → WeakDual ℝ H := fun k ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (v k))
  have hξ : ∀ k, ξ k ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) C := by
    intro k
    simpa only [ξ, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hbound k
  obtain ⟨ζ, hζ, φ, hφ, hlim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) C hξ
  let w : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ζ)
  refine ⟨w, φ, ?_, hφ, ?_⟩
  · have hz : ‖WeakDual.toStrongDual ζ‖ ≤ C := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hζ
    simpa only [w, LinearIsometryEquiv.norm_map] using hz
  · intro l
    let z : H := (InnerProductSpace.toDual ℝ H).symm l
    have h := ((WeakDual.eval_continuous z).tendsto ζ).comp hlim
    have heval (q : H) : inner ℝ q z = l q := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hw : ζ z = l w := by
      change (WeakDual.toStrongDual ζ) z = l w
      rw [← InnerProductSpace.toDual_symm_apply]
      exact heval w
    have af3 : Tendsto (fun k ↦ inner ℝ (v (φ k)) z) atTop (𝓝 (ζ z)) := h
    simpa only [heval, hw] using af3
theorem mi2 {H : Type*} [Qa H]
    [Qb ℝ H] (v : ℕ → H) (w : H) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ k, ‖v k‖ ≤ C)
    (aaj : ∀ l : H →L[ℝ] ℝ, Tendsto (fun k ↦ l (v k)) atTop (𝓝 (l w)))
    (Q : H →L[ℝ] H →L[ℝ] ℝ) (Qk : ℕ → H →L[ℝ] H →L[ℝ] ℝ)
    (mo : ∀ z, 0 ≤ Q z z)
    (hQ : Tendsto (fun k ↦ ‖Qk k - Q‖) atTop (𝓝 (0 : ℝ))) :
    ∃ ell : ℕ → ℝ, Tendsto ell atTop (𝓝 (Q w w)) ∧
      ∀ k, ell k ≤ Qk k (v k) (v k) := by
  have yJ : Tendsto (fun k ↦ ‖Qk k - Q‖ * C ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h := hQ.mul_const (C ^ 2)
    simpa only [zero_mul] using h
  have hlin := ((aaj (Q.flip w)).add (aaj (Q w))).sub
    (tendsto_const_nhds (x := Q w w) (f := atTop))
  have hlim : Tendsto
      (fun k ↦ Q (v k) w + Q w (v k) - Q w w - ‖Qk k - Q‖ * C ^ 2)
      atTop (𝓝 (Q w w)) := by
    simpa only [ContinuousLinearMap.flip_apply, add_sub_cancel_right, sub_zero] using
      hlin.sub yJ
  refine ⟨_, hlim, ?_⟩
  intro k
  have hnonneg := mo (v k - w)
  simp only [map_sub, ContinuousLinearMap.sub_apply] at hnonneg
  have hnorm : |(Qk k - Q) (v k) (v k)| ≤ ‖Qk k - Q‖ * C ^ 2 := by
    calc
      |(Qk k - Q) (v k) (v k)| ≤ ‖Qk k - Q‖ * ‖v k‖ * ‖v k‖ :=
        (Qk k - Q).le_opNorm₂ _ _
      _ ≤ ‖Qk k - Q‖ * C * C := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hbound k) (Qk k - Q).opNorm_nonneg
        · exact hbound k
        · exact norm_nonneg _
        · exact mul_nonneg (Qk k - Q).opNorm_nonneg hC
      _ = _ := by ring
  have zL := (abs_le.mp hnorm).1
  simp only [ContinuousLinearMap.sub_apply] at zL
  linarith
theorem iBi {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, Qa (H i)] [∀ i, Qb ℝ (H i)]
    (v : ∀ i, ℕ → H i) (w : ∀ i, H i) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i k, ‖v i k‖ ≤ C i)
    (aaj : ∀ i, ∀ l : H i →L[ℝ] ℝ,
      Tendsto (fun k ↦ l (v i k)) atTop (𝓝 (l (w i))))
    (Q : ∀ i, H i →L[ℝ] H i →L[ℝ] ℝ)
    (Qk : ∀ i, ℕ → H i →L[ℝ] H i →L[ℝ] ℝ)
    (mo : ∀ i z, 0 ≤ Q i z z)
    (hQ : ∀ i, Tendsto (fun k ↦ ‖Qk i k - Q i‖) atTop (𝓝 (0 : ℝ)))
    (potential action : ℕ → ℝ) (P L : ℝ)
    (aoS : Tendsto potential atTop (𝓝 P)) (afT : Tendsto action atTop (𝓝 L))
    (zQ : ∀ k, (∑ i, Qk i k (v i k) (v i k)) + potential k ≤ action k) :
    (∑ i, Q i (w i) (w i)) + P ≤ L := by
  classical
  choose ell hlim hell using fun i ↦ mi2 (v i) (w i) (C i) (hC i)
    (hbound i) (aaj i) (Q i) (Qk i) (mo i) (hQ i)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hlim i)
  apply le_of_tendsto_of_tendsto (hsum.add aoS) afT
  apply Filter.Eventually.of_forall
  intro k
  exact (add_le_add (Finset.sum_le_sum (fun i _ ↦ hell i k)) le_rfl).trans (zQ k)
end PoincareMT.acL
end
section
open Set Filter Topology
open scoped BoundedContinuousFunction
namespace PoincareMT.acL
private theorem qbi {A X ι : Type*}
    [Qc A] [Jg X] [Qt X] [Jd X]
    (f : ι → A → X) {t : A} (hf : EquicontinuousAt f t)
    (ht : TotallyBounded (Set.range (fun i ↦ f i t))) :
    ∃ U ∈ 𝓝 t, ∃ K : Set X, Qm K ∧ ∀ s ∈ U, ∀ i, f i s ∈ K := by
  have hcompact := ht.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨δ, hδ, hK⟩ := hcompact.exists_isCompact_cthickening
  have iJ := Metric.equicontinuousAt_iff_right.mp hf δ hδ
  refine ⟨{s | ∀ i, dist (f i t) (f i s) < δ}, iJ,
    Metric.cthickening δ (closure (Set.range (fun i ↦ f i t))), hK, ?_⟩
  intro s hs i
  exact Metric.mem_cthickening_of_dist_le _ (f i t) _ _
    (subset_closure (Set.mem_range_self i)) (by simpa only [dist_comm] using (hs i).le)
theorem yVZ {A X ι : Type*}
    [Qc A] [Ja A]
    [Jg X] [Qt X] [Jd X]
    (f : ι → A → X) (hf : Equicontinuous f) (a : A) (x : X)
    (ha : ∀ i, f i a = x) : ∀ t, TotallyBounded (Set.range (fun i ↦ f i t)) := by
  let P : Set A := {t | TotallyBounded (Set.range (fun i ↦ f i t))}
  have hclosed : IsClosed P := by
    apply isClosed_of_closure_subset
    intro t ht
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    have iJ := Metric.equicontinuousAt_iff_right.mp (hf t) (ε / 2) (half_pos hε)
    obtain ⟨s, hsP, hst⟩ :=
      ((mem_closure_iff_frequently.mp ht).and_eventually iJ).exists
    obtain ⟨N, dez, hN⟩ := Metric.totallyBounded_iff.mp hsP (ε / 2) (half_pos hε)
    refine ⟨N, dez, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨z, hz, hiz⟩ := Set.mem_iUnion₂.mp (hN (Set.mem_range_self i))
    refine Set.mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    change dist (f i t) z < ε
    have hsum := (dist_triangle (f i t) (f i s) z).trans_lt
      (add_lt_add (hst i) hiz)
    simpa only [add_halves] using hsum
  have hopen : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨U, hU, K, hK, hUK⟩ := qbi f (hf t) ht
    apply Filter.mem_of_superset hU
    intro s hs
    exact hK.totallyBounded.subset (by rintro _ ⟨i, rfl⟩; exact hUK s hs i)
  have haP : a ∈ P := by
    apply (totallyBounded_singleton (a := x)).subset
    rintro _ ⟨i, rfl⟩
    exact Set.mem_singleton_iff.mpr (ha i)
  have hP : P = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, haP⟩
  intro t
  change t ∈ P
  rw [hP]
  exact Set.mem_univ t
theorem qbh {A X ι : Type*}
    [Qc A] [CompactSpace A] [Ja A]
    [Jg X] [Qt X] [Jd X]
    (f : ι → A → X) (hf : Equicontinuous f) (a : A) (x : X)
    (ha : ∀ i, f i a = x) :
    ∃ K : Set X, Qm K ∧ ∀ i t, f i t ∈ K := by
  have hfibers := yVZ f hf a x ha
  choose U hU K hK hUK using fun t ↦ qbi f (hf t) (hfibers t)
  obtain ⟨S, hS⟩ := finite_cover_nhds hU
  refine ⟨⋃ t ∈ S, K t, S.isCompact_biUnion (fun t _ ↦ hK t), ?_⟩
  intro i t
  have ht : t ∈ ⋃ s ∈ S, U s := hS.symm ▸ Set.mem_univ t
  obtain ⟨s, hs, hts⟩ := Set.mem_iUnion₂.mp ht
  exact Set.mem_iUnion₂.mpr ⟨s, hs, hUK s t hts i⟩
theorem yV0 {A X : Type*}
    [Qc A] [CompactSpace A] [Ja A]
    [Jg X] [Qt X] [Jd X]
    (f : ℕ → A → X) (hf : Equicontinuous f) (a : A) (x : X)
    (ha : ∀ i, f i a = x) :
    ∃ g : C(A, X), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k ↦ f (φ k)) g atTop := by
  classical
  obtain ⟨K, hK, hfK⟩ := qbh f hf a x ha
  let F : ℕ → A →ᵇ X := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨f k, hf.continuous k⟩
  have hF : Equicontinuous (fun g : Set.range F ↦ (g.1 : A → X)) := by
    have h := hf.comp (fun g : Set.range F ↦ Classical.choose g.2)
    convert h using 1
    funext g t
    have hg := congrArg (fun q : A →ᵇ X ↦ q t) (Classical.choose_spec g.2)
    exact hg.symm
  have hcompact := BoundedContinuousFunction.arzela_ascoli K hK (Set.range F)
    (by rintro _ t ⟨k, rfl⟩; exact hfK k t) hF
  obtain ⟨g, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun k ↦ subset_closure (Set.mem_range_self k))
  exact ⟨g.toContinuousMap, φ, hφ,
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩
end PoincareMT.acL
end
section
open scoped BigOperators Matrix Classical
namespace PoincareMT.acL
variable {V ι κ : Type*} [Qa V] [Qj ℝ V]
  [Fintype ι] [Fintype κ]
theorem yXg (e : Module.Basis ι ℝ V)
    (b : Qy κ ℝ V) (i j : ι) :
    ∑ a, e.repr (b a) i * e.repr (b a) j = (Matrix.gram ℝ e)⁻¹ i j := by
  classical
  let A : Matrix ι κ ℝ := e.toMatrix b.toBasis
  let B : Matrix κ ι ℝ := b.toBasis.toMatrix e
  have hAB : A * B = 1 := e.toMatrix_mul_toMatrix_flip b.toBasis
  have hBA : B * A = 1 := b.toBasis.toMatrix_mul_toMatrix_flip e
  have hG : Matrix.gram ℝ e = B.transpose * B := by
    have hB : (Matrix.of fun a i ↦ b.repr (e i) a) = B := by
      ext a i
      simp only [B, Matrix.of_apply, Module.Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply]
    simpa only [hB, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.gram_eq_conjTranspose_mul b e
  have hInv : (Matrix.gram ℝ e)⁻¹ = A * A.transpose := by
    apply Matrix.inv_eq_left_inv
    rw [hG]
    calc
      A * A.transpose * (B.transpose * B) =
          A * (A.transpose * B.transpose) * B := by simp only [Matrix.mul_assoc]
      _ = A * (B * A).transpose * B := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [hBA, Matrix.transpose_one, Matrix.mul_one, hAB]
  rw [hInv]
  rfl
theorem qb3 (e : Module.Basis ι ℝ V)
    (b : Qy κ ℝ V) (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ a, L (b a) (b a) =
      ∑ i, ∑ j, (Matrix.gram ℝ e)⁻¹ i j * L (e i) (e j) := by
  classical
  have hL (v w : V) : L v w =
      ∑ i, ∑ j, (e.repr v i * e.repr w j) * L (e i) (e j) := by
    calc
      L v w = L (∑ i, e.repr v i • e i) (∑ j, e.repr w j • e j) := by
        rw [e.sum_repr, e.sum_repr]
      _ = _ := by
        rw [map_sum]
        simp only [LinearMap.sum_apply, map_sum, map_smul, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  calc
    (∑ a, L (b a) (b a)) =
        ∑ a, ∑ i, ∑ j, (e.repr (b a) i * e.repr (b a) j) * L (e i) (e j) :=
      Finset.sum_congr rfl fun a _ ↦ hL (b a) (b a)
    _ = _ := ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, yXg e b i j]
private def yXh (A : MultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ) (v z : V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u w ↦ A ![u, v, w, z])
    (fun u₁ u₂ w ↦ by simpa only [Matrix.vecCons] using A.cons_add ![v, w, z] u₁ u₂)
    (fun a u w ↦ by simpa only [Matrix.vecCons] using A.cons_smul ![v, w, z] a u)
    (fun u w₁ w₂ ↦ by
      simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
        ((A.curryLeft u).curryLeft v).cons_add ![z] w₁ w₂)
    (fun a u w ↦ by
      simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
        ((A.curryLeft u).curryLeft v).cons_smul ![z] a w)
private def yXi (A : MultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ) (u w : V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v z ↦ A ![u, v, w, z])
    (fun v₁ v₂ z ↦ by
      simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
        (A.curryLeft u).cons_add ![w, z] v₁ v₂)
    (fun a v z ↦ by
      simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
        (A.curryLeft u).cons_smul ![w, z] a v)
    (fun v z₁ z₂ ↦ by
      simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
        (((A.curryLeft u).curryLeft v).curryLeft w).cons_add ![] z₁ z₂)
    (fun a v z ↦ by
      simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
        (((A.curryLeft u).curryLeft v).curryLeft w).cons_smul ![] a z)
theorem yXj (e : Module.Basis ι ℝ V)
    (b : Qy κ ℝ V) (A : MultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ) :
    (∑ a, ∑ c, A ![b a, b c, b a, b c]) =
      ∑ i, ∑ j, ∑ k, ∑ l, (Matrix.gram ℝ e)⁻¹ i j * (Matrix.gram ℝ e)⁻¹ k l *
        A ![e i, e k, e j, e l] := by
  classical
  have h02 (v : V) : (∑ a, A ![b a, v, b a, v]) =
      ∑ i, ∑ j, (Matrix.gram ℝ e)⁻¹ i j * A ![e i, v, e j, v] :=
    qb3 e b (yXh A v v)
  have h13 (u w : V) : (∑ c, A ![u, b c, w, b c]) =
      ∑ k, ∑ l, (Matrix.gram ℝ e)⁻¹ k l * A ![u, e k, w, e l] :=
    qb3 e b (yXi A u w)
  rw [Finset.sum_comm]
  simp_rw [h02]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, h13]
  simp only [Finset.mul_sum, mul_assoc]
end PoincareMT.acL
end
section
namespace PoincareMT.xT
theorem lt8 (s H B C e dR r : ℝ)
    (hs : 0 ≤ s) (hsH : s ≤ H) (hB : 0 ≤ B) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hdR : |dR| ≤ C * Real.sqrt e) (hr : |r| ≤ B * e) :
    |4 * s ^ 2 * dR - 4 * s * r| ≤ (2 * H ^ 2 * C + 4 * H * B) * (e + 1) := by
  have hH : 0 ≤ H := hs.trans hsH
  have hs2 : s ^ 2 ≤ H ^ 2 := by nlinarith
  have yT : 2 * Real.sqrt e ≤ e + 1 := by
    nlinarith [sq_nonneg (Real.sqrt e - 1), Real.sq_sqrt he]
  have oR := mul_le_mul_of_nonneg_left yT (show 0 ≤ 2 * H ^ 2 * C by positivity)
  have awc := mul_le_mul_of_nonneg_left (show e ≤ e + 1 by linarith)
    (show 0 ≤ 4 * H * B by positivity)
  calc
    _ ≤ |4 * s ^ 2 * dR| + |4 * s * r| := abs_sub _ _
    _ = 4 * s ^ 2 * |dR| + 4 * s * |r| := by
      simp only [abs_mul, abs_of_nonneg (show 0 ≤ (4 : ℝ) by norm_num),
        abs_of_nonneg (sq_nonneg s), abs_of_nonneg hs]
    _ ≤ 4 * s ^ 2 * (C * Real.sqrt e) + 4 * s * (B * e) :=
      add_le_add (mul_le_mul_of_nonneg_left hdR (by positivity))
        (mul_le_mul_of_nonneg_left hr (by positivity))
    _ ≤ 4 * H ^ 2 * (C * Real.sqrt e) + 4 * H * (B * e) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (by norm_num))
          (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsH (by norm_num))
          (by positivity))
    _ ≤ _ := by nlinarith
theorem qgm (e e' : ℝ → ℝ) (H A : ℝ)
    (hH : 0 ≤ H) (_hA : 0 ≤ A)
    (hc : Qd e (Set.Icc 0 H))
    (he : ∀ s ∈ Set.Icc 0 H, 0 ≤ e s)
    (hd : ∀ s ∈ Set.Ico 0 H, Qe e (e' s) s)
    (hbound : ∀ s ∈ Set.Ico 0 H, |e' s| ≤ A * (e s + 1)) :
    ∀ s ∈ Set.Icc 0 H, e s + 1 ≤ (e 0 + 1) * Real.exp (A * s) := by
  have hn : ∀ s ∈ Set.Icc 0 H, 0 ≤ e s + 1 :=
    fun s hs ↦ add_nonneg (he s hs) zero_le_one
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun s ↦ e s + 1) (f' := e') (a := 0) (b := H)
    (δ := e 0 + 1) (K := A) (ε := 0)
    (hc.add_const 1) (fun s hs ↦ ((hd s hs).add_const 1).hasDerivWithinAt)
    (by simp only [Real.norm_eq_abs, abs_of_nonneg (hn 0 ⟨le_rfl, hH⟩), le_refl])
    (fun s hs ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hn s ⟨hs.1, hs.2.le⟩), add_zero]
        using hbound s hs)
  intro s hs
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hn s hs), gronwallBound_ε0, sub_zero]
    using h s hs
end PoincareMT.xT
end
section
open scoped intervalIntegral
namespace PoincareMT.xT
theorem l1O (f g h : ℝ → ℝ) (a b c d C : ℝ)
    (hd : 0 < d) (hac : a ≤ c - d) (hcb : c + d ≤ b)
    (hf : Qg f MeasureTheory.volume a b)
    (hg : Qg g MeasureTheory.volume a b)
    (hh : Qg h MeasureTheory.volume a b)
    (hleft : Set.EqOn h f (Set.Ioo a (c - d)))
    (hright : Set.EqOn h g (Set.Ioo (c + d) b))
    (hbound : ∀ s ∈ Set.Icc (c - d) (c + d), |f s| ≤ C ∧ |g s| ≤ C ∧ |h s| ≤ C) :
    |(∫ s in a..b, h s) - ((∫ s in a..c, f s) + ∫ s in c..b, g s)| ≤ 4 * C * d := by
  have hab : a ≤ b := by linarith
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hc : c ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hl : c - d ∈ Set.Icc a b := ⟨hac, by linarith⟩
  have hr : c + d ∈ Set.Icc a b := ⟨by linarith, hcb⟩
  have mono (k : ℝ → ℝ) (hk : Qg k MeasureTheory.volume a b)
      (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
      Qg k MeasureTheory.volume x y := by
    exact hk.mono_set (Set.uIcc_subset_uIcc
      (by simpa only [Set.uIcc_of_le hab] using hx)
      (by simpa only [Set.uIcc_of_le hab] using hy))
  have hL : (∫ s in a..c - d, h s) = ∫ s in a..c - d, f s :=
    intervalIntegral.integral_congr_Ioo_of_le hac hleft
  have hR : (∫ s in c + d..b, h s) = ∫ s in c + d..b, g s :=
    intervalIntegral.integral_congr_Ioo_of_le hcb hright
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (mono h hh a c ha hc) (mono h hh c b hc hb)
  have mlz := intervalIntegral.integral_add_adjacent_intervals
    (mono h hh a (c - d) ha hl) (mono h hh (c - d) c hl hc)
  have mlA := intervalIntegral.integral_add_adjacent_intervals
    (mono h hh c (c + d) hc hr) (mono h hh (c + d) b hr hb)
  have fsplit := intervalIntegral.integral_add_adjacent_intervals
    (mono f hf a (c - d) ha hl) (mono f hf (c - d) c hl hc)
  have afrQ := intervalIntegral.integral_add_adjacent_intervals
    (mono g hg c (c + d) hc hr) (mono g hg (c + d) b hr hb)
  have heq : (∫ s in a..b, h s) - ((∫ s in a..c, f s) + ∫ s in c..b, g s) =
      (∫ s in c - d..c, h s - f s) + ∫ s in c..c + d, h s - g s := by
    rw [intervalIntegral.integral_sub (mono h hh (c - d) c hl hc) (mono f hf (c - d) c hl hc),
      intervalIntegral.integral_sub (mono h hh c (c + d) hc hr) (mono g hg c (c + d) hc hr)]
    linarith
  have eUP : ‖∫ s in c - d..c, h s - f s‖ ≤ 2 * C * d := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := c - d) (b := c) (C := 2 * C) (f := fun s ↦ h s - f s) (by
        intro s hs
        have hs' : s ∈ Set.Ioc (c - d) c := by
          simpa only [Set.uIoc_of_le (by linarith : c - d ≤ c)] using hs
        have hm : s ∈ Set.Icc (c - d) (c + d) := ⟨hs'.1.le, by linarith [hs'.2]⟩
        simpa only [Real.norm_eq_abs] using (norm_sub_le (h s) (f s)).trans
          (by simpa only [Real.norm_eq_abs, ← two_mul] using
            add_le_add (hbound s hm).2.2 (hbound s hm).1))
    simpa only [sub_sub_cancel, abs_of_pos hd] using h
  have afrR : ‖∫ s in c..c + d, h s - g s‖ ≤ 2 * C * d := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := c) (b := c + d) (C := 2 * C) (f := fun s ↦ h s - g s) (by
        intro s hs
        have hs' : s ∈ Set.Ioc c (c + d) := by
          simpa only [Set.uIoc_of_le (by linarith : c ≤ c + d)] using hs
        have hm : s ∈ Set.Icc (c - d) (c + d) := ⟨by linarith [hs'.1], hs'.2⟩
        simpa only [Real.norm_eq_abs] using (norm_sub_le (h s) (g s)).trans
          (by simpa only [Real.norm_eq_abs, ← two_mul] using
            add_le_add (hbound s hm).2.2 (hbound s hm).2.1))
    simpa only [add_sub_cancel_left, abs_of_pos hd] using h
  rw [heq, ← Real.norm_eq_abs]
  exact (norm_add_le _ _).trans (by linarith)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem lwo (L : ℝ × E → ℝ) (S : E → ℝ) (a : ℝ → E)
    (P : E →L[ℝ] ℝ) (r : ℝ)
    (hL : Qf ℝ L (r, a r)) (hS : Qf ℝ S (a r))
    (ha : Qf ℝ a r)
    (hprefix : ∀ w : ℝ × E, fderiv ℝ L (r, a r) w = P w.2) (w : ℝ × E) :
    fderiv ℝ (fun z : ℝ × E ↦ L (z.1, a z.1 + z.2) + S (a z.1 + z.2)) (r, 0) w =
      (P + fderiv ℝ S (a r)) (fderiv ℝ a r w.1 + w.2) := by
  have hy : Qr (fun z : ℝ × E ↦ a z.1 + z.2)
      ((fderiv ℝ a r).comp (ContinuousLinearMap.fst ℝ ℝ E) + ContinuousLinearMap.snd ℝ ℝ E)
      (r, 0) := (ha.hasFDerivAt.comp (r, (0 : E)) hasFDerivAt_fst).add hasFDerivAt_snd
  have hL' : DifferentiableAt ℝ L (r, a r + 0) := by simpa only [add_zero] using hL
  have hS' : DifferentiableAt ℝ S (a r + 0) := by simpa only [add_zero] using hS
  have aUe := (hL'.hasFDerivAt.comp (r, (0 : E)) (hasFDerivAt_fst.prodMk hy)).add
    (hS'.hasFDerivAt.comp (r, (0 : E)) hy)
  have heval : fderiv ℝ (fun z : ℝ × E ↦ L (z.1, a z.1 + z.2) + S (a z.1 + z.2)) (r, 0) w =
      fderiv ℝ L (r, a r) (w.1, fderiv ℝ a r w.1 + w.2) +
        fderiv ℝ S (a r) (fderiv ℝ a r w.1 + w.2) := by
    simpa only [Function.comp_def, Pi.add_def, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      add_zero] using congrArg (fun B : (ℝ × E) →L[ℝ] ℝ ↦ B w) aUe.fderiv
  rw [heval, hprefix]
  rfl
end PoincareMT.xT
end
section
open scoped ContDiff
namespace PoincareMT.xT
noncomputable def bvQ (s : ℝ) : ℝ :=
  Real.smoothTransition ((s + 1) / 2)
theorem gAs : Qn ℝ ∞ bvQ :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
theorem gAh (s : ℝ) : bvQ s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem lw5 {s : ℝ} (hs : s ≤ -1) : bvQ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem lw4 {s : ℝ} (hs : 1 ≤ s) : bvQ s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem y7U (c d s : ℝ) :
    Qe (fun t ↦ bvQ ((t - c) / d))
      (deriv bvQ ((s - c) / d) / d) s := by
  have h : Qe bvQ (deriv bvQ ((s - c) / d))
      ((s - c) / d) := (gAs.differentiable (by simp)).differentiableAt.hasDerivAt
  simpa only [Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using
    h.comp s (((hasDerivAt_id s).sub_const c).div_const d)
theorem jFR :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖deriv bvQ s‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (gAs.continuous_deriv (by simp)).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs ↦ (hC s hs).trans (le_max_left _ _)⟩
variable {E : Type*} [Qa E] [Qb ℝ E]
noncomputable def bAF (f g : ℝ → E) (c d s : ℝ) : E :=
  f s + bvQ ((s - c) / d) • (g s - f s)
theorem y7V (f g : ℝ → E) (c : ℝ) {d s : ℝ}
    (hd : 0 < d) (hs : s ≤ c - d) : bAF f g c d s = f s := by
  have h : (s - c) / d ≤ -1 := (div_le_iff₀ hd).mpr (by linarith)
  simp only [bAF, lw5 h, zero_smul, add_zero]
theorem y7W (f g : ℝ → E) (c : ℝ) {d s : ℝ}
    (hd : 0 < d) (hs : c + d ≤ s) : bAF f g c d s = g s := by
  have h : 1 ≤ (s - c) / d := (le_div_iff₀ hd).mpr (by linarith)
  simp only [bAF, lw4 h, one_smul, add_sub_cancel]
theorem lw3 (f g : ℝ → E) (c d s : ℝ)
    (K : Set E) (hK : Convex ℝ K) (hf : f s ∈ K) (hg : g s ∈ K) :
    bAF f g c d s ∈ K := by
  apply hK.add_smul_mem hf (by simpa only [add_sub_cancel] using hg)
  exact gAh _
theorem qfU (f g : ℝ → E) (c d : ℝ) (U : Set ℝ)
    (hf : Qh ℝ ∞ f U) (hg : Qh ℝ ∞ g U) :
    Qh ℝ ∞ (bAF f g c d) U :=
  hf.add ((gAs.comp
    ((contDiff_id.sub contDiff_const).div_const d)).contDiffOn.smul (hg.sub hf))
theorem lvS (f g : ℝ → E) (c d s : ℝ)
    (hf : Qf ℝ f s) (hg : Qf ℝ g s) :
    Qe (bAF f g c d)
      (deriv f s + (deriv bvQ ((s - c) / d) / d) • (g s - f s) +
        bvQ ((s - c) / d) • (deriv g s - deriv f s)) s := by
  convert! hf.hasDerivAt.add ((y7U c d s).smul
    (hg.hasDerivAt.sub hf.hasDerivAt)) using 1 <;>
    simp only [bAF, Pi.sub_apply, add_assoc, add_comm, add_left_comm]
theorem y7X (f g : ℝ → E)
    (U : Set ℝ) (hU : IsOpen U) (hf : Qh ℝ ∞ f U) (hg : Qh ℝ ∞ g U)
    (c r : ℝ) (hr : 0 < r) (hI : Set.Icc (c - r) (c + r) ⊆ U) (heq : f c = g c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d, 0 < d → d ≤ r → ∀ s ∈ Set.Icc (c - d) (c + d),
      ‖deriv (bAF f g c d) s‖ ≤ C := by
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hf.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn).mono hI)
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hg.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn).mono hI)
  let C := max (max Cf Cg) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hfC (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) : ‖deriv f s‖ ≤ C :=
    (hCf s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgC (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) : ‖deriv g s‖ ≤ C :=
    (hCg s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hfd (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) : Qf ℝ f s :=
    (hf.contDiffAt (hU.mem_nhds (hI hs))).differentiableAt (by simp)
  have hgd (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) : Qf ℝ g s :=
    (hg.contDiffAt (hU.mem_nhds (hI hs))).differentiableAt (by simp)
  obtain ⟨K, hK, hKb⟩ := jFR
  refine ⟨3 * C + K * (2 * C), by positivity, ?_⟩
  intro d hd hdr s hs
  have hsI : s ∈ Set.Icc (c - r) (c + r) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcI : c ∈ Set.Icc (c - r) (c + r) := ⟨by linarith, by linarith⟩
  have habs : ‖s - c‖ ≤ d := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs.1, hs.2]
  have jU : (s - c) / d ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hd).mpr (by linarith [hs.1]),
      (div_le_iff₀ hd).mpr (by linarith [hs.2])⟩
  have hfg : ‖g s - f s‖ ≤ 2 * C * d := by
    have hfL := (convex_Icc (c - r) (c + r)).norm_image_sub_le_of_norm_deriv_le
      hfd hfC hcI hsI
    have hgL := (convex_Icc (c - r) (c + r)).norm_image_sub_le_of_norm_deriv_le
      hgd hgC hcI hsI
    have he : g s - f s = (g s - g c) - (f s - f c) := by rw [heq]; abel
    rw [he]
    exact (norm_sub_le _ _).trans (by nlinarith [hfL, hgL, mul_le_mul_of_nonneg_left habs hC])
  have alb : ‖bvQ ((s - c) / d)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (gAh _).1]
    exact (gAh _).2
  have hKD : ‖deriv bvQ ((s - c) / d) / d‖ ≤ K / d := by
    rw [norm_div, Real.norm_of_nonneg hd.le]
    exact div_le_div_of_nonneg_right (hKb _ jU) hd.le
  have hterm : ‖(deriv bvQ ((s - c) / d) / d) • (g s - f s)‖ ≤ K * (2 * C) := by
    rw [norm_smul]
    calc
      _ ≤ (K / d) * (2 * C * d) := mul_le_mul hKD hfg (norm_nonneg _) (div_nonneg hK hd.le)
      _ = K * (2 * C) := by field_simp [hd.ne']
  have hlast : ‖bvQ ((s - c) / d) • (deriv g s - deriv f s)‖ ≤ 2 * C := by
    rw [norm_smul]
    calc
      _ ≤ 1 * (‖deriv g s‖ + ‖deriv f s‖) :=
        mul_le_mul alb (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 2 * C := by linarith [hfC s hsI, hgC s hsI]
  rw [(lvS f g c d s (hfd s hsI) (hgd s hsI)).deriv]
  exact (norm_add_le _ _).trans (by
    have hsum := norm_add_le (deriv f s)
      ((deriv bvQ ((s - c) / d) / d) • (g s - f s))
    linarith [hfC s hsI, hterm, hlast])
end PoincareMT.xT
end
section
open Set Metric
namespace PoincareMT.xT
theorem y8G {X : Type*} [Jg X]
    [Qt X] {S : Set X} (hS : IsClosed S)
    (akM : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, Qm K ∧
      ∀ y ∈ S, ∃ z ∈ K, dist y z < ε) : Qm S := by
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨Metric.totallyBounded_iff.mpr ?_, hS.isComplete⟩
  intro ε hε
  obtain ⟨K, hK, iJ⟩ := akM (ε / 2) (half_pos hε)
  obtain ⟨C, hC, hcover⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded
    (ε / 2) (half_pos hε)
  refine ⟨C, hC, ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := iJ y hy
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hcover hz)
  apply Set.mem_iUnion₂.mpr ⟨w, hw, ?_⟩
  change dist y w < ε
  have y8H : dist z w < ε / 2 := hzw
  have htri := dist_triangle y z w
  linarith
theorem y8I {X : Type*} [Jg X]
    [Qt X] [Jd X]
    (aAt : ∀ (x : X) (R r ε : ℝ), 0 ≤ r → r ≤ R → 0 < ε →
      closedBall x R ⊆ thickening (R - r + ε) (closedBall x r)) : ProperSpace X := by
  have y8J (x : X) (r : ℝ) (hr : 0 ≤ r)
      (hcompact : Qm (closedBall x r)) :
      ∃ R : ℝ, r < R ∧ Qm (closedBall x R) := by
    obtain ⟨δ, hδ, hthick⟩ := hcompact.exists_isCompact_cthickening
    refine ⟨r + δ / 2, by linarith, ?_⟩
    have hsub := aAt x (r + δ / 2) r (δ / 2) hr (by linarith) (half_pos hδ)
    rw [show r + δ / 2 - r + δ / 2 = δ by ring] at hsub
    exact hthick.of_isClosed_subset isClosed_closedBall
      (hsub.trans (thickening_subset_cthickening δ _))
  have abE (x : X) (R : ℝ) (hR : 0 ≤ R)
      (hbelow : ∀ r : ℝ, 0 ≤ r → r < R → Qm (closedBall x r)) :
      Qm (closedBall x R) := by
    by_cases hR0 : R = 0
    · subst R
      simpa using isCompact_singleton (x := x)
    have aja : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    apply y8G isClosed_closedBall
    intro ε hε
    let r := max 0 (R - ε / 2)
    have hr : 0 ≤ r := le_max_left _ _
    have hrlt : r < R := max_lt aja (by linarith)
    refine ⟨closedBall x r, hbelow r hr hrlt, ?_⟩
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp
      (aAt x R r (ε / 2) hr hrlt.le (half_pos hε) hy)
    refine ⟨z, hz, hyz.trans_le ?_⟩
    have o8 : R - ε / 2 ≤ r := le_max_right _ _
    linarith
  apply ProperSpace.of_isCompact_closedBall_of_le 0
  intro x R0 _hR0
  by_contra hbad
  let A : Set ℝ := {r | 0 ≤ r ∧ Qm (closedBall x r)}
  have hzero : (0 : ℝ) ∈ A := ⟨le_rfl, by simpa using isCompact_singleton (x := x)⟩
  have hnonempty : A.Nonempty := ⟨0, hzero⟩
  have hbounded : BddAbove A := by
    refine ⟨R0, ?_⟩
    intro r hr
    by_contra hnot
    exact hbad (hr.2.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall (le_of_lt (lt_of_not_ge hnot))))
  have mlI : 0 ≤ sSup A := le_csSup hbounded hzero
  have y8K : Qm (closedBall x (sSup A)) := by
    apply abE x (sSup A) mlI
    intro r hr hrlt
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hnonempty hrlt
    exact hs.2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hrs.le)
  obtain ⟨R, hR, hcompact⟩ := y8J x (sSup A) mlI y8K
  have hmem : R ∈ A := ⟨mlI.trans hR.le, hcompact⟩
  exact (not_le_of_gt hR) (le_csSup hbounded hmem)
end PoincareMT.xT
end
section
open scoped ContDiff Topology Manifold
open Set Filter
namespace PoincareMT.xT
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem y8X (U K : Set E) (hU : IsOpen U)
    (hK : Qm K) (hKU : K ⊆ U) (f : E → F) (hf : Qh ℝ ∞ f U) :
    ∃ (g : E → F) (V : Set E), Qn ℝ ∞ g ∧ IsOpen V ∧ K ⊆ V ∧
      V ⊆ U ∧ Set.EqOn g f V := by
  have hdisjoint : Disjoint Uᶜ K := by
    rw [Set.disjoint_left]
    intro x hx hxK
    exact hx (hKU hxK)
  obtain ⟨φ, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, E))
      hU.isClosed_compl hK.isClosed hdisjoint (n := ⊤)
  let g : E → F := fun x ↦ φ x • f x
  have hg : Qn ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact φ.contMDiff.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hlocal : ∀ᶠ y in 𝓝 x, φ y = 0 :=
        (nhds_le_nhdsSet (show x ∈ Uᶜ from hx)) hzero
      have hgeq : g =ᶠ[𝓝 x] fun _ ↦ (0 : F) := by
        filter_upwards [hlocal] with y hy
        simp only [g, hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hgeq
  have iJ : U ∩ {x | φ x = 1} ∈ 𝓝ˢ K :=
    inter_mem (hU.mem_nhdsSet.mpr hKU) hone
  obtain ⟨V, hV, hKV, asj⟩ := mem_nhdsSet_iff_exists.mp iJ
  refine ⟨g, V, hg, hV, hKV, fun x hx ↦ (asj hx).1, ?_⟩
  intro x hx
  change φ x • f x = f x
  rw [(asj hx).2, one_smul]
end PoincareMT.xT
end
section
namespace PoincareMT.xT
theorem y80 {n : ℕ} {t l R K d G D : ℝ} (ht : 0 < t)
    (hd : d = R - l / t + K / (2 * t * Real.sqrt t))
    (hG : G = l / t - K / (t * Real.sqrt t) - R) :
    let δ := (n : ℝ) / (2 * t) - R - K / (2 * t * Real.sqrt t) - D
    d + D - ((n : ℝ) / 2 - l) / t = -δ ∧
      d - D + G - R + (n : ℝ) / (2 * t) = δ ∧
      2 * D - G + R + (l - (n : ℝ)) / t = -2 * δ := by
  dsimp only
  rw [hd, hG]
  have ht0 := ne_of_gt ht
  have hs0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ht0, hs0] <;> ring
theorem y6C {n : ℕ} {t l R K d G D : ℝ} (ht : 0 < t)
    (hd : d = R - l / t + K / (2 * t * Real.sqrt t))
    (hG : G = l / t - K / (t * Real.sqrt t) - R)
    (hD : D ≤ (n : ℝ) / (2 * t) - R - K / (2 * t * Real.sqrt t)) :
    d + D ≤ ((n : ℝ) / 2 - l) / t ∧
      0 ≤ d - D + G - R + (n : ℝ) / (2 * t) ∧
      2 * D - G + R + (l - (n : ℝ)) / t ≤ 0 := by
  obtain ⟨fO, kJ, apq⟩ := y80 ht hd hG (D := D)
  have hδ : 0 ≤ (n : ℝ) / (2 * t) - R - K / (2 * t * Real.sqrt t) - D :=
    sub_nonneg.mpr hD
  refine ⟨?_, ?_, ?_⟩
  · apply sub_nonpos.mp
    rw [fO]
    exact neg_nonpos.mpr hδ
  · rw [kJ]
    exact hδ
  · rw [apq]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_two) hδ
end PoincareMT.xT
end
section
open scoped ContDiff
namespace PoincareMT.xT
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem ijc (f : E → F) (S : Set E) (hS : IsOpen S)
    (hf : Qh ℝ ∞ f S) (x : E) (hx : x ∈ S)
    (hbij : Function.Bijective (fderiv ℝ f x)) :
    ∃ e : Qp E F, x ∈ e.source ∧ e.source ⊆ S ∧
      (e : E → F) = f ∧ Qh ℝ ∞ e.symm e.target ∧
      ∀ y ∈ e.source, Function.Bijective (fderiv ℝ f y) := by
  let L : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hbij).toContinuousLinearEquiv
  have hL : (L : E →L[ℝ] F) = fderiv ℝ f x := by ext v; rfl
  have hfx : Ql ℝ ∞ f x := hf.contDiffAt (hS.mem_nhds hx)
  have hdx : Qr f (L : E →L[ℝ] F) x := by
    rw [hL]
    exact (hfx.differentiableAt (by simp)).hasFDerivAt
  let e0 := hfx.toOpenPartialHomeomorph f hdx (by simp)
  let V := S ∩ (fderiv ℝ f) ⁻¹' {L : E →L[ℝ] F | Function.Injective L}
  have hV : IsOpen V :=
    (hf.continuousOn_fderiv_of_isOpen hS (by simp)).isOpen_inter_preimage hS
      ContinuousLinearMap.isOpen_injective
  have hxV : x ∈ V := ⟨hx, hbij.1⟩
  let e := e0.restrOpen V hV
  have he : (e : E → F) = f := rfl
  have hsub : e.source ⊆ S := fun y hy ↦ hy.2.1
  have y8L : Module.finrank ℝ E = Module.finrank ℝ F := L.toLinearEquiv.finrank_eq
  have hb (y : E) (hy : y ∈ e.source) : Function.Bijective (fderiv ℝ f y) :=
    ⟨hy.2.2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ f y).toLinearMap) y8L).mp hy.2.2⟩
  refine ⟨e, ⟨hfx.mem_toOpenPartialHomeomorph_source hdx (by simp), hxV⟩,
    hsub, he, ?_, hb⟩
  intro y hy
  have hx' : e.symm y ∈ S := hsub (e.map_target hy)
  have hsmooth : Ql ℝ ∞ f (e.symm y) := hf.contDiffAt (hS.mem_nhds hx')
  let L' : E ≃L[ℝ] F := (LinearEquiv.ofBijective (fderiv ℝ f (e.symm y)).toLinearMap
    (hb (e.symm y) (e.map_target hy))).toContinuousLinearEquiv
  have hL' : (L' : E →L[ℝ] F) = fderiv ℝ f (e.symm y) := by ext v; rfl
  apply (e.contDiffAt_symm hy (f₀' := L') ?_ ?_).contDiffWithinAt
  · rw [he, hL']
    exact (hsmooth.differentiableAt (by simp)).hasFDerivAt
  · rwa [he]
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem fHb (f : ℝ × ℝ → E) (s u : ℝ)
    (hf : Qf ℝ f (s, u)) :
    Qe (fun r ↦ f (r, u)) (fderiv ℝ f (s, u) (1, 0)) s :=
  hf.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))
theorem d4W (f : ℝ × ℝ → E) (s u : ℝ)
    (hf : Qf ℝ f (s, u)) :
    Qe (fun r ↦ f (s, r)) (fderiv ℝ f (s, u) (0, 1)) u :=
  hf.hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u s).prodMk (hasDerivAt_id u))
theorem mkp (f : ℝ × ℝ → E)
    (hf : Ql ℝ ∞ f (0, 0)) (k : ℝ → E) (w : E)
    (hk : Qe k w 0)
    (nQ : ∀ᶠ u in 𝓝 (0 : ℝ), Qe (fun s ↦ f (s, u)) (k u) 0) :
    Qe (fun s ↦ deriv (fun u ↦ f (s, u)) 0) w 0 := by
  have htwo : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hD : Qf ℝ (fderiv ℝ f) (0, 0) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have htime : Qe (fun s ↦ fderiv ℝ f (s, 0) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (0, 0) (1, 0) (0, 1)) 0 := by
    simpa only [map_zero, add_zero] using
      (fHb (fderiv ℝ f) 0 0 hD).clm_apply
        (hasDerivAt_const 0 ((0, 1) : ℝ × ℝ))
  have apA : Qe (fun u ↦ fderiv ℝ f (0, u) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (0, 0) (0, 1) (1, 0)) 0 := by
    simpa only [map_zero, add_zero] using
      (d4W (fderiv ℝ f) 0 0 hD).clm_apply
        (hasDerivAt_const 0 ((1, 0) : ℝ × ℝ))
  have iJ : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), Qf ℝ f z :=
    ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun z hz ↦ hz.differentiableAt (by simp))
  have laQ : (fun u ↦ fderiv ℝ f (0, u) (1, 0)) =ᶠ[𝓝 (0 : ℝ)] k := by
    filter_upwards [nQ,
      (continuous_const.prodMk continuous_id).continuousAt.eventually iJ] with u hu hd
    exact (fHb f 0 u hd).unique hu
  have heq := (apA.congr_of_eventuallyEq laQ.symm).unique hk
  have hsymm := (hf.isSymmSndFDerivAt (by simpa using htwo)) ((1, 0) : ℝ × ℝ) (0, 1)
  rw [hsymm, heq] at htime
  apply htime.congr_of_eventuallyEq
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually iJ]
    with s hs
  exact (d4W f s 0 hs).deriv
theorem qeU (f : ℝ × ℝ → E) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hf : Qh ℝ ∞ f U) :
    Qh ℝ ∞ (fun s ↦ deriv (fun u ↦ f (s, u)) 0)
      ((fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' U) := by
  have hD := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
  have hcomp : Qh ℝ ∞ (fun s ↦ fderiv ℝ f (s, 0) (0, 1))
      ((fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' U) :=
    (hD.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs ↦ hs)).clm_apply contDiffOn_const
  apply hcomp.congr
  intro s hs
  exact (d4W f s 0
    ((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp))).deriv
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {P E : Type*} [Qa P] [Qb ℝ P]
  [Qa E] [Qb ℝ E]
def mlL : E →L[ℝ] (P × E) × ℝ :=
  ((0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)).prod 0
noncomputable def eXG (C : (P × E) × ℝ → ℝ)
    (z : (P × E) × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ C z).comp mlL
noncomputable def j3c (C : (P × E) × ℝ → ℝ)
    (z : (P × E) × ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (fderiv ℝ (eXG C) z).comp mlL
theorem j3d (C : (P × E) × ℝ → ℝ)
    (U : Set ((P × E) × ℝ)) (hU : IsOpen U) (hC : Qh ℝ ∞ C U) :
    Qh ℝ ∞ (eXG C) U :=
  (hC.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_comp contDiffOn_const
theorem y69 (C : (P × E) × ℝ → ℝ)
    (U : Set ((P × E) × ℝ)) (hU : IsOpen U) (hC : Qh ℝ ∞ C U) :
    Qh ℝ ∞ (j3c C) U :=
  ((j3d C U hU hC).fderiv_of_isOpen hU
    (m := ∞) (by simp)).clm_comp contDiffOn_const
theorem qfz (C : (P × E) × ℝ → ℝ)
    (a : P) (y : E) (t : ℝ) (hC : Qf ℝ C ((a, y), t)) :
    fderiv ℝ (fun v ↦ C ((a, v), t)) y = eXG C ((a, y), t) := by
  exact (hC.hasFDerivAt.comp y
    (((hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)).prodMk
      (hasFDerivAt_const t y))).fderiv
theorem y66 (C : (P × E) × ℝ → ℝ)
    (U : Set ((P × E) × ℝ)) (hU : IsOpen U) (hC : Qh ℝ ∞ C U)
    (a : P) (y : E) (t : ℝ) (hz : ((a, y), t) ∈ U) :
    fderiv ℝ (fderiv ℝ (fun v ↦ C ((a, v), t))) y =
      j3c C ((a, y), t) := by
  have hi : Qs (fun v : E ↦ ((a, v), t)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have heq : fderiv ℝ (fun v ↦ C ((a, v), t)) =ᶠ[𝓝 y]
      (fun v ↦ eXG C ((a, v), t)) := by
    filter_upwards [hi.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)] with v hv
    exact qfz C a v t
      ((hC.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp))
  rw [heq.fderiv_eq]
  have hD := ((j3d C U hU hC).contDiffAt
    (hU.mem_nhds hz)).differentiableAt (by simp)
  have sO : Qr (fun v : E ↦ ((a, v), t))
      mlL y :=
    ((hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)).prodMk
      (hasFDerivAt_const t y)
  exact (hD.hasFDerivAt.comp y sO).fderiv
theorem y67 (C : (P × E) × ℝ → ℝ)
    (a : P) (y : E) (t : ℝ) (hC : Qf ℝ C ((a, y), t)) :
    deriv (fun s ↦ C ((a, y), s)) t = fderiv ℝ C ((a, y), t) ((0, 0), 1) := by
  have h := (hC.hasFDerivAt.comp t
    ((hasFDerivAt_const (a, y) t).prodMk (hasFDerivAt_id t))).hasDerivAt
  exact h.deriv
end PoincareMT.xT
end
section
open scoped Topology intervalIntegral
open Set
namespace PoincareMT.xT
noncomputable def bJK : C(ℝ, Set.Icc (-1 : ℝ) 1) :=
  ⟨Set.projIcc (-1) 1 (by norm_num), continuous_projIcc⟩
@[simp] theorem mlM {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    bJK r = ⟨r, hr⟩ :=
  Set.projIcc_of_mem (by norm_num) hr
variable {E : Type*} [Qa E] [Qb ℝ E] [Qt E]
noncomputable def dVX :
    C(Set.Icc (-1 : ℝ) 1, E) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, E) := by
  let L : C(Set.Icc (-1 : ℝ) 1, E) →ₗ[ℝ] C(Set.Icc (-1 : ℝ) 1, E) := {
    toFun := fun v ↦ ⟨fun r ↦ ∫ s in 0..(r : ℝ), v (bJK s),
      (intervalIntegral.continuous_primitive
        (fun a b ↦ (v.continuous.comp bJK.continuous).intervalIntegrable a b)
        0).comp continuous_subtype_val⟩
    map_add' := by
      intro v w
      ext r
      exact intervalIntegral.integral_add
        ((v.continuous.comp bJK.continuous).intervalIntegrable _ _)
        ((w.continuous.comp bJK.continuous).intervalIntegrable _ _)
    map_smul' := by
      intro c v
      ext r
      exact intervalIntegral.integral_smul c _
  }
  have hL : ∀ v, ‖L v‖ ≤ 1 * ‖v‖ := by
    intro v
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg v)).2
    intro r
    change ‖∫ s in 0..(r : ℝ), v (bJK s)‖ ≤ ‖v‖
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := (r : ℝ)) (fun s _ ↦ v.norm_coe_le_norm (bJK s))
    calc
      ‖∫ s in 0..(r : ℝ), v (bJK s)‖ ≤ ‖v‖ * |(r : ℝ) - 0| := hbound
      _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left
        (by simpa only [sub_zero] using (abs_le.mpr r.property)) (norm_nonneg v)
      _ = ‖v‖ := mul_one _
  exact L.mkContinuous 1 hL
@[simp] theorem y82 (v : C(Set.Icc (-1 : ℝ) 1, E))
    (r : Set.Icc (-1 : ℝ) 1) :
    dVX v r = ∫ s in 0..(r : ℝ), v (bJK s) := rfl
@[simp] theorem afrS (v : C(Set.Icc (-1 : ℝ) 1, E)) :
    dVX v ⟨0, by norm_num⟩ = 0 := by
  simp only [y82, intervalIntegral.integral_same]
theorem y83 (v : C(Set.Icc (-1 : ℝ) 1, E))
    (r : ℝ) (_hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    Qe (fun t : ℝ ↦ ∫ s in 0..t, v (bJK s))
      (v (bJK r)) r :=
  ((v.continuous.comp bJK.continuous).integral_hasStrictDerivAt 0 r).hasDerivAt
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff Topology
open Set Filter
namespace PoincareMT.xT
universe u v
variable {K : Type v} [Qc K] [CompactSpace K]
  {E F : Type u} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
noncomputable def dSf (A : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) :=
  ({
    toFun := fun v ↦ ⟨fun k ↦ A k (v k), A.continuous.clm_apply v.continuous⟩
    map_add' := by intro v w; ext k; simp
    map_smul' := by intro c v; ext k; simp
  } : C(K, E) →ₗ[ℝ] C(K, F)).mkContinuous ‖A‖ (by
    intro v
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg v))).2
    intro k
    exact ((A k).le_opNorm (v k)).trans
      (mul_le_mul (A.norm_coe_le_norm k) (v.norm_coe_le_norm k)
        (norm_nonneg _) (norm_nonneg _)))
@[simp] theorem afrT (A : C(K, E →L[ℝ] F)) (v : C(K, E)) (k : K) :
    dSf A v k = A k (v k) := rfl
theorem lwg (A : C(K, E →L[ℝ] F)) :
    ‖dSf A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg v))).2
  intro k
  exact ((A k).le_opNorm (v k)).trans
    (mul_le_mul (A.norm_coe_le_norm k) (v.norm_coe_le_norm k)
      (norm_nonneg _) (norm_nonneg _))
noncomputable def c9g : C(K, E →L[ℝ] F) →L[ℝ] (C(K, E) →L[ℝ] C(K, F)) := by
  let L : C(K, E →L[ℝ] F) →ₗ[ℝ] (C(K, E) →L[ℝ] C(K, F)) := {
    toFun := fun A ↦ dSf (K := K) (E := E) (F := F) A
    map_add' := by intro A B; ext v k; rfl
    map_smul' := by intro c A; ext v k; rfl
  }
  have hL : ∀ A : C(K, E →L[ℝ] F), ‖L A‖ ≤ 1 * ‖A‖ := by
    intro (A : C(K, E →L[ℝ] F))
    change ‖dSf (K := K) (E := E) (F := F) A‖ ≤ 1 * ‖A‖
    exact (lwg (K := K) (E := E) (F := F) A).trans_eq
      (one_mul ‖A‖).symm
  exact LinearMap.mkContinuous L 1 hL
@[simp] theorem qgh (A : C(K, E →L[ℝ] F)) :
    c9g A = dSf A := rfl
theorem mlN [FiniteDimensional ℝ E]
    (f : C(E, F)) (Df : C(E, E →L[ℝ] F))
    (hDf : ∀ x, Qr f (Df x) x) (φ : C(K, E)) :
    Qr (fun ψ : C(K, E) ↦ f.comp ψ)
      (dSf (Df.comp φ)) φ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  let S := Metric.closedBall (0 : E) (‖φ‖ + 1)
  have hcompact : Qm S := isCompact_closedBall _ _
  obtain ⟨δ, hδ, adh⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous Df.continuous.continuousOn) ε hε
  have iJ : ∀ᶠ ψ : C(K, E) in 𝓝 φ, ‖ψ - φ‖ < min 1 δ := by
    filter_upwards [Metric.ball_mem_nhds φ (lt_min zero_lt_one hδ)] with ψ hψ
    simpa only [Metric.mem_ball, dist_eq_norm] using hψ
  filter_upwards [iJ] with ψ hψ
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro k
  have hφ : φ k ∈ S := by
    change dist (φ k) 0 ≤ ‖φ‖ + 1
    rw [dist_zero_right]
    exact (φ.norm_coe_le_norm k).trans (le_add_of_nonneg_right zero_le_one)
  have hψk : ‖ψ k - φ k‖ ≤ ‖ψ - φ‖ := (ψ - φ).norm_coe_le_norm k
  have hψS : ψ k ∈ S := by
    change dist (ψ k) 0 ≤ ‖φ‖ + 1
    rw [dist_zero_right]
    calc
      ‖ψ k‖ = ‖(ψ k - φ k) + φ k‖ := by rw [sub_add_cancel]
      _ ≤ ‖ψ k - φ k‖ + ‖φ k‖ := norm_add_le _ _
      _ ≤ 1 + ‖φ‖ := add_le_add (hψk.trans (lt_of_lt_of_le hψ (min_le_left _ _)).le)
        (φ.norm_coe_le_norm k)
      _ = ‖φ‖ + 1 := add_comm _ _
  have ahG : segment ℝ (φ k) (ψ k) ⊆ S :=
    (convex_closedBall (0 : E) (‖φ‖ + 1)).segment_subset hφ hψS
  have hbound : ∀ x ∈ segment ℝ (φ k) (ψ k), ‖Df x - Df (φ k)‖ ≤ ε := by
    intro x hx
    apply le_of_lt
    have hdist : dist x (φ k) < δ := by
      rw [dist_eq_norm]
      exact (norm_sub_le_of_mem_segment hx).trans_lt
        (hψk.trans_lt (lt_of_lt_of_le hψ (min_le_right _ _)))
    simpa only [dist_eq_norm] using adh x (ahG hx) (φ k) hφ hdist
  have awd := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x (_ : x ∈ segment ℝ (φ k) (ψ k)) ↦ (hDf x).hasFDerivWithinAt)
    hbound (convex_segment (φ k) (ψ k))
    (left_mem_segment ℝ (φ k) (ψ k)) (right_mem_segment ℝ (φ k) (ψ k))
  exact awd.trans (mul_le_mul_of_nonneg_left hψk hε.le)
theorem mlO [FiniteDimensional ℝ E]
    (n : ℕ) (f : C(E, F)) (hf : Qn ℝ n f) :
    Qn ℝ n (fun φ : C(K, E) ↦ f.comp φ) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr f.continuous_postcomp
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one] at hf ⊢
    obtain ⟨df, hdf, hderiv⟩ := contDiff_succ_iff_hasFDerivAt.mp hf
    let Df : C(E, E →L[ℝ] F) := ⟨df, hdf.continuous⟩
    refine contDiff_succ_iff_hasFDerivAt.mpr
      ⟨fun φ ↦ dSf (Df.comp φ), ?_, fun φ ↦ mlN f Df hderiv φ⟩
    exact (c9g (K := K) (E := E) (F := F)).contDiff.comp (ih Df hdf)
theorem qfQ [FiniteDimensional ℝ E]
    (f : C(E, F)) (hf : Qn ℝ ∞ f) :
    Qn ℝ ∞ (fun φ : C(K, E) ↦ f.comp φ) :=
  contDiff_infty.mpr fun n ↦ mlO n f (contDiff_infty.mp hf n)
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Set Filter
namespace PoincareMT.xT
variable {P Q R : Type*}
  [Qa P] [Qb ℝ P] [Qt P]
  [Qa Q] [Qb ℝ Q] [Qt Q]
  [Qa R] [Qb ℝ R] [Qt R]
theorem lwh (H : P × Q → R) (hH : Qn ℝ ∞ H) (u : P × Q)
    (hi : ((fderiv ℝ H u).comp (ContinuousLinearMap.inr ℝ P Q)).IsInvertible) :
    ∃ (sigma : P → Q) (U : Set P) (W : Set (P × Q)),
      IsOpen U ∧ u.1 ∈ U ∧ IsOpen W ∧ u ∈ W ∧
      sigma u.1 = u.2 ∧ Qh ℝ ∞ sigma U ∧
      (∀ p ∈ U, (p, sigma p) ∈ W ∧ H (p, sigma p) = H u) ∧
      ∀ z ∈ W, H z = H u ↔ sigma z.1 = z.2 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hc : Ql ℝ ∞ H u := hH.contDiffAt
  let sigma := hc.implicitFunction hn hi
  have oO : sigma u.1 = u.2 := hc.implicitFunction_apply_self hn hi
  have hsmooth : Ql ℝ ∞ sigma u.1 := hc.contDiffAt_implicitFunction hn hi
  have eWT := hc.eventually_apply_implicitFunction hn hi
  have r7 : Tendsto (fun p ↦ (p, sigma p)) (𝓝 u.1) (𝓝 u) := by
    simpa only [oO, id_eq, Prod.mk.eta] using
      (continuousAt_id.prodMk hsmooth.continuousAt).tendsto
  obtain ⟨W, hW, amu, huW⟩ :=
    mem_nhds_iff.mp (hc.eventually_apply_eq_iff_implicitFunction hn hi)
  have hD : Qs (fun z : P × Q ↦
      (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ P Q)) :=
    (hH.continuous_fderiv hn).clm_comp_const _
  obtain ⟨e, he⟩ := hi
  have hInv : ∀ᶠ z in 𝓝 u,
      ((fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ P Q)).IsInvertible := by
    have heN : Set.range (fun e : Q ≃L[ℝ] R ↦ (e : Q →L[ℝ] R)) ∈
        𝓝 ((fderiv ℝ H u).comp (ContinuousLinearMap.inr ℝ P Q)) := by
      rw [← he]
      exact e.nhds
    exact hD.continuousAt.preimage_mem_nhds heN
  have iJ : ∀ᶠ p in 𝓝 u.1,
      (p, sigma p) ∈ W ∧ H (p, sigma p) = H u ∧
      ((fderiv ℝ H (p, sigma p)).comp (ContinuousLinearMap.inr ℝ P Q)).IsInvertible :=
    (r7.eventually (amu.mem_nhds huW)).and
      (eWT.and (r7.eventually hInv))
  obtain ⟨U, hU, hUopen, huU⟩ := mem_nhds_iff.mp iJ
  refine ⟨sigma, U, W, hUopen, huU, amu, huW, oO, ?_,
    fun p hp ↦ ⟨(hU hp).1, (hU hp).2.1⟩, hW⟩
  apply hUopen.contDiffOn_iff.mpr
  intro p hp
  have hcp : Ql ℝ ∞ H (p, sigma p) := hH.contDiffAt
  let ip := (hU hp).2.2
  let rho := hcp.implicitFunction hn ip
  have jD : rho p = sigma p := hcp.implicitFunction_apply_self hn ip
  have j3n : Ql ℝ ∞ rho p := hcp.contDiffAt_implicitFunction hn ip
  have y8Z : Tendsto (fun q ↦ (q, rho q)) (𝓝 p) (𝓝 (p, sigma p)) := by
    simpa only [jD, id_eq] using (continuousAt_id.prodMk j3n.continuousAt).tendsto
  have heq : sigma =ᶠ[𝓝 p] rho := by
    filter_upwards [hcp.eventually_apply_implicitFunction hn ip,
      y8Z.eventually (amu.mem_nhds (hU hp).1)] with q hq hqW
    exact (hW hqW).mp (hq.trans (hU hp).2.1)
  exact j3n.congr_of_eventuallyEq heq
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped ContDiff
namespace PoincareMT.xT
variable {E V : Type*} [Qa E] [Qb ℝ E]
  [Qa V] [Qb ℝ V]
theorem j29 (G : ℝ × E → V) (s : ℝ) (y v : E)
    (hG : Ql ℝ ∞ G (s, y)) :
    Qe (fun r ↦ fderiv ℝ G (r, y) (0, v))
      (fderiv ℝ (fun x ↦ fderiv ℝ G (s, x) (1, 0)) y v) s := by
  have hDG : Qf ℝ (fderiv ℝ G) (s, y) :=
    (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have htime : Qe (fun r ↦ fderiv ℝ G (r, y) (0, v))
      (fderiv ℝ (fderiv ℝ G) (s, y) (1, 0) (0, v)) s := by
    simpa using (hDG.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))).clm_apply
        (hasDerivAt_const s ((0, v) : ℝ × E))
  have oD := (hDG.hasFDerivAt.comp y
    ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).clm_apply
      (hasFDerivAt_const ((1, 0) : ℝ × E) y)
  have hvalue : fderiv ℝ (fun x ↦ fderiv ℝ G (s, x) (1, 0)) y v =
      fderiv ℝ (fderiv ℝ G) (s, y) (0, v) (1, 0) := by
    simpa using congrArg (fun L : E →L[ℝ] V ↦ L v) oD.fderiv
  have htwo : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  rw [(hG.isSymmSndFDerivAt (by simpa using htwo)) ((1, 0) : ℝ × E) (0, v)] at htime
  exact htime.congr_deriv hvalue.symm
end PoincareMT.xT
end
section
namespace PoincareMT.xT
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
theorem jFX (L : E × ℝ →L[ℝ] F × ℝ) (K : E →L[ℝ] F)
    (htime : ∀ z, (L z).2 = z.2) (oD : ∀ W, (L (W, 0)).1 = K W) :
    Function.Bijective L ↔ Function.Bijective K := by
  have hsplit (z : E × ℝ) : (L z).1 = K z.1 + (L (0, z.2)).1 := by
    have hz : z = (z.1, 0) + (0, z.2) := by ext <;> simp
    calc
      _ = (L ((z.1, 0) + (0, z.2))).1 := congrArg (fun w ↦ (L w).1) hz
      _ = (L (z.1, 0)).1 + (L (0, z.2)).1 := by rw [map_add]; rfl
      _ = _ := by rw [oD]
  constructor
  · intro hL
    constructor
    · intro v w hvw
      have he : L (v, 0) = L (w, 0) :=
        Prod.ext (by simpa only [oD] using hvw) (by simp only [htime])
      exact congrArg Prod.fst (hL.1 he)
    · intro v
      obtain ⟨z, hz⟩ := hL.2 (v, 0)
      have ht : z.2 = 0 := by simpa only [htime] using congrArg Prod.snd hz
      refine ⟨z.1, ?_⟩
      have he := congrArg Prod.fst hz
      rw [hsplit, ht] at he
      have hzero : (L (0, 0)).1 = 0 := by
        change (L (0 : E × ℝ)).1 = 0
        rw [map_zero]
        rfl
      simpa only [hzero, add_zero] using he
  · intro hK
    constructor
    · intro v w hvw
      have ht : v.2 = w.2 := by simpa only [htime] using congrArg Prod.snd hvw
      refine Prod.ext (hK.1 ?_) ht
      have he := congrArg Prod.fst hvw
      rw [hsplit v, hsplit w, ht] at he
      exact add_right_cancel he
    · intro z
      obtain ⟨W, hW⟩ := hK.2 (z.1 - (L (0, z.2)).1)
      refine ⟨(W, z.2), Prod.ext ?_ (htime _)⟩
      rw [hsplit, hW]
      exact sub_add_cancel _ _
end PoincareMT.xT
end
section
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem mlJ {f g : ℝ → E} {K : Set ℝ} {s : ℝ}
    (heq : Set.EqOn f g K) (hs : s ∈ K) (hK : UniqueDiffWithinAt ℝ K s)
    (hf : Qf ℝ f s) (hg : Qf ℝ g s) :
    deriv f s = deriv g s := by
  rw [← hf.derivWithin hK, ← hg.derivWithin hK]
  exact derivWithin_congr heq (heq hs)
theorem y8M {f g : ℝ → E} {K : Set ℝ} {s : ℝ} {v : E}
    (heq : Set.EqOn f g K) (hs : s ∈ K) (hK : UniqueDiffWithinAt ℝ K s)
    (hf : Qe f v s) (hg : Qf ℝ g s) :
    Qe g v s :=
  hg.hasDerivAt.congr_deriv
    ((mlJ heq hs hK hf.differentiableAt hg).symm.trans hf.deriv)
theorem y8N {f g : ℝ → E} {K : Set ℝ} {s : ℝ} {v : E × E}
    (heq : Set.EqOn f g K) (hs : s ∈ K) (hK : UniqueDiffOn ℝ K)
    (hf : ∀ r ∈ K, Qf ℝ f r)
    (hg : ∀ r ∈ K, Qf ℝ g r)
    (hdg : Qf ℝ (deriv g) s)
    (zW : Qe (fun r ↦ (f r, deriv f r)) v s) :
    Qe (fun r ↦ (g r, deriv g r)) v s := by
  apply y8M (K := K) (s := s) ?_ hs (hK s hs) zW
    ((hg s hs).prodMk hdg)
  intro r hr
  exact Prod.ext (heq hr) (mlJ heq hr (hK r hr) (hf r hr) (hg r hr))
end PoincareMT.xT
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.aaE
theorem y99 {f : ℝ → ℝ} {x a : ℝ}
    (avZ : ∀ ε > 0, ∃ (b : ℝ → ℝ) (d : ℝ),
      b x = f x ∧ Qe b d x ∧
      (∀ᶠ y in 𝓝[>] x, f y ≤ b y) ∧ d ≤ a + ε)
    {r : ℝ} (hr : a < r) : ∃ᶠ y in 𝓝[>] x, slope f x y < r := by
  obtain ⟨b, d, hbx, hbd, j4, hd⟩ := avZ ((r - a) / 2) (by linarith)
  have hdr : d < r := by linarith
  have hfreq : ∃ᶠ y in 𝓝[>] x, slope b x y < r :=
    hbd.hasDerivWithinAt.liminf_right_slope_le hdr
  refine (hfreq.and_eventually (j4.and self_mem_nhdsWithin)).mono ?_
  intro y hy
  apply lt_of_le_of_lt _ hy.1
  rw [slope_def_field, slope_def_field, hbx]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hy.2.1 _) (le_of_lt (sub_pos.mpr hy.2.2))
theorem zaa {m : ℝ → ℝ} {c : ℝ}
    (hcont : Qd m (Ioi 0))
    (z5 : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), m t ≤ c + ε)
    (avZ : ∀ t > 0, ∀ ε > 0, ∃ (b : ℝ → ℝ) (d : ℝ),
      b t = m t ∧ Qe b d t ∧
      (∀ᶠ s in 𝓝[>] t, m s ≤ b s) ∧ d ≤ (c - m t) / t + ε)
    {T : ℝ} (hT : 0 < T) : m T ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, hma, ha⟩ := ((z5 ε hε).and (Ioo_mem_nhdsGT hT)).exists
  have hcont' : Qd m (Icc a T) :=
    hcont.mono fun t ht => lt_of_lt_of_le ha.1 ht.1
  have hslope : ∀ t ∈ Ico a T, ∀ r, (c - m t) / t < r →
      ∃ᶠ s in 𝓝[>] t, slope m t s < r := by
    intro t ht r hr
    exact y99
      (avZ t (lt_of_lt_of_le ha.1 ht.1)) hr
  apply image_le_of_liminf_slope_right_lt_deriv_boundary hcont' hslope hma
    (fun t => hasDerivAt_const t (c + ε)) ?_ ⟨ha.2.le, le_rfl⟩
  intro t ht hmt
  have htpos : 0 < t := lt_of_lt_of_le ha.1 ht.1
  apply div_neg_of_neg_of_pos _ htpos
  change m t = c + ε at hmt
  linarith
end PoincareMT.aaE
end
section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PoincareMT.aaE.Variation.Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
local instance afsF : Qa (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsG : Qb ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afsH : Qa (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsI : Qb ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem bkj (z : ℝ × ℝ → E) {p : ℝ × ℝ}
    (hz : Qf ℝ z p) :
    Qe (fun s ↦ z (s, p.2)) (fderiv ℝ z p (1, 0)) p.1 :=
  hz.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
theorem bCn (z : ℝ × ℝ → E) {p : ℝ × ℝ}
    (hz : Qf ℝ z p) :
    Qe (fun u ↦ z (p.1, u)) (fderiv ℝ z p (0, 1)) p.2 :=
  hz.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
theorem gqW {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (z : ℝ × ℝ → E) (hz : Qh ℝ ∞ z Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    ∃ k : E,
      Qe (fun u ↦ deriv (fun s ↦ z (s, u)) p.1) k p.2 ∧
      Qe (fun s ↦ deriv (fun u ↦ z (s, u)) p.2) k p.1 := by
  have hza := (hz p hp).contDiffAt (hΩ.mem_nhds hp)
  have hfd : Qf ℝ (fderiv ℝ z) p :=
    (hza.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let k := fderiv ℝ (fderiv ℝ z) p (0, 1) (1, 0)
  refine ⟨k, ?_, ?_⟩
  · have h := (bCn (fderiv ℝ z) hfd).clm_apply
      (hasDerivAt_const p.2 ((1 : ℝ), (0 : ℝ)))
    have hd : Qe (fun u ↦ fderiv ℝ z (p.1, u) (1, 0)) k p.2 := by
      simpa only [map_zero, add_zero] using h
    apply hd.congr_of_eventuallyEq
    have iJ : ∀ᶠ u in 𝓝 p.2, (p.1, u) ∈ Ω :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
    filter_upwards [iJ] with u hu
    exact (bkj z
      (((hz (p.1, u) hu).contDiffAt (hΩ.mem_nhds hu)).differentiableAt (by simp))).deriv
  · have h := (bkj (fderiv ℝ z) hfd).clm_apply
      (hasDerivAt_const p.1 ((0 : ℝ), (1 : ℝ)))
    have htwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      change (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    have hsym := (hza.isSymmSndFDerivAt htwo) (1, 0) (0, 1)
    have hd : Qe (fun s ↦ fderiv ℝ z (s, p.2) (0, 1)) k p.1 := by
      simpa only [map_zero, add_zero, hsym] using h
    apply hd.congr_of_eventuallyEq
    have iJ : ∀ᶠ s in 𝓝 p.1, (s, p.2) ∈ Ω :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
    filter_upwards [iJ] with s hs
    exact (bCn z
      (((hz (s, p.2) hs).contDiffAt (hΩ.mem_nhds hs)).differentiableAt (by simp))).deriv
theorem j1T
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ)
    (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (DV : E →L[ℝ] ℝ)
    {z q : ℝ → E} {u : ℝ} {w k : E}
    (hG : Qr G DG (z u)) (hV : Qr V DV (z u))
    (hz : Qe z w u) (hq : Qe q k u)
    (hsym : ∀ v v' : E, G (z u) v v' = G (z u) v' v) :
    Qe (fun v ↦ G (z v) (q v) (q v) / 2 + V (z v))
      (DG w (q u) (q u) / 2 + G (z u) (q u) k + DV w) u := by
  have d7 := ((hG.comp_hasDerivAt u hz).clm_apply hq).clm_apply hq
  have h := (d7.div_const 2).add (hV.comp_hasDerivAt u hz)
  convert h using 1 <;> try rfl
  simp only [add_apply, Function.comp_apply]
  rw [hsym k (q u)]
  ring
theorem mh6 {P : ℝ → E →L[ℝ] ℝ}
    {w : ℝ → E} {s d : ℝ} {k : E}
    (hP : Qf ℝ P s) (hw : Qe w k s)
    (nT : Qe (fun r ↦ P r (w s)) d s) :
    Qe (fun r ↦ P r (w r)) (d + P s k) s := by
  have hconst := hP.hasDerivAt.clm_apply (hasDerivAt_const s (w s))
  have hd : deriv P s (w s) = d := by
    simpa only [map_zero, add_zero] using hconst.unique nT
  simpa only [hd] using hP.hasDerivAt.clm_apply hw
end PoincareMT.aaE.Variation.Geometry
end
end
section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff intervalIntegral
namespace PoincareMT.aaE.Variation.Geometry
def a2O (C P : Set ℝ) (L : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ L (C ×ˢ P) z (0, 1)
theorem b0C {C P : Set ℝ}
    (hC : UniqueDiffOn ℝ C) (hP : IsOpen P) (L : ℝ × ℝ → ℝ)
    (hL : Qh ℝ ∞ L (C ×ˢ P)) :
    Qh ℝ ∞ (a2O C P L) (C ×ˢ P) :=
  (hL.fderivWithin (hC.prod hP.uniqueDiffOn) (by simp)).clm_apply contDiffOn_const
theorem czC {C P : Set ℝ} (hP : IsOpen P)
    (L : ℝ × ℝ → ℝ) (hL : Qh ℝ ∞ L (C ×ˢ P))
    {s u : ℝ} (hs : s ∈ C) (hu : u ∈ P) :
    Qe (fun v ↦ L (s, v)) (a2O C P L (s, u)) u := by
  have hd := ((hL (s, u) ⟨hs, hu⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hi : Qi (fun v : ℝ ↦ (s, v)) (0, 1) P u :=
    (hasDerivWithinAt_const u P s).prodMk (hasDerivWithinAt_id u P)
  exact (hd.comp_hasDerivWithinAt u hi (fun v hv ↦ ⟨hs, hv⟩)).hasDerivAt
    (hP.mem_nhds hu)
theorem dzE {a b : ℝ} (hab : a < b)
    {P : Set ℝ} (hP : IsOpen P) (L : ℝ × ℝ → ℝ)
    (hL : Qh ℝ ∞ L (Icc a b ×ˢ P)) {u : ℝ} (hu : u ∈ P) :
    Qe (fun v ↦ ∫ s in a..b, L (s, v))
      (∫ s in a..b, a2O (Icc a b) P L (s, u)) u := by
  let L' := a2O (Icc a b) P L
  have hL' : Qh ℝ ∞ L' (Icc a b ×ˢ P) :=
    b0C (uniqueDiffOn_Icc hab) hP L hL
  have sO (v : ℝ) (hv : v ∈ P) : Qd (fun s ↦ L (s, v)) (Icc a b) :=
    hL.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, hv⟩)
  have c8R (v : ℝ) (hv : v ∈ P) : Qd (fun s ↦ L' (s, v)) (Icc a b) :=
    hL'.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs ↦ ⟨hs, hv⟩)
  obtain ⟨l, r, hulr, iJ, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hP.mem_nhds hu)
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_Icc : Qm (Icc l r))).exists_bound_of_continuousOn
    (hL'.continuousOn.mono (prod_mono Subset.rfl hsub))
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v s ↦ L (s, v)) (F' := fun v s ↦ L' (s, v))
    (bound := fun _ ↦ K) iJ ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hP.mem_nhds hu] with v hv
    exact ((sO v hv).intervalIntegrable_of_Icc hab.le).aestronglyMeasurable_restrict_uIoc
  · exact (sO u hu).intervalIntegrable_of_Icc hab.le
  · exact ((c8R u hu).intervalIntegrable_of_Icc hab.le).aestronglyMeasurable_restrict_uIoc
  · exact Eventually.of_forall (fun s hs v hv ↦ hK (s, v)
      ⟨Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab.le] using hs), hv⟩)
  · exact Eventually.of_forall (fun s hs v hv ↦ czC hP L hL
      (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab.le] using hs)) (hsub hv))
theorem lvG {a b : ℝ} (hab : a < b)
    {P : Set ℝ} (hP : IsOpen P) (L : ℝ × ℝ → ℝ)
    (hL : Qh ℝ ∞ L (Icc a b ×ˢ P)) {u : ℝ} (hu : u ∈ P) :
    Qe (fun v ↦ deriv (fun w ↦ ∫ s in a..b, L (s, w)) v)
      (∫ s in a..b, a2O (Icc a b) P
        (a2O (Icc a b) P L) (s, u)) u := by
  have hd := dzE hab hP (a2O (Icc a b) P L)
    (b0C (uniqueDiffOn_Icc hab) hP L hL) hu
  apply hd.congr_of_eventuallyEq
  filter_upwards [hP.mem_nhds hu] with v hv
  exact (dzE hab hP L hL hv).deriv
end PoincareMT.aaE.Variation.Geometry
end
end
section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT.aaE.Variation
theorem zan {c : ℝ} (hc : 0 < c)
    (R V S G C D : ℝ → ℝ)
    (hRc : Qd R (Icc 0 c)) (hVc : Qd V (Icc 0 c))
    (hR : ∀ s ∈ Ioo 0 c, Qe R (-2 * s * S s + G s) s)
    (hV : ∀ s ∈ Ioo 0 c, Qe V (-4 * s * C s + 4 * s ^ 2 * G s) s)
    (hD : Qg D volume 0 c)
    (htrace : ∀ s ∈ Ioo 0 c,
      c ^ 2 * D s = 2 - 4 * s ^ 2 * R s + 2 * s ^ 4 * S s - s ^ 2 * C s) :
    c ^ 2 * (∫ s in 0..c, D s) =
      2 * c - c ^ 3 * R c + c * V c / 4 -
        (∫ s in 0..c, V s / 2 + 2 * s ^ 2 * R s) / 2 := by
  let A : ℝ → ℝ := fun s => V s / 2 + 2 * s ^ 2 * R s
  let Q : ℝ → ℝ := fun s => -(s ^ 3 * R s) + s * V s / 4
  have hAc : Qd A (Icc 0 c) :=
    (hVc.div_const 2).add ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hRc)
  have hQc : Qd Q (Icc 0 c) :=
    ((continuousOn_id.pow 3).mul hRc).neg.add ((continuousOn_id.mul hVc).div_const 4)
  have hAi : Qg A volume 0 c := hAc.intervalIntegrable_of_Icc hc.le
  have hQi : Qg (fun s => c ^ 2 * D s - 2 + A s / 2) volume 0 c :=
    ((hD.const_mul _).sub intervalIntegrable_const).add (hAi.div_const 2)
  have hQd (s : ℝ) (hs : s ∈ Ioo 0 c) :
      Qe Q (c ^ 2 * D s - 2 + A s / 2) s := by
    have h := (((hasDerivAt_pow 3 s).mul (hR s hs)).neg).add
      (((hasDerivAt_id s).mul (hV s hs)).div_const 4)
    apply h.congr_deriv
    rw [htrace s hs]
    dsimp only [A]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, one_mul, id_eq]
    ring
  have avp : (∫ s in 0..c, c ^ 2 * D s - 2 + A s / 2) = Q c - Q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.le hQc hQd hQi
  rw [intervalIntegral.integral_add ((hD.const_mul _).sub intervalIntegrable_const)
      (hAi.div_const 2),
    intervalIntegral.integral_sub (hD.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_div] at avp
  simp only [Q, zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_mul, zero_div,
    neg_zero, add_zero, sub_zero, smul_eq_mul] at avp
  change c ^ 2 * (∫ s in 0..c, D s) =
    2 * c - c ^ 3 * R c + c * V c / 4 - (∫ s in 0..c, A s) / 2
  linarith
theorem mlZ {c τ m : ℝ} (hc : 0 < c) (hτ : τ = c ^ 2)
    (R V S G C D : ℝ → ℝ)
    (hRc : Qd R (Icc 0 c)) (hVc : Qd V (Icc 0 c))
    (hR : ∀ s ∈ Ioo 0 c, Qe R (-2 * s * S s + G s) s)
    (hV : ∀ s ∈ Ioo 0 c, Qe V (-4 * s * C s + 4 * s ^ 2 * G s) s)
    (hD : Qg D volume 0 c)
    (htrace : ∀ s ∈ Ioo 0 c,
      c ^ 2 * D s = 2 - 4 * s ^ 2 * R s + 2 * s ^ 4 * S s - s ^ 2 * C s)
    (yP : V c = 0)
    (afT : (∫ s in 0..c, V s / 2 + 2 * s ^ 2 * R s) = 2 * c * m)
    (hindex : 0 ≤ ∫ s in 0..c, D s) :
    τ * R c + m ≤ 2 := by
  have hid := zan hc R V S G C D hRc hVc hR hV hD htrace
  rw [yP, afT] at hid
  have abK : 0 ≤ c * (2 - c ^ 2 * R c - m) := by
    have hnonneg := mul_nonneg (sq_nonneg c) hindex
    nlinarith only [hid, hnonneg]
  have hbound := nonneg_of_mul_nonneg_right abK hc
  rw [hτ]
  linarith
end PoincareMT.aaE.Variation
end
section
open Set Filter Topology
namespace PoincareMT.aaE
theorem dd8 {X Y : Type*} [Jg X] [UniformSpace Y]
    {a b : ℝ} {K : Set X} (hK : Qm K) (B : ℝ × X → Y)
    (hB : Qd B (Icc a b ×ˢ K))
    (α : ℕ → ℝ → X) (γ : ℝ → X)
    (hαK : ∀ᶠ k in atTop, MapsTo (α k) (Icc a b) K)
    (hγK : MapsTo γ (Icc a b) K)
    (hlim : Ji α γ atTop (Icc a b)) :
    Ji (fun k s ↦ B (s, α k s)) (fun s ↦ B (s, γ s)) atTop
      (Icc a b) := by
  have hpair : Ji (fun k s ↦ (s, α k s)) (fun s ↦ (s, γ s))
      atTop (Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with k hk
    intro s hs
    simpa only [dist_prod_same_left] using hk s hs
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually
    (F := fun k s ↦ (s, α k s)) (f := fun s ↦ (s, γ s)) (g := B)
    (t := Icc a b) (s := Icc a b ×ˢ K)
    (hαK.mono (fun k hk s hs ↦ ⟨hs, hk hs⟩))
    (fun s hs ↦ ⟨hs, hγK hs⟩)
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hB) hpair
theorem foY {X ι : Type*}
    [Jg X] [Jd X] (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    {a b : ℝ} (hab : a ≤ b) (γ : ℝ → X) (hγ : Qs γ)
    (α : ℕ → ℝ → X) (hlim : Ji α γ atTop (Icc a b)) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (c : Fin m → ι) (K : Fin m → Set X) (N : ℕ),
      Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      (∀ i, Qm (K i) ∧
        γ '' Icc (t i.castSucc) (t i.succ) ⊆ interior (K i) ∧ K i ⊆ U (c i)) ∧
      ∀ k ≥ N, ∀ i, MapsTo (α k) (Icc (t i.castSucc) (t i.succ)) (K i) := by
  classical
  let V : ι → Set (Icc a b) := fun i ↦ (fun s : Icc a b ↦ γ s) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i ↦
    (hU i).preimage (hγ.comp continuous_subtype_val)
  have bV6 : univ ⊆ ⋃ i, V i := by
    intro s _
    obtain ⟨i, hi⟩ := hcover (γ s)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨u, hua, cYj, ⟨m, hum⟩, aiE⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hV bV6
  let t : Fin (m + 1) → ℝ := fun i ↦ u i
  have htm : Monotone t := fun i j hij ↦ cYj hij
  have hta : t 0 = a := hua
  have htb : t (Fin.last m) = b := hum m le_rfl
  choose c hc using fun i : Fin m ↦ aiE i.1
  have hsub (i : Fin m) : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := by
    intro s hs
    exact ⟨(u i.1).2.1.trans hs.1, hs.2.trans (u (i.1 + 1)).2.2⟩
  have hsrc (i : Fin m) : γ '' Icc (t i.castSucc) (t i.succ) ⊆ U (c i) := by
    rintro _ ⟨s, hs, rfl⟩
    exact hc i (show (⟨s, hsub i hs⟩ : Icc a b) ∈ Icc (u i.1) (u (i.1 + 1)) from hs)
  have hcompact (i : Fin m) : Qm (γ '' Icc (t i.castSucc) (t i.succ)) :=
    isCompact_Icc.image hγ
  choose K hK hγK hKU using fun i ↦ exists_compact_between (hcompact i) (hU (c i)) (hsrc i)
  have htail (i : Fin m) : ∀ᶠ k in atTop,
      MapsTo (α k) (Icc (t i.castSucc) (t i.succ)) (K i) := by
    obtain ⟨δ, hδ, aby⟩ := (hcompact i).exists_cthickening_subset_open
      isOpen_interior (hγK i)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with k hk
    intro s hs
    apply interior_subset (aby ?_)
    exact Metric.mem_cthickening_of_dist_le _ (γ s) _ _
      (mem_image_of_mem γ hs) (by simpa only [dist_comm] using (hk s (hsub i hs)).le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr htail)
  exact ⟨m, t, c, K, N, htm, hta, htb, fun i ↦ ⟨hK i, hγK i, hKU i⟩, hN⟩
end PoincareMT.aaE
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aaE.aun
variable {E : Type*} [Qa E] [Qb ℝ E]
def iEb : Jh (0 : ℝ) := default
def eXd (k : ℕ) (A : E) (x : ℝ) : E :=
  (x ^ k / (k.factorial : ℝ)) • A
theorem qbA (k : ℕ) (A : E) :
    Qn ℝ ∞ (eXd k A) :=
  ((contDiff_id.pow k).div_const _).smul_const A
theorem qbB (k m : ℕ) (A : E) :
    iteratedDeriv m (eXd k A) 0 = if m = k then A else 0 := by
  unfold eXd
  have hp : ContDiffAt ℝ m (fun x : ℝ ↦ x ^ k / (k.factorial : ℝ)) 0 := by fun_prop
  rw [iteratedDeriv_smul_const hp A, iteratedDeriv_div_const,
    iteratedDeriv_fun_pow_zero]
  by_cases h : m = k <;> simp [h, Nat.factorial_ne_zero]
def f1q (k : ℕ) (A : E) (x : ℝ) : E :=
  iEb x • eXd k A x
theorem qbC (k : ℕ) (A : E) :
    Qn ℝ ∞ (f1q k A) :=
  iEb.contDiff.smul (qbA k A)
theorem qbD (k : ℕ) (A : E) :
    Jc (f1q k A) :=
  iEb.hasCompactSupport.smul_right
theorem qbE (k : ℕ) (A : E) :
    f1q k A =ᶠ[𝓝 0] eXd k A := by
  filter_upwards [iEb.eventuallyEq_one] with x hx
  simp only [f1q, hx, Pi.one_apply, one_smul]
theorem qbF (k : ℕ) (A : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → E, Qn ℝ ∞ f ∧ Jc f ∧
      (∀ m < k, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ ε) ∧
      (∀ m, iteratedDeriv m f 0 = if m = k then A else 0) := by
  let φ := f1q k A
  have hφ : Qn ℝ ∞ φ := qbC k A
  have hsupp : Jc φ := qbD k A
  choose B hB using fun m : ℕ ↦
    (hsupp.iteratedFDeriv m).exists_bound_of_continuous
      ((hφ.of_le (show (m : ℕ∞ω) ≤ ∞ from
        WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv')
  let C := 1 + ∑ m ∈ Finset.range k, max 0 (B m)
  have hsum : 0 ≤ ∑ m ∈ Finset.range k, max 0 (B m) :=
    Finset.sum_nonneg (fun m _ ↦ le_max_left _ _)
  have hC : 0 < C := by dsimp only [C]; linarith
  have hBC (m : ℕ) (hm : m < k) : B m ≤ C := by
    have h := Finset.single_le_sum (s := Finset.range k) (f := fun i ↦ max 0 (B i))
      (fun i _ ↦ le_max_left 0 (B i)) (Finset.mem_range.mpr hm)
    dsimp only [C]
    linarith [le_max_right 0 (B m)]
  let r := min 1 (ε / C)
  have hr : 0 < r := lt_min zero_lt_one (div_pos hε hC)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrC : r * C ≤ ε := (le_div_iff₀ hC).mp (min_le_right 1 (ε / C))
  let f : ℝ → E := fun x ↦ r ^ k • φ (r⁻¹ * x)
  have hf : Qn ℝ ∞ f :=
    (hφ.comp (contDiff_const.mul contDiff_id)).const_smul (r ^ k)
  have hfsupp : Jc f := by
    exact (hsupp.comp_smul (inv_ne_zero hr.ne')).smul_left
  have hderiv (m : ℕ) (x : ℝ) :
      iteratedFDeriv ℝ m f x =
        (r ^ k * (r⁻¹) ^ m) • iteratedFDeriv ℝ m φ (r⁻¹ * x) := by
    have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hc : Qn ℝ ∞ (fun y : ℝ ↦ φ (r⁻¹ • y)) :=
      hφ.comp ((contDiff_id : Qn ℝ ∞ (id : ℝ → ℝ)).const_smul r⁻¹)
    rw [show f = fun x ↦ r ^ k • φ (r⁻¹ • x) from rfl]
    rw [iteratedFDeriv_const_smul_apply' (i := m) (a := r ^ k)
      (hc.of_le hm).contDiffAt]
    rw [iteratedFDeriv_comp_const_smul r⁻¹ (hφ.of_le hm)]
    simp only [smul_smul, smul_eq_mul]
  have cQ (m : ℕ) (hm : m < k) (x : ℝ) : ‖iteratedFDeriv ℝ m f x‖ ≤ ε := by
    have xg : r ^ k * (r⁻¹) ^ m = r ^ (k - m) := by
      rw [pow_sub₀ r hr.ne' hm.le, inv_pow]
    have hpow : r ^ (k - m) ≤ r := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ k - m by omega)
    rw [hderiv, xg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr.le _)]
    calc
      r ^ (k - m) * ‖iteratedFDeriv ℝ m φ (r⁻¹ * x)‖ ≤ r ^ (k - m) * C :=
        mul_le_mul_of_nonneg_left ((hB m _).trans (hBC m hm)) (pow_nonneg hr.le _)
      _ ≤ r * C := mul_le_mul_of_nonneg_right hpow hC.le
      _ ≤ ε := hrC
  have iJ : f =ᶠ[𝓝 0] eXd k A := by
    have hc : Tendsto (fun x : ℝ ↦ r⁻¹ * x) (𝓝 0) (𝓝 0) := by
      have hc : Qs (fun x : ℝ ↦ r⁻¹ * x) :=
        continuous_const.mul continuous_id
      simpa only [ContinuousAt, mul_zero] using
        hc.continuousAt (x := (0 : ℝ))
    filter_upwards [hc.eventually (qbE k A)] with x hx
    change r ^ k • f1q k A (r⁻¹ * x) = eXd k A x
    rw [hx]
    unfold eXd
    rw [smul_smul]
    congr 1
    rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  exact ⟨f, hf, hfsupp, cQ, fun m ↦
    (iJ.iteratedDeriv_eq m).trans (qbB k m A)⟩
variable [FiniteDimensional ℝ E]
theorem mhY (A : ℕ → E) :
    ∃ f : ℝ → E, Qn ℝ ∞ f ∧ ∀ m, iteratedDeriv m f 0 = A m := by
  choose f hf hsupp cQ nQ using fun k : ℕ ↦
    qbF k (A k) (ε := (1 / 2 : ℝ) ^ k) (by positivity)
  have ad5 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose B hB using fun m k : ℕ ↦
    ((hsupp k).iteratedFDeriv m).exists_bound_of_continuous
      (((hf k).of_le (show (m : ℕ∞ω) ≤ ∞ from
        WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv')
  let C : ℕ → ℕ → ℝ := fun m k ↦ if m < k then (1 / 2 : ℝ) ^ k else B m k
  have qhg (m : ℕ) : Summable (C m) := by
    apply ad5.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop m] with k hk
    simp only [C, if_pos hk]
  have hbound (m k : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ m (f k) x‖ ≤ C m k := by
    by_cases h : m < k
    · simpa only [C, if_pos h] using cQ k m h x
    · simpa only [C, if_neg h] using hB m k x
  let g : ℝ → E := fun x ↦ ∑' k, f k x
  have hg : Qn ℝ ∞ g :=
    contDiff_tsum hf (fun m _ ↦ qhg m) (fun m k x _ ↦ hbound m k x)
  refine ⟨g, hg, ?_⟩
  intro m
  have hd : iteratedFDeriv ℝ m g 0 = ∑' k, iteratedFDeriv ℝ m (f k) 0 :=
    iteratedFDeriv_tsum_apply hf (fun j _ ↦ qhg j)
      (fun j k x _ ↦ hbound j k x) (by simp) 0
  have hj : iteratedDeriv m g 0 = ∑' k, iteratedDeriv m (f k) 0 := by
    simp only [iteratedDeriv_eq_equiv_comp, Function.comp_apply]
    rw [hd]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) E).symm.toContinuousLinearEquiv.map_tsum
  rw [hj]
  simp only [nQ]
  simpa only [eq_comm] using (tsum_ite_eq m (fun k ↦ A k))
end PoincareMT.aaE.aun
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aaE.aun
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem qbk (F : ℕ → ℝ → E)
    (hF : ∀ k x, Qe (F k) (F (k + 1) x) x) : Qn ℝ ∞ (F 0) := by
  have hiter (k : ℕ) : iteratedDeriv k (F 0) = F k := by
    induction k with
    | zero => exact iteratedDeriv_zero
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext (fun x ↦ (hF k x).deriv)
  apply contDiff_of_differentiable_iteratedDeriv (n := ⊤)
  intro k _
  rw [hiter k]
  exact fun x ↦ (hF k x).differentiableAt
noncomputable def dVQ (a b : ℝ) (f l r : ℕ → ℝ → E)
    (k : ℕ) (x : ℝ) : E :=
  if x ≤ a then l k x else if x ≤ b then f k x else r k x
theorem mhN {a b : ℝ} {f l r : ℕ → ℝ → E}
    (k : ℕ) {x : ℝ} (hx : x ≤ a) : dVQ a b f l r k x = l k x :=
  if_pos hx
theorem gMa {a b : ℝ} {f l r : ℕ → ℝ → E}
    (hl : ∀ k, l k a = f k a) (k : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    dVQ a b f l r k x = f k x := by
  by_cases ha : x ≤ a
  · have hxa : x = a := le_antisymm ha hx.1
    simpa only [dVQ, hxa, le_refl, if_pos] using hl k
  · simp only [dVQ, if_neg ha, if_pos hx.2]
theorem mhO {a b : ℝ} (hab : a < b)
    {f l r : ℕ → ℝ → E} (hr : ∀ k, r k b = f k b)
    (k : ℕ) {x : ℝ} (hx : b ≤ x) :
    dVQ a b f l r k x = r k x := by
  have hxa : ¬ x ≤ a := not_le.mpr (hab.trans_le hx)
  by_cases hxb : x ≤ b
  · have zca : x = b := le_antisymm hxb hx
    simpa only [dVQ, zca, not_le.mpr hab, if_false, le_refl, if_true]
      using (hr k).symm
  · simp only [dVQ, if_neg hxa, if_neg hxb]
theorem qbl {a b : ℝ} (hab : a < b)
    (f l r : ℕ → ℝ → E)
    (hf : ∀ k x, x ∈ Icc a b → Qi (f k) (f (k + 1) x) (Icc a b) x)
    (hl : ∀ k x, Qe (l k) (l (k + 1) x) x)
    (hr : ∀ k x, Qe (r k) (r (k + 1) x) x)
    (hla : ∀ k, l k a = f k a) (hrb : ∀ k, r k b = f k b)
    (k : ℕ) (x : ℝ) :
    Qe (dVQ a b f l r k)
      (dVQ a b f l r (k + 1) x) x := by
  let F := dVQ a b f l r
  have hL : EqOn (F k) (l k) (Iic a) := fun _ hx ↦ mhN k hx
  have hC : EqOn (F k) (f k) (Icc a b) :=
    fun _ hx ↦ gMa hla k hx
  have hR : EqOn (F k) (r k) (Ici b) :=
    fun _ hx ↦ mhO hab hrb k hx
  rcases lt_trichotomy x a with hxa | hxa | hax
  · rw [mhN (k + 1) hxa.le]
    exact (hl k x).congr_of_eventuallyEq (eventuallyEq_of_mem (Iic_mem_nhds hxa) hL)
  · subst x
    have hleft : Qi (F k) (f (k + 1) a) (Iic a) a := by
      rw [← hla (k + 1)]
      exact (hl k a).hasDerivWithinAt.congr_of_mem hL self_mem_Iic
    have hcenter : Qi (F k) (f (k + 1) a) (Icc a b) a :=
      (hf k a ⟨le_rfl, hab.le⟩).congr_of_mem hC ⟨le_rfl, hab.le⟩
    rw [gMa hla (k + 1) ⟨le_rfl, hab.le⟩]
    apply (hleft.union hcenter).hasDerivAt
    rw [Iic_union_Icc_eq_Iic hab.le]
    exact Iic_mem_nhds hab
  · rcases lt_trichotomy x b with hxb | hxb | hbx
    · rw [gMa hla (k + 1) ⟨hax.le, hxb.le⟩]
      exact ((hf k x ⟨hax.le, hxb.le⟩).congr_of_mem hC ⟨hax.le, hxb.le⟩).hasDerivAt
        (Icc_mem_nhds hax hxb)
    · subst x
      have hcenter : Qi (F k) (f (k + 1) b) (Icc a b) b :=
        (hf k b ⟨hab.le, le_rfl⟩).congr_of_mem hC ⟨hab.le, le_rfl⟩
      have hright : Qi (F k) (f (k + 1) b) (Ici b) b := by
        rw [← hrb (k + 1)]
        exact (hr k b).hasDerivWithinAt.congr_of_mem hR self_mem_Ici
      rw [gMa hla (k + 1) ⟨hab.le, le_rfl⟩]
      apply (hcenter.union hright).hasDerivAt
      rw [Icc_union_Ici_eq_Ici hab.le]
      exact Ici_mem_nhds hab
    · rw [mhO hab hrb (k + 1) hbx.le]
      exact (hr k x).congr_of_eventuallyEq (eventuallyEq_of_mem (Ici_mem_nhds hbx) hR)
theorem qbm {a b : ℝ} (hab : a < b)
    (f l r : ℝ → E) (hf : Qh ℝ ∞ f (Icc a b))
    (hl : Qn ℝ ∞ l) (hr : Qn ℝ ∞ r)
    (hla : ∀ k, iteratedDeriv k l a = iteratedDerivWithin k f (Icc a b) a)
    (hrb : ∀ k, iteratedDeriv k r b = iteratedDerivWithin k f (Icc a b) b) :
    ∃ g : ℝ → E, Qn ℝ ∞ g ∧ EqOn g f (Icc a b) := by
  let F := dVQ a b
    (fun k ↦ iteratedDerivWithin k f (Icc a b)) (fun k ↦ iteratedDeriv k l)
      (fun k ↦ iteratedDeriv k r)
  have hk (k : ℕ) : (k : ℕ∞ω) < ∞ := by
    change (↑(k : ℕ∞) : ℕ∞ω) < ↑(⊤ : ℕ∞)
    exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
  have hF : ∀ k x, Qe (F k) (F (k + 1) x) x := by
    apply qbl hab _ _ _ _ _ _ hla hrb
    · intro k x hx
      rw [iteratedDerivWithin_succ]
      exact ((hf.differentiableOn_iteratedDerivWithin (hk k) (uniqueDiffOn_Icc hab)) x hx).hasDerivWithinAt
    · intro k x
      rw [iteratedDeriv_succ]
      exact (hl.differentiable_iteratedDeriv k (hk k) x).hasDerivAt
    · intro k x
      rw [iteratedDeriv_succ]
      exact (hr.differentiable_iteratedDeriv k (hk k) x).hasDerivAt
  refine ⟨F 0, qbk F hF, ?_⟩
  intro x hx
  simpa only [iteratedDerivWithin_zero] using gMa hla 0 hx
end PoincareMT.aaE.aun
end
section
open Filter Topology
namespace PoincareMT.aaE.aun
theorem mi2 {H : Type*} [Qa H]
    [Qb ℝ H] (v : ℕ → H) (w : H) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ k, ‖v k‖ ≤ C)
    (aaj : ∀ l : H →L[ℝ] ℝ, Tendsto (fun k => l (v k)) atTop (𝓝 (l w)))
    (Q : H →L[ℝ] H →L[ℝ] ℝ) (Qk : ℕ → H →L[ℝ] H →L[ℝ] ℝ)
    (mo : ∀ z, 0 ≤ Q z z)
    (hQ : Tendsto (fun k => ‖Qk k - Q‖) atTop (𝓝 (0 : ℝ))) :
    ∃ ell : ℕ → ℝ, Tendsto ell atTop (𝓝 (Q w w)) ∧
      ∀ k, ell k ≤ Qk k (v k) (v k) := by
  have yJ : Tendsto (fun k => ‖Qk k - Q‖ * C ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h := hQ.mul_const (C ^ 2)
    simpa only [zero_mul] using h
  have hlin := ((aaj (Q.flip w)).add (aaj (Q w))).sub
    (tendsto_const_nhds (x := Q w w) (f := atTop))
  have hlim : Tendsto
      (fun k => Q (v k) w + Q w (v k) - Q w w - ‖Qk k - Q‖ * C ^ 2)
      atTop (𝓝 (Q w w)) := by
    simpa only [ContinuousLinearMap.flip_apply, add_sub_cancel_right, sub_zero] using
      hlin.sub yJ
  refine ⟨_, hlim, ?_⟩
  intro k
  have hnonneg := mo (v k - w)
  simp only [map_sub, sub_apply] at hnonneg
  have hnorm : |(Qk k - Q) (v k) (v k)| ≤ ‖Qk k - Q‖ * C ^ 2 := by
    calc
      |(Qk k - Q) (v k) (v k)| ≤ ‖Qk k - Q‖ * ‖v k‖ * ‖v k‖ :=
        (Qk k - Q).le_opNorm₂ _ _
      _ ≤ ‖Qk k - Q‖ * C * C := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hbound k) (Qk k - Q).opNorm_nonneg
        · exact hbound k
        · exact norm_nonneg _
        · exact mul_nonneg (Qk k - Q).opNorm_nonneg hC
      _ = _ := by ring
  have zL := (abs_le.mp hnorm).1
  simp only [sub_apply] at zL
  linarith
theorem iBi {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, Qa (H i)] [∀ i, Qb ℝ (H i)]
    (v : ∀ i, ℕ → H i) (w : ∀ i, H i) (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hbound : ∀ i k, ‖v i k‖ ≤ C i)
    (aaj : ∀ i, ∀ l : H i →L[ℝ] ℝ,
      Tendsto (fun k => l (v i k)) atTop (𝓝 (l (w i))))
    (Q : ∀ i, H i →L[ℝ] H i →L[ℝ] ℝ)
    (Qk : ∀ i, ℕ → H i →L[ℝ] H i →L[ℝ] ℝ)
    (mo : ∀ i z, 0 ≤ Q i z z)
    (hQ : ∀ i, Tendsto (fun k => ‖Qk i k - Q i‖) atTop (𝓝 (0 : ℝ)))
    (potential action : ℕ → ℝ) (P L : ℝ)
    (aoS : Tendsto potential atTop (𝓝 P)) (afT : Tendsto action atTop (𝓝 L))
    (zQ : ∀ k, (∑ i, Qk i k (v i k) (v i k)) + potential k ≤ action k) :
    (∑ i, Q i (w i) (w i)) + P ≤ L := by
  classical
  choose ell hlim hell using fun i => mi2 (v i) (w i) (C i) (hC i)
    (hbound i) (aaj i) (Q i) (Qk i) (mo i) (hQ i)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  apply le_of_tendsto_of_tendsto (hsum.add aoS) afT
  apply Filter.Eventually.of_forall
  intro k
  exact (add_le_add (Finset.sum_le_sum (fun i _ => hell i k)) le_rfl).trans (zQ k)
end PoincareMT.aaE.aun
end
section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 800000
open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff
namespace PoincareMT.aaE.aun
variable {E : Type*} [Qa E] [Qb ℝ E]
noncomputable local instance aftl : Qa (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance cA5 : Qb ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance aftm :
    Qa (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance cA6 : Qb ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance aftn :
    Qa (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
theorem gAe
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ)
    (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (DV : E →L[ℝ] ℝ)
    (x η v ν : E) (ε : ℝ)
    (hG : Qr G DG (x + ε • η))
    (hV : Qr V DV (x + ε • η))
    (hsym : ∀ z z' : E, G (x + ε • η) z z' = G (x + ε • η) z' z) :
    Qe
      (fun e : ℝ => G (x + e • η) (v + e • ν) (v + e • ν) / 2 +
        V (x + e • η))
      (DG η (v + ε • ν) (v + ε • ν) / 2 +
        G (x + ε • η) (v + ε • ν) ν + DV η) ε := by
  have hx : Qe (fun e : ℝ => x + e • η) η ε := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id ε).smul_const η).const_add x
  have hv : Qe (fun e : ℝ => v + e • ν) ν ε := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id ε).smul_const ν).const_add v
  have hGc : Qe (fun e : ℝ ↦ G (x + e • η)) (DG η) ε :=
    by simpa only [Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt ε (l := G) (l' := DG) hG hx
  have zbG := (hGc.clm_apply hv).clm_apply hv
  have aQh : Qe (fun e : ℝ ↦ V (x + e • η)) (DV η) ε :=
    HasFDerivAt.comp_hasDerivAt ε (l := V) (l' := DV) hV hx
  have aJ9 := (zbG.div_const 2).add aQh
  convert aJ9 using 1 <;> try rfl
  show DG η (v + ε • ν) (v + ε • ν) / 2 +
      G (x + ε • η) (v + ε • ν) ν + DV η =
    (DG η (v + ε • ν) (v + ε • ν) + G (x + ε • η) ν (v + ε • ν) +
      G (x + ε • η) (v + ε • ν) ν) / 2 + DV η
  rw [hsym ν (v + ε • ν)]
  ring
theorem qce {x D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) :
    (x + D) ^ 2 / 2 + (x + D) + 1 ≤ (D ^ 2 + D + 3) * (1 + x ^ 2) := by
  nlinarith [sq_nonneg (x - D), sq_nonneg (x - 1),
    mul_nonneg hD (sq_nonneg x), mul_nonneg (sq_nonneg D) (sq_nonneg x)]
theorem qcf
    (G : E →L[ℝ] E →L[ℝ] ℝ) (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (DV : E →L[ℝ] ℝ) (v η ν : E) {ε C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hε : |ε| ≤ 1)
    (hG : ‖G‖ ≤ C) (hDG : ‖DG‖ ≤ C) (hDV : ‖DV‖ ≤ C)
    (hη : ‖η‖ ≤ D) (hν : ‖ν‖ ≤ D) :
    ‖DG η (v + ε • ν) (v + ε • ν) / 2 + G (v + ε • ν) ν + DV η‖ ≤
      C * D * (D ^ 2 + D + 3) * (1 + ‖v‖ ^ 2) := by
  let W := ‖v‖ + D
  have hW : 0 ≤ W := add_nonneg (norm_nonneg v) hD
  have hv : ‖v + ε • ν‖ ≤ W := by
    calc
      ‖v + ε • ν‖ ≤ ‖v‖ + ‖ε • ν‖ := norm_add_le _ _
      _ = ‖v‖ + |ε| * ‖ν‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v‖ + 1 * D := by gcongr
      _ = W := by rw [one_mul]
  have hDGη : ‖DG η‖ ≤ C * D :=
    (DG.le_opNorm η).trans (mul_le_mul hDG hη (norm_nonneg η) hC)
  have ht : ‖DG η (v + ε • ν) (v + ε • ν)‖ ≤ C * D * W ^ 2 := by
    calc
      _ ≤ ‖DG η‖ * ‖v + ε • ν‖ * ‖v + ε • ν‖ := (DG η).le_opNorm₂ _ _
      _ ≤ (C * D) * W * W := by gcongr
      _ = C * D * W ^ 2 := by ring
  have hg : ‖G (v + ε • ν) ν‖ ≤ C * W * D := by
    calc
      _ ≤ ‖G‖ * ‖v + ε • ν‖ * ‖ν‖ := G.le_opNorm₂ _ _
      _ ≤ C * W * D := by gcongr
  have hdv : ‖DV η‖ ≤ C * D :=
    (DV.le_opNorm η).trans (mul_le_mul hDV hη (norm_nonneg η) hC)
  calc
    _ ≤ (‖DG η (v + ε • ν) (v + ε • ν) / 2‖ + ‖G (v + ε • ν) ν‖) +
        ‖DV η‖ := (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C * D * W ^ 2 / 2 + C * W * D) + C * D := by
      rw [norm_div, Real.norm_ofNat]
      gcongr
    _ = C * D * (W ^ 2 / 2 + W + 1) := by ring
    _ ≤ C * D * ((D ^ 2 + D + 3) * (1 + ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (qce (norm_nonneg v) hD)
        (mul_nonneg hC hD)
    _ = _ := by ring
theorem iBl {a b δ C D : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (K : Set E) (u w η ν : ℝ → E)
    (hu : Qd u (Icc a b)) (hw : MemLp w 2 (volume.restrict (Icc a b)))
    (hη : Qd η (Icc a b)) (hν : Qd ν (Icc a b))
    (G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ → E → ℝ)
    (DG : ℝ → E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (DV : ℝ → E → E →L[ℝ] ℝ)
    (bZ8 : Qd (fun p : ℝ × E ↦ G p.1 p.2) (Icc a b ×ˢ K))
    (cZq : Qd (fun p : ℝ × E ↦ V p.1 p.2) (Icc a b ×ˢ K))
    (kPr : Qd (fun p : ℝ × E ↦ DG p.1 p.2) (Icc a b ×ˢ K))
    (zbH : Qd (fun p : ℝ × E ↦ DV p.1 p.2) (Icc a b ×ˢ K))
    (hmem : ∀ e ∈ Ioo (-δ) δ, ∀ s ∈ Icc a b, u s + e • η s ∈ K)
    (mmb : ∀ s ∈ Icc a b, ∀ x ∈ K, Qr (G s) (DG s x) x)
    (lfK : ∀ s ∈ Icc a b, ∀ x ∈ K, Qr (V s) (DV s x) x)
    (hsym : ∀ s ∈ Icc a b, ∀ x ∈ K, ∀ v v' : E, G s x v v' = G s x v' v)
    (hcoeff : ∀ s ∈ Icc a b, ∀ x ∈ K,
      ‖G s x‖ ≤ C ∧ ‖DG s x‖ ≤ C ∧ ‖DV s x‖ ≤ C)
    (hdir : ∀ s ∈ Icc a b, ‖η s‖ ≤ D ∧ ‖ν s‖ ≤ D) :
    Qg
      (fun s ↦ DG s (u s) (η s) (w s) (w s) / 2 + G s (u s) (w s) (ν s) +
        DV s (u s) (η s)) volume a b ∧
    Qe
      (fun e : ℝ ↦ ∫ s in a..b,
        G s (u s + e • η s) (w s + e • ν s) (w s + e • ν s) / 2 +
          V s (u s + e • η s))
      (∫ s in a..b,
        DG s (u s) (η s) (w s) (w s) / 2 + G s (u s) (w s) (ν s) +
          DV s (u s) (η s)) 0 := by
  let μ := volume.restrict (Icc a b)
  let f (e s : ℝ) :=
    G s (u s + e • η s) (w s + e • ν s) (w s + e • ν s) / 2 +
      V s (u s + e • η s)
  let f' (e s : ℝ) :=
    DG s (u s + e • η s) (η s) (w s + e • ν s) (w s + e • ν s) / 2 +
      G s (u s + e • η s) (w s + e • ν s) (ν s) + DV s (u s + e • η s) (η s)
  let bound (s : ℝ) := C * D * (D ^ 2 + D + 3) * (1 + ‖w s‖ ^ 2)
  have hzero : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hnhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds hzero.1 hzero.2
  have huK (s : ℝ) (hs : s ∈ Icc a b) : u s ∈ K := by
    simpa only [zero_smul, add_zero] using hmem 0 hzero s hs
  have hsub : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  have hΓ (e : ℝ) : Qd (fun s ↦ (s, u s + e • η s)) (Icc a b) :=
    continuousOn_id.prodMk (hu.add (continuousOn_const.smul hη))
  have j3x (e : ℝ) (he : e ∈ Ioo (-δ) δ) :
      MapsTo (fun s ↦ (s, u s + e • η s)) (Icc a b) (Icc a b ×ˢ K) :=
    fun s hs ↦ ⟨hs, hmem e he s hs⟩
  have hGε (e : ℝ) (he : e ∈ Ioo (-δ) δ) :
      Qd (fun s ↦ G s (u s + e • η s)) (Icc a b) :=
    bZ8.comp (hΓ e) (j3x e he)
  have hVε (e : ℝ) (he : e ∈ Ioo (-δ) δ) :
      Qd (fun s ↦ V s (u s + e • η s)) (Icc a b) :=
    cZq.comp (hΓ e) (j3x e he)
  have hG0 : Qd (fun s ↦ G s (u s)) (Icc a b) := by
    simpa only [zero_smul, add_zero] using hGε 0 hzero
  have hV0 : Qd (fun s ↦ V s (u s)) (Icc a b) := by
    simpa only [zero_smul, add_zero] using hVε 0 hzero
  have zbI : Qd (fun s ↦ DG s (u s)) (Icc a b) := by
    simpa only [zero_smul, add_zero, Function.comp_def] using kPr.comp (hΓ 0) (j3x 0 hzero)
  have zbJ : Qd (fun s ↦ DV s (u s)) (Icc a b) := by
    simpa only [zero_smul, add_zero, Function.comp_def] using zbH.comp (hΓ 0) (j3x 0 hzero)
  have hwm : AEStronglyMeasurable w μ := hw.aestronglyMeasurable
  have hηm : AEStronglyMeasurable η μ := hη.aestronglyMeasurable measurableSet_Icc
  have hνm : AEStronglyMeasurable ν μ := hν.aestronglyMeasurable measurableSet_Icc
  have hfm (e : ℝ) (he : e ∈ Ioo (-δ) δ) : AEStronglyMeasurable (f e) μ := by
    have hgm : AEStronglyMeasurable (fun s ↦ G s (u s + e • η s)) μ :=
      (hGε e he).aestronglyMeasurable measurableSet_Icc
    have hvm := hwm.add (hνm.const_smul e)
    have hgw := (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      hgm hvm
    have zbK := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hgw hvm
    exact (zbK.div₀ aestronglyMeasurable_const).add
      ((hVε e he).aestronglyMeasurable measurableSet_Icc)
  have zbL : AEStronglyMeasurable (fun s ↦ G s (u s) (w s) (w s)) μ := by
    have hgw := (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      (hG0.aestronglyMeasurable measurableSet_Icc) hwm
    exact (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hgw hwm
  have qhd : Integrable (fun s ↦ ‖w s‖ ^ 2) μ := hw.norm.integrable_sq
  have bFi : Integrable (fun s ↦ G s (u s) (w s) (w s)) μ := by
    apply (qhd.const_mul C).mono' zbL
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc
      _ ≤ ‖G s (u s)‖ * ‖w s‖ * ‖w s‖ := (G s (u s)).le_opNorm₂ _ _
      _ ≤ C * ‖w s‖ * ‖w s‖ := by gcongr; exact (hcoeff s hs (u s) (huK s hs)).1
      _ = C * ‖w s‖ ^ 2 := by ring
  have hfint : Qg (f 0) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    simp only [f, zero_smul, add_zero]
    convert (bFi.div_const 2).add hV0.integrableOn_Icc using 1 <;> rfl
  have hf'm : AEStronglyMeasurable (f' 0) μ := by
    have hDη := zbI.clm_apply hη
    have zbM : AEStronglyMeasurable (fun s ↦ DG s (u s) (η s)) μ :=
      hDη.aestronglyMeasurable measurableSet_Icc
    have zbN := (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      zbM hwm
    have zbO := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ zbN hwm
    have hGw := (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      (hG0.aestronglyMeasurable measurableSet_Icc) hwm
    have zbP := (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hGw hνm
    have zbQ : AEStronglyMeasurable (fun s ↦ DV s (u s) (η s)) μ :=
      (zbJ.clm_apply hη).aestronglyMeasurable measurableSet_Icc
    simp only [f', zero_smul, add_zero]
    convert ((zbO.div₀ aestronglyMeasurable_const).add zbP).add zbQ using 1 <;> rfl
  have zbR : Qg bound volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact ((integrable_const (1 : ℝ)).add qhd).const_mul (C * D * (D ^ 2 + D + 3))
  have zbS := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := f') (bound := bound) hnhds
    (by
      filter_upwards [hnhds] with e he
      exact (hfm e he).mono_measure (Measure.restrict_mono hsub le_rfl)) hfint
    (hf'm.mono_measure (Measure.restrict_mono hsub le_rfl))
    (by
      filter_upwards with s hs e he
      have hcs := hcoeff s (hsub hs) _ (hmem e he s (hsub hs))
      exact qcf _ _ _ (w s) (η s) (ν s) hC hD
        ((abs_lt.mpr he).le.trans hδ1) hcs.1 hcs.2.1 hcs.2.2
        (hdir s (hsub hs)).1 (hdir s (hsub hs)).2)
    zbR
    (by
      filter_upwards with s hs e he
      exact gAe (G s) (V s) _ _ (u s) (η s) (w s) (ν s) e
        (mmb s (hsub hs) _ (hmem e he s (hsub hs)))
        (lfK s (hsub hs) _ (hmem e he s (hsub hs)))
        (hsym s (hsub hs) _ (hmem e he s (hsub hs))))
  simpa only [f, f', zero_smul, add_zero] using zbS
section InnerProduct
variable {F : Type*} [Qa F] [Qj ℝ F] [Qt F]
noncomputable def aPc (G : F →L[ℝ] F →L[ℝ] ℝ) (w : F) : F :=
  (InnerProductSpace.toDual ℝ F).symm (G w)
noncomputable def aQC (DG : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (DV : F →L[ℝ] ℝ) (w : F) : F :=
  (InnerProductSpace.toDual ℝ F).symm
    ((1 / 2 : ℝ) • ((DG.flip w).flip w) + DV)
theorem dbM (G : F →L[ℝ] F →L[ℝ] ℝ) (w z : F) :
    inner ℝ z (aPc G w) = G w z := by
  rw [real_inner_comm, aPc, InnerProductSpace.toDual_symm_apply]
theorem dbN (DG : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (DV : F →L[ℝ] ℝ) (w z : F) :
    inner ℝ z (aQC DG DV w) = DG z w w / 2 + DV z := by
  rw [real_inner_comm, aQC, InnerProductSpace.toDual_symm_apply]
  simp only [add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply,
    smul_eq_mul]
  ring
theorem qcg (G : F →L[ℝ] F →L[ℝ] ℝ) (w : F) :
    ‖aPc G w‖ ≤ ‖G‖ * ‖w‖ := by
  rw [aPc, (InnerProductSpace.toDual ℝ F).symm.norm_map]
  exact G.le_opNorm w
theorem qch (DG : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (DV : F →L[ℝ] ℝ) (w : F) :
    ‖aQC DG DV w‖ ≤ ‖DG‖ * ‖w‖ ^ 2 / 2 + ‖DV‖ := by
  have hL : ‖(DG.flip w).flip w‖ ≤ ‖DG‖ * ‖w‖ ^ 2 := by
    calc
      _ ≤ ‖(DG.flip w).flip‖ * ‖w‖ := ((DG.flip w).flip).le_opNorm w
      _ = ‖DG.flip w‖ * ‖w‖ := by rw [ContinuousLinearMap.opNorm_flip]
      _ ≤ (‖DG.flip‖ * ‖w‖) * ‖w‖ := by
        gcongr
        exact DG.flip.le_opNorm w
      _ = ‖DG‖ * ‖w‖ ^ 2 := by rw [ContinuousLinearMap.opNorm_flip]; ring
  rw [aQC, (InnerProductSpace.toDual ℝ F).symm.norm_map]
  calc
    _ ≤ ‖(1 / 2 : ℝ) • ((DG.flip w).flip w)‖ + ‖DV‖ := norm_add_le _ _
    _ = ‖(DG.flip w).flip w‖ / 2 + ‖DV‖ := by rw [norm_smul]; norm_num; ring
    _ ≤ _ := by gcongr
theorem eQV {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (w : ℝ → F) (hw : MemLp w 2 (volume.restrict (Icc a b)))
    (G : ℝ → F →L[ℝ] F →L[ℝ] ℝ)
    (DG : ℝ → F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) (DV : ℝ → F →L[ℝ] ℝ)
    (hG : Qd G (Icc a b)) (hDG : Qd DG (Icc a b))
    (hDV : Qd DV (Icc a b))
    (hbound : ∀ s ∈ Icc a b, ‖G s‖ ≤ C ∧ ‖DG s‖ ≤ C ∧ ‖DV s‖ ≤ C) :
    Qg (fun s ↦ aPc (G s) (w s)) volume a b ∧
      Qg (fun s ↦ aQC (DG s) (DV s) (w s)) volume a b := by
  let μ := volume.restrict (Icc a b)
  have hwm : AEStronglyMeasurable w μ := hw.aestronglyMeasurable
  have hGm : AEStronglyMeasurable G μ := hG.aestronglyMeasurable measurableSet_Icc
  have zbT : AEStronglyMeasurable DG μ := hDG.aestronglyMeasurable measurableSet_Icc
  have zbU : AEStronglyMeasurable DV μ := hDV.aestronglyMeasurable measurableSet_Icc
  have hGw := (ContinuousLinearMap.id ℝ (F →L[ℝ] F →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
    (𝕜 := ℝ) hGm hwm
  have hPm : AEStronglyMeasurable (fun s ↦ aPc (G s) (w s)) μ :=
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp_aestronglyMeasurable hGw
  have hDf : AEStronglyMeasurable (fun s ↦ (DG s).flip) μ :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F (F →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable zbT
  have zbV := (ContinuousLinearMap.id ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
    (𝕜 := ℝ) hDf hwm
  have zbW : AEStronglyMeasurable (fun s ↦ ((DG s).flip (w s)).flip) μ :=
    (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).continuous.comp_aestronglyMeasurable zbV
  have hL := (ContinuousLinearMap.id ℝ (F →L[ℝ] F →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
    (𝕜 := ℝ) zbW hwm
  have hQm : AEStronglyMeasurable (fun s ↦ aQC (DG s) (DV s) (w s)) μ :=
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp_aestronglyMeasurable
      ((hL.const_smul (1 / 2 : ℝ)).add zbU)
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    apply ((MemLp.integrable (by norm_num) hw).norm.const_mul C).mono' hPm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (qcg (G s) (w s)).trans
      (mul_le_mul_of_nonneg_right (hbound s hs).1 (norm_nonneg _))
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    have hi : Integrable (fun s ↦ C * ‖w s‖ ^ 2 / 2 + C) μ :=
      ((hw.norm.integrable_sq.const_mul C).div_const 2).add (integrable_const C)
    apply hi.mono' hQm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply (qch (DG s) (DV s) (w s)).trans
    gcongr
    · exact (hbound s hs).2.1
    · exact (hbound s hs).2.2
theorem gAi {a b : ℝ}
    (P Q : ℝ → F) (hP : Qg P volume a b)
    (hQ : Qg Q volume a b) (φ : ℝ → ℝ) (hφ : Qn ℝ ∞ φ)
    (aX7 : ∀ z : F,
      (∫ s in a..b, deriv φ s * inner ℝ z (P s) + φ s * inner ℝ z (Q s)) = 0) :
    (∫ s in a..b, deriv φ s • P s) = -(∫ s in a..b, φ s • Q s) := by
  have hDP : Qg (fun s ↦ deriv φ s • P s) volume a b :=
    hP.continuousOn_smul (hφ.continuous_deriv (by norm_num)).continuousOn
  have hφQ : Qg (fun s ↦ φ s • Q s) volume a b :=
    hQ.continuousOn_smul hφ.continuous.continuousOn
  apply ext_inner_left ℝ
  intro z
  let l : F →L[ℝ] ℝ := innerSL ℝ z
  have zbX : Qg (fun s ↦ l (deriv φ s • P s)) volume a b :=
    ⟨l.integrable_comp hDP.1, l.integrable_comp hDP.2⟩
  have zbY : Qg (fun s ↦ l (φ s • Q s)) volume a b :=
    ⟨l.integrable_comp hφQ.1, l.integrable_comp hφQ.2⟩
  have hzero : (∫ s in a..b, l (deriv φ s • P s)) +
      (∫ s in a..b, l (φ s • Q s)) = 0 := by
    rw [← intervalIntegral.integral_add zbX zbY]
    simpa only [l, innerSL_apply_apply, inner_smul_right] using aX7 z
  change l (∫ s in a..b, deriv φ s • P s) = l (-(∫ s in a..b, φ s • Q s))
  rw [map_neg, ← l.intervalIntegral_comp_comm hDP, ← l.intervalIntegral_comp_comm hφQ]
  linarith
theorem iBm {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (w : ℝ → F) (hw : MemLp w 2 (volume.restrict (Icc a b)))
    (G : ℝ → F →L[ℝ] F →L[ℝ] ℝ)
    (DG : ℝ → F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ) (DV : ℝ → F →L[ℝ] ℝ)
    (hG : Qd G (Icc a b)) (hDG : Qd DG (Icc a b))
    (hDV : Qd DV (Icc a b))
    (hbound : ∀ s ∈ Icc a b, ‖G s‖ ≤ C ∧ ‖DG s‖ ≤ C ∧ ‖DV s‖ ≤ C)
    (φ : ℝ → ℝ) (hφ : Qn ℝ ∞ φ)
    (aX7 : ∀ z : F,
      (∫ s in a..b, DG s (φ s • z) (w s) (w s) / 2 +
        G s (w s) (deriv φ s • z) + DV s (φ s • z)) = 0) :
    Qg (fun s ↦ aPc (G s) (w s)) volume a b ∧
    Qg (fun s ↦ aQC (DG s) (DV s) (w s)) volume a b ∧
    (∫ s in a..b, deriv φ s • aPc (G s) (w s)) =
      -(∫ s in a..b, φ s • aQC (DG s) (DV s) (w s)) := by
  obtain ⟨hP, hQ⟩ := eQV hab hC w hw G DG DV
    hG hDG hDV hbound
  refine ⟨hP, hQ, gAi _ _ hP hQ φ hφ ?_⟩
  intro z
  calc
    _ = ∫ s in a..b, DG s (φ s • z) (w s) (w s) / 2 +
        G s (w s) (deriv φ s • z) + DV s (φ s • z) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [dbM, dbN]
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    _ = 0 := aX7 z
end InnerProduct
end PoincareMT.aaE.aun
end
section
open Filter Topology
namespace PoincareMT.aaE.aun
theorem mi1 {H : Type*} [Qa H]
    [Qj ℝ H] [Qt H] [TopologicalSpace.SeparableSpace H]
    (v : ℕ → H) (C : ℝ) (hbound : ∀ k, ‖v k‖ ≤ C) :
    ∃ w : H, ∃ φ : ℕ → ℕ, ‖w‖ ≤ C ∧ StrictMono φ ∧
      ∀ l : H →L[ℝ] ℝ,
        Tendsto (fun k => l (v (φ k))) atTop (𝓝 (l w)) := by
  let ξ : ℕ → WeakDual ℝ H := fun k =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (v k))
  have hξ : ∀ k, ξ k ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) C := by
    intro k
    simpa only [ξ, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hbound k
  obtain ⟨ζ, hζ, φ, hφ, hlim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ H (0 : StrongDual ℝ H) C hξ
  let w : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual ζ)
  refine ⟨w, φ, ?_, hφ, ?_⟩
  · have hz : ‖WeakDual.toStrongDual ζ‖ ≤ C := by
      simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using hζ
    simpa only [w, LinearIsometryEquiv.norm_map] using hz
  · intro l
    let z : H := (InnerProductSpace.toDual ℝ H).symm l
    have h := ((WeakDual.eval_continuous z).tendsto ζ).comp hlim
    have heval (q : H) : inner ℝ q z = l q := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hw : ζ z = l w := by
      change (WeakDual.toStrongDual ζ) z = l w
      rw [← InnerProductSpace.toDual_symm_apply]
      exact heval w
    have af3 : Tendsto (fun k => inner ℝ (v (φ k)) z) atTop (𝓝 (ζ z)) := h
    simpa only [heval, hw] using af3
theorem iBf {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, Qa (H i)] [∀ i, Qj ℝ (H i)]
    [∀ i, Qt (H i)] [∀ i, TopologicalSpace.SeparableSpace (H i)]
    (v : ∀ i, ℕ → H i) (C : ι → ℝ) (hbound : ∀ i k, ‖v i k‖ ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ∀ i, H i,
      ∀ i, ‖w i‖ ≤ C i ∧ ∀ l : H i →L[ℝ] ℝ,
        Tendsto (fun k => l (v i (φ k))) atTop (𝓝 (l (w i))) := by
  classical
  have hfinite (s : Finset ι) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∃ w : H i, ‖w‖ ≤ C i ∧ ∀ l : H i →L[ℝ] ℝ,
        Tendsto (fun k => l (v i (φ k))) atTop (𝓝 (l w)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨φ, hφ, hold⟩ := ih
      obtain ⟨w, ψ, hw, hψ, aaj⟩ :=
        mi1 (fun k => v i (φ k)) (C i) (fun k => hbound i (φ k))
      refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨w, hw, aaj⟩
      · obtain ⟨z, hz, hlim⟩ := hold j hj
        exact ⟨z, hz, fun l => (hlim l).comp hψ.tendsto_atTop⟩
  obtain ⟨φ, hφ, hlim⟩ := hfinite Finset.univ
  choose w hw using fun i => hlim i (Finset.mem_univ i)
  exact ⟨φ, hφ, w, hw⟩
end PoincareMT.aaE.aun
end
section
open scoped Topology
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem jsl (S : Set (ℝ × E)) (hS : IsOpen S)
    (V : ℝ × E → E) (hV : Qh ℝ 1 V S)
    (f g : ℝ → E) (t0 : ℝ) (h0 : (t0, f t0) ∈ S) (heq : f t0 = g t0)
    (hf : ∀ᶠ t in 𝓝 t0, (t, f t) ∈ S ∧ Qe f (V (t, f t)) t)
    (hg : ∀ᶠ t in 𝓝 t0, (t, g t) ∈ S ∧ Qe g (V (t, g t)) t) :
    f =ᶠ[𝓝 t0] g := by
  obtain ⟨K, Q, hQ, hL⟩ := (hV.contDiffAt (hS.mem_nhds h0)).exists_lipschitzOnWith
  have zO : ∀ t : ℝ, Jm K (fun x ↦ V (t, x)) {x | (t, x) ∈ Q} := by
    intro t x hx y hy
    simpa only [Prod.edist_eq, edist_self,
      max_eq_right (show 0 ≤ edist x y from bot_le)] using hL hx hy
  have hfQ : ∀ᶠ t in 𝓝 t0, (t, f t) ∈ Q :=
    (continuousAt_id.prodMk hf.self_of_nhds.2.continuousAt).preimage_mem_nhds hQ
  have hgQ : ∀ᶠ t in 𝓝 t0, (t, g t) ∈ Q := by
    apply (continuousAt_id.prodMk hg.self_of_nhds.2.continuousAt).preimage_mem_nhds
    simpa only [heq, Function.id_def] using hQ
  exact ODE_solution_unique_of_eventually (Filter.Eventually.of_forall zO)
    ((hf.and hfQ).mono (fun _ h ↦ ⟨h.1.2, h.2⟩))
    ((hg.and hgQ).mono (fun _ h ↦ ⟨h.1.2, h.2⟩)) heq
end PoincareMT.xT
end
section
open scoped Topology
namespace PoincareMT.xT
theorem y7C (D : Set ℝ) (hD : IsOpen D)
    (h0 : 0 ∈ D) (S : ℝ) (hS : 0 ≤ S) (r : ℝ) (hr : 0 < r)
    (hstep : ∀ t ∈ Set.Icc 0 S, t ∈ D → Set.Ioo (t - r) (t + r) ⊆ D) :
    Set.Icc 0 S ⊆ D := by
  let E := Set.Icc 0 S
  let : Ja E := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let A : Set E := {t | (t : ℝ) ∈ D}
  have hopen : IsOpen A := hD.preimage continuous_subtype_val
  have hcompl : IsOpen Aᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hN : Set.Ioo ((t : ℝ) - r) ((t : ℝ) + r) ∈ 𝓝 (t : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hN] with z hz
    change (z : ℝ) ∉ D
    intro hzD
    apply ht
    exact hstep z z.property hzD ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have bFk : A = Set.univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hcompl, hopen⟩
    ⟨⟨0, le_rfl, hS⟩, h0⟩
  intro s hs
  have hm : (⟨s, hs⟩ : E) ∈ A := by rw [bFk]; trivial
  exact hm
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff
namespace PoincareMT.xT
variable {V : Type*} [Qa V] [Qb ℝ V]
  [FiniteDimensional ℝ V]
noncomputable def fpL (A : MultilinearMap ℝ (fun _ : Fin 2 ↦ V) ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    (MultilinearMap.ofSubsingletonₗ ℝ ℝ V ℝ (0 : Fin 1)).symm.toLinearMap.comp A.curryLeft
  ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).toLinearMap.comp
    L).toContinuousLinearMap
theorem iFO (A : MultilinearMap ℝ (fun _ : Fin 2 ↦ V) ℝ)
    (v w : V) : fpL A v w = A ![v, w] := by
  change A (Fin.cons v (fun _ : Fin 1 ↦ w)) = A ![v, w]
  congr 1
  funext i
  fin_cases i <;> rfl
variable {n : ℕ} {M : Type*} [Qc M]
  [Qw (Qq ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
theorem iDO
    {W : Type*} [Qa W] [Qb ℝ W]
    {k : WithTop ℕ∞} {f : M → V →L[ℝ] W} {U : Set M} :
    Je (𝓡 n) (𝓘(ℝ, V →L[ℝ] W)) k f U ↔
      ∀ v, Je (𝓡 n) (𝓘(ℝ, W)) k (fun q ↦ f q v) U := by
  constructor
  · intro h v
    exact h.clm_apply contMDiffOn_const
  · intro h
    let d := Module.finrank ℝ V
    have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
    let e₁ : V ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
    let e₂ := (e₁.arrowCongr (ContinuousLinearEquiv.refl ℝ W)).trans
      (ContinuousLinearEquiv.piRing (Fin d))
    rw [← Function.id_comp f, ← e₂.symm_comp_self]
    exact e₂.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn
      (contMDiffOn_pi_space.mpr fun i ↦ h _)
theorem gLV {k : WithTop ℕ∞}
    {f : M → V →L[ℝ] V →L[ℝ] ℝ} {U : Set M} :
    Je (𝓡 n) (𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) k f U ↔
      ∀ v w, Je (𝓡 n) (𝓘(ℝ, ℝ)) k (fun q ↦ f q v w) U := by
  rw [iDO]
  simp_rw [iDO]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qb ℝ E]
noncomputable def ccr (C : E → E →L[ℝ] E →L[ℝ] E)
    (x u v w : E) : E :=
  fderiv ℝ C x u v w - fderiv ℝ C x v u w +
    C x u (C x v w) - C x v (C x u w)
theorem mmg (C : E → E →L[ℝ] E →L[ℝ] E)
    (x u v w : E) : ccr C x u v w = -ccr C x v u w := by
  unfold ccr
  abel
private theorem ezc
    {V W : Type*} [Qa V] [Qb ℝ V]
    [Qa W] [Qb ℝ W]
    {f : E → V →L[ℝ] W} {f' : E →L[ℝ] V →L[ℝ] W} {x : E}
    (hf : Qr f f' x) (v : V) :
    Qr (fun y ↦ f y v) (f'.flip v) x := by
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using
    hf.clm_apply (hasFDerivAt_const v x)
set_option maxHeartbeats 800000 in
theorem mmh (C : E → E →L[ℝ] E →L[ℝ] E)
    (x : E) (hC : Qf ℝ C x)
    (hDC : Qf ℝ (fderiv ℝ C) x) (a u v w : E) :
    fderiv ℝ (fun y ↦ ccr C y u v w) x a =
      fderiv ℝ (fderiv ℝ C) x a u v w -
        fderiv ℝ (fderiv ℝ C) x a v u w +
        (fderiv ℝ C x a u (C x v w) + C x u (fderiv ℝ C x a v w)) -
        (fderiv ℝ C x a v (C x u w) + C x v (fderiv ℝ C x a u w)) := by
  have fO := ezc
    (ezc (ezc hDC.hasFDerivAt u) v) w
  have kJ := ezc
    (ezc (ezc hDC.hasFDerivAt v) u) w
  have hCu := ezc hC.hasFDerivAt u
  have hCv := ezc hC.hasFDerivAt v
  have hleft := hCu.clm_apply (ezc hCv w)
  have hright := hCv.clm_apply (ezc hCu w)
  have h := congrArg (fun L : E →L[ℝ] E ↦ L a)
    (((fO.sub kJ).add hleft).sub hright).fderiv
  change fderiv ℝ (fun y ↦ ccr C y u v w) x a = _ at h
  simpa only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, add_zero, zero_add, add_comm] using h
noncomputable def eXN
    (C : E → E →L[ℝ] E →L[ℝ] E) (x a u v w : E) : E :=
  fderiv ℝ (fun y ↦ ccr C y u v w) x a +
    C x a (ccr C x u v w) -
    ccr C x u v (C x a w)
set_option maxHeartbeats 800000 in
theorem zcC (C : E → E →L[ℝ] E →L[ℝ] E)
    (x : E) (hC : Ql ℝ ∞ C x) (a u v w : E) :
    eXN C x a u v w +
      eXN C x u v a w +
      eXN C x v a u w = 0 := by
  have hD := hC.differentiableAt (by simp)
  have hDD := (hC.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have htwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hsym := hC.isSymmSndFDerivAt htwo
  unfold eXN
  rw [mmh C x hD hDD,
    mmh C x hD hDD,
    mmh C x hD hDD]
  simp only [ccr, map_add, map_sub]
  rw [hsym a u, hsym a v, hsym u v]
  abel
noncomputable def f2d
    (C : E → E →L[ℝ] E →L[ℝ] E) (x a u v w : E) : E :=
  eXN C x a u v w -
    ccr C x (C x a u) v w -
    ccr C x u (C x a v) w
theorem zcB (C : E → E →L[ℝ] E →L[ℝ] E)
    (x : E) (hC : Ql ℝ ∞ C x)
    (hsym : ∀ u v, C x u v = C x v u) (a u v w : E) :
    f2d C x a u v w +
      f2d C x u v a w +
      f2d C x v a u w = 0 := by
  have hb := zcC C x hC a u v w
  unfold f2d
  rw [hsym u a, hsym v a, hsym v u,
    mmg C x u (C x a v) w,
    mmg C x v (C x a u) w,
    mmg C x a (C x u v) w]
  calc
    _ = eXN C x a u v w +
        eXN C x u v a w +
        eXN C x v a u w := by abel
    _ = 0 := hb
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem gGi (f : ℝ → ℝ) (x : ℝ)
    (hf : Qu f x) (hmin : Jo f x) : 0 ≤ deriv (deriv f) x := by
  by_contra h
  have hneg : deriv (deriv f) x < 0 := lt_of_not_ge h
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hf
  have heq : f =ᶠ[𝓝 x] fun _ ↦ f x := by
    filter_upwards [hmin, hmax] with y nW apz
    exact le_antisymm apz nW
  have b4M : deriv f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [heq.deriv] with y hy
    simpa only [deriv_const] using hy
  have hzero : deriv (deriv f) x = 0 := by
    simpa only [deriv_const] using b4M.deriv_eq
  exact hneg.ne hzero
theorem zcH (f : E → ℝ) (x : E)
    (hf : Ql ℝ ∞ f x) (hmin : Jo f x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let a : ℝ → E := fun t ↦ x + t • v
  have ha (t : ℝ) : Qe a v t := by
    simpa only [a, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have ha0 : a 0 = x := by simp only [a, zero_smul, add_zero]
  have iJ : ∀ᶠ y in 𝓝 x, Qf ℝ f y :=
    ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun y hy ↦ hy.differentiableAt (by simp))
  have fO : deriv (f ∘ a) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ f (a t) v := by
    have bpW : ∀ᶠ t in 𝓝 (0 : ℝ), Qf ℝ f (a t) :=
      ((ha 0).continuousAt.tendsto.mono_right (by rw [ha0])).eventually iJ
    filter_upwards [bpW] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (ha t)).deriv
  have hD : Qf ℝ (fderiv ℝ f) (a 0) := by
    rw [ha0]
    exact (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have kJ : Qe (fun t ↦ fderiv ℝ f (a t) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    simpa only [Function.comp_apply, ha0, map_zero, add_zero] using
      (hD.hasFDerivAt.comp_hasDerivAt 0 (ha 0)).clm_apply (hasDerivAt_const 0 v)
  have hmin' : Jo (f ∘ a) 0 := by
    have h := (ha 0).continuousAt.preimage_mem_nhds (show {y | f x ≤ f y} ∈ 𝓝 (a 0) from
      ha0.symm ▸ hmin)
    change ∀ᶠ t in 𝓝 (0 : ℝ), f (a 0) ≤ f (a t)
    rw [ha0]
    exact h
  have hf' : Qu (f ∘ a) 0 := by
    apply ContinuousAt.comp _ (ha 0).continuousAt
    simpa only [ha0] using hf.continuousAt
  have hpos := gGi (f ∘ a) 0 hf' hmin'
  rwa [fO.deriv_eq, kJ.deriv] at hpos
theorem zcI
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hpos : ∀ v, 0 ≤ B v v) (v : E) (hzero : B v v = 0) (w : E) : B v w = 0 := by
  let a : ℝ → E := fun t ↦ v + t • w
  have ha : Qe a w 0 := by
    simpa only [a, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hd : Qe (fun t ↦ B (a t) (a t)) (B w v + B v w) 0 := by
    simpa only [Function.comp_apply, a, zero_smul, add_zero] using
      (B.hasFDerivAt.comp_hasDerivAt 0 ha).clm_apply ha
  have hmin : Jo (fun t ↦ B (a t) (a t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [a, zero_smul, add_zero, hzero] using hpos (a t)
  have a8G := hmin.hasDerivAt_eq_zero hd
  rw [hsymm w v] at a8G
  linarith
theorem y9v (f : E → ℝ) (x : E)
    (hf : Ql ℝ ∞ f x) (hmin : Jo f x)
    (v : E) (hv : fderiv ℝ (fderiv ℝ f) x v v = 0) (w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = 0 := by
  have htwo : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  apply zcI (fderiv ℝ (fderiv ℝ f) x)
    (fun v w ↦ hf.isSymmSndFDerivAt (by simpa using htwo) v w)
    (zcH f x hf hmin) v hv w
end PoincareMT.xT
end
section
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qj ℝ E]
  [FiniteDimensional ℝ E]
theorem f14 (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v : E, v ≠ 0 → 0 < B v v) : B.IsInvertible := by
  have hinj : Function.Injective B := by
    intro v w h
    have hz : B (v - w) = 0 := by rw [map_sub, h, sub_self]
    have hvw : v - w = 0 := by
      by_contra hn
      have hp := hB (v - w) hn
      have hzero : B (v - w) (v - w) = 0 := by rw [hz]; rfl
      linarith
    exact sub_eq_zero.mp hvw
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toLinearEquiv.finrank_eq
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := B.toLinearMap)).mp hinj
  let e := (LinearEquiv.ofBijective B.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  exact ⟨e, rfl⟩
end PoincareMT.xT
end
section
namespace PoincareMT.xT
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def dGp : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
theorem mme (A : E →L[ℝ] E) :
    dGp A = LinearMap.trace ℝ E A.toLinearMap := rfl
theorem zci (A B : E →L[ℝ] E) :
    dGp (A * B) = dGp (B * A) :=
  LinearMap.trace_mul_comm ℝ A.toLinearMap B.toLinearMap
end PoincareMT.xT
end
section
open scoped Topology
open Filter
namespace PoincareMT.xT
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qc X]
theorem y85
    (G : X → E →L[ℝ] E →L[ℝ] ℝ) (x0 : X) (hG : Qu G x0)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G x0 v v) :
    ∃ c : ℝ, 0 < c ∧ ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
      ∀ x ∈ U, ∀ v : E, c * ‖v‖ ^ 2 ≤ G x v v := by
  classical
  let S := Metric.sphere (0 : E) 1
  have hS : Qm S := isCompact_sphere _ _
  have hunit (v : E) (hv : v ≠ 0) : (‖v‖⁻¹ : ℝ) • v ∈ S := by
    simpa [S, Metric.mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) hv
  rcases S.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, zero_lt_one, Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    intro x _ v
    have hv : v = 0 := by
      by_contra hv
      have h := hunit v hv
      simpa only [hempty, Set.mem_empty_iff_false] using h
    simp only [hv, norm_zero, zero_pow two_ne_zero, mul_zero, map_zero, zero_apply, le_refl]
  · have heval : Qs (fun v : E ↦ G x0 v v) :=
      (continuous_const.clm_apply continuous_id).clm_apply continuous_id
    obtain ⟨v0, hv0, hmin⟩ := hS.exists_isMinOn hne heval.continuousOn
    have qhl : v0 ≠ 0 := by
      have hn : ‖v0‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hv0
      intro hz
      simpa only [hz, norm_zero, zero_ne_one] using hn
    let c := G x0 v0 v0 / 2
    have hc : 0 < c := div_pos (hpos v0 qhl) zero_lt_two
    have iJ : ∀ᶠ x in 𝓝 x0, ∀ v ∈ S, c < G x v v := by
      apply hS.eventually_forall_of_forall_eventually
      intro v hv
      have hvalue : c < G x0 v v := by
        have hmin' : G x0 v0 v0 ≤ G x0 v v := hmin hv
        have hpos' := hpos v0 qhl
        dsimp only [c]
        linarith
      have hcont : Qu (fun z : X × E ↦ G z.1 z.2 z.2) (x0, v) :=
        ((hG.comp (continuousAt_fst (p := (x0, v)))).clm_apply
          continuousAt_snd).clm_apply continuousAt_snd
      exact hcont.eventually (isOpen_Ioi.mem_nhds hvalue)
    obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp iJ
    refine ⟨c, hc, U, hU, hxU, ?_⟩
    intro x hx v
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [norm_zero, zero_pow two_ne_zero, mul_zero, map_zero, zero_apply, le_refl]
    · let u : E := (‖v‖⁻¹ : ℝ) • v
      have hu : u ∈ S := hunit v hv
      have jg : ‖v‖ • u = v := by
        simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      calc
        c * ‖v‖ ^ 2 ≤ G x u u * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hUsub hx u hu).le (sq_nonneg _)
        _ = G x (‖v‖ • u) (‖v‖ • u) := by
          simp only [map_smul, smul_apply, smul_eq_mul]
          ring
        _ = G x v v := by rw [jg]
theorem y87
    (G : E →L[ℝ] E →L[ℝ] ℝ) (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    (hG : ∀ v : E, c * ‖v‖ ^ 2 ≤ G v v)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ D) (v : E) :
    (L v) ^ 2 ≤ (D ^ 2 / c) * G v v := by
  have hbound : |L v| ≤ D * ‖v‖ :=
    (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hsq : (L v) ^ 2 ≤ D ^ 2 * ‖v‖ ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hD (norm_nonneg _))).mpr hbound
    simpa only [sq_abs, mul_pow] using h
  have hnorm : ‖v‖ ^ 2 ≤ G v v / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hG v)
  calc
    _ ≤ D ^ 2 * ‖v‖ ^ 2 := hsq
    _ ≤ D ^ 2 * (G v v / c) := mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = _ := by ring
theorem y88
    (G : E →L[ℝ] E →L[ℝ] ℝ) (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    (hG : ∀ v : E, c * ‖v‖ ^ 2 ≤ G v v)
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ‖H‖ ≤ D) (v : E) :
    H v v ≤ (D / c) * G v v := by
  have hnorm : ‖v‖ ^ 2 ≤ G v v / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hG v)
  calc
    H v v ≤ |H v v| := le_abs_self _
    _ ≤ ‖H v‖ * ‖v‖ := (H v).le_opNorm v
    _ ≤ (‖H‖ * ‖v‖) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg _)
    _ ≤ (D * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hH (norm_nonneg _)) (norm_nonneg _)
    _ = D * ‖v‖ ^ 2 := by ring
    _ ≤ D * (G v v / c) := mul_le_mul_of_nonneg_left hnorm hD
    _ = _ := by ring
end PoincareMT.xT
end
section
open scoped ContDiff Topology intervalIntegral
namespace PoincareMT.xT
noncomputable def fp2 (B C f : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv f s ^ 2 + B s * f s * deriv f s + C s * f s ^ 2
noncomputable def fp3 (B C f g : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv f s * deriv g s + B s / 2 * (deriv f s * g s + f s * deriv g s) +
    C s * f s * g s
noncomputable def dGn (B C : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ s in 0..c, fp2 B C f s
noncomputable def gMF (B C : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ s in 0..c, fp3 B C f g s
theorem qeK (B C f : ℝ → ℝ) (U : Set ℝ)
    (hU : IsOpen U) (hB : Qd B U) (hC : Qd C U)
    (hf : Qh ℝ ∞ f U) : Qd (fp2 B C f) U := by
  have hd := (hf.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn
  exact ((hd.pow 2).add ((hB.mul hf.continuousOn).mul hd)).add
    (hC.mul (hf.continuousOn.pow 2))
theorem y49 (B C f g : ℝ → ℝ) (U : Set ℝ)
    (hU : IsOpen U) (hB : Qd B U) (hC : Qd C U)
    (hf : Qh ℝ ∞ f U) (hg : Qh ℝ ∞ g U) :
    Qd (fp3 B C f g) U := by
  have hdf := (hf.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn
  have hdg := (hg.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn
  exact ((hdf.mul hdg).add ((hB.div_const 2).mul
    ((hdf.mul hg.continuousOn).add (hf.continuousOn.mul hdg)))).add
      ((hC.mul hf.continuousOn).mul hg.continuousOn)
theorem y5a (B C f g : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 c ⊆ U)
    (hB : Qd B U) (hC : Qd C U)
    (hf : Qh ℝ ∞ f U) (hg : Qh ℝ ∞ g U) (t : ℝ) :
    dGn B C c (fun s ↦ f s + t * g s) = dGn B C c f +
      (2 * t) * gMF B C c f g + t ^ 2 * dGn B C c g := by
  have hfi : Qg (fp2 B C f) MeasureTheory.volume 0 c :=
    ((qeK B C f U hU hB hC hf).mono hKU).intervalIntegrable_of_Icc hc
  have hgi : Qg (fp2 B C g) MeasureTheory.volume 0 c :=
    ((qeK B C g U hU hB hC hg).mono hKU).intervalIntegrable_of_Icc hc
  have hmi : Qg (fp3 B C f g) MeasureTheory.volume 0 c :=
    ((y49 B C f g U hU hB hC hf hg).mono hKU).intervalIntegrable_of_Icc hc
  unfold dGn gMF
  calc
    (∫ s in 0..c, fp2 B C (fun r ↦ f r + t * g r) s) =
        ∫ s in 0..c, fp2 B C f s +
          (2 * t) * fp3 B C f g s + t ^ 2 * fp2 B C g s := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hsU := hKU (by simpa only [Set.uIcc_of_le hc] using hs)
      have hfd := ((hf.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasDerivAt
      have hgd := ((hg.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasDerivAt
      have hd : deriv (fun r ↦ f r + t * g r) s = deriv f s + t * deriv g s := by
        simpa only [Pi.add_def] using (hfd.add (hgd.const_mul t)).deriv
      dsimp only [fp2, fp3]
      rw [hd]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hfi.add (hmi.const_mul _)) (hgi.const_mul _),
        intervalIntegral.integral_add hfi (hmi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
set_option backward.isDefEq.respectTransparency false in
theorem y5b (a b : ℝ)
    (h : ∀ t : ℝ, 0 ≤ a * t + b * t ^ 2) : a = 0 := by
  have hmin : Jo (fun t : ℝ ↦ a * t + b * t ^ 2) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using h t
  have hd : Qe (fun t : ℝ ↦ a * t + b * t ^ 2) a 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).const_mul a).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul b) using 1 <;> norm_num
  exact hmin.hasDerivAt_eq_zero hd
theorem y5c (B C : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 c ⊆ U)
    (hB : Qd B U) (hC : Qd C U) (d : ℝ)
    (acM : ∀ f : ℝ → ℝ, Qh ℝ ∞ f U → f 0 = 0 →
      d * f c ^ 2 ≤ dGn B C c f)
    (heq : dGn B C c (fun s ↦ s / c) = d)
    (w : ℝ → ℝ) (hw : Qh ℝ ∞ w U) (hw0 : w 0 = 0) :
    gMF B C c (fun s ↦ s / c) w = d * w c := by
  have hy : Qh ℝ ∞ (fun s : ℝ ↦ s / c) U := contDiffOn_id.div_const c
  have hq (t : ℝ) :
      0 ≤ (2 * (gMF B C c (fun s ↦ s / c) w - d * w c)) * t +
        (dGn B C c w - d * w c ^ 2) * t ^ 2 := by
    have h := acM (fun s ↦ s / c + t * w s)
      (hy.add (contDiffOn_const.mul hw)) (by simp [hw0])
    rw [y5a B C _ w c hc.le U hU hKU hB hC hy hw t, heq] at h
    have hcc : c / c = 1 := div_self hc.ne'
    rw [hcc] at h
    nlinarith
  have h := y5b _ _ hq
  linarith
end PoincareMT.xT
end
section
open Set Metric
namespace PoincareMT.abG
theorem cOd {X : Type*} [EMetricSpace X] [Ja X]
    (x y : X) : edist x y ≠ ⊤ := by
  have hball : eball x ⊤ = (univ : Set X) :=
    IsClopen.eq_univ ⟨isClosed_eball_top, isOpen_eball⟩ ⟨x, by simp⟩
  have hy : y ∈ eball x ⊤ := by rw [hball]; trivial
  exact (by simpa only [mem_eball, edist_comm] using hy : edist x y < ⊤).ne
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped BigOperators
namespace PoincareMT.abG
variable {E : Type*} [Qa E] [Qj ℝ E]
  [FiniteDimensional ℝ E] [Jb E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
theorem qdB {ι : Type*} [Fintype ι]
    (b : Qy ι ℝ E) {u : E → ℝ} {V : E → E}
    (hu : ∀ x ∈ tsupport V, Qf ℝ u x)
    (hV : ∀ x ∈ tsupport u, Qf ℝ V x)
    (hleft : ∀ i, Integrable (fun x ↦ fderiv ℝ u x (b i) * inner ℝ (b i) (V x)) μ)
    (hright : ∀ i, Integrable (fun x ↦ u x * inner ℝ (b i) (fderiv ℝ V x (b i))) μ)
    (hprod : ∀ i, Integrable (fun x ↦ u x * inner ℝ (b i) (V x)) μ) :
    Integrable (fun x ↦ u x * LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap) μ ∧
      Integrable (fun x ↦ fderiv ℝ u x (V x)) μ ∧
      (∫ x, u x * LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap ∂μ) =
        -(∫ x, fderiv ℝ u x (V x) ∂μ) := by
  classical
  have hpair (x : E) : fderiv ℝ u x (V x) =
      ∑ i, fderiv ℝ u x (b i) * inner ℝ (b i) (V x) := by
    nth_rw 1 [← b.sum_repr' (V x)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have htrace (x : E) : u x * LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap =
      ∑ i, u x * inner ℝ (b i) (fderiv ℝ V x (b i)) := by
    rw [LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum]
    rfl
  have apV (i : ι) (x : E) :
      u x * fderiv ℝ (fun y ↦ inner ℝ (b i) (V y)) x (b i) =
        u x * inner ℝ (b i) (fderiv ℝ V x (b i)) := by
    by_cases hx : u x = 0
    · simp only [hx, zero_mul]
    · rw [fderiv_inner_apply ℝ (differentiableAt_const (b i)) (hV x (subset_closure hx))]
      have hc : fderiv ℝ (fun _ : E ↦ b i) x = 0 := fderiv_const_apply (b i)
      simp only [hc, zero_apply, inner_zero_left, add_zero]
  have aqU (i : ι) :
      (∫ x, u x * inner ℝ (b i) (fderiv ℝ V x (b i)) ∂μ) =
        -(∫ x, fderiv ℝ u x (b i) * inner ℝ (b i) (V x) ∂μ) := by
    have hsupp : tsupport (fun x ↦ inner ℝ (b i) (V x)) ⊆ tsupport V := by
      apply closure_mono
      intro x hx
      change V x ≠ 0
      intro hz
      exact hx (by simp only [hz, inner_zero_right])
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := b i) (hleft i) (by simpa only [apV] using hright i) (hprod i)
      (fun x hx ↦ hu x (hsupp hx))
      (fun x hx ↦ (differentiableAt_const (b i)).inner ℝ (hV x hx))
    simpa only [apV] using h
  have y1R := integrable_finsetSum Finset.univ (fun i _ ↦ hright i)
  have y1S := integrable_finsetSum Finset.univ (fun i _ ↦ hleft i)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← htrace] using y1R
  · simpa only [← hpair] using y1S
  · simp_rw [htrace, hpair]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hright i),
      integral_finsetSum Finset.univ (fun i _ ↦ hleft i)]
    simp_rw [aqU]
    exact Finset.sum_neg_distrib _
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
theorem qdD {U : Set E} (hU : IsOpen U)
    {f : E → F} {k : ℕ∞ω} (hf : Qh ℝ k f U) (hs : tsupport f ⊆ U) :
    Qn ℝ k f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.contDiffAt (hU.mem_nhds (hs hx))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
omit [Qb ℝ E] [Qb ℝ F] in
theorem f1P
    [Jb E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {U K : Set E} (hU : IsOpen U) (hK : Qm K) (hKU : K ⊆ U)
    {f : E → F} (hf : Qd f U) (hs : tsupport f ⊆ K) : Integrable f μ := by
  have hcont := hf.continuous_of_tsupport_subset hU (hs.trans hKU)
  exact hcont.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport _) hs)
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.abG
theorem y1T {X : Type*} [Jb X]
    {μ : Measure X} {f : ℕ → X → ℝ} {u v : X → ℝ} {ε : ℕ → ℝ}
    (hv : Integrable v μ) (huv : Integrable (fun x ↦ u x * v x) μ)
    (hfv : ∀ j, Integrable (fun x ↦ f j x * v x) μ)
    (hε : Tendsto ε atTop (𝓝 0))
    (zL : ∀ j, ∀ x ∈ Function.support v, |f j x - u x| ≤ ε j) :
    Tendsto (fun j ↦ ∫ x, f j x * v x ∂μ) atTop (𝓝 (∫ x, u x * v x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ |u x * v x| + |v x|)
    (Eventually.of_forall (fun j ↦ (hfv j).aestronglyMeasurable))
  · filter_upwards [hε (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with j hj
    exact Eventually.of_forall (fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hx : v x = 0
      · simp only [hx, mul_zero, abs_zero, add_zero, le_refl]
      · have he := (zL j x hx).trans hj.le
        calc
          |f j x * v x| = |u x * v x + (f j x - u x) * v x| := by congr 1; ring
          _ ≤ |u x * v x| + |(f j x - u x) * v x| := abs_add_le _ _
          _ ≤ |u x * v x| + |v x| := by
            simp only [abs_mul]
            nlinarith [abs_nonneg (v x)])
  · exact huv.abs.add hv.abs
  · exact Eventually.of_forall (fun x ↦ by
      by_cases hx : v x = 0
      · simpa only [hx, mul_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
      · have he : Tendsto (fun j ↦ f j x - u x) atTop (𝓝 0) :=
          squeeze_zero_norm (fun j ↦ by simpa only [Real.norm_eq_abs] using zL j x hx) hε
        have hf : Tendsto (fun j ↦ f j x) atTop (𝓝 (u x)) := by
          simpa only [sub_add_cancel, zero_add] using he.add (tendsto_const_nhds (x := u x))
        exact hf.mul tendsto_const_nhds)
end PoincareMT.abG
end
section
open Filter MeasureTheory
open scoped Topology
namespace PoincareMT.abG
theorem y1U {X : Type*} [Jb X]
    {μ : Measure X} {a : ℕ → X → ℝ} {b c : X → ℝ} {I : ℝ}
    (ha : ∀ k, Integrable (a k) μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (j4 : ∀ k, a k ≤ᵐ[μ] c)
    (hlim : ∀ᵐ x ∂μ, ∃ r : ℝ, Tendsto (fun k ↦ a k x) atTop (𝓝 r) ∧ r ≤ b x)
    (hint : Tendsto (fun k ↦ ∫ x, a k x ∂μ) atTop (𝓝 I)) :
    I ≤ ∫ x, b x ∂μ := by
  let G := fun k x ↦ max (b x) (a k x)
  have hGi (k : ℕ) : Integrable (G k) μ := hb.sup (ha k)
  have hbound (k : ℕ) : ∀ᵐ x ∂μ, ‖G k x‖ ≤ |b x| + |c x| := by
    filter_upwards [j4 k] with x hx
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · calc
        -(|b x| + |c x|) ≤ -|b x| := by linarith [abs_nonneg (c x)]
        _ ≤ b x := neg_abs_le _
        _ ≤ G k x := le_max_left _ _
    · apply max_le
      · linarith [le_abs_self (b x), abs_nonneg (c x)]
      · linarith [hx, le_abs_self (c x), abs_nonneg (b x)]
  have hGl : ∀ᵐ x ∂μ, Tendsto (fun k ↦ G k x) atTop (𝓝 (b x)) := by
    filter_upwards [hlim] with x hx
    obtain ⟨r, hr, hrb⟩ := hx
    have h := (tendsto_const_nhds (x := b x)).max hr
    simpa only [G, max_eq_left hrb] using h
  have bOM := tendsto_integral_of_dominated_convergence
    (fun x ↦ |b x| + |c x|) (fun k ↦ (hGi k).aestronglyMeasurable)
    (hb.abs.add hc.abs) hbound hGl
  apply le_of_tendsto_of_tendsto hint bOM
  exact Eventually.of_forall (fun k ↦ integral_mono_ae (ha k) (hGi k)
    (Eventually.of_forall (fun x ↦ le_max_right (b x) (a k x))))
end PoincareMT.abG
end
section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology NNReal
namespace PoincareMT.abG
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Jb E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
theorem y2b (κ : Jh (0 : E))
    {f : E → ℝ} (hf : Qs f) :
    Qn ℝ ∞ (κ.normed μ ⋆[lsmul ℝ ℝ, μ] f) :=
  κ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    κ.contDiff_normed hf.locallyIntegrable
theorem y2e (κ : Jh (0 : E))
    {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (x : E) :
    dist ((κ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x) (f x) ≤ L * κ.rOut := by
  apply κ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  exact (hf.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left hy.le L.coe_nonneg)
theorem f1Q (κ : Jh (0 : E))
    {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (κ.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hex := (κ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
    (μ := μ) (lsmul ℝ ℝ)
    κ.continuous_normed hf.continuous.locallyIntegrable
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, convolution, convolution, ← integral_sub (hex x) (hex y)]
  calc
    _ ≤ ∫ z, κ.normed μ z * (L * dist x y) ∂μ := by
      apply norm_integral_le_of_norm_le (κ.integrable_normed.mul_const _)
      exact Eventually.of_forall (fun z ↦ by
        simp only [lsmul_apply, smul_eq_mul, ← mul_sub, norm_mul,
          Real.norm_of_nonneg (κ.nonneg_normed z)]
        apply mul_le_mul_of_nonneg_left _ (κ.nonneg_normed z)
        simpa only [← dist_eq_norm, dist_sub_right] using hf.dist_le_mul (x - z) (y - z))
    _ = L * dist x y := by rw [integral_mul_const, κ.integral_normed, one_mul]
end PoincareMT.abG
end
section
open Filter
open scoped Topology
namespace PoincareMT.abG
variable {E : Type*} [Qa E] [Qb ℝ E]
noncomputable def aE0 (r : ℝ) (hr : 0 < r) (j : ℕ) : Jh (0 : E) where
  rIn := r / ((j : ℝ) + 1) / 2
  rOut := r / ((j : ℝ) + 1)
  rIn_pos := half_pos (div_pos hr (by positivity))
  rIn_lt_rOut := half_lt_self (div_pos hr (by positivity))
omit [Qb ℝ E] in
theorem y2d (r : ℝ) (hr : 0 < r) (j : ℕ) :
    (aE0 (E := E) r hr j).rOut ≤ r :=
  div_le_self hr.le (le_add_of_nonneg_left (Nat.cast_nonneg j))
omit [Qb ℝ E] in
theorem y2a (r : ℝ) (hr : 0 < r) :
    Tendsto (fun j ↦ (aE0 (E := E) r hr j).rOut) atTop (𝓝 0) := by
  simpa only [aE0, one_div, div_eq_mul_inv, mul_zero, one_mul] using
    (tendsto_const_nhds (x := r)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
end PoincareMT.abG
end
section
namespace PoincareMT.abG
theorem y3R (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (((4 * t) • (1 : Matrix (Fin n) (Fin n) ℝ)).det) =
      (2 * Real.sqrt t) ^ n := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hbase : 4 * t = (2 * Real.sqrt t) ^ 2 := by
    nlinarith [Real.sq_sqrt ht]
  rw [hbase, ← pow_mul, Nat.mul_comm 2 n, pow_mul,
    Real.sqrt_sq (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg t)) n)]
theorem y3S (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.rpow t (-(n : ℝ) / 2) * (2 * Real.sqrt t) ^ n = (2 : ℝ) ^ n := by
  have hpow : Real.rpow t (-(n : ℝ) / 2) = ((Real.sqrt t) ^ n)⁻¹ := by
    conv_lhs => rw [← Real.sq_sqrt ht.le]
    rw [Real.rpow_eq_pow, ← Real.rpow_natCast_mul (Real.sqrt_nonneg t) 2]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring,
      Real.rpow_neg (Real.sqrt_nonneg t), Real.rpow_natCast]
  rw [hpow, mul_pow]
  have hne : (Real.sqrt t) ^ n ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.2 ht).ne'
  field_simp
end PoincareMT.abG
end
section
namespace PoincareMT.abG
variable {X Y : Type*} [Qa X] [Qb ℝ X]
  [Qa Y] [Qb ℝ Y]
theorem gMv {f : X × ℝ → Y} {z : X × ℝ}
    (hf : Qf ℝ f z) (h : X) :
    fderiv ℝ f z (h, 0) = fderiv ℝ (fun x ↦ f (x, z.2)) z.1 h := by
  have hc := hf.hasFDerivAt.comp (f := fun x : X ↦ (x, z.2)) z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  change fderiv ℝ f z (h, 0) = fderiv ℝ (f ∘ fun x : X ↦ (x, z.2)) z.1 h
  rw [hc.fderiv]
  rfl
theorem dGk {f : X × ℝ → Y} {z : X × ℝ}
    (hf : Qf ℝ f z) :
    Qe (fun t ↦ f (z.1, t)) (fderiv ℝ f z (0, 1)) z.2 := by
  exact hf.hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
end PoincareMT.abG
end
section
open Set
open scoped Topology ContDiff
namespace PoincareMT.abG
variable {X Y : Type*} [Qa X] [Qb ℝ X]
  [Qa Y] [Qb ℝ Y]
theorem y2p (D : (X × ℝ) →L[ℝ] Y)
    (hD : Function.Bijective (fun h : X ↦ D (h, 0))) :
    Function.Bijective (D.prod (ContinuousLinearMap.snd ℝ X ℝ)) := by
  constructor
  · intro a b hab
    change (D a, a.2) = (D b, b.2) at hab
    have ht : a.2 = b.2 := congrArg (fun z : Y × ℝ ↦ z.2) hab
    have hx : D a = D b := congrArg (fun z : Y × ℝ ↦ z.1) hab
    apply Prod.ext _ ht
    apply hD.1
    have hsplit (z : X × ℝ) : D z = D (z.1, 0) + D (0, z.2) := by
      rw [← map_add]
      congr 1
      simp
    rw [hsplit a, hsplit b, ht] at hx
    exact add_right_cancel hx
  · rintro ⟨y, t⟩
    obtain ⟨x, hx⟩ := hD.2 (y - D (0, t))
    change D (x, 0) = y - D (0, t) at hx
    refine ⟨(x, t), Prod.ext ?_ rfl⟩
    change D (x, t) = y
    have hsplit : (x, t) = (x, 0) + (0, t) := by simp
    rw [hsplit, map_add, hx, sub_add_cancel]
variable [FiniteDimensional ℝ X]
theorem y2q {E : X × ℝ → Y} {z₀ : X × ℝ}
    {k : ℕ∞ω} (hE : Ql ℝ k E z₀) (hk : k ≠ 0)
    (aqb : Function.Bijective (fun h : X ↦ fderiv ℝ E z₀ (h, 0))) :
    ∃ φ : Qp (X × ℝ) (Y × ℝ),
      (∀ z, φ z = (E z, z.2)) ∧ z₀ ∈ φ.source ∧
      Ql ℝ k φ.symm (E z₀, z₀.2) ∧
      ∀ w ∈ φ.target, (φ.symm w).2 = w.2 := by
  let H : X × ℝ → Y × ℝ := fun z ↦ (E z, z.2)
  let D : (X × ℝ) →L[ℝ] Y × ℝ :=
    (fderiv ℝ E z₀).prod (ContinuousLinearMap.snd ℝ X ℝ)
  have hD : Function.Bijective D := y2p _ aqb
  let e : (X × ℝ) ≃L[ℝ] Y × ℝ :=
    (LinearEquiv.ofBijective D.toLinearMap hD).toContinuousLinearEquiv
  have hH : Ql ℝ k H z₀ := hE.prodMk contDiffAt_snd
  have hdH : Qr H (e : (X × ℝ) →L[ℝ] Y × ℝ) z₀ := by
    exact (hE.differentiableAt hk).hasFDerivAt.prodMk hasFDerivAt_snd
  let φ := hH.toOpenPartialHomeomorph H hdH hk
  refine ⟨φ, fun _ ↦ rfl, hH.mem_toOpenPartialHomeomorph_source hdH hk,
    hH.to_localInverse hdH hk, ?_⟩
  intro w hw
  exact congrArg Prod.snd (φ.right_inv hw)
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.abG
section Topology
variable {X Y : Type*} [Qc X] [Qc Y]
def f1S (e : Qp (X × ℝ) (Y × ℝ))
    (htime : ∀ z, (e z).2 = z.2)
    (fpY : ∀ z ∈ e.target, (e.symm z).2 = z.2) (t : ℝ) :
    Qp X Y where
  toFun := fun x ↦ (e (x, t)).1
  invFun := fun y ↦ (e.symm (y, t)).1
  source := {x | (x, t) ∈ e.source}
  target := {y | (y, t) ∈ e.target}
  map_source' := by
    intro x hx
    have h := e.map_source hx
    have heq : e (x, t) = ((e (x, t)).1, t) := Prod.ext rfl (htime (x, t))
    rwa [heq] at h
  map_target' := by
    intro y hy
    have h := e.map_target hy
    have heq : e.symm (y, t) = ((e.symm (y, t)).1, t) :=
      Prod.ext rfl (fpY (y, t) hy)
    rwa [heq] at h
  left_inv' := by
    intro x hx
    have heq : e (x, t) = ((e (x, t)).1, t) := Prod.ext rfl (htime (x, t))
    change (e.symm ((e (x, t)).1, t)).1 = x
    rw [← heq]
    exact congrArg Prod.fst (e.left_inv hx)
  right_inv' := by
    intro y hy
    have heq : e.symm (y, t) = ((e.symm (y, t)).1, t) :=
      Prod.ext rfl (fpY (y, t) hy)
    change (e ((e.symm (y, t)).1, t)).1 = y
    rw [← heq]
    exact congrArg Prod.fst (e.right_inv hy)
  open_source := e.open_source.preimage (continuous_id.prodMk continuous_const)
  open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun :=
    (e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx ↦ hx)).fst
  continuousOn_invFun :=
    (e.symm.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy ↦ hy)).fst
end Topology
section Smoothness
variable {n : ℕ} {E M : Type*} [Qa E] [Qb ℝ E]
  [Qc M] [Qw (Qq ℝ (Fin n)) M]
theorem y2r
    (e : Qp (E × ℝ) (M × ℝ))
    (htime : ∀ z, (e z).2 = z.2)
    (fpY : ∀ z ∈ e.target, (e.symm z).2 = z.2) (t : ℝ)
    {k : ℕ∞ω}
    (he : Je ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ)))
      ((𝓡 n).prod (𝓘(ℝ, ℝ))) k e e.source) :
    Je 𝓘(ℝ, E) (𝓡 n) k (f1S e htime fpY t)
      (f1S e htime fpY t).source :=
  contMDiff_fst.comp_contMDiffOn
    (he.comp (contMDiff_id.prodMk (contMDiff_const (c := t))).contMDiffOn (fun _ hx ↦ hx))
theorem y2s
    (e : Qp (E × ℝ) (M × ℝ))
    (htime : ∀ z, (e z).2 = z.2)
    (fpY : ∀ z ∈ e.target, (e.symm z).2 = z.2) (t : ℝ)
    {k : ℕ∞ω}
    (he : Je ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) k e.symm e.target) :
    Je (𝓡 n) 𝓘(ℝ, E) k (f1S e htime fpY t).symm
      (f1S e htime fpY t).target :=
  contMDiff_fst.comp_contMDiffOn
    (he.comp (contMDiff_id.prodMk (contMDiff_const (c := t))).contMDiffOn (fun _ hx ↦ hx))
end Smoothness
end PoincareMT.abG
end
section
open scoped ContDiff
namespace PoincareMT.abG
variable {Y : Type*} [Qa Y] [Qb ℝ Y]
theorem y3a (B : Y →L[ℝ] Y →L[ℝ] ℝ)
    (hsym : ∀ v w : Y, B v w = B w v) (v : Y) :
    Qr (fun w ↦ B w w) ((2 : ℝ) • B v) v := by
  have hd : Qr (fun w : Y ↦ B w w) (B v + B.flip v) v := by
    simpa only [ContinuousLinearMap.comp_id, id_eq] using
      (B.hasFDerivAt.clm_apply (hasFDerivAt_id v))
  have heq : B v + B.flip v = (2 : ℝ) • B v := by
    ext w
    simp only [smul_apply, smul_eq_mul, add_apply, ContinuousLinearMap.flip_apply]
    rw [hsym w v]
    ring
  rwa [heq] at hd
noncomputable def dGl (B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ)
    (R : Y × ℝ → ℝ) (a : ℝ × Y × Y) : ℝ :=
  Real.sqrt a.1 * (R (a.2.1, a.1) + B (a.2.1, a.1) a.2.2 a.2.2)
theorem qdY {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ}
    {R : Y × ℝ → ℝ} {a : ℝ × Y × Y} {k : ℕ∞ω}
    (hB : Ql ℝ k B (a.2.1, a.1))
    (hR : Ql ℝ k R (a.2.1, a.1)) (ht : 0 < a.1) :
    Ql ℝ k (dGl B R) a := by
  have aae : Ql ℝ k (fun b : ℝ × Y × Y ↦ (b.2.1, b.1)) a :=
    contDiffAt_snd.fst.prodMk contDiffAt_fst
  exact (contDiffAt_fst.sqrt ht.ne').mul ((hR.comp a aae).add
    (((hB.comp a aae).clm_apply contDiffAt_snd.snd).clm_apply contDiffAt_snd.snd))
theorem y2Y {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ}
    {R : Y × ℝ → ℝ} {a : ℝ × Y × Y}
    (hL : Qf ℝ (dGl B R) a)
    (hsym : ∀ v w : Y, B (a.2.1, a.1) v w = B (a.2.1, a.1) w v) (w : Y) :
    fderiv ℝ (dGl B R) a (0, 0, w) =
      2 * Real.sqrt a.1 * B (a.2.1, a.1) a.2.2 w := by
  let j : Y → ℝ × Y × Y := fun v ↦ (a.1, a.2.1, v)
  let j' : Y →L[ℝ] ℝ × Y × Y := (0 : Y →L[ℝ] ℝ).prod
    ((0 : Y →L[ℝ] Y).prod (ContinuousLinearMap.id ℝ Y))
  have hj : Qr j j' a.2.2 :=
    (hasFDerivAt_const a.1 a.2.2).prodMk
      ((hasFDerivAt_const a.2.1 a.2.2).prodMk (hasFDerivAt_id a.2.2))
  have hc := hL.hasFDerivAt.comp (f := j) a.2.2 hj
  have hq := ((hasFDerivAt_const (R (a.2.1, a.1)) a.2.2).add
    (y3a (B (a.2.1, a.1)) hsym a.2.2)).const_mul
      (Real.sqrt a.1)
  have aJ9 := congrArg (fun D : Y →L[ℝ] ℝ ↦ D w) (hc.unique hq)
  simp only [j', ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, zero_add] at aJ9
  calc
    _ = Real.sqrt a.1 * (2 * B (a.2.1, a.1) a.2.2 w) := aJ9
    _ = _ := by ring
end PoincareMT.abG
end
section
open Filter
open scoped Topology
namespace PoincareMT.abG
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem y0O {V : E → E} {f g : ℝ → E} {t₀ : ℝ}
    (hV : Ql ℝ 1 V (f t₀))
    (hf : ∀ᶠ t in 𝓝 t₀, Qe f (V (f t)) t)
    (hg : ∀ᶠ t in 𝓝 t₀, Qe g (V (g t)) t)
    (heq : f t₀ = g t₀) : f =ᶠ[𝓝 t₀] g := by
  obtain ⟨K, U, hU, zO⟩ := hV.exists_lipschitzOnWith
  have hfU : ∀ᶠ t in 𝓝 t₀, f t ∈ U := hf.self_of_nhds.continuousAt hU
  have hgU : ∀ᶠ t in 𝓝 t₀, g t ∈ U :=
    hg.self_of_nhds.continuousAt (by simpa only [heq] using hU)
  exact ODE_solution_unique_of_eventually (v := fun _ ↦ V) (s := fun _ ↦ U)
    (Eventually.of_forall (fun _ ↦ zO)) (hf.and hfU) (hg.and hgU) heq
end PoincareMT.abG
end
section
open Filter
open scoped Topology
namespace PoincareMT.abG
variable {X Y : Type*} [Qa X] [Qb ℝ X]
  [Qa Y] [Qb ℝ Y]
theorem y2Z
    {E : X × ℝ → Y} {A : X × ℝ → ℝ} {P : X × ℝ → Y →L[ℝ] ℝ}
    {L : ℝ × Y × Y → ℝ} {z₀ : X × ℝ}
    (hE : Ql ℝ 2 E z₀) (hA : Ql ℝ 2 A z₀)
    (hP : Qf ℝ P z₀)
    (hL : Qf ℝ L (z₀.2, E z₀, fderiv ℝ E z₀ (0, 1)))
    (oD : ∀ᶠ z in 𝓝 z₀, ∀ h : X,
      fderiv ℝ A z (h, 0) = P z (fderiv ℝ E z (h, 0)))
    (htime : ∀ᶠ z in 𝓝 z₀,
      fderiv ℝ A z (0, 1) = L (z.2, E z, fderiv ℝ E z (0, 1)))
    (aev : ∀ v : Y,
      fderiv ℝ L (z₀.2, E z₀, fderiv ℝ E z₀ (0, 1)) (0, 0, v) = P z₀ v)
    (hsurj : Function.Surjective (fun h : X ↦ fderiv ℝ E z₀ (h, 0))) (v : Y) :
    fderiv ℝ P z₀ (0, 1) v =
      fderiv ℝ L (z₀.2, E z₀, fderiv ℝ E z₀ (0, 1)) (0, v, 0) := by
  have hDE : Qf ℝ (fderiv ℝ E) z₀ :=
    (hE.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDA : Qf ℝ (fderiv ℝ A) z₀ :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have qd1 (w : X × ℝ) : Qr (fun z ↦ fderiv ℝ E z w)
      ((fderiv ℝ (fderiv ℝ E) z₀).flip w) z₀ := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hDE.hasFDerivAt.clm_apply (hasFDerivAt_const w z₀)
  have qd2 (w : X × ℝ) : Qr (fun z ↦ fderiv ℝ A z w)
      ((fderiv ℝ (fderiv ℝ A) z₀).flip w) z₀ := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hDA.hasFDerivAt.clm_apply (hasFDerivAt_const w z₀)
  obtain ⟨h, rfl⟩ := hsurj v
  let et : X × ℝ := (0, 1)
  let eh : X × ℝ := (h, 0)
  have hS := congrArg (fun D : (X × ℝ) →L[ℝ] ℝ ↦ D et)
    (Filter.EventuallyEq.fderiv_eq (oD.mono (fun _ hz ↦ hz h)))
  rw [(qd2 eh).fderiv, (hP.hasFDerivAt.clm_apply (qd1 eh)).fderiv] at hS
  simp only [ContinuousLinearMap.flip_apply, add_apply,
    ContinuousLinearMap.comp_apply] at hS
  let c : X × ℝ → ℝ × Y × Y := fun z ↦ (z.2, E z, fderiv ℝ E z et)
  have hC : Qr c
      ((ContinuousLinearMap.snd ℝ X ℝ).prod
        ((fderiv ℝ E z₀).prod ((fderiv ℝ (fderiv ℝ E) z₀).flip et))) z₀ :=
    hasFDerivAt_snd.prodMk
      ((hE.differentiableAt two_ne_zero).hasFDerivAt.prodMk (qd1 et))
  have hT := congrArg (fun D : (X × ℝ) →L[ℝ] ℝ ↦ D eh)
    (Filter.EventuallyEq.fderiv_eq htime)
  change fderiv ℝ (fun z ↦ fderiv ℝ A z et) z₀ eh = fderiv ℝ (L ∘ c) z₀ eh at hT
  rw [(qd2 et).fderiv, (hL.hasFDerivAt.comp z₀ hC).fderiv] at hT
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply] at hT
  have hsplit : ((0 : ℝ), fderiv ℝ E z₀ eh, fderiv ℝ (fderiv ℝ E) z₀ eh et) =
      (0, fderiv ℝ E z₀ eh, 0) + (0, 0, fderiv ℝ (fderiv ℝ E) z₀ eh et) := by
    simp
  change fderiv ℝ (fderiv ℝ A) z₀ eh et =
    fderiv ℝ L (z₀.2, E z₀, fderiv ℝ E z₀ et)
      (0, fderiv ℝ E z₀ eh, fderiv ℝ (fderiv ℝ E) z₀ eh et) at hT
  rw [hsplit, map_add, aev] at hT
  have hAsymm := (hA.isSymmSndFDerivAt (by simp)).eq et eh
  have k5e := (hE.isSymmSndFDerivAt (by simp)).eq et eh
  rw [hAsymm, k5e] at hS
  change fderiv ℝ P z₀ et (fderiv ℝ E z₀ eh) =
    fderiv ℝ L (z₀.2, E z₀, fderiv ℝ E z₀ et) (0, fderiv ℝ E z₀ eh, 0)
  linarith
end PoincareMT.abG
end
section
open Filter
open scoped Topology
namespace PoincareMT.abG
theorem lw6 {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Tendsto (fun s : ℝ ↦ (s⁻¹) ^ 2 • A s) (𝓝[>] (0 : ℝ))
      (𝓝 ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))) :
    Tendsto (fun s : ℝ ↦ (s ^ n)⁻¹ * Real.sqrt (A s).det)
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 : ℝ) ^ n)) := by
  have hdet := (Real.continuous_sqrt.comp continuous_id.matrix_det).continuousAt.tendsto.comp hA
  simp only [Function.comp_def, id_eq] at hdet
  have abE : Real.sqrt (((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det) =
      (2 : ℝ) ^ n := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hp : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [hp, Real.sqrt_sq (pow_nonneg (by norm_num) n)]
  rw [abE] at hdet
  apply hdet.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Matrix.det_smul, Fintype.card_fin]
  have hp : ((s⁻¹) ^ 2) ^ n = ((s⁻¹) ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hp, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg (inv_nonneg.2 hs.le) n), inv_pow]
end PoincareMT.abG
end
section
open scoped BigOperators
namespace PoincareMT.abG
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def fpA :
    ContinuousMultilinearMap ℝ (fun _ : ι ↦ ι → ℝ) ℝ where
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
    (hA : Qe A B t) :
    Qe (fun s ↦ (A s).det) (∑ i, ((A t).updateRow i (B i)).det) t := by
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
    (hA : Qe A (C * A t) t) :
    Qe (fun s ↦ (A s).det) (C.trace * (A t).det) t := by
  have hrow (i : ι) : (C * A t) i = ∑ k, C i k • A t k := by
    ext j
    simp [Matrix.mul_apply]
  have hdet (i : ι) : ((A t).updateRow i ((C * A t) i)).det = C i i * (A t).det := by
    rw [hrow, Matrix.det_updateRow_sum, smul_eq_mul]
  simpa only [hdet, Matrix.trace, Matrix.diag, Finset.sum_mul] using meD hA
theorem meF {A : ℝ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ}
    {t : ℝ} (hA : Qe A (C * A t) t) (hpos : 0 < (A t).det) :
    Qe (fun s ↦ Real.sqrt (A s).det)
      (C.trace * Real.sqrt (A t).det / 2) t := by
  have yT : Real.sqrt (A t).det ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h := (meE hA).sqrt hpos.ne'
  convert h using 1
  field_simp [yT]
  rw [Real.sq_sqrt hpos.le]
theorem meG {A : ℝ → Matrix ι ι ℝ}
    {B : Matrix ι ι ℝ} {t : ℝ} (hA : Qe A B t) (hAt : A t = 1) :
    Qe (fun s ↦ Real.sqrt (A s).det) (B.trace / 2) t := by
  have h : HasDerivAt A (B * A t) t := by simpa only [hAt, mul_one] using hA
  have hpos : 0 < (A t).det := by simp only [hAt, Matrix.det_one, zero_lt_one]
  simpa only [hAt, Matrix.det_one, Real.sqrt_one, mul_one] using
    meF h hpos
end PoincareMT.abG
end
section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PoincareMT.abG
variable {X : Type*} [Jb X]
theorem me2 (μ : Measure X)
    {J : X → ℝ} {A : Set X} (hA : Jj A)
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
end PoincareMT.abG
end
section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace PoincareMT.abG
variable {X : Type*} [Qc X] [SecondCountableTopology X]
  [Jb X] [OpensMeasurableSpace X]
theorem ebz {μ ν : Measure X} {U : Set X} {c : ℝ≥0∞}
    (hlocal : ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ A : Set X, Jj A → A ⊆ V → μ A ≤ c * ν A)
    {A : Set X} (hA : Jj A) (hAU : A ⊆ U) : μ A ≤ c * ν A := by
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
  have hDm : ∀ k, Jj (D k) := fun k ↦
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
      ∀ A : Set X, Jj A → A ⊆ V → μ A ≤ c k * ν A)
    (ano : ∀ k, ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ A : Set X, Jj A → A ⊆ V → ν A ≤ c k * μ A)
    {A : Set X} (hA : Jj A) (hAU : A ⊆ U) : μ A = ν A := by
  have hlim (a : ℝ≥0∞) : Tendsto (fun k ↦ c k * a) atTop (𝓝 a) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hc (b := a) (Or.inl one_ne_zero)
  apply le_antisymm
  · exact ge_of_tendsto' (hlim (ν A)) fun k ↦
      ebz (yI k) hA hAU
  · exact ge_of_tendsto' (hlim (μ A)) fun k ↦
      ebz (ano k) hA hAU
end PoincareMT.abG
end
section
open MeasureTheory Set
namespace PoincareMT.abG
variable {X Y : Type*} [Qc X] [Qc Y]
  [Jb X] [BorelSpace X] [Jb Y] [BorelSpace Y]
theorem dbT (e : Qp X Y) (μ : Measure Y)
    {A : Set X} (hA : Jj A) (bo3 : A ⊆ e.source) :
    ((μ.restrict e.target).map e.symm) A = μ (e '' A) := by
  have hmeas : AEMeasurable e.symm (μ.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  rw [Measure.map_apply_of_aemeasurable hmeas hA,
    Measure.restrict_apply' e.open_target.measurableSet,
    e.image_eq_target_inter_inv_preimage bo3, inter_comm]
end PoincareMT.abG
end
section
open scoped BigOperators
namespace PoincareMT.abG
variable {E ι : Type*} [Qa E] [Qj ℝ E] [Fintype ι]
theorem y1F (b : Qy ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] ℝ) {K : ℝ}
    (hcoeff : ∀ i j, |B (b i) (b j)| ≤ K) (v : E) :
    |B v v| ≤ (Fintype.card ι : ℝ) ^ 2 * K * ‖v‖ ^ 2 := by
  classical
  let c := fun i ↦ b.repr v i
  have hc (i : ι) : |c i| ≤ ‖v‖ := by
    dsimp only [c]
    rw [b.repr_apply_apply]
    simpa only [b.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) v
  have hexpand : B v v = ∑ i, ∑ j, c i * c j * B (b i) (b j) := by
    calc
      B v v = B (∑ i, c i • b i) (∑ j, c j • b j) := by
        rw [b.sum_repr]
      _ = ∑ i, ∑ j, c i * c j * B (b i) (b j) := by
        simp only [map_sum, map_smul, sum_apply, smul_apply,
          smul_eq_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [hexpand]
  calc
    |∑ i, ∑ j, c i * c j * B (b i) (b j)| ≤
        ∑ i, ∑ j, |c i * c j * B (b i) (b j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _i : ι, ∑ _j : ι, ‖v‖ * ‖v‖ * K := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (hc i) (hc j) (abs_nonneg _) (norm_nonneg _))
        (hcoeff i j) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (Fintype.card ι : ℝ) ^ 2 * K * ‖v‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
end PoincareMT.abG
end
section
open Filter
open scoped Topology
namespace PoincareMT.abG
variable {S X Y : Type*} [Qc S]
  [Qa X] [Qb ℝ X]
  [Qa Y] [Qj ℝ Y]
set_option backward.isDefEq.respectTransparency false in
theorem meN
    {B : S → X →L[ℝ] X →L[ℝ] ℝ} {s₀ : S} (hB : Qu B s₀)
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
end PoincareMT.abG
end
section
namespace PoincareMT.abG
variable {E : Type*} [Qa E] [Qj ℝ E]
theorem y1D (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : B.IsInvertible) (C : E ≃L[ℝ] E)
    (hC : ∀ v w, B (C v) (C w) = inner ℝ v w) (v : E) :
    ‖C v‖ ^ 2 ≤ ‖B.inverse‖ * ‖v‖ ^ 2 := by
  let β := C v
  let z := B.inverse (innerSL ℝ β)
  have hz (w : E) : B z w = inner ℝ β w := by
    exact congrArg (fun d : E →L[ℝ] ℝ ↦ d w) (hi.self_apply_inverse (innerSL ℝ β))
  have hnz : ‖z‖ ≤ ‖B.inverse‖ * ‖β‖ := by
    simpa only [innerSL_apply_norm] using B.inverse.le_opNorm (innerSL ℝ β)
  have mD : inner ℝ (C.symm z) v = B z β := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hC (C.symm z) v).symm
  have hself : inner ℝ (C.symm z) (C.symm z) = B z z := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (hC (C.symm z) (C.symm z)).symm
  have hcs := real_inner_mul_inner_self_le (C.symm z) v
  rw [mD, hself, hz β, hz z, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hcs
  have hzz : inner ℝ β z ≤ ‖B.inverse‖ * ‖β‖ ^ 2 := calc
    inner ℝ β z ≤ ‖β‖ * ‖z‖ := real_inner_le_norm _ _
    _ ≤ ‖β‖ * (‖B.inverse‖ * ‖β‖) := mul_le_mul_of_nonneg_left hnz (norm_nonneg β)
    _ = ‖B.inverse‖ * ‖β‖ ^ 2 := by ring
  have hbound := hcs.trans (mul_le_mul_of_nonneg_right hzz (sq_nonneg ‖v‖))
  by_cases hβ : β = 0
  · change ‖β‖ ^ 2 ≤ _
    simp only [hβ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have hpos : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
    change ‖β‖ ^ 2 ≤ _
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith [hbound]
end PoincareMT.abG
end
section
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {Y : Type*} [Qa Y] [Qj ℝ Y]
  [FiniteDimensional ℝ Y]
theorem f1O (B : Y →L[ℝ] Y →L[ℝ] ℝ)
    (hpos : ∀ v : Y, v ≠ 0 → 0 < B v v) : B.IsInvertible := by
  have hinj : Function.Injective B := by
    intro v w hvw
    apply sub_eq_zero.mp
    by_contra hne
    have hz : B (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hp := hpos (v - w) hne
    rw [hz] at hp
    exact (lt_irrefl (0 : ℝ)) hp
  have hdim : Module.finrank ℝ Y = Module.finrank ℝ (Y →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ Y).toLinearEquiv.finrank_eq
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.toLinearMap) hdim).mp hinj
  exact ⟨(LinearEquiv.ofBijective B.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩
noncomputable def eXy (B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ)
    (a : ℝ × Y × (Y →L[ℝ] ℝ)) : Y :=
  (2 * Real.sqrt a.1)⁻¹ • (B (a.2.1, a.1)).inverse a.2.2
theorem y1d {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ}
    {a : ℝ × Y × (Y →L[ℝ] ℝ)} {k : ℕ∞ω}
    (hB : Ql ℝ k B (a.2.1, a.1)) (ht : 0 < a.1)
    (hi : (B (a.2.1, a.1)).IsInvertible) :
    Ql ℝ k (eXy B) a := by
  have aae : Ql ℝ k
      (fun b : ℝ × Y × (Y →L[ℝ] ℝ) ↦ (b.2.1, b.1)) a :=
    contDiffAt_snd.fst.prodMk contDiffAt_fst
  have aVs := hi.contDiffAt_map_inverse.comp a (hB.comp a aae)
  exact ((contDiffAt_const.mul (contDiffAt_fst.sqrt ht.ne')).inv
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht).ne')).smul
      (aVs.clm_apply contDiffAt_snd.snd)
omit [FiniteDimensional ℝ Y] in
theorem y1e (B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ)
    (x : Y) {t : ℝ} (ht : 0 < t) (hi : (B (x, t)).IsInvertible) (v : Y) :
    eXy B (t, x, (2 * Real.sqrt t) • B (x, t) v) = v := by
  dsimp only [eXy]
  rw [map_smul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht).ne'),
    one_smul, hi.inverse_apply_self]
end PoincareMT.abG
end
section
namespace PoincareMT.abG
noncomputable section
variable {E : Type*} [Qa E] [Qb ℝ E]
local instance afrx : Qa (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afry : Qb ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem y1o
    (B : E →L[ℝ] E →L[ℝ] ℝ) (Q : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (d : E →L[ℝ] ℝ) (v : E) {S H : ℝ} (hS : 0 ≤ S)
    (hB : ‖B‖ ≤ S) (hQ : ‖Q‖ ≤ S) (hI : ‖B.inverse‖ ≤ S) (hd : ‖d‖ ≤ S)
    (hH : H ≤ S * B v v) :
    H + Q v v (B.inverse d) - Q (B.inverse d) v v / 2 ≤
      (S ^ 2 + 2 * S ^ 3) * ‖v‖ ^ 2 := by
  let a := B.inverse d
  have ha : ‖a‖ ≤ S ^ 2 := by
    calc
      ‖a‖ ≤ ‖B.inverse‖ * ‖d‖ := B.inverse.le_opNorm d
      _ ≤ S * S := mul_le_mul hI hd (norm_nonneg _) hS
      _ = S ^ 2 := by ring
  have hBv : B v v ≤ S * ‖v‖ ^ 2 := calc
    B v v ≤ |B v v| := le_abs_self _
    _ ≤ ‖B‖ * ‖v‖ * ‖v‖ := B.le_opNorm₂ v v
    _ ≤ S * ‖v‖ * ‖v‖ := by gcongr
    _ = S * ‖v‖ ^ 2 := by ring
  have hQa (x y z : E) : |Q x y z| ≤ S * ‖x‖ * ‖y‖ * ‖z‖ := calc
    |Q x y z| ≤ ‖Q x‖ * ‖y‖ * ‖z‖ := (Q x).le_opNorm₂ y z
    _ ≤ (‖Q‖ * ‖x‖) * ‖y‖ * ‖z‖ := by gcongr; exact Q.le_opNorm x
    _ ≤ S * ‖x‖ * ‖y‖ * ‖z‖ := by gcongr
  have fO : |Q v v a| ≤ S ^ 3 * ‖v‖ ^ 2 := calc
    _ ≤ S * ‖v‖ * ‖v‖ * ‖a‖ := hQa v v a
    _ ≤ S * ‖v‖ * ‖v‖ * S ^ 2 := by gcongr
    _ = S ^ 3 * ‖v‖ ^ 2 := by ring
  have kJ : |Q a v v| ≤ S ^ 3 * ‖v‖ ^ 2 := calc
    _ ≤ S * ‖a‖ * ‖v‖ * ‖v‖ := hQa a v v
    _ ≤ S * S ^ 2 * ‖v‖ * ‖v‖ := by gcongr
    _ = S ^ 3 * ‖v‖ ^ 2 := by ring
  have hH' := hH.trans (mul_le_mul_of_nonneg_left hBv hS)
  have a1l := (abs_le.mp fO).2
  have bVN := (abs_le.mp kJ).1
  change H + Q v v a - Q a v v / 2 ≤ _
  nlinarith [mul_nonneg (pow_nonneg hS 3) (sq_nonneg ‖v‖)]
end
end PoincareMT.abG
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {E : Type*} [Qa E] [Qb ℝ E] [Qt E]
theorem j2D {B : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {y : E}
    (hB : Ql ℝ 1 B y) (hf : Ql ℝ 2 f y)
    (hi : (B y).IsInvertible) :
    Ql ℝ 1 (fun z ↦ (B z).inverse (fderiv ℝ f z)) y := by
  exact (hi.contDiffAt_map_inverse.comp y hB).clm_apply
    (hf.fderiv_right (by norm_num))
theorem qdt
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {f : E → ℝ} {y : E}
    (hB : Ql ℝ 1 B y) (hf : Ql ℝ 2 f y)
    (hi : (B y).IsInvertible) (v w : E) :
    B y (fderiv ℝ (fun z ↦ (B z).inverse (fderiv ℝ f z)) y v) w +
        fderiv ℝ B y v ((B y).inverse (fderiv ℝ f y)) w =
      fderiv ℝ (fderiv ℝ f) y v w := by
  let a := fun z ↦ (B z).inverse (fderiv ℝ f z)
  have ha := (j2D hB hf hi).differentiableAt one_ne_zero
  have hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible :=
    hB.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  have heq : (fun z ↦ B z (a z)) =ᶠ[𝓝 y] fderiv ℝ f := by
    filter_upwards [hinv] with z hz
    exact hz.self_apply_inverse _
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply (hB.differentiableAt one_ne_zero) ha] at hd
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L v w) hd
end PoincareMT.abG
end
section
open scoped BigOperators
namespace PoincareMT.abG
variable {E : Type*} [Qa E] [Qj ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem qdw {ι : Type*} [Fintype ι]
    (b : Qy ι ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (C : E ≃L[ℝ] E) (hC : ∀ v w, B (C v) (C w) = inner ℝ v w)
    (A : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E A = ∑ i, B (A (C (b i))) (C (b i)) := by
  rw [← LinearMap.trace_conj' A C.toLinearEquiv.symm,
    LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearEquiv.conj_apply_apply]
  change inner ℝ (b i) (C.symm (A (C (b i)))) = _
  have h := hC (C.symm (A (C (b i)))) (b i)
  simpa only [ContinuousLinearEquiv.apply_symm_apply, real_inner_comm] using h.symm
theorem qdx {ρ : E → ℝ} {a : E → E} {y : E}
    (hρ : Qf ℝ ρ y) (ha : Qf ℝ a y) :
    LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ ρ z • a z) y).toLinearMap =
      ρ y * LinearMap.trace ℝ E (fderiv ℝ a y).toLinearMap +
        fderiv ℝ ρ y (a y) := by
  rw [fderiv_fun_smul hρ ha, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul]
  change ρ y * LinearMap.trace ℝ E (fderiv ℝ a y).toLinearMap +
      LinearMap.trace ℝ E ((fderiv ℝ ρ y).toLinearMap.smulRight (a y)) = _
  rw [LinearMap.trace_smulRight]
  rfl
end PoincareMT.abG
end
section
open Set
namespace PoincareMT.abG
variable {X A : Type*} [Qc X] [Qc A]
theorem qeb {f : X → ℝ} (hf : Qs f)
    {K : Set X} (hK : Qm K) {L : ℝ}
    (hsub : ∀ x, f x ≤ L → x ∈ K) (hcomp : ∃ x, f x ≤ L) :
    ∃ x ∈ K, (∀ y, f x ≤ f y) ∧ f x = sInf (range f) := by
  obtain ⟨z, hz⟩ := hcomp
  have hzK := hsub z hz
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨z, hzK⟩ hf.continuousOn
  have ahv (y : X) : f x ≤ f y := by
    by_cases hy : f y ≤ L
    · exact hmin (hsub y hy)
    · exact (hmin hzK).trans (hz.trans (le_of_not_ge hy))
  refine ⟨x, hx, ahv, ?_⟩
  apply Eq.symm
  apply IsLeast.csInf_eq
  refine ⟨mem_range_self x, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ahv y
theorem y3D {f : A → X → ℝ}
    (hf : Qs (fun z : A × X ↦ f z.1 z.2))
    {K : Set X} (hK : Qm K) {L : ℝ}
    (hsub : ∀ a x, f a x ≤ L → x ∈ K) (hcomp : ∀ a, ∃ x, f a x ≤ L) :
    Qs (fun a ↦ sInf (range (f a))) := by
  have heq (a : A) : sInf (range (f a)) = sInf (f a '' K) := by
    obtain ⟨x, hx, hmin, hval⟩ := qeb (f := f a)
      (hf.comp (continuous_const.prodMk continuous_id)) hK (hsub a) (hcomp a)
    rw [← hval]
    apply Eq.symm
    apply IsLeast.csInf_eq
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact hmin y
  simp_rw [heq]
  exact hK.continuous_sInf hf
end PoincareMT.abG
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.abG
variable {A X ι : Type*} [Qc A] [Jg X]
theorem y3L {f : ι → A → X} (hf : Equicontinuous f) :
    IsClosed {a | TotallyBounded (range (fun i ↦ f i a))} := by
  apply isClosed_of_closure_subset
  intro a ha
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have iJ := Metric.equicontinuousAt_iff_right.mp (hf a) (ε / 2) (half_pos hε)
  obtain ⟨b, y3M, hb⟩ := mem_closure_iff_nhds.mp ha _ iJ
  obtain ⟨S, hS, hcover⟩ := Metric.totallyBounded_iff.mp hb (ε / 2) (half_pos hε)
  refine ⟨S, hS, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.mp (hcover (mem_range_self i))
  apply mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  change dist (f i a) y < ε
  have hdy : dist (f i b) y < ε / 2 := hdist
  exact lt_of_le_of_lt (dist_triangle _ (f i b) _) (by linarith [y3M i])
variable [Qt X] [Jd X]
theorem qeg {f : ι → A → X} {a : A}
    (hf : EquicontinuousAt f a) (ha : TotallyBounded (range (fun i ↦ f i a))) :
    ∃ K : Set X, Qm K ∧ ∀ᶠ b in 𝓝 a, ∀ i, f i b ∈ K := by
  have hc : Qm (closure (range (fun i ↦ f i a))) :=
    ha.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨δ, hδ, hK⟩ := hc.exists_isCompact_cthickening
  refine ⟨cthickening δ (closure (range (fun i ↦ f i a))), hK, ?_⟩
  filter_upwards [Metric.equicontinuousAt_iff_right.mp hf δ hδ] with b hb
  intro i
  apply mem_cthickening_of_dist_le _ (f i a) _ _ (subset_closure (mem_range_self i))
  simpa only [dist_comm] using (hb i).le
theorem y3N {f : ι → A → X} (hf : Equicontinuous f) :
    IsOpen {a | TotallyBounded (range (fun i ↦ f i a))} := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨K, hK, iJ⟩ := qeg (hf a) ha
  filter_upwards [iJ] with b hb
  exact hK.totallyBounded.subset (range_subset_iff.mpr hb)
theorem y3I
    [CompactSpace A] [Ja A] {f : ι → A → X}
    (hf : Equicontinuous f) (a₀ : A) (p : X) (axB : ∀ i, f i a₀ = p) :
    ∃ K : Set X, Qm K ∧ ∀ i a, f i a ∈ K := by
  classical
  have y3O : TotallyBounded (range (fun i ↦ f i a₀)) := by
    apply (isCompact_singleton (x := p)).totallyBounded.subset
    rintro _ ⟨i, rfl⟩
    exact mem_singleton_iff.mpr (axB i)
  have hall : {a | TotallyBounded (range (fun i ↦ f i a))} = univ :=
    IsClopen.eq_univ ⟨y3L hf,
      y3N hf⟩ ⟨a₀, y3O⟩
  have hlocal (a : A) : ∃ K : Set X, Qm K ∧
      ∀ᶠ b in 𝓝 a, ∀ i, f i b ∈ K :=
    qeg (hf a) (by
      change a ∈ {b | TotallyBounded (range (fun i ↦ f i b))}
      rw [hall]
      trivial)
  choose K hK iJ using hlocal
  obtain ⟨s, hs⟩ := finite_cover_nhds iJ
  refine ⟨⋃ a ∈ s, K a, s.isCompact_biUnion (fun a _ ↦ hK a), ?_⟩
  intro i a
  have ha : a ∈ ⋃ b ∈ s, {c | ∀ j, f j c ∈ K b} := by rw [hs]; trivial
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp ha
  exact mem_iUnion₂.mpr ⟨b, hb, hab i⟩
end PoincareMT.abG
end
section
open Filter Set
open scoped Topology
namespace PoincareMT.abG
variable {S X Y : Type*} [Qc S]
  [Qa X] [Qb ℝ X] [FiniteDimensional ℝ X]
  [Qa Y] [Qb ℝ Y]
theorem y0A {D : S → X →L[ℝ] Y} {s₀ : S}
    (hD : Qu D s₀) (h₀ : Function.Bijective (D s₀)) :
    ∀ᶠ s in 𝓝 s₀, Function.Bijective (D s) := by
  have hi : (D s₀).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (D s₀).toLinearMap h₀).toContinuousLinearEquiv, rfl⟩
  have hopen : IsOpen {A : X →L[ℝ] Y | A.IsInvertible} :=
    ContinuousLinearEquiv.isOpen
  filter_upwards [hD (hopen.mem_nhds hi)] with s hs
  obtain ⟨e, he⟩ := hs
  rw [← he]
  exact e.bijective
end PoincareMT.abG
end
section
open scoped Topology
namespace PoincareMT.abG
theorem yZ8
    {X Y : Type*} [Qc X] [T2Space X] [Qc Y]
    {l : X → ℝ} {x : X} {Q : Set X} (hQ : Q ∈ 𝓝 x)
    {K : Set Y} (hK : Qm K) {endpoint : Y → X} {cost : Y → ℝ}
    (ao4 : Qd endpoint K) (aUe : Qd cost K)
    (yZ9 : ∀ z ∈ Q, ∃ w ∈ K, endpoint w = z ∧ cost w = l z)
    (mK : ∀ w ∈ K, endpoint w = x → l x ≤ cost w) :
    LowerSemicontinuousAt l x := by
  intro c hc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set K := {w | cost w ≤ c}
  have hS : Qm S :=
    (isClosed_le aUe.domRestrict continuous_const).isCompact
  have hclosed : IsClosed ((fun w : K ↦ endpoint w) '' S) :=
    (hS.image ao4.domRestrict).isClosed
  have hx : x ∈ ((fun w : K ↦ endpoint w) '' S)ᶜ := by
    rintro ⟨w, hw, hwx⟩
    exact (not_le_of_gt hc) ((mK w w.property hwx).trans hw)
  filter_upwards [hQ, hclosed.isOpen_compl.mem_nhds hx] with z hz y0a
  by_contra eeh
  obtain ⟨w, hw, hwz, hwl⟩ := yZ9 z hz
  apply y0a
  exact ⟨⟨w, hw⟩, by simpa only [S, Set.mem_ofPred_eq, hwl] using le_of_not_gt eeh, hwz⟩
end PoincareMT.abG
end
section
open Set Filter
open scoped Topology NNReal
namespace PoincareMT.abG
theorem iCZ {f g : ℝ → ℝ} {x d r : ℝ}
    (hg : Qe g d x) (heq : g x = f x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ g y) (hdr : d < r) :
    ∃ᶠ y in 𝓝[>] x, slope f x y < r := by
  have hs := hg.hasDerivWithinAt.limsup_slope_le' (s := Ioi x) (lt_irrefl x) hdr
  have iJ : ∀ᶠ y in 𝓝[>] x, f y ≤ g y := nhdsWithin_le_nhds hle
  apply Filter.Eventually.frequently
  filter_upwards [hs, iJ, self_mem_nhdsWithin] with y hys hy hxy
  apply lt_of_le_of_lt _ hys
  rw [slope_def_field, slope_def_field, heq]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hy _) (sub_pos.mpr hxy).le
set_option backward.isDefEq.respectTransparency false in
theorem y06 {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hf : Qd f (Icc a b))
    (hsupport : ∀ x ∈ Ico a b, ∃ g : ℝ → ℝ, ∃ d : ℝ,
      Qe g d x ∧ g x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ d ≤ C) :
    f b - f a ≤ C * (b - a) := by
  have mK : ∀ x ∈ Icc a b, f x ≤ f a + C * (x - a) := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary hf
      (B' := fun _ ↦ C)
    · simp
    · fun_prop
    · intro x _
      simpa only [mul_one, id_eq] using
        ((((hasDerivAt_id x).sub_const a).const_mul C).const_add (f a)).hasDerivWithinAt
    · intro x hx r hr
      obtain ⟨g, d, hd, heq, hle, hC⟩ := hsupport x hx
      exact iCZ hd heq hle (hC.trans_lt hr)
  exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using mK b ⟨hab, le_rfl⟩)
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem qdi {S : Set E} (hS : Convex ℝ S)
    {f : E → ℝ} (hf : Qd f S) {C : ℝ}
    (hsupport : ∀ z ∈ S, ∃ g : E → ℝ, ∃ L : E →L[ℝ] ℝ,
      Qr g L z ∧ g z = f z ∧
        (∀ᶠ w in 𝓝 z, f w ≤ g w) ∧ ‖L‖ ≤ C)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    f y - f x ≤ C * ‖y - x‖ := by
  let c : ℝ → E := AffineMap.lineMap x y
  have hc : Qs c := AffineMap.lineMap_continuous
  have hcS : MapsTo c (Icc 0 1) S := fun _ ht ↦ hS.lineMap_mem hx hy ht
  have acW := y06 (f := f ∘ c) (C := C * ‖y - x‖)
    zero_le_one (hf.comp hc.continuousOn hcS) (fun t ht ↦ ?_)
  · simpa only [Function.comp_apply, c, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, sub_zero, mul_one] using acW
  obtain ⟨g, L, hL, heq, hdom, hbound⟩ := hsupport (c t) (hcS (Ico_subset_Icc_self ht))
  refine ⟨g ∘ c, L (y - x),
    hL.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap, heq,
    hc.continuousAt hdom, ?_⟩
  exact (le_abs_self _).trans ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)))
theorem y07 {S : Set E} (hS : Convex ℝ S)
    {f : E → ℝ} (hf : Qd f S) {C : ℝ≥0}
    (hsupport : ∀ z ∈ S, ∃ g : E → ℝ, ∃ L : E →L[ℝ] ℝ,
      Qr g L z ∧ g z = f z ∧
        (∀ᶠ w in 𝓝 z, f w ≤ g w) ∧ ‖L‖ ≤ C) :
    Jm C f S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, dist_eq_norm]
  apply abs_le.mpr
  constructor
  · have h := qdi hS hf hsupport hx hy
    rw [norm_sub_rev] at h
    linarith
  · exact qdi hS hf hsupport hy hx
end PoincareMT.abG
end
section
open Set Metric
open scoped NNReal
namespace PoincareMT.abG
variable {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
theorem y02 {f : E → ℝ} {x : E} {r : ℝ}
    (hr : 0 < r) (hf : Qd f (ball x (4 * r)))
    (aUd : ConcaveOn ℝ (ball x (4 * r)) f) :
    ∃ (L : ℝ≥0) (g : E → ℝ), LipschitzWith L g ∧ EqOn f g (ball x (2 * r)) := by
  have hsub : closedBall x (3 * r) ⊆ ball x (4 * r) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨A, hA⟩ := (isCompact_closedBall x (3 * r)).bddAbove_image
    ((hf.mono hsub).abs)
  have hbound (y : E) (hy : dist y x < 3 * r) : |f y| ≤ A :=
    hA ⟨y, mem_closedBall.mpr hy.le, rfl⟩
  have y03 : ConcaveOn ℝ (ball x (3 * r)) f :=
    aUd.subset (ball_subset_ball (by linarith)) (convex_ball _ _)
  have zO := y03.lipschitzOnWith_of_abs_le hr hbound
  rw [show 3 * r - r = 2 * r by ring] at zO
  obtain ⟨g, hg, heq⟩ := zO.extend_real
  exact ⟨_, g, hg, heq⟩
end PoincareMT.abG
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.abG
theorem qdg {f B : ℝ → ℝ} {c : ℝ}
    (kS : B c = f c) (j4 : ∀ᶠ t in 𝓝 c, f t ≤ B t)
    (hcont : Qu B c) (kJ : deriv (deriv B) c < 0) :
    ¬ Jo f c := by
  intro hmin
  have c3m : Jo B c := by
    filter_upwards [hmin, j4] with t ht htB
    exact kS.trans_le (ht.trans htB)
  have hBmax := isLocalMax_of_deriv_deriv_neg kJ c3m.deriv_eq_zero hcont
  have heq : B =ᶠ[𝓝 c] (fun _ ↦ B c) := by
    filter_upwards [c3m, hBmax] with t ht₁ ht₂
    exact le_antisymm ht₂ ht₁
  have hzero : deriv (deriv B) c = 0 := by
    simpa only [deriv_const', deriv_const] using heq.deriv.deriv_eq
  linarith only [kJ, hzero]
theorem y01 {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Qd f (Icc a b))
    (axW : ∀ c ∈ Ioo a b, ∃ B : ℝ → ℝ,
      B c = f c ∧ (∀ᶠ t in 𝓝 c, f t ≤ B t) ∧
        Qu B c ∧ deriv (deriv B) c < 0)
    {x : ℝ} (hx : x ∈ Icc a b) : min (f a) (f b) ≤ f x := by
  by_contra! hbad
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf
  have hcx : f c ≤ f x := hmin hx
  have hca : c ≠ a := by
    intro heq
    subst c
    exact (not_lt_of_ge (hcx.trans' (min_le_left _ _))) hbad
  have hcb : c ≠ b := by
    intro heq
    subst c
    exact (not_lt_of_ge (hcx.trans' (min_le_right _ _))) hbad
  have ey5 : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 hca.symm, lt_of_le_of_ne hc.2 hcb⟩
  obtain ⟨B, kS, j4, hcont, kJ⟩ := axW c ey5
  exact qdg kS j4 hcont kJ
    (hmin.isLocalMin (Icc_mem_nhds ey5.1 ey5.2))
end PoincareMT.abG
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.abG
theorem y4q {f : ℝ → ℝ} {b C : ℝ} (hb : 0 < b)
    (hf : ∀ t ∈ Ioo 0 b, Qe f (f t / t) t)
    (hlim : Tendsto (fun s : ℝ ↦ (s⁻¹) ^ 2 * f (s ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 C)) {t : ℝ} (ht : t ∈ Ioo 0 b) :
    f t = C * t := by
  have hd (r : ℝ) (hr : r ∈ Ioo 0 b) : Qe (fun s ↦ f s / s) 0 r := by
    apply ((hf r hr).div (hasDerivAt_id r) hr.1.ne').congr_deriv
    simp only [id_eq]
    field_simp [hr.1.ne']
    ring
  have hconst (r : ℝ) (hr : r ∈ Ioo 0 b) : f r / r = f t / t :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 b).isPreconnected
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hd s hs).deriv) hr ht
  have heq : (fun s : ℝ ↦ (s⁻¹) ^ 2 * f (s ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun _ ↦ f t / t) := by
    filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.2 hb)] with s hs
    have aek : s ^ 2 ∈ Ioo 0 b := by
      refine ⟨sq_pos_of_pos hs.1, ?_⟩
      nlinarith [Real.sq_sqrt hb.le, hs.1, hs.2]
    calc
      (s⁻¹) ^ 2 * f (s ^ 2) = f (s ^ 2) / s ^ 2 := by
        rw [div_eq_mul_inv, inv_pow]
        ring
      _ = f t / t := hconst (s ^ 2) aek
  have hC : C = f t / t := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
  exact (div_eq_iff ht.1.ne').mp hC.symm
end PoincareMT.abG
end
section
open Set
namespace PoincareMT.abG
variable {X Y : Type*} [Qc X] [Qc Y] [T2Space X]
theorem y0v {f : X → Y} (hf : Qs f)
    (hfopen : IsOpenMap f) {S : Set X} (hS : IsOpen S) (hdense : Dense S)
    (hinj : InjOn f S) : Function.Injective f := by
  intro x y hxy
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hne
  have bkR : IsOpen (U ∩ f ⁻¹' (f '' V)) := hU.inter ((hfopen V hV).preimage hf)
  have y4l : (U ∩ f ⁻¹' (f '' V)).Nonempty :=
    ⟨x, hxU, y, hyV, hxy.symm⟩
  obtain ⟨u, huS, hu⟩ := hdense.exists_mem_open bkR y4l
  obtain ⟨v, hvV, hvu⟩ := hu.2
  have y4m : IsOpen (V ∩ f ⁻¹' (f '' (U ∩ S))) :=
    hV.inter ((hfopen (U ∩ S) (hU.inter hS)).preimage hf)
  have y4n : (V ∩ f ⁻¹' (f '' (U ∩ S))).Nonempty :=
    ⟨v, hvV, u, ⟨hu.1, huS⟩, hvu.symm⟩
  obtain ⟨v', y4o, hv'⟩ := hdense.exists_mem_open y4m y4n
  obtain ⟨u', hu', heq⟩ := hv'.2
  have huv := hinj hu'.2 y4o heq
  exact Set.disjoint_left.mp hdisj hu'.1 (huv.symm ▸ hv'.1)
end PoincareMT.abG
end
section
namespace PoincareMT.abG
theorem y4k {t : ℝ} (ht : 0 < t) :
    Qe (fun s : ℝ ↦ (2 * Real.sqrt s)⁻¹)
      (-(2 * t)⁻¹ * (2 * Real.sqrt t)⁻¹) t := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  apply (((Real.hasDerivAt_sqrt ht.ne').const_mul 2).inv
    (mul_ne_zero (by norm_num) hs)).congr_deriv
  field_simp [ht.ne', hs]
  nlinarith [Real.sq_sqrt ht.le]
theorem qer {E : Type*} [Qa E]
    [Qb ℝ E] (y : E) {t : ℝ} (ht : 0 < t) :
    Qe (fun s : ℝ ↦ (2 * Real.sqrt s)⁻¹ • y)
      (-(2 * t)⁻¹ • ((2 * Real.sqrt t)⁻¹ • y)) t := by
  simpa only [mul_smul] using (y4k ht).smul_const y
end PoincareMT.abG
end
section
namespace Poincare.Geometry
theorem zdB {f : ℝ → ℝ}
    (hi : Isometry f) (hinv : Function.Involutive f) :
    (∀ x, f x = x) ∨ ∃ c : ℝ, ∀ x, f x = 2 * c - x := by
  have hs (x y : ℝ) : (f x - f y) ^ 2 = (x - y) ^ 2 := by
    have h := congrArg (fun z : ℝ => z ^ 2) (hi.dist_eq x y)
    simpa only [Real.dist_eq, sq_abs] using h
  have hsign : f 1 - f 0 = 1 ∨ f 1 - f 0 = -1 := by
    have h := hs 1 0
    norm_num at h
    exact h
  rcases hsign with hsign | hsign
  · have oA (x : ℝ) : f x = f 0 + x := by
      have h0 := hs x 0
      have h1 := hs x 1
      nlinarith
    have hzero : f 0 = 0 := by
      have h := hinv 0
      rw [oA] at h
      linarith
    exact Or.inl (fun x => by simpa [hzero] using oA x)
  · refine Or.inr ⟨f 0 / 2, ?_⟩
    intro x
    have h0 := hs x 0
    have h1 := hs x 1
    nlinarith
section Sphere
variable {E : Type*} [Qa E] [Qj ℝ E]
omit [Qj ℝ E] in
private theorem j3E (x : Metric.sphere (0 : E) 1) : ‖(x : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property
theorem qhL
    {f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hi : Isometry f) (x y : Metric.sphere (0 : E) 1) :
    inner ℝ (f x : E) (f y : E) = inner ℝ (x : E) (y : E) := by
  have h := congrArg (fun z : ℝ => z ^ 2) (hi.dist_eq x y)
  simp only [Subtype.dist_eq, dist_eq_norm] at h
  rw [norm_sub_sq_real, norm_sub_sq_real] at h
  simp only [j3E, one_pow] at h
  linarith
theorem qhM
    {f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    (hi : Isometry f) (hinv : Function.Involutive f) (hfree : ∀ x, f x ≠ x)
    (x : Metric.sphere (0 : E) 1) : f x = -x := by
  classical
  by_contra hnot
  have hsum : (x : E) + (f x : E) ≠ 0 := by
    intro h
    apply hnot
    apply Subtype.ext
    change (f x : E) = -(x : E)
    exact eq_neg_of_add_eq_zero_right h
  let r : ℝ := ‖(x : E) + (f x : E)‖
  have hr : 0 < r := norm_pos_iff.mpr hsum
  let m : Metric.sphere (0 : E) 1 :=
    ⟨r⁻¹ • ((x : E) + (f x : E)), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ (ne_of_gt hr)⟩
  have hmx := qhL hi m x
  have qhN := qhL hi m (f x)
  rw [hinv x] at qhN
  have hmm : inner ℝ (m : E) (m : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, j3E, one_pow]
  have zdC : inner ℝ (f m : E) (m : E) = 1 := by
    calc
      inner ℝ (f m : E) (m : E) =
          r⁻¹ * (inner ℝ (f m : E) (x : E) + inner ℝ (f m : E) (f x : E)) := by
            simp only [m, real_inner_smul_right, inner_add_right]
      _ = r⁻¹ * (inner ℝ (m : E) (f x : E) + inner ℝ (m : E) (x : E)) := by
            rw [hmx, qhN]
      _ = inner ℝ (m : E) (m : E) := by
            change _ = inner ℝ (m : E) (r⁻¹ • ((x : E) + (f x : E)))
            rw [real_inner_smul_right, inner_add_right]
            ring
      _ = 1 := hmm
  have hdist : ‖(f m : E) - (m : E)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, j3E, j3E, zdC]
    norm_num
  exact hfree m (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp hdist))))
end Sphere
theorem zdD
    {E : Type*} [Qa E] [Qj ℝ E]
    {f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1} {g : ℝ → ℝ}
    (hf : Isometry f) (hg : Isometry g)
    (hfi : Function.Involutive f) (hgi : Function.Involutive g)
    (hfree : ∀ x z, (f x, g z) ≠ (x, z)) :
    (∀ x z, (f x, g z) = (-x, z)) ∨
      ∃ c : ℝ, ∀ x z, (f x, g z) = (-x, 2 * c - z) := by
  rcases zdB hg hgi with hid | ⟨c, href⟩
  · have mmt (x) : f x ≠ x := by
      intro h
      exact hfree x 0 (Prod.ext h (hid 0))
    exact Or.inl (fun x z => Prod.ext
      (qhM hf hfi mmt x) (hid z))
  · have mmt (x) : f x ≠ x := by
      intro h
      exact hfree x c (Prod.ext h (by rw [href]; ring))
    exact Or.inr ⟨c, fun x z => Prod.ext
      (qhM hf hfi mmt x) (href z)⟩
end Poincare.Geometry
end
section
noncomputable section
namespace Poincare.cJQ
def scalar (a b c : ℝ) : ℝ := a + b + c
def normSq (a b c : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2
def dGt (a b c : ℝ) : ℝ :=
  normSq a b c - scalar a b c ^ 2 / 3
def quartic (a b c : ℝ) : ℝ :=
  2 * normSq a b c ^ 2 + scalar a b c ^ 4 -
    5 * scalar a b c ^ 2 * normSq a b c +
    4 * scalar a b c * (a ^ 3 + b ^ 3 + c ^ 3)
theorem zjo (a b c : ℝ) :
    dGt a b c =
      ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) / 3 := by
  unfold dGt normSq scalar
  ring
theorem fmP (a b c : ℝ) : 0 ≤ dGt a b c := by
  rw [zjo]
  positivity
theorem qjz
    {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    3 * c ^ 2 * dGt a b c ≤ quartic a b c := by
  have hid : quartic a b c - 3 * c ^ 2 * dGt a b c =
      2 * (a - b) ^ 2 * ((a - b) ^ 2 + 3 * (a - b) * (b - c) +
        2 * (a - b) * c + 3 * (b - c) ^ 2 + 4 * (b - c) * c) := by
    unfold quartic dGt normSq scalar
    ring
  have hnonneg : 0 ≤ 2 * (a - b) ^ 2 *
      ((a - b) ^ 2 + 3 * (a - b) * (b - c) +
        2 * (a - b) * c + 3 * (b - c) ^ 2 + 4 * (b - c) * c) := by
    have ha : 0 ≤ a - b := sub_nonneg.mpr hab
    have hb : 0 ≤ b - c := sub_nonneg.mpr hbc
    positivity
  linarith
theorem zjp
    {a b c δ : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (ab5 : δ * scalar a b c ≤ c) :
    3 * δ ^ 2 * scalar a b c ^ 2 * dGt a b c ≤ quartic a b c := by
  have hR : 0 ≤ scalar a b c := by
    unfold scalar
    linarith
  have hsq : (δ * scalar a b c) ^ 2 ≤ c ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hδ hR) ab5 2
  have hmul := mul_le_mul_of_nonneg_right hsq
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (fmP a b c))
  have hbound := qjz hab hbc hc
  nlinarith only [hmul, hbound]
theorem zjq
    {a b c δ : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (ab5 : δ * scalar a b c ≤ c) :
    2 * δ ^ 2 * normSq a b c * dGt a b c ≤ quartic a b c := by
  have hnorm : normSq a b c ≤ scalar a b c ^ 2 := by
    have hb := hc.trans hbc
    have ha := hb.trans hab
    unfold normSq scalar
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc]
  have hmul := mul_le_mul_of_nonneg_right hnorm
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg δ))
      (fmP a b c))
  have h8i : 0 ≤ δ ^ 2 * scalar a b c ^ 2 * dGt a b c := by
    exact mul_nonneg (mul_nonneg (sq_nonneg δ) (sq_nonneg _))
      (fmP a b c)
  have hbound := zjp hab hbc hc hδ ab5
  nlinarith only [hmul, h8i, hbound]
theorem xog
    {a b c δ ε : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (ab5 : δ * scalar a b c ≤ c) (hε : ε ≤ 2 * δ ^ 2) :
    ε * normSq a b c * dGt a b c - quartic a b c ≤ 0 := by
  have hprod : 0 ≤ normSq a b c * dGt a b c := by
    apply mul_nonneg _ (fmP a b c)
    unfold normSq
    positivity
  have hcoef := mul_le_mul_of_nonneg_right hε hprod
  have hbound := zjq hab hbc hc hδ ab5
  nlinarith only [hcoef, hbound]
theorem pE1 (a b c : ℝ) :
    quartic a b c = 2 * normSq a b c ^ 2 - 2 * scalar a b c *
      ((5 / 2 : ℝ) * scalar a b c * normSq a b c -
        (1 / 2 : ℝ) * scalar a b c ^ 3 - 2 * (a ^ 3 + b ^ 3 + c ^ 3)) := by
  unfold quartic
  ring
end Poincare.cJQ
end
end
section
noncomputable section
open Matrix
namespace PoincareMT.bY.Splitting
private theorem qjr
    (L : Qq ℝ (Fin 3) ≃ₗᵢ[ℝ] Qq ℝ (Fin 3))
    (hfree : ∀ x, ‖x‖ = 1 → L x ≠ x) {v : Qq ℝ (Fin 3)}
    (hv : L v = v) : v = 0 := by
  by_contra hne
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  apply hfree (‖v‖⁻¹ • v)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hn]
  · rw [L.map_smul, hv]
private def fqk
    (L : Qq ℝ (Fin 3) ≃ₗᵢ[ℝ] Qq ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearEquiv.toLinearMap
private theorem ziK :
    fqk (1 : Qq ℝ (Fin 3) ≃ₗᵢ[ℝ]
      Qq ℝ (Fin 3)) = 1 := LinearMap.toMatrix_id _
private theorem ziL
    (L K : Qq ℝ (Fin 3) ≃ₗᵢ[ℝ] Qq ℝ (Fin 3)) :
    fqk (L * K) = fqk L * fqk K :=
  LinearMap.toMatrix_comp _ _ _ _ _
private theorem ziM
    (L : Qq ℝ (Fin 3) ≃ₗᵢ[ℝ] Qq ℝ (Fin 3))
    (x : Qq ℝ (Fin 3)) :
    fqk L *ᵥ WithLp.ofLp x = WithLp.ofLp (L x) := by
  have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L.toLinearEquiv.toLinearMap x
  have azW (v : Qq ℝ (Fin 3)) :
      ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr v) = WithLp.ofLp v := by
    funext i
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [azW x, azW (L.toLinearEquiv.toLinearMap x)] at h
  exact h
private theorem qjs
    (L : Qq ℝ (Fin 3) ≃ₗᵢ[ℝ] Qq ℝ (Fin 3))
    (hfree : ∀ x, ‖x‖ = 1 → L x ≠ x) :
    (fqk L).det = -1 := by
  let A := fqk L
  have hA : A * A.transpose = 1 := by
    exact (Matrix.mem_orthogonalGroup_iff _ _).mp
      (L.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin 3) ℝ)
        (EuclideanSpace.basisFun (Fin 3) ℝ))
  have hdet : (A - 1).det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply (Matrix.isUnit_iff_isUnit_det (A - 1)).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    apply sub_eq_zero.mp
    have hz : (A - 1) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have heq : A *ᵥ (x - y) = x - y := by
      simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] using hz
    have nT : L (WithLp.toLp 2 (x - y)) = WithLp.toLp 2 (x - y) := by
      apply WithLp.ofLp_injective
      exact (ziM L (WithLp.toLp 2 (x - y))).symm.trans heq
    exact congrArg WithLp.ofLp (qjr L hfree nT)
  have eHG : (1 - A.transpose).det = -(A - 1).det := by
    rw [← Matrix.det_transpose (1 - A.transpose)]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose]
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) - A = -(A - 1) by abel, Matrix.det_neg]
    norm_num
  have hmul : A * (1 - A.transpose) = A - 1 := by
    rw [mul_sub, mul_one, hA]
  have h := congrArg Matrix.det hmul
  rw [Matrix.det_mul, eHG] at h
  have heq : (A.det + 1) * (A - 1).det = 0 := by nlinarith
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp heq).resolve_right hdet)
variable (H : Subgroup (Qq ℝ (Fin 3) ≃ₗᵢ[ℝ] Qq ℝ (Fin 3)))
  (hfree : ∀ L : H, L ≠ 1 → ∀ x : Qq ℝ (Fin 3), ‖x‖ = 1 → L.val x ≠ x)
private def j39 : H →* ℝ where
  toFun L := (fqk L.val).det
  map_one' := by rw [show (1 : H).val = 1 from rfl, ziK, Matrix.det_one]
  map_mul' L K := by
    rw [show (L * K).val = L.val * K.val from rfl, ziL, Matrix.det_mul]
include hfree
private theorem ziN (L : H) :
    j39 H L = 1 ↔ L = 1 := by
  constructor
  · intro h
    by_contra hne
    have hneg := qjs L.val (hfree L hne)
    change j39 H L = -1 at hneg
    linarith
  · rintro rfl
    exact (j39 H).map_one
theorem pcO (L : H) (hL : L ≠ 1) :
    L.val = LinearIsometryEquiv.neg ℝ := by
  have hdet : j39 H L = -1 :=
    qjs L.val (hfree L hL)
  have hsq : L * L = 1 := by
    apply (ziN H hfree _).mp
    rw [map_mul, hdet]
    norm_num
  have hinv (x : Qq ℝ (Fin 3)) : L.val (L.val x) = x := by
    exact congrArg (fun K : H => K.val x) hsq
  apply LinearIsometryEquiv.ext
  intro x
  change L.val x = -x
  apply eq_neg_of_add_eq_zero_right
  apply qjr L.val (hfree L hL)
  rw [L.val.map_add, hinv]
  exact add_comm _ _
end PoincareMT.bY.Splitting
end
end
section
open Set MeasureTheory
namespace Poincare.Analysis
theorem zkc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, 1 / Real.sqrt s) = 2 * Real.sqrt b - 2 * Real.sqrt a := by
  have hcont : Qd (fun s : ℝ => 1 / Real.sqrt s) (Icc a b) :=
    continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun s hs => (Real.sqrt_pos.2 (ha.trans_le hs.1)).ne')
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab] using hcont))
  intro s hs
  have hs' : 0 < s := ha.trans_le ((uIcc_of_le hab) ▸ hs).1
  convert! (Real.hasDerivAt_sqrt hs'.ne').const_mul 2 using 1
  field_simp
theorem zj4
    {f v : ℝ → ℝ} {a b τ C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ τ)
    (hC : 0 < C) (hf : Qg f volume 0 τ)
    (hf0 : ∀ s ∈ Icc 0 τ, 0 ≤ f s)
    (hv : Qd v (Icc a b))
    (zQ : ∀ s ∈ Icc a b, Real.sqrt s * v s ^ 2 ≤ f s) :
    (∫ s in a..b, v s) ≤ ((∫ s in 0..τ, f s) + 2 * C ^ 2 * Real.sqrt τ) / (2 * C) := by
  have hτ : 0 ≤ τ := ha.le.trans (hab.trans hb)
  have hfi : Qg f volume a b := hf.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hτ]
    exact Icc_subset_Icc ha.le hb)
  have hvi : Qg v volume a b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hv
  have hwi : Qg (fun s : ℝ => 1 / Real.sqrt s) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun s hs => (Real.sqrt_pos.2 (ha.trans_le hs.1)).ne')
  have hpoint (s : ℝ) (hs : s ∈ Icc a b) :
      2 * C * v s ≤ f s + C ^ 2 * (1 / Real.sqrt s) := by
    have hw : 0 < Real.sqrt s := Real.sqrt_pos.2 (ha.trans_le hs.1)
    have hsq := sq_nonneg (Real.sqrt s * v s - C)
    have he := mul_le_mul_of_nonneg_left (zQ s hs) hw.le
    have hdiv : Real.sqrt s * (C ^ 2 * (1 / Real.sqrt s)) = C ^ 2 := by
      field_simp
    apply (mul_le_mul_iff_right₀ hw).mp
    nlinarith
  have h := intervalIntegral.integral_mono_on hab (hvi.const_mul (2 * C))
    (hfi.add (hwi.const_mul (C ^ 2))) hpoint
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hfi (hwi.const_mul (C ^ 2)),
    intervalIntegral.integral_const_mul, zkc ha hab] at h
  have kL := intervalIntegral.integral_mono_interval ha.le hab hb
    ((ae_restrict_mem measurableSet_Ioc).mono (fun s hs => hf0 s ⟨hs.1.le, hs.2⟩)) hf
  have yT := Real.sqrt_le_sqrt hb
  apply (le_div_iff₀ (by positivity : 0 < 2 * C)).mpr
  nlinarith [Real.sqrt_nonneg a, sq_nonneg C]
end Poincare.Analysis
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace PoincareMT.iF9
private theorem zlc {x : ℝ} (hx : 0 < x) :
    0 < (x - 1) * Real.exp x + 1 := by
  let F := fun t : ℝ => (t - 1) * Real.exp t + 1
  have hd (t : ℝ) : Qe F (t * Real.exp t) t := by
    dsimp only [F]
    convert (((hasDerivAt_id t).sub_const 1).mul (Real.hasDerivAt_exp t)).add_const 1 using 1 <;>
      first | rfl | skip
    simp only [id_eq]
    ring
  have hm : StrictMonoOn F (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (show Continuous F by unfold F; fun_prop).continuousOn
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hd t).deriv]
    exact mul_pos ht (Real.exp_pos t)
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx.le) hx
  simpa [F] using h
theorem zld {x : ℝ} (hx : 0 < x) :
    2 * (Real.exp x - 1) < x * (Real.exp x + 1) := by
  let F := fun t : ℝ => t * (Real.exp t + 1) - 2 * (Real.exp t - 1)
  have hd (t : ℝ) : Qe F ((t - 1) * Real.exp t + 1) t := by
    dsimp only [F]
    convert ((hasDerivAt_id t).mul ((Real.hasDerivAt_exp t).add_const 1)).sub
      (((Real.hasDerivAt_exp t).sub_const 1).const_mul 2) using 1 <;>
      first | rfl | skip
    simp only [id_eq]
    ring
  have hm : StrictMonoOn F (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (show Continuous F by unfold F; fun_prop).continuousOn
    intro t ht
    rw [interior_Ici, mem_Ioi] at ht
    rw [(hd t).deriv]
    exact zlc ht
  have h := hm (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hx.le) hx
  have h' : 0 < x * (Real.exp x + 1) - 2 * (Real.exp x - 1) := by
    simpa [F] using h
  linarith
end PoincareMT.iF9
end
end
section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace ContDiff
namespace Poincare.bY.Splitting
variable {E : Type*} [Qa E] [Qj ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
private lemma o2Z {A : E →L[ℝ] E} (hA : IsUnit A) :
    A.IsInvertible := by
  rcases hA with ⟨e, rfl⟩
  exact ⟨ContinuousLinearEquiv.ofUnit e, rfl⟩
lemma lyc (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    (A + A.ker.starProjection).IsInvertible := by
  let K := A.ker
  let P := K.starProjection
  have hinj : Function.Injective (A + P) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change A x + P x = 0 at hx
    have hAP : A (P x) = 0 := (K.orthogonalProjectionOnto x).property
    have horth : inner ℝ (A x) (P x) = 0 := by
      calc
        inner ℝ (A x) (P x) = inner ℝ x (A (P x)) := hA x (P x)
        _ = 0 := by rw [hAP, inner_zero_right]
    have hP : P x = 0 := inner_self_eq_zero.mp (by
      calc
        inner ℝ (P x) (P x) = inner ℝ (A x + P x) (P x) := by
          rw [inner_add_left, horth, zero_add]
        _ = 0 := by rw [hx, inner_zero_left])
    have hAx : A x = 0 := by simpa [hP] using hx
    have hfix : P x = x := K.starProjection_mem_subspace_eq_self ⟨x, hAx⟩
    exact hfix.symm.trans hP
  apply o2Z
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
private lemma jGF (A : E →L[ℝ] E)
    (K : Submodule ℝ E) (hB : (A + K.starProjection).IsInvertible)
    (hdim : Module.finrank ℝ A.ker = Module.finrank ℝ K) (c : K) :
    A ((A + K.starProjection).inverse c) = 0 := by
  let L : A.ker →ₗ[ℝ] K :=
    K.orthogonalProjectionOnto.toLinearMap.comp A.ker.subtype
  have hL : Function.Injective L := by
    intro x y hxy
    apply Subtype.ext
    apply hB.injective
    change A x + K.starProjection x = A y + K.starProjection y
    rw [show A x = 0 from x.property, show A y = 0 from y.property, zero_add, zero_add]
    exact congrArg Subtype.val hxy
  obtain ⟨z, hz⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL c
  have dCK : (A + K.starProjection) z = c := by
    change A z + K.starProjection z = c
    rw [show A z = 0 from z.property, zero_add]
    exact congrArg Subtype.val hz
  rw [hB.inverse_apply_eq.mpr dCK.symm]
  exact z.property
private lemma vLT
    {A D : ℝ → E →L[ℝ] E} {J : Set ℝ} {t : ℝ}
    (ht : t ∈ J) (hJu : UniqueDiffWithinAt ℝ J t)
    (hA : Qi A (D t) J t)
    (K : Submodule ℝ E)
    (hB : ∀ s ∈ J, (A s + K.starProjection).IsInvertible)
    (hdim : Module.finrank ℝ (A t).ker = Module.finrank ℝ K)
    (aT9 : ∀ v, A t v = 0 → D t v = 0) (c : K) :
    Qi (fun s => (A s + K.starProjection).inverse c) 0 J t := by
  let B := fun s => A s + K.starProjection
  let y := fun s => (B s).inverse c
  have hBd : Qi B (D t) J t := hA.add_const _
  have hyd : DifferentiableWithinAt ℝ y J t :=
    (((hB t ht).contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp_differentiableWithinAt
      t hBd.differentiableWithinAt |>.clm_apply (differentiableWithinAt_const (c : E))
  let dy := derivWithin y J t
  have hyD : Qi y dy J t := hyd.hasDerivWithinAt
  have hprod := hBd.clm_apply hyD
  have hconst : Qi (fun s => B s (y s)) 0 J t :=
    (hasDerivWithinAt_const t J (c : E)).congr_of_mem
      (fun s hs => (hB s hs).self_apply_inverse c) ht
  have aag : A t (y t) = 0 :=
    jGF (A t) K (hB t ht) hdim c
  have hzero : dy = 0 := by
    apply (hB t ht).injective
    have heq := (hprod.derivWithin hJu).symm.trans (hconst.derivWithin hJu)
    simpa only [aT9 (y t) aag, zero_add, map_zero] using heq
  simpa only [hzero] using hyD
theorem vLU
    {A D : ℝ → E →L[ℝ] E} {J : Set ℝ} {k : ℕ}
    (hJ : Convex ℝ J) (hJu : UniqueDiffOn ℝ J)
    (hA : ∀ t ∈ J, Qi A (D t) J t)
    (hsym : ∀ t ∈ J, (A t).toLinearMap.IsSymmetric)
    (hdim : ∀ t ∈ J, Module.finrank ℝ (A t).ker = k)
    (aT9 : ∀ t ∈ J, ∀ v, A t v = 0 → D t v = 0)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    (A s).ker = (A t).ker := by
  have hlocal (t : ℝ) (ht : t ∈ J) :
      ∃ r > 0, ∀ s ∈ Metric.ball t r ∩ J, (A s).ker = (A t).ker := by
    let K := (A t).ker
    let B := fun s => A s + K.starProjection
    have hBt : (B t).IsInvertible := lyc (A t) (hsym t ht)
    have iJ : ∀ᶠ s in 𝓝[J] t, IsUnit (B s) :=
      ((hA t ht).continuousWithinAt.add_const K.starProjection).eventually
        (Units.isOpen.mem_nhds (ContinuousLinearMap.isUnit_iff_bijective.mpr hBt.bijective))
    obtain ⟨r, hr, hrad⟩ := Metric.mem_nhdsWithin_iff.mp iJ
    let V := J ∩ Metric.ball t r
    have hV : Convex ℝ V := hJ.inter (convex_ball t r)
    have hVu : UniqueDiffOn ℝ V := hJu.inter Metric.isOpen_ball
    have htV : t ∈ V := ⟨ht, Metric.mem_ball_self hr⟩
    have hB (q : ℝ) (hq : q ∈ V) : (B q).IsInvertible :=
      o2Z (hrad ⟨hq.2, hq.1⟩)
    have adi (c : K) (q : ℝ) (hq : q ∈ V) :
        (B q).inverse c = (B t).inverse c := by
      have hd (z : ℝ) (hz : z ∈ V) :
          Qi (fun w => (B w).inverse c) 0 V z :=
        vLT hz (hVu z hz)
          ((hA z hz.1).mono inter_subset_left) K hB
          ((hdim z hz.1).trans (hdim t ht).symm) (aT9 z hz.1) c
      have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hd (fun z hz => le_refl ‖(0 : E)‖) hV htV hq
      simpa only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound
    refine ⟨r, hr, ?_⟩
    intro q hq
    have hqV : q ∈ V := ⟨hq.2, hq.1⟩
    have hle : K ≤ (A q).ker := by
      intro c hc
      have hfix : (B t).inverse c = c := hBt.inverse_apply_eq.mpr (by
        change c = A t c + K.starProjection c
        rw [show A t c = 0 from hc, zero_add,
          K.starProjection_mem_subspace_eq_self ⟨c, hc⟩])
      have heq : (B q).inverse c = c := (adi ⟨c, hc⟩ q hqV).trans hfix
      have aag := jGF (A q) K (hB q hqV)
        ((hdim q hq.2).trans (hdim t ht).symm) ⟨c, hc⟩
      rwa [heq] at aag
    exact (Submodule.eq_of_le_of_finrank_eq hle
      ((hdim t ht).trans (hdim q hq.2).symm)).symm
  let K : J → Submodule ℝ E := fun q => (A q).ker
  have hK : IsLocallyConstant K := by
    apply (IsLocallyConstant.iff_eventually_eq K).mpr
    intro p
    obtain ⟨r, hr, hloc⟩ := hlocal p p.property
    have iJ : ∀ᶠ q : J in 𝓝 p, (q : ℝ) ∈ Metric.ball p.val r :=
      (continuous_subtype_val.tendsto p).eventually (Metric.ball_mem_nhds p.val hr)
    filter_upwards [iJ] with q hq
    exact hloc q ⟨hq, q.property⟩
  let : Ja J := isPreconnected_iff_preconnectedSpace.mp hJ.isPreconnected
  exact hK.apply_eq_of_preconnectedSpace ⟨s, hs⟩ ⟨t, ht⟩
end Poincare.bY.Splitting
end
end
section
set_option autoImplicit true
namespace PoincareMT.bY.Splitting.MaximumPrinciple.Barrier
noncomputable def dCN (rho lam H0 : ℝ) : ℝ :=
  min (rho ^ 2 / 2) (min (1 / 4) (lam * rho ^ 2 / (2 * (H0 + 1))))
theorem o29 {rho lam H0 : ℝ}
    (jD : 0 < rho) (aq3 : 0 < lam) (hH0 : 0 ≤ H0) :
    0 < dCN rho lam H0 ∧
      dCN rho lam H0 ≤ rho ^ 2 / 2 ∧
      dCN rho lam H0 ≤ 1 / 4 ∧
      2 * H0 * dCN rho lam H0 ^ 2 ≤ lam * rho ^ 2 := by
  let d := dCN rho lam H0
  have hd : 0 < d := by dsimp [d, dCN]; positivity
  have hdr : d ≤ rho ^ 2 / 2 := min_le_left _ _
  have hdq : d ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hdf : d ≤ lam * rho ^ 2 / (2 * (H0 + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hden : 0 < 2 * (H0 + 1) := by positivity
  have hmul := (le_div_iff₀ hden).mp hdf
  have hd2 : d ^ 2 ≤ d := by nlinarith
  have ae3W := mul_le_mul_of_nonneg_left hd2 hH0
  exact ⟨hd, hdr, hdq, by dsimp [d] at *; nlinarith⟩
noncomputable def dCM (rho lam Lam H0 : ℝ) : ℝ :=
  8 * Lam * rho ^ 2 / dCN rho lam H0 ^ 3 +
    2 * H0 / dCN rho lam H0 ^ 2
theorem vMD {rho lam Lam H0 : ℝ}
    (jD : 0 < rho) (aq3 : 0 < lam) (cPU : lam ≤ Lam) (hH0 : 0 ≤ H0) :
    0 ≤ dCM rho lam Lam H0 := by
  have hd := (o29 jD aq3 hH0).1
  have vME : 0 < Lam := lt_of_lt_of_le aq3 cPU
  unfold dCM
  positivity
private theorem vMF {rho lam H0 d s Q H : ℝ}
    (aq3 : 0 < lam) (hH0 : 0 ≤ H0) (hs : 0 < s) (hsd : s ≤ d)
    (hdr : d ≤ rho ^ 2 / 2) (hdq : d ≤ 1 / 4)
    (hdH : 2 * H0 * d ^ 2 ≤ lam * rho ^ 2)
    (hQ : lam * (rho ^ 2 - s) ≤ Q) (hH : H ≤ H0) :
    0 ≤ 4 * Q / s ^ 4 - 8 * Q / s ^ 3 - 2 * H / s ^ 2 := by
  have hr : rho ^ 2 / 2 ≤ rho ^ 2 - s := by linarith
  have hlr := mul_le_mul_of_nonneg_left hr aq3.le
  have hQ0 : 0 ≤ Q := by nlinarith [sq_nonneg rho]
  have hQs : 8 * Q * s ≤ 2 * Q := by nlinarith
  have hs2 : s ^ 2 ≤ d ^ 2 := by nlinarith
  have hH2 := mul_le_mul_of_nonneg_left hs2 hH0
  have hHs := mul_le_mul_of_nonneg_right hH (sq_nonneg s)
  have hnum : 0 ≤ 4 * Q - 8 * Q * s - 2 * H * s ^ 2 := by nlinarith
  have hid : 4 * Q / s ^ 4 - 8 * Q / s ^ 3 - 2 * H / s ^ 2 =
      (4 * Q - 8 * Q * s - 2 * H * s ^ 2) / s ^ 4 := by
    field_simp
  rw [hid]
  exact div_nonneg hnum (pow_nonneg hs.le _)
theorem vMG {rho lam Lam H0 s Q H : ℝ}
    (jD : 0 < rho) (aq3 : 0 < lam) (cPU : lam ≤ Lam) (hH0 : 0 ≤ H0)
    (hs : 0 < s) (ij3 : s ≤ rho ^ 2)
    (dCO : lam * (rho ^ 2 - s) ≤ Q)
    (gAP : Q ≤ Lam * (rho ^ 2 - s)) (hH : H ≤ H0) :
    0 ≤ dCM rho lam Lam H0 + 4 * Q / s ^ 4 -
      8 * Q / s ^ 3 - 2 * H / s ^ 2 := by
  obtain ⟨hd, hdr, hdq, hdH⟩ := o29 jD aq3 hH0
  have hC := vMD jD aq3 cPU hH0
  by_cases hsd : s ≤ dCN rho lam H0
  · have hn := vMF aq3 hH0 hs hsd hdr hdq hdH dCO hH
    linarith
  · have hds := le_of_lt (lt_of_not_ge hsd)
    have vME : 0 ≤ Lam := (lt_of_lt_of_le aq3 cPU).le
    have hQ0 : 0 ≤ Q := (mul_nonneg aq3.le (sub_nonneg.mpr ij3)).trans dCO
    have hQr : Q ≤ Lam * rho ^ 2 := by nlinarith
    have vMH : dCN rho lam H0 ^ 3 ≤ s ^ 3 :=
      pow_le_pow_left₀ hd.le hds 3
    have hpow2 : dCN rho lam H0 ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ hd.le hds 2
    have ae3X : 8 * Q / s ^ 3 ≤
        8 * Lam * rho ^ 2 / dCN rho lam H0 ^ 3 := by
      calc
        8 * Q / s ^ 3 ≤ (8 * Lam * rho ^ 2) / s ^ 3 :=
          div_le_div_of_nonneg_right (by nlinarith) (pow_nonneg hs.le _)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) vMH
    have ae3Y : 2 * H / s ^ 2 ≤ 2 * H0 / dCN rho lam H0 ^ 2 := by
      calc
        2 * H / s ^ 2 ≤ 2 * H0 / s ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow2
    have hpos : 0 ≤ 4 * Q / s ^ 4 := by positivity
    unfold dCM
    linarith
theorem vMI {rho lam Lam H0 s r2 Q H : ℝ}
    (jD : 0 < rho) (aq3 : 0 < lam) (cPU : lam ≤ Lam) (hH0 : 0 ≤ H0)
    (hs : 0 < s) (ij3 : s ≤ rho ^ 2) (hr2 : r2 = rho ^ 2 - s)
    (dCO : lam * r2 ≤ Q) (gAP : Q ≤ Lam * r2) (hH : H ≤ H0) :
    0 ≤ dCM rho lam Lam H0 + 4 * Q / s ^ 4 -
      8 * Q / s ^ 3 - 2 * H / s ^ 2 := by
  subst r2
  exact vMG jD aq3 cPU hH0 hs ij3 dCO gAP hH
end PoincareMT.bY.Splitting.MaximumPrinciple.Barrier
end
section
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace PoincareMT.bY.Splitting.MaximumPrinciple.Barrier
def doJ (s : ℝ) : ℝ := s⁻¹ ^ 2 * expNegInvGlue s
def euu (s : ℝ) : ℝ :=
  (s⁻¹ ^ 4 - 2 * s⁻¹ ^ 3) * expNegInvGlue s
theorem o3a (s : ℝ) :
    Qe expNegInvGlue (doJ s) s := by
  simpa [doJ] using
    expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) s
theorem vMJ (s : ℝ) :
    Qe doJ (euu s) s := by
  have h : Qe doJ
      (s⁻¹ ^ 2 * (s⁻¹ ^ 2 - 2 * s⁻¹) * expNegInvGlue s) s := by
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul
      (Polynomial.X ^ 2 : Polynomial ℝ) s
    simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X_pow, Polynomial.eval_C, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    rw [Polynomial.eval_X] at h
    exact h
  apply h.congr_deriv
  unfold euu
  ring
theorem vMd (s : ℝ) : expNegInvGlue s ≤ 1 := by
  by_cases hs : s ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hs]
    exact zero_le_one
  · simp only [expNegInvGlue, if_neg hs]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge hs)))
variable {E : Type*} [Qa E]
def bAH (rho : ℝ) (c x : E) : ℝ := rho ^ 2 - ‖x - c‖ ^ 2
def cgO (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ) (x : E) : ℝ :=
  Real.exp (-C * (t - a)) * expNegInvGlue (bAH rho (gamma t) x)
theorem o23 {rho : ℝ} (C a : ℝ) (gamma : ℝ → E)
    (t : ℝ) {x : E} (hr : 0 ≤ rho) (hx : rho ≤ ‖x - gamma t‖) :
    cgO rho C a gamma t x = 0 := by
  have hq : bAH rho (gamma t) x ≤ 0 := by
    unfold bAH
    nlinarith [norm_nonneg (x - gamma t)]
  simp [cgO, expNegInvGlue.zero_of_nonpos hq]
theorem vMK (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ) :
    cgO rho C a gamma t (gamma t) =
      Real.exp (-C * (t - a)) * expNegInvGlue (rho ^ 2) := by
  simp [cgO, bAH]
theorem vMe {rho : ℝ} (C a : ℝ) (gamma : ℝ → E)
    (t : ℝ) (hr : 0 < rho) : 0 < cgO rho C a gamma t (gamma t) := by
  rw [vMK]
  exact mul_pos (Real.exp_pos _) (expNegInvGlue.pos_of_pos (sq_pos_of_pos hr))
variable [Qj ℝ E]
theorem jGI (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ) :
    Qn ℝ ∞ (cgO rho C a gamma t) := by
  unfold cgO bAH
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))))
theorem vMa (rho C a : ℝ) {gamma : ℝ → E}
    (hg : Qn ℝ ∞ gamma) :
    Qn ℝ ∞ (fun z : ℝ × E => cgO rho C a gamma z.1 z.2) := by
  unfold cgO bAH
  exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub (hg.comp contDiff_fst)))))
end PoincareMT.bY.Splitting.MaximumPrinciple.Barrier
end
end
section
set_option autoImplicit true
noncomputable section
open Set Metric Filter Topology
namespace PoincareMT.bY.Splitting.MaximumPrinciple.gAO
variable {E H M : Type*} [Qa E] [Qb ℝ E]
  [Qc H] {I : Qz ℝ E H}
  [Qc M] [Qw H M]
structure d9r (I : Qz ℝ E H) (U : Set M) where
  center : M
  radius : ℝ
  radius_pos : 0 < radius
  jGK : closedBall (extChartAt I center center) radius ⊆
    (extChartAt I center).target
  vMZ : (extChartAt I center).symm ''
    closedBall (extChartAt I center center) radius ⊆ U
namespace d9r
variable {U : Set M} (B : d9r I U)
def domain : Set M := (extChartAt I B.center).symm ''
  closedBall (extChartAt I B.center B.center) B.radius
def core : Set M := (extChartAt I B.center).source ∩
  extChartAt I B.center ⁻¹' ball (extChartAt I B.center B.center) B.radius
theorem vMt [FiniteDimensional ℝ E] : Qm B.domain :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm B.center).mono B.jGK)
theorem aIH : B.domain ⊆ U := B.vMZ
theorem vMu : B.domain ⊆ (chartAt H B.center).source := by
  rintro x ⟨y, hy, rfl⟩
  simpa only [extChartAt_source] using
    (extChartAt I B.center).map_target (B.jGK hy)
theorem d9s : IsOpen B.core :=
  isOpen_extChartAt_preimage' B.center isOpen_ball
theorem vM0 : B.center ∈ B.core :=
  ⟨mem_extChartAt_source B.center, mem_ball_self B.radius_pos⟩
theorem lyl : B.core ⊆ interior B.domain := by
  apply interior_maximal _ B.d9s
  intro x hx
  exact ⟨extChartAt I B.center x, ball_subset_closedBall hx.2,
    (extChartAt I B.center).left_inv hx.1⟩
theorem vMY {y : E}
    (hy : y ∈ ball (extChartAt I B.center B.center) B.radius) :
    (extChartAt I B.center).symm y ∈ B.core := by
  have ht := B.jGK (ball_subset_closedBall hy)
  exact ⟨(extChartAt I B.center).map_target ht,
    by simpa only [mem_preimage, (extChartAt I B.center).right_inv ht] using hy⟩
end d9r
theorem vM1 [I.Boundaryless] {U : Set M} (hU : IsOpen U)
    {p : M} (hp : p ∈ U) :
    ∃ B : d9r I U, B.center = p := by
  have ht := (extChartAt I p).map_source (mem_extChartAt_source p)
  have hc : Qu (extChartAt I p).symm (extChartAt I p p) :=
    ((continuousOn_extChartAt_symm p) _ ht).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds ht)
  have hU' : (extChartAt I p).symm ⁻¹' U ∈ 𝓝 (extChartAt I p p) :=
    hc.preimage_mem_nhds (hU.mem_nhds (by
      simpa only [(extChartAt I p).left_inv (mem_extChartAt_source p)] using hp))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((isOpen_extChartAt_target p).mem_nhds ht) hU')
  have hclosed := (closedBall_subset_ball (half_lt_self hr)).trans hball
  exact ⟨⟨p, r / 2, half_pos hr, fun _ hy => (hclosed hy).1,
    by rintro _ ⟨y, hy, rfl⟩; exact (hclosed hy).2⟩, rfl⟩
include I in
theorem jdX : Jk M := by
  let : Jk (range I) := I.convex_range.locallyPathConnectedSpace
  let : Jk H :=
    I.isClosedEmbedding.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H M
include I in
theorem vM2 {U : Set M} (hU : IsOpen U) (hconn : IsConnected U)
    {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ γ : Path p q, Qm (range γ) ∧ range γ ⊆ U := by
  let : Jk M := jdX (I := I)
  have hj := (hU.isConnected_iff_isPathConnected.mp hconn).joinedIn p hp q hq
  exact ⟨hj.somePath, isCompact_range hj.somePath.continuous,
    by rintro _ ⟨t, rfl⟩; exact hj.somePath_mem t⟩
structure Subdivision {U : Set M} {p q : M} (γ : Path p q) where
  count : ℕ
  count_pos : 0 < count
  cut : ℕ → unitInterval
  vMq : cut 0 = 0
  aId : cut count = 1
  o3b : Monotone cut
  ball : Fin count → d9r I U
  subordinate : ∀ i : Fin count, ∀ t ∈ Icc (cut i) (cut (i + 1)),
    γ t ∈ (ball i).core
theorem vM3 [I.Boundaryless] {U : Set M} (hU : IsOpen U) {p q : M}
    (γ : Path p q) (hγ : range γ ⊆ U) : Nonempty (Subdivision (I := I) (U := U) γ) := by
  classical
  have hc : ∀ t : unitInterval, ∃ B : d9r I U, γ t ∈ B.core := by
    intro t
    obtain ⟨B, hB⟩ := vM1 (I := I) hU (hγ (mem_range_self t))
    exact ⟨B, hB ▸ B.vM0⟩
  obtain ⟨cut, hzero, hmono, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun B : d9r I U => B.d9s.preimage γ.continuous)
      (show univ ⊆ ⋃ B : d9r I U, γ ⁻¹' B.core from
        fun t _ => by obtain ⟨B, hB⟩ := hc t; exact mem_iUnion.mpr ⟨B, hB⟩)
  choose B hB using hsub
  exact ⟨⟨n + 1, Nat.succ_pos n, cut, hzero, hn _ (Nat.le_succ n), hmono,
    fun i => B i, fun i => hB i⟩⟩
theorem vMp [I.Boundaryless] {U : Set M} (hU : IsOpen U)
    (hconn : IsConnected U) {p q : M} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ γ : Path p q, Qm (range γ) ∧ range γ ⊆ U ∧
      Nonempty (Subdivision (I := I) (U := U) γ) := by
  obtain ⟨γ, hcompact, hγ⟩ := vM2 (I := I) hU hconn hp hq
  exact ⟨γ, hcompact, hγ, vM3 hU γ hγ⟩
end PoincareMT.bY.Splitting.MaximumPrinciple.gAO
end
end
section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace Poincare.bY.Splitting
variable {E : Type*} [Qa E] [Qj ℝ E]
  [FiniteDimensional ℝ E]
def dSl {k : ℕ} (A : E →L[ℝ] E) (v : Fin k → E) : ℝ :=
  ∑ i, inner ℝ (A (v i)) (v i)
def doI (k : ℕ) (A : E →L[ℝ] E) : ℝ :=
  sInf (dSl A '' {v : Fin k → E | Jl ℝ v})
theorem lx9 (k : ℕ) :
    Qm {v : Fin k → E | Jl ℝ v} := by
  have hclosed : IsClosed {v : Fin k → E | Jl ℝ v} := by
    simp_rw [orthonormal_iff_ite, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  apply (isCompact_univ_pi fun _ : Fin k => isCompact_closedBall (0 : E) 1).of_isClosed_subset
    hclosed
  intro v hv i _
  simp [Metric.mem_closedBall, dist_zero_right, hv.norm_eq_one i]
theorem lya {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    ∃ v : Fin k → E, Jl ℝ v := by
  exact ⟨(stdOrthonormalBasis ℝ E) ∘ Fin.castLE hk,
    (stdOrthonormalBasis ℝ E).orthonormal.comp _ (Fin.castLE_injective hk)⟩
omit [FiniteDimensional ℝ E] in
theorem lyb {k : ℕ} (A : E →L[ℝ] E) :
    Qs (dSl (k := k) A) := by
  unfold dSl
  exact continuous_finsetSum _ fun i _ =>
    (A.continuous.comp (continuous_apply i)).inner (continuous_apply i)
theorem ij0 {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    (A : E →L[ℝ] E) :
    ∃ v : Fin k → E, Jl ℝ v ∧
      dSl A v = doI k A := by
  obtain ⟨v, hv, hmin⟩ := (lx9 (E := E) k).exists_isMinOn
    (lya hk) (lyb A).continuousOn
  refine ⟨v, hv, ?_⟩
  apply le_antisymm
  · exact le_csInf ⟨_, mem_image_of_mem _ hv⟩ (by
      rintro _ ⟨w, hw, rfl⟩
      exact hmin hw)
  · exact csInf_le
      ((lx9 (E := E) k).image (lyb A)).bddBelow
      (mem_image_of_mem _ hv)
theorem jGE {k : ℕ} (A : E →L[ℝ] E)
    {v : Fin k → E} (hv : Jl ℝ v) :
    doI k A ≤ dSl A v := by
  exact csInf_le
    ((lx9 (E := E) k).image (lyb A)).bddBelow
    (mem_image_of_mem _ hv)
omit [FiniteDimensional ℝ E] in
theorem o2N {k : ℕ} (A B : E →L[ℝ] E)
    {v : Fin k → E} (hv : Jl ℝ v) :
    |dSl A v - dSl B v| ≤ k * ‖A - B‖ := by
  have hterm (i : Fin k) : |inner ℝ ((A - B) (v i)) (v i)| ≤ ‖A - B‖ := by
    calc
      _ ≤ ‖(A - B) (v i)‖ * ‖v i‖ := abs_real_inner_le_norm _ _
      _ = ‖(A - B) (v i)‖ := by rw [hv.norm_eq_one, mul_one]
      _ ≤ ‖A - B‖ := by simpa [hv.norm_eq_one] using (A - B).le_opNorm (v i)
  calc
    _ = |∑ i, inner ℝ ((A - B) (v i)) (v i)| := by
      simp only [dSl, sub_apply, inner_sub_left,
        Finset.sum_sub_distrib]
    _ ≤ ∑ i, |inner ℝ ((A - B) (v i)) (v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, ‖A - B‖ := Finset.sum_le_sum fun i _ => hterm i
    _ = k * ‖A - B‖ := by simp
theorem vLA {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    (A B : E →L[ℝ] E) :
    |doI k A - doI k B| ≤ k * ‖A - B‖ := by
  obtain ⟨v, hv, b0I⟩ := ij0 hk A
  obtain ⟨w, hw, dRv⟩ := ij0 hk B
  have hAw := jGE A hw
  have hBv := jGE B hv
  have ckJ := o2N A B hv
  have a8M := o2N A B hw
  rw [b0I] at ckJ
  rw [dRv] at a8M
  rw [abs_le] at ckJ a8M ⊢
  constructor <;> linarith
theorem vLB {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    LipschitzWith k (doI (E := E) k) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_natCast] using
    vLA hk A B
theorem vLC {k : ℕ} (hk : k ≤ Module.finrank ℝ E) :
    Qs (doI (E := E) k) :=
  (vLB hk).continuous
omit [FiniteDimensional ℝ E] in
theorem vLD {A : E →L[ℝ] E} (hA : A.IsPositive)
    (x : E) : inner ℝ (A x) x = 0 ↔ A x = 0 := by
  constructor
  · intro hx
    have am5 (t : ℝ) :
        0 ≤ inner ℝ (A (A x)) (A x) * (t * t) +
          (2 * inner ℝ (A x) (A x)) * t + 0 := by
      have hpos := hA.inner_nonneg_left (t • A x + x)
      simp only [map_add, map_smul, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hx,
        hA.inner_left_eq_inner_right (A x) x] at hpos
      nlinarith
    have hd := discrim_le_zero am5
    simp only [discrim, mul_zero, sub_zero] at hd
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    nlinarith [sq_nonneg (inner ℝ (A x) (A x))]
  · intro hx
    simp [hx]
theorem o2I {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {A : E →L[ℝ] E} (hA : A.IsPositive) : 0 ≤ doI k A := by
  obtain ⟨v, _, hmin⟩ := ij0 hk A
  rw [← hmin]
  exact Finset.sum_nonneg fun i _ => hA.inner_nonneg_left (v i)
theorem vLE {k : ℕ}
    (hk : k ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (hA : A.IsPositive) :
    doI k A = 0 ↔
      ∃ v : Fin k → E, Jl ℝ v ∧ ∀ i, A (v i) = 0 := by
  constructor
  · intro hzero
    obtain ⟨v, hv, hmin⟩ := ij0 hk A
    refine ⟨v, hv, fun i => (vLD hA (v i)).mp ?_⟩
    have hsum : ∑ j, inner ℝ (A (v j)) (v j) = 0 := hmin.trans hzero
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hA.inner_nonneg_left (v j))).mp hsum i (Finset.mem_univ i)
  · rintro ⟨v, hv, hker⟩
    apply le_antisymm _ (o2I hk hA)
    have hframe : dSl A v = 0 := by simp [dSl, hker]
    simpa only [hframe] using jGE A hv
theorem vLm {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {A : E →L[ℝ] E} (hA : A.IsPositive) :
    doI k A = 0 ↔ k ≤ Module.finrank ℝ A.ker := by
  rw [vLE hk hA]
  constructor
  · rintro ⟨v, hv, hker⟩
    let w : Fin k → A.ker := fun i => ⟨v i, hker i⟩
    have hw : Jl ℝ w :=
      A.ker.subtypeₗᵢ.orthonormal_comp_iff.mp hv
    simpa using hw.linearIndependent.fintype_card_le_finrank
  · intro hdim
    obtain ⟨w, hw⟩ := lya hdim
    exact ⟨fun i => (w i : E), A.ker.subtypeₗᵢ.orthonormal_comp_iff.mpr hw,
      fun i => (w i).property⟩
end Poincare.bY.Splitting
end
end
section
open Set
open scoped Manifold ContDiff
namespace Manifold
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E G F : Type*}
  [Qa E] [Qb 𝕜 E]
  [Qa G] [Qb 𝕜 G]
  [Qa F] [Qb 𝕜 F]
  {M N P : Type*} [Qc M] [Qw E M]
  [Qc N] [Qw G N]
  [Qc P] [Qw G P]
  {n : ℕ∞ω} [IsManifold 𝓘(𝕜, G) n P]
  {f : M → N} {p : N → P}
theorem IsImmersionOfComplement.gJz
    (hf : IsImmersionOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, G) n f)
    (hp : ∀ x, IsLocalDiffeomorphAt 𝓘(𝕜, G) 𝓘(𝕜, G) n p (f x)) :
    IsImmersionOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, G) n (p ∘ f) := by
  intro x
  let h := hf x
  obtain ⟨φ, hx, heq⟩ := hp x
  let s := f ⁻¹' φ.source
  have hs : IsOpen s := φ.open_source.preimage hf.contMDiff.continuous
  let d := h.domChart.restr s
  let b := φ.symm.toOpenPartialHomeomorph.trans h.codChart
  have a8z : d.source = h.domChart.source ∩ s :=
    h.domChart.restr_source' s hs
  have hb : b ∈ IsManifold.maximalAtlas 𝓘(𝕜, G) n P := by
    apply b.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        (φ.symm.contMDiffOn.mono inter_subset_left) inter_subset_right
    · exact φ.contMDiffOn.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono
          inter_subset_left) inter_subset_right
  have hsource (y : M) (hy : y ∈ d.source) : p (f y) ∈ b.source := by
    rw [a8z] at hy
    have hfy : f y ∈ φ.source := hy.2
    change p (f y) ∈ φ.target ∧ φ.symm (p (f y)) ∈ h.codChart.source
    rw [heq hfy]
    change φ (f y) ∈ φ.target ∧ φ.toPartialEquiv.symm (φ.toPartialEquiv (f y)) ∈ _
    rw [φ.toPartialEquiv.left_inv hfy]
    exact ⟨φ.map_source hfy, h.source_subset_preimage_source hy.1⟩
  have hdx : x ∈ d.source := by rw [a8z]; exact ⟨h.mem_domChart_source, hx⟩
  apply IsImmersionAtOfComplement.mk_of_charts h.equiv d b hdx
    (hsource x hdx) (restr_mem_maximalAtlas _ h.domChart_mem_maximalAtlas hs) hb hsource
  intro v hv
  have hv' : v ∈ d.target := by simpa using hv
  have hdv := d.map_target hv'
  rw [a8z] at hdv
  have hfv : f (d.symm v) ∈ φ.source := hdv.2
  change h.codChart (φ.symm (p (f (d.symm v)))) = h.equiv (v, 0)
  rw [heq hfv]
  change h.codChart (φ.toPartialEquiv.symm (φ.toPartialEquiv (f (d.symm v)))) = _
  rw [φ.toPartialEquiv.left_inv hfv]
  apply h.writtenInCharts
  simpa using hv'.1
theorem IsImmersion.gJz
    (hf : IsImmersion 𝓘(𝕜, E) 𝓘(𝕜, G) n f)
    (hp : ∀ x, IsLocalDiffeomorphAt 𝓘(𝕜, G) 𝓘(𝕜, G) n p (f x)) :
    IsImmersion 𝓘(𝕜, E) 𝓘(𝕜, G) n (p ∘ f) :=
  (hf.isImmersionOfComplement_complement.gJz hp).isImmersion
theorem IsSmoothEmbedding.gJz [CompactSpace M] [T2Space P]
    (hf : IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n f)
    (hp : ∀ x, IsLocalDiffeomorphAt 𝓘(𝕜, G) 𝓘(𝕜, G) n p (f x))
    (hinj : Function.Injective (p ∘ f)) :
    IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n (p ∘ f) := by
  have hi := hf.isImmersion.gJz hp
  exact ⟨hi, (hi.contMDiff.continuous.isClosedEmbedding hinj).isEmbedding⟩
end Manifold
end
section
namespace PoincareMT.je
theorem xCf {gamma epsilon bound : ℝ}
    (kN : 0 ≤ gamma) (jg : 6 * gamma ≤ epsilon) (hbound : bound < gamma ^ 2) :
    36 * bound < epsilon ^ 2 := by
  have hepsilon : 0 ≤ epsilon := (by positivity : (0 : ℝ) ≤ 6 * gamma).trans jg
  have hsq := (sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 6 * gamma) hepsilon).mpr jg
  nlinarith
end PoincareMT.je
end
section
namespace PoincareMT.Proofs.je
theorem pH7
    {epsilon D aNg Q h a dqD fXC fXD : ℝ}
    (he : 0 < epsilon)
    (hD : 0 < D) (aZD : 0 < aNg) (hQ : 0 < Q) (hh : 0 < h) (ha : 0 < a)
    (hnormal : Q * a ^ 2 = 1) (jg : Q * h ^ 2 ≤ 8 * D)
    (dTL : epsilon * Real.sqrt D * aNg ≤ 1)
    (pH8 : 0 ≤ dqD) (_hmodelNonneg : 0 ≤ fXC)
    (ahL : dqD ≤ aNg * h + (5 / 2 : ℝ) * epsilon⁻¹ * a)
    (oq : fXC ≤ (101 / 100 : ℝ) * h⁻¹ * dqD)
    (hscalar : fXD ≤ (101 / 100 : ℝ) * Q * h ^ 2) :
    fXC * Real.sqrt fXD < (57 / 10 : ℝ) * epsilon⁻¹ := by
  have hQa : Real.sqrt Q * a = 1 := by
    have hsq : (Real.sqrt Q * a) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hQ.le]
      exact hnormal
    nlinarith only [hsq, mul_pos (Real.sqrt_pos.mpr hQ) ha]
  have hQh : Real.sqrt Q * h ≤ 3 * Real.sqrt D := by
    have hsq : (Real.sqrt Q * h) ^ 2 ≤ 8 * D := by
      rw [mul_pow, Real.sq_sqrt hQ.le]
      exact jg
    nlinarith only [hsq, Real.sq_sqrt hD.le, Real.sqrt_nonneg D,
      mul_pos (Real.sqrt_pos.mpr hQ) hh]
  have hR : Real.sqrt fXD ≤ (101 / 100 : ℝ) * Real.sqrt Q * h := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have mo : 0 ≤ Q * h ^ 2 := mul_nonneg hQ.le (sq_nonneg h)
    have hsq : ((101 / 100 : ℝ) * Real.sqrt Q * h) ^ 2 =
        (101 / 100 : ℝ) ^ 2 * Q * h ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ.le]
    rw [hsq]
    nlinarith only [hscalar, mo]
  have hcap : Real.sqrt D * aNg ≤ epsilon⁻¹ := by
    have h := (le_inv_mul_iff₀ he).mpr
      (show epsilon * (Real.sqrt D * aNg) ≤ 1 by nlinarith only [dTL])
    simpa only [mul_one] using h
  have byT := mul_le_mul_of_nonneg_right hQh aZD.le
  have lXY : Real.sqrt Q * aNg * h ≤ 3 * epsilon⁻¹ := by
    nlinarith only [byT, hcap]
  have pH9 := mul_le_mul_of_nonneg_left ahL (Real.sqrt_nonneg Q)
  have xw3 : Real.sqrt Q * dqD ≤ (11 / 2 : ℝ) * epsilon⁻¹ := by
    have hcancel : Real.sqrt Q * (aNg * h + (5 / 2 : ℝ) * epsilon⁻¹ * a) =
        Real.sqrt Q * aNg * h + (5 / 2 : ℝ) * epsilon⁻¹ := by
      calc
        _ = Real.sqrt Q * aNg * h +
            (5 / 2 : ℝ) * epsilon⁻¹ * (Real.sqrt Q * a) := by ring
        _ = _ := by rw [hQa, mul_one]
    rw [hcancel] at pH9
    linarith only [pH9, lXY]
  have ad7 := mul_le_mul oq hR (Real.sqrt_nonneg fXD)
    (by positivity : 0 ≤ (101 / 100 : ℝ) * h⁻¹ * dqD)
  have hcancel : ((101 / 100 : ℝ) * h⁻¹ * dqD) *
      ((101 / 100 : ℝ) * Real.sqrt Q * h) =
        (101 / 100 : ℝ) ^ 2 * (Real.sqrt Q * dqD) := by
    field_simp
  rw [hcancel] at ad7
  have h := mul_le_mul_of_nonneg_left xw3
    (by norm_num : 0 ≤ (101 / 100 : ℝ) ^ 2)
  nlinarith only [ad7, h, inv_pos.mpr he]
theorem xw4
    {epsilon beta D aNg Q h a dqD fXC fXD : ℝ}
    (he : 0 < epsilon) (aam : 0 < beta) (fXo : beta < 1 / 2)
    (hD : 0 < D) (aZD : 0 < aNg) (hQ : 0 < Q) (hh : 0 < h) (ha : 0 < a)
    (hnormal : Q * a ^ 2 = 1) (jg : Q * h ^ 2 ≤ 8 * D)
    (dTL : epsilon * Real.sqrt D * aNg ≤ 1)
    (pH8 : 0 ≤ dqD) (_hmodelNonneg : 0 ≤ fXC)
    (ahL : dqD ≤ aNg * h + (5 / 2 : ℝ) * epsilon⁻¹ * a)
    (oq : fXC ≤ (101 / 100 : ℝ) * h⁻¹ * dqD)
    (hscalar : fXD ≤ (101 / 100 : ℝ) * Q * h ^ 2) :
    fXC * Real.sqrt fXD < (19 / 20 : ℝ) * (beta * epsilon / 3)⁻¹ := by
  have hdist := pH7 he hD aZD hQ hh ha hnormal jg
    dTL pH8 _hmodelNonneg ahL oq hscalar
  have lXe : 2 < beta⁻¹ := by
    have h := mul_lt_mul_of_pos_right
      (show 2 * beta < 1 by linarith only [fXo]) (inv_pos.mpr aam)
    simpa only [mul_assoc, mul_inv_cancel₀ aam.ne', mul_one, one_mul] using h
  have aby : (57 / 10 : ℝ) * epsilon⁻¹ <
      (19 / 20 : ℝ) * (beta * epsilon / 3)⁻¹ := by
    have h := mul_lt_mul_of_pos_right lXe (inv_pos.mpr he)
    have hid : (beta * epsilon / 3)⁻¹ = 3 * beta⁻¹ * epsilon⁻¹ := by
      field_simp
    rw [hid]
    nlinarith only [h]
  exact hdist.trans aby
end PoincareMT.Proofs.je
end
section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT.je
theorem pNz {c sigma : ℝ} (hc : 0 < c) (oO : 0 < sigma) :
    0 < sigma * Real.exp (-5 / c) ∧ sigma * Real.exp (-5 / c) < sigma := by
  refine ⟨mul_pos oO (Real.exp_pos _), ?_⟩
  apply mul_lt_of_lt_one_right oO
  apply Real.exp_lt_one_iff.mpr
  exact div_neg_of_neg_of_pos (by norm_num) hc
theorem xMD
    {d c sigma a eta : ℝ} (hc : 0 < c) (oO : 0 < sigma)
    (gIs : sigma ≤ d / 2) (ha : a = sigma * Real.exp (-5 / c))
    (jh : eta < a) (f r : ℝ → ℝ)
    (hfi : Qg f volume eta d)
    (hf : ∀ v ∈ Icc eta d, 0 ≤ f v)
    (hscalar : ∀ v ∈ Icc a sigma, Real.sqrt (d / 2) * r v ≤ f v)
    (j4 : (∫ v in eta..d, f v) ≤ 3 * Real.sqrt d) :
    ∃ v ∈ Icc a sigma, v * r v ≤ c := by
  have fYx := pNz hc oO
  rw [← ha] at fYx
  have dBJ : 0 < a := fYx.1
  have gIy : a ≤ sigma := fYx.2.le
  have hd : 0 < d := by linarith
  have l1S : sigma ≤ d := by linarith
  have cQ : Icc a sigma ⊆ Icc eta d := Icc_subset_Icc jh.le l1S
  have xMI : Qg f volume a sigma := hfi.mono_set (by
    rw [uIcc_of_le gIy, uIcc_of_le (jh.le.trans (gIy.trans l1S))]
    exact cQ)
  have hInv : Qg (fun v : ℝ => v⁻¹) volume a sigma :=
    (continuousOn_id.inv₀ (fun v hv => (dBJ.trans_le hv.1).ne')).intervalIntegrable_of_Icc
      gIy
  by_contra hnone
  push Not at hnone
  have acM := intervalIntegral.integral_mono_on gIy
    (hInv.const_mul (Real.sqrt (d / 2) * c)) xMI (fun v hv => by
      have xMJ : 0 < v := dBJ.trans_le hv.1
      have hcv : c * v⁻¹ ≤ r v := by
        rw [← div_eq_mul_inv]
        apply (div_le_iff₀ xMJ).2
        nlinarith [hnone v hv]
      exact (show Real.sqrt (d / 2) * c * v⁻¹ ≤ Real.sqrt (d / 2) * r v by
        nlinarith [mul_le_mul_of_nonneg_left hcv (Real.sqrt_nonneg (d / 2))]).trans
          (hscalar v hv))
  have hlog : Real.log (sigma / a) = 5 / c := by
    rw [Real.log_div oO.ne' dBJ.ne', ha,
      Real.log_mul oO.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos dBJ oO, hlog] at acM
  have hcancel : Real.sqrt (d / 2) * c * (5 / c) = 5 * Real.sqrt (d / 2) := by
    field_simp
  rw [hcancel] at acM
  have hmono := intervalIntegral.integral_mono_interval jh.le gIy l1S
    ((ae_restrict_mem measurableSet_Ioc).mono (fun v hv => hf v ⟨hv.1.le, hv.2⟩)) hfi
  have abo : 3 * Real.sqrt d < 5 * Real.sqrt (d / 2) := by
    by_contra h
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 5 * Real.sqrt (d / 2))
      (by positivity : 0 ≤ 3 * Real.sqrt d)).2 (le_of_not_gt h)
    nlinarith [Real.sq_sqrt hd.le, Real.sq_sqrt (half_pos hd).le]
  exact (not_lt_of_ge (acM.trans (hmono.trans j4))) abo
end PoincareMT.je
end
section
open Set
open scoped Topology
namespace PoincareMT.je
theorem xMF {u : ℝ → ℝ} {s t L : ℝ}
    (hst : s ≤ t) (hu : Qd u (Icc s t))
    (hs : L < u s) (ht : u t ≤ L) :
    ∃ r ∈ Ioc s t, u r = L ∧ ∀ w ∈ Ico s r, L < u w := by
  have hclosed : IsClosed (Icc s t ∩ u ⁻¹' Iic L) :=
    hu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨r, hr, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
      ⟨t, ⟨⟨hst, le_rfl⟩, ht⟩⟩
  have hsr : s < r := by
    apply lt_of_le_of_ne hr.1.1
    intro heq
    have h := hr.2
    rw [← heq] at h
    exact not_le_of_gt hs h
  have hvalue : u r = L := by
    obtain ⟨w, hw, huw⟩ := intermediate_value_Icc' hsr.le
      (hu.mono (Icc_subset_Icc le_rfl hr.1.2)) ⟨hr.2, hs.le⟩
    have hrw : r ≤ w := hmin ⟨⟨hw.1, hw.2.trans hr.1.2⟩, huw.le⟩
    simpa only [le_antisymm hw.2 hrw] using huw
  refine ⟨r, ⟨hsr, hr.1.2⟩, hvalue, ?_⟩
  intro w hw
  apply lt_of_not_ge
  intro hwL
  exact not_le_of_gt hw.2 (hmin ⟨⟨hw.1, hw.2.le.trans hr.1.2⟩, hwL⟩)
theorem lYR
    {u : ℝ → ℝ} {a b A L : ℝ} (_hab : a ≤ b) (hA : 0 ≤ A) (hL : 0 < L)
    (hu : Qd u (Icc a b)) (yP : u b ≤ L)
    (hderiv : ∀ w ∈ Ioo a b, L < u w →
      ∃ z : ℝ, Qe u z w ∧ |z| ≤ A * u w ^ 2)
    (tO : A * L * (b - a) ≤ 1 / 4) :
    ∀ s ∈ Icc a b, u s ≤ 4 * L / 3 := by
  intro s hs
  by_cases tW : L < u s
  · obtain ⟨r, hr, hvalue, oW⟩ := xMF hs.2
      (hu.mono (Icc_subset_Icc hs.1 le_rfl)) tW yP
    have mo : ∀ w ∈ Icc s r, 0 < u w := by
      intro w hw
      rcases lt_or_eq_of_le hw.2 with hwr | rfl
      · exact hL.trans (oW w ⟨hw.1, hwr⟩)
      · rwa [hvalue]
    have hsub : Icc s r ⊆ Icc a b := Icc_subset_Icc hs.1 hr.2
    have hcont : Qd (fun w => (u w)⁻¹) (Icc s r) :=
      (hu.mono hsub).inv₀ (fun w hw => (mo w hw).ne')
    have yQ (w : ℝ) (hw : w ∈ interior (Icc s r)) :
        ∃ z : ℝ, Qe (fun v => (u v)⁻¹) z w ∧ z ≤ A := by
      rw [interior_Icc] at hw
      obtain ⟨z, hz, hbound⟩ := hderiv w
        ⟨hs.1.trans_lt hw.1, hw.2.trans_le hr.2⟩
        (oW w ⟨hw.1.le, hw.2⟩)
      refine ⟨-z / u w ^ 2, hz.inv (mo w ⟨hw.1.le, hw.2.le⟩).ne', ?_⟩
      apply (div_le_iff₀ (sq_pos_of_pos (mo w ⟨hw.1.le, hw.2.le⟩))).2
      exact (neg_le_abs z).trans hbound
    have mK := (convex_Icc s r).image_sub_le_mul_sub_of_deriv_le hcont
      (fun w hw => (yQ w hw).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun w hw => by
        obtain ⟨z, hz, hzA⟩ := yQ w hw
        simpa only [hz.deriv] using hzA)
      s ⟨le_rfl, hr.1.le⟩ r ⟨hr.1.le, le_rfl⟩ hr.1.le
    rw [hvalue] at mK
    have htime : A * (r - s) ≤ A * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.1, hr.2]) hA
    have eVg : L⁻¹ - (u s)⁻¹ ≤ A * (b - a) := mK.trans htime
    have hmul := mul_le_mul_of_nonneg_left eVg hL.le
    have lHs : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
    have aed : 1 - L * (u s)⁻¹ ≤ 1 / 4 := by
      calc
        _ = L * (L⁻¹ - (u s)⁻¹) := by rw [mul_sub, lHs]
        _ ≤ L * (A * (b - a)) := hmul
        _ ≤ 1 / 4 := by nlinarith [tO]
    have hus : 0 < u s := hL.trans tW
    have hfinal := mul_le_mul_of_nonneg_right
      (show (3 / 4 : ℝ) ≤ L * (u s)⁻¹ by linarith) hus.le
    have hinv : (L * (u s)⁻¹) * u s = L := by
      rw [mul_assoc, inv_mul_cancel₀ hus.ne', mul_one]
    rw [hinv] at hfinal
    linarith
  · have nW := le_of_not_gt tW
    linarith
end PoincareMT.je
end
section
namespace PoincareMT.aKp
theorem xmY {epsilon beta C : ℝ}
    (hepsilon : 0 < epsilon) (aam : 0 < beta) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R D : ℝ, 0 < R → D ≤ R ^ 2 →
      D / R ^ 2 ≤ C / R ^ epsilon → 960 * R * D - (4 * beta / 3) * R ^ 3 ≤ L := by
  obtain ⟨B0, hB0⟩ := Filter.tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop hepsilon) (720 * C / beta)
  let B := max 1 B0
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  refine ⟨960 * B ^ 3, by positivity, ?_⟩
  intro R D hR hD aiA
  by_cases abo : B ≤ R
  · have aoK : 720 * C / beta ≤ R ^ epsilon :=
      hB0 R ((le_max_right _ _).trans abo)
    have hratio : C / R ^ epsilon ≤ beta / 720 := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hR epsilon)).mpr
      have h := (div_le_iff₀ aam).mp aoK
      nlinarith only [h]
    have hdef := (div_le_iff₀ (sq_pos_of_pos hR)).mp (aiA.trans hratio)
    have hmul := mul_le_mul_of_nonneg_left hdef (show 0 ≤ 960 * R by positivity)
    have atw : 960 * R * D - (4 * beta / 3) * R ^ 3 ≤ 0 := by
      nlinarith only [hmul]
    exact atw.trans (by positivity)
  · have hRB : R ≤ B := (lt_of_not_ge abo).le
    have hmul := mul_le_mul_of_nonneg_left hD (show 0 ≤ 960 * R by positivity)
    have bav : R ^ 3 ≤ B ^ 3 := by gcongr
    have k0P : 0 ≤ (4 * beta / 3) * R ^ 3 := by positivity
    nlinarith only [hmul, bav, k0P]
theorem xmZ {eta C : ℝ} (jh : 0 < eta) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → C * R ≤ eta * R ^ 3 + K := by
  let B := max 1 (C / eta)
  let K := max 1 (C * B)
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro R hR
  by_cases abo : B ≤ R
  · have hR1 : 1 ≤ R := (le_max_left _ _).trans abo
    have hCR : C ≤ R * eta := (div_le_iff₀ jh).mp ((le_max_right _ _).trans abo)
    have hsq : R ≤ R ^ 2 := by nlinarith only [hR1, sq_nonneg (R - 1)]
    have gue := mul_le_mul_of_nonneg_left hsq jh.le
    have hbound : C ≤ eta * R ^ 2 := by nlinarith only [hCR, gue]
    have hmul := mul_le_mul_of_nonneg_right hbound hR.le
    nlinarith only [hmul, hK]
  · have cQ := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge abo)) hC
    have hCB : C * B ≤ K := le_max_right _ _
    have bav : 0 ≤ eta * R ^ 3 := by positivity
    linarith only [cQ, hCB, bav]
end PoincareMT.aKp
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.je
theorem xpR
    (tau : ℕ → ℝ) (kB : ∀ k, 0 < tau k)
    (Available : ℕ → ℕ → Prop) (P : ℕ → ℕ → ℝ → Prop)
    (hmod : ∀ k i, Available k i → ∃ delta : ℝ, 0 < delta ∧
      ∀ s ∈ Icc (-tau k) 0, |s| < delta → P k i s) :
    ∃ s : ℕ → ℝ, (∀ k, s k ∈ Ioo (-tau k) 0) ∧
      Tendsto s atTop (𝓝 0) ∧
      ∀ k i, i ≤ k → Available k i → P k i (s k) := by
  classical
  have xpS (k i : ℕ) : ∃ delta : ℝ, 0 < delta ∧
      (Available k i → ∀ s ∈ Icc (-tau k) 0, |s| < delta → P k i s) := by
    by_cases hi : Available k i
    · obtain ⟨delta, hd, hds⟩ := hmod k i hi
      exact ⟨delta, hd, fun _ => hds⟩
    · exact ⟨1, zero_lt_one, fun h => (hi h).elim⟩
  choose d hd hds using xpS
  let b (k : ℕ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (k + 1) => d k i)
  have hb (k : ℕ) : 0 < b k :=
    (Finset.lt_inf'_iff _).mpr (fun i _ => hd k i)
  let a (k : ℕ) : ℝ := min (tau k / 2) (min (b k / 2) (1 / ((k : ℝ) + 1)))
  have ha (k : ℕ) : 0 < a k :=
    lt_min (half_pos (kB k)) (lt_min (half_pos (hb k)) (by positivity))
  have pFL (k : ℕ) : a k < tau k :=
    (min_le_left _ _).trans_lt (half_lt_self (kB k))
  have hab (k : ℕ) : a k < b k :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (hb k))
  have han (k : ℕ) : a k ≤ 1 / ((k : ℝ) + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hzero : Tendsto a atTop (𝓝 0) :=
    squeeze_zero (fun k => (ha k).le) han tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun k => -a k, fun k => ⟨neg_lt_neg (pFL k), neg_neg_of_pos (ha k)⟩,
    by simpa only [neg_zero] using hzero.neg, ?_⟩
  intro k i hik hi
  apply hds k i hi (-a k) ⟨(neg_lt_neg (pFL k)).le, (neg_neg_of_pos (ha k)).le⟩
  rw [abs_neg, abs_of_pos (ha k)]
  exact (hab k).trans_le (Finset.inf'_le _ (Finset.mem_univ (⟨i, by omega⟩ : Fin (k + 1))))
theorem xpP
    {Z : Type*} {Y : ℕ → Type*} [∀ i, PseudoMetricSpace (Y i)]
    (K : ℕ → Set Z) (tau : ℕ → ℝ) (kB : ∀ k, 0 < tau k)
    (Available : ℕ → ℕ → Prop) (lWq : ∀ i, ∀ᶠ k in atTop, Available k i)
    (f : ∀ (_ : ℕ), ∀ i : ℕ, ℝ → Z → Y i) (limit : ∀ i, Z → Y i)
    (abE : ∀ i, Ji (fun k => f k i 0) (limit i) atTop (K i))
    (hmod : ∀ k i, Available k i → ∀ rho : ℝ, 0 < rho →
      ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc (-tau k) 0, |s| < delta →
        ∀ z ∈ K i, dist (f k i s z) (f k i 0 z) < rho) :
    ∃ s : ℕ → ℝ, (∀ k, s k ∈ Ioo (-tau k) 0) ∧ Tendsto s atTop (𝓝 0) ∧
      ∀ i, Ji (fun k => f k i (s k)) (limit i) atTop (K i) := by
  let P := fun k i s => ∀ z ∈ K i,
    dist (f k i s z) (f k i 0 z) < 1 / ((k : ℝ) + 1)
  have hm (k i : ℕ) (hi : Available k i) : ∃ delta : ℝ, 0 < delta ∧
      ∀ s ∈ Icc (-tau k) 0, |s| < delta → P k i s :=
    hmod k i hi _ (by positivity)
  obtain ⟨s, hs, hzero, hrows⟩ := xpR
    tau kB Available P hm
  refine ⟨s, hs, hzero, ?_⟩
  intro i
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  have yJ : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < epsilon / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (Iio_mem_nhds (half_pos hepsilon))
  filter_upwards [lWq i, eventually_ge_atTop i, yJ,
      (Metric.tendstoUniformlyOn_iff.mp (abE i)) (epsilon / 2) (half_pos hepsilon)]
    with k hk hi zL hlim z hz
  have hrow := hrows k i hi hk z hz
  calc
    dist (limit i z) (f k i (s k) z) ≤
        dist (limit i z) (f k i 0 z) + dist (f k i 0 z) (f k i (s k) z) :=
      dist_triangle _ _ _
    _ < epsilon / 2 + epsilon / 2 :=
      add_lt_add (hlim z hz) (by simpa only [dist_comm] using hrow.trans zL)
    _ = epsilon := by ring
end PoincareMT.je
end
section
open Set Metric
namespace PoincareMT.je
variable {M : Type*} [Jg M] [ConnectedSpace M]
theorem xoO
    (dQ : ℝ → M → M) (hzero : ∀ x, dQ 0 x = x)
    (hadd : ∀ s t x, dQ (s + t) x = dQ s (dQ t x))
    (hiso : ∀ t, Isometry (dQ t)) {K : Set M} (hK : Qm K)
    (hne : K.Nonempty)
    (hopen : IsOpen {x | ∃ t : ℝ, ∃ k ∈ K, dQ t k = x}) :
    {x | ∃ t : ℝ, ∃ k ∈ K, dQ t k = x} = univ := by
  let S : Set M := {x | ∃ t : ℝ, ∃ k ∈ K, dQ t k = x}
  have hKS : K ⊆ S := fun x hx => ⟨0, x, hx, hzero x⟩
  obtain ⟨epsilon, hepsilon, adr⟩ := hK.exists_thickening_subset_open hopen hKS
  have hSS : thickening epsilon S ⊆ S := by
    intro y hy
    obtain ⟨z, hz, hdist⟩ := mem_thickening_iff.mp hy
    obtain ⟨t, k, hk, hzk⟩ := hz
    have iJ : dQ (-t) y ∈ thickening epsilon K := by
      apply mem_thickening_iff.mpr
      refine ⟨k, hk, ?_⟩
      have hd := (hiso (-t)).dist_eq y z
      rw [← hzk, ← hadd, neg_add_cancel, hzero] at hd
      rw [hzk] at hd
      exact hd.trans_lt hdist
    obtain ⟨s, q, hq, he⟩ := adr iJ
    refine ⟨t + s, q, hq, ?_⟩
    rw [hadd, he, ← hadd, add_neg_cancel, hzero]
  exact (IsClopen.of_thickening_subset_self hepsilon hSS).eq_univ (hne.mono hKS)
theorem xoP
    (dQ : ℝ → M → M) (hzero : ∀ x, dQ 0 x = x)
    (hadd : ∀ s t x, dQ (s + t) x = dQ s (dQ t x))
    (hiso : ∀ t, Isometry (dQ t)) {K : Set M} (hK : Qm K)
    (hne : K.Nonempty)
    (hopen : IsOpen {x | ∃ t : ℝ, ∃ k ∈ K, dQ t k = x})
    (f : M → ℝ) (hf : Qd f K) (fIG : ∀ t x, f (dQ t x) = f x) :
    ∃ B : ℝ, ∀ x, f x ≤ B := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image hf
  have kL := xoO dQ hzero hadd hiso hK hne hopen
  refine ⟨B, fun x => ?_⟩
  obtain ⟨t, k, hk, hpoint⟩ := (kL.symm ▸ mem_univ x)
  rw [← hpoint, fIG]
  exact hB (mem_image_of_mem f hk)
end PoincareMT.je
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.je
theorem xrW
    {E F : Type*} [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    {U : Set E} (hU : IsOpen U) (hconvex : Convex ℝ U)
    (f : E → F) (P : E → Qv ℝ E F)
    (hzero : ∀ x ∈ closure U, (P x 0).curry0 = f x)
    (afe : ∀ m : ℕ, Qd (fun x => P x m) (closure U))
    (hderiv : ∀ m : ℕ, ∀ x ∈ U,
      Qr (fun y => P y m) (P x (m + 1)).curryLeft x) :
    Qo ∞ f P (closure U) ∧ Qh ℝ ∞ f (closure U) := by
  have ars (m : ℕ) (x : E) (hx : x ∈ closure U) :
      HasFDerivWithinAt (fun y => P y m) (P x (m + 1)).curryLeft (closure U) x := by
    have abE : Tendsto (fun y => fderiv ℝ (fun z => P z m) y)
        (𝓝[U] x) (𝓝 (P x (m + 1)).curryLeft) := by
      have hc := ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => E) F).continuous.tendsto (P x (m + 1))).comp
          ((afe (m + 1) x hx).mono subset_closure)
      apply hc.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hderiv m y hy).fderiv.symm
    exact hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hderiv m y hy).differentiableAt.differentiableWithinAt)
      hconvex hU (fun y hy => (afe m y hy).mono subset_closure) abE
  have d5G : Qo ∞ f P (closure U) :=
    ⟨hzero, fun m _ x hx => ars m x hx, fun m _ => afe m⟩
  exact ⟨d5G, d5G.contDiffOn⟩
end PoincareMT.je
end
section
open Set
open scoped ContDiff
namespace PoincareMT.je
theorem xrP
    {E F : Type*} [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    {f : ℝ × E → F} (hf : Qh ℝ ∞ f (J ×ˢ U)) (m : ℕ) :
    Qh ℝ ∞
      (fun p : ℝ × E => iteratedFDeriv ℝ m (fun y => f (p.1, y)) p.2) (J ×ˢ U) := by
  induction m with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp_contDiffOn hf
  | succ m ih =>
    have hpartial : Qh ℝ ∞
        (fun p : ℝ × E => fderivWithin ℝ
          (fun y => iteratedFDeriv ℝ m (fun z => f (p.1, z)) y) U p.2) (J ×ˢ U) := by
      intro p hp
      have hmap : Qn ℝ ∞
          (fun q : (ℝ × E) × E => (q.1.1, q.2)) :=
        (contDiff_fst.fst).prodMk contDiff_snd
      have hc := (ih p hp).comp (p, p.2) hmap.contDiffWithinAt
        (show MapsTo (fun q : (ℝ × E) × E => (q.1.1, q.2))
          ((J ×ˢ U) ×ˢ U) (J ×ˢ U) from fun q hq => ⟨hq.1.1, hq.2⟩)
      exact ContDiffWithinAt.fderivWithin
        (f := fun (q : ℝ × E) y => iteratedFDeriv ℝ m (fun z => f (q.1, z)) y)
        (g := Prod.snd) hc contDiffWithinAt_snd hU.uniqueDiffOn (by simp) hp
        (fun q hq => hq.2)
    have hnext := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => E) F).symm.contDiff.comp_contDiffOn hpartial
    apply hnext.congr
    intro p hp
    change iteratedFDeriv ℝ (m + 1) (fun z => f (p.1, z)) p.2 =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm
        (fderivWithin ℝ (iteratedFDeriv ℝ m (fun z => f (p.1, z))) U p.2)
    rw [fderivWithin_of_mem_nhds (hU.mem_nhds hp.2)]
    exact congrFun iteratedFDeriv_succ_eq_comp_left p.2
end PoincareMT.je
end
section
namespace PoincareMT.je
private def xsu (N : ℕ → ℕ) (z : ℕ × ℕ) : Σ j, Fin (N j + 1) :=
  ⟨z.1, ⟨z.2 % (N z.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩
def b2o (N : ℕ → ℕ) (n : ℕ) : Σ j, Fin (N j + 1) :=
  xsu N (Nat.unpair n)
theorem xsv (N : ℕ → ℕ) :
    b2o N 0 = ⟨0, 0⟩ := by
  rw [b2o, Nat.unpair_zero]
  apply congrArg (fun q : Fin (N 0 + 1) => (⟨0, q⟩ : Σ j, Fin (N j + 1)))
  apply Fin.ext
  exact Nat.zero_mod _
theorem jTm (N : ℕ → ℕ) (j : ℕ) (i : Fin (N j + 1)) :
    b2o N (Nat.pair j i.val) = ⟨j, i⟩ := by
  rw [b2o, Nat.unpair_pair]
  apply congrArg (fun q : Fin (N j + 1) => (⟨j, q⟩ : Σ j, Fin (N j + 1)))
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt
end PoincareMT.je
end
section
open Set
open scoped Topology
namespace ContinuousLinearMap
variable {X E : Type*} [Qc X]
  [Qa E] [Qb ℝ E]
theorem ywY
    [FiniteDimensional ℝ E]
    {B : X → E →L[ℝ] E →L[ℝ] ℝ} {K : Set X}
    (hK : Qm K) (hB : Qd B K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ B x v v := by
  have afe : Qd (fun p : X × E => B p.1 p.2 p.2)
      (K ×ˢ Metric.sphere 0 1) :=
    ((hB.comp (continuous_fst.continuousOn : Qd (Prod.fst : X × E → X)
      (K ×ˢ Metric.sphere 0 1)) (fun _ h => h.1)).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨c, hc, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_forall_le'
    afe (a := (0 : ℝ)) (by
      intro p hp
      apply hpos p.1 hp.1
      intro hzero
      simpa [hzero] using hp.2)
  refine ⟨c, hc, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hn]
  have h := mul_le_mul_of_nonneg_left (hmin (x, ‖v‖⁻¹ • v) ⟨hx, hunit⟩)
    (sq_nonneg ‖v‖)
  have jg : ‖v‖ ^ 2 * B x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = B x v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  simpa only [jg, mul_comm (‖v‖ ^ 2) c] using h
theorem ywZ {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) :
    ∃ D : ℝ, 0 < D ∧ ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (e : ℝ),
      0 ≤ e → (∀ i j, ‖B (b i) (b j)‖ ≤ e) → ‖B‖ ≤ D * e := by
  obtain ⟨D₁, hD₁, h₁⟩ := b.exists_opNorm_le (F := E →L[ℝ] ℝ)
  obtain ⟨D₂, hD₂, h₂⟩ := b.exists_opNorm_le (F := ℝ)
  refine ⟨D₁ * D₂, mul_pos hD₁ hD₂, fun B e he hcoeff => ?_⟩
  have hinner : ∀ i, ‖B (b i)‖ ≤ D₂ * e := fun i => h₂ he (hcoeff i)
  simpa only [mul_assoc] using h₁ (mul_nonneg hD₂.le he) hinner
theorem yw0
    (A B : E →L[ℝ] E →L[ℝ] ℝ) {c k : ℝ} (hk : 1 < k)
    (jG : ∀ v, c * ‖v‖ ^ 2 ≤ B v v)
    (yJ : ‖B - A‖ ≤ c * (k - 1) / k) (v : E) : B v v ≤ k * A v v := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hnorm : ‖(B - A) v v‖ ≤ ‖B - A‖ * ‖v‖ ^ 2 := by
    calc
      ‖(B - A) v v‖ ≤ ‖(B - A) v‖ * ‖v‖ := le_opNorm _ _
      _ ≤ (‖B - A‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg v)
      _ = _ := by ring
  have hdiff : B v v - A v v ≤ c * (k - 1) / k * ‖v‖ ^ 2 := by
    exact (le_abs_self _).trans
      (hnorm.trans (mul_le_mul_of_nonneg_right yJ (sq_nonneg ‖v‖)))
  have hmul := mul_le_mul_of_nonneg_left hdiff hk0.le
  have hcancel : k * (c * (k - 1) / k * ‖v‖ ^ 2) =
      (k - 1) * (c * ‖v‖ ^ 2) := by field_simp
  rw [hcancel] at hmul
  have hbase := mul_le_mul_of_nonneg_left (jG v) (sub_pos.mpr hk).le
  nlinarith
theorem yw1
    [FiniteDimensional ℝ E] {ι α : Type*} [Finite ι]
    (b : Module.Basis ι ℝ E) {l : Filter α}
    {B : X → E →L[ℝ] E →L[ℝ] ℝ}
    {A : α → X → E →L[ℝ] E →L[ℝ] ℝ} {K : Set X}
    (hK : Qm K) (hB : Qd B K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v)
    (hconv : ∀ i j, ∀ e : ℝ, 0 < e →
      ∀ᶠ t in l, ∀ x ∈ K, ‖(B x - A t x) (b i) (b j)‖ ≤ e)
    {k : ℝ} (hk : 1 < k) :
    ∀ᶠ t in l, ∀ x ∈ K, ∀ v : E, B x v v ≤ k * A t x v v := by
  obtain ⟨c, hc, jG⟩ := ywY hK hB hpos
  obtain ⟨D, hD, hnorm⟩ := ywZ b
  let e := c * (k - 1) / (k * D)
  have hk0 : 0 < k := zero_lt_one.trans hk
  have he : 0 < e := div_pos (mul_pos hc (sub_pos.mpr hk)) (mul_pos hk0 hD)
  have hall : ∀ᶠ t in l, ∀ i j, ∀ x ∈ K,
      ‖(B x - A t x) (b i) (b j)‖ ≤ e :=
    Filter.eventually_all.mpr (fun i =>
      Filter.eventually_all.mpr (fun j => hconv i j e he))
  filter_upwards [hall] with t ht
  intro x hx v
  apply yw0 (A t x) (B x) hk (jG x hx)
  have yJ := hnorm (B x - A t x) e he.le (fun i j => ht i j x hx)
  have hcancel : D * e = c * (k - 1) / k := by
    dsimp [e]
    field_simp
  exact yJ.trans_eq hcancel
end ContinuousLinearMap
end
section
open Set
namespace PoincareMT.au6.Transport
theorem cOd {X : Type*} [PseudoEMetricSpace X]
    [Ja X] (x y : X) : edist x y ≠ ⊤ := by
  have hc : IsClopen (Metric.eball y ⊤) :=
    ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
  have hu : Metric.eball y ⊤ = Set.univ :=
    hc.eq_univ ⟨y, Metric.mem_eball_self (by simp)⟩
  have hx : x ∈ Metric.eball y ⊤ := by rw [hu]; exact mem_univ x
  exact ne_of_lt hx
end PoincareMT.au6.Transport
end
section
open Set
open scoped Manifold ENNReal ContDiff Topology
namespace Manifold
variable {E : Type*} [Qa E] [Qb ℝ E]
  {H : Type*} [Qc H] {I : Qz ℝ E H}
  {M : Type*} [Qc M] [Qw H M]
  [∀ x : M, ENorm (Qx I x)]
  {Y : Type*} [PseudoEMetricSpace Y]
theorem ywW
    {ι : Sort*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (f : M → Y) (C : ℝ≥0∞)
    (hlocal : ∀ i, ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b →
      Je 𝓘(ℝ, ℝ) I 1 γ (Icc a b) →
      MapsTo γ (Icc a b) (U i) →
      edist (f (γ a)) (f (γ b)) ≤ C * pathELength I γ a b)
    {γ : ℝ → M} (hγ : Je 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1)) :
    edist (f (γ 0)) (f (γ 1)) ≤ C * pathELength I γ 0 1 := by
  let V : ι → Set unitInterval := fun i => (fun t => γ t) ⁻¹' U i
  have hV (i : ι) : IsOpen (V i) :=
    (hU i).preimage hγ.continuousOn.domRestrict
  have bV6 : univ ⊆ ⋃ i, V i := by
    intro t _
    obtain ⟨i, hi⟩ := hcover (γ t)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, aqP⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hV bV6
  have hbound : ∀ k, edist (f (γ 0)) (f (γ (t k))) ≤
      C * pathELength I γ 0 (t k) := by
    intro k
    induction k with
    | zero => simp [ht0]
    | succ k ih =>
      obtain ⟨i, hi⟩ := aqP k
      have hstep : (t k : ℝ) ≤ t (k + 1) := hmono (Nat.le_succ k)
      have hsub : Icc (t k : ℝ) (t (k + 1)) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (t k).property.1 (t (k + 1)).property.2
      have himage : MapsTo γ (Icc (t k : ℝ) (t (k + 1))) (U i) := by
        intro s hs
        exact hi (show (⟨s, hsub hs⟩ : unitInterval) ∈ Icc (t k) (t (k + 1))
          from hs)
      calc
        edist (f (γ 0)) (f (γ (t (k + 1)))) ≤
            edist (f (γ 0)) (f (γ (t k))) +
              edist (f (γ (t k))) (f (γ (t (k + 1)))) := edist_triangle _ _ _
        _ ≤ C * pathELength I γ 0 (t k) +
            C * pathELength I γ (t k) (t (k + 1)) :=
          add_le_add ih (hlocal i γ _ _ hstep (hγ.mono hsub) himage)
        _ = C * pathELength I γ 0 (t (k + 1)) := by
          rw [← mul_add, pathELength_add (t k).property.1 hstep]
  simpa [hn n le_rfl] using hbound n
theorem ywX
    {ι : Sort*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) (f : M → Y)
    {C : ℝ≥0∞} (hC0 : C ≠ 0) (eWy : C ≠ ⊤)
    (hlocal : ∀ i, ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b →
      Je 𝓘(ℝ, ℝ) I 1 γ (Icc a b) →
      MapsTo γ (Icc a b) (U i) →
      edist (f (γ a)) (f (γ b)) ≤ C * pathELength I γ a b)
    (x y : M) : edist (f x) (f y) ≤ C * riemannianEDist I x y := by
  by_contra h
  have hlt : riemannianEDist I x y < edist (f x) (f y) / C :=
    (ENNReal.lt_div_iff_mul_lt (.inl hC0) (.inl eWy)).mpr
      (by simpa [mul_comm] using lt_of_not_ge h)
  obtain ⟨γ, hx, hy, hγ, uj⟩ := exists_lt_of_riemannianEDist_lt hlt
  have hb := ywW U hU hcover f C hlocal hγ
  rw [hx, hy] at hb
  exact (not_lt_of_ge hb) (ENNReal.mul_lt_of_lt_div' uj)
end Manifold
end
section
noncomputable section
open Bundle
open scoped Manifold ENNReal NNReal
namespace PoincareMT.au6.Transport
variable {E H M F : Type*}
  [Qa E] [Qb ℝ E] [Qc H]
  {I : Qz ℝ E H}
  [Qc M] [Qw H M]
  [RiemannianBundle (Qx I : M → Type _)]
  [Qa F] [Qj ℝ F]
theorem jtd {f : M → F} {y : M} {C : ℝ≥0}
    (h : ‖mfderiv I 𝓘(ℝ, F) f y‖ ≤ (C : ℝ)) :
    letI := normedAddCommGroupTangentSpaceVectorSpace (f y)
    letI := normedSpaceTangentSpaceVectorSpace (f y)
    letI : Jn
        (Qx I y →L[ℝ] Qx 𝓘(ℝ, F) (f y)) :=
      ContinuousLinearMap.toSeminormedAddCommGroup
    ‖mfderiv I 𝓘(ℝ, F) f y‖ₑ ≤ C := by
  have hp (v : Qx I y) :
      ‖(show F from mfderiv I 𝓘(ℝ, F) f y v)‖ ≤ (C : ℝ) * ‖v‖ := by
    rw [← norm_tangentSpace_vectorSpace
      (x := f y) (v := mfderiv I 𝓘(ℝ, F) f y v)]
    exact ((mfderiv I 𝓘(ℝ, F) f y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  letI := normedAddCommGroupTangentSpaceVectorSpace (f y)
  letI := normedSpaceTangentSpaceVectorSpace (f y)
  letI : Jn
      (Qx I y →L[ℝ] Qx 𝓘(ℝ, F) (f y)) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hb : ‖mfderiv I 𝓘(ℝ, F) f y‖ ≤ (C : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg hp
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hb).trans_eq (by simp)
theorem ywF {f : F → M} {z : F} {C : ℝ≥0}
    (h : ‖mfderiv 𝓘(ℝ, F) I f z‖ ≤ (C : ℝ)) :
    letI := normedAddCommGroupTangentSpaceVectorSpace z
    letI := normedSpaceTangentSpaceVectorSpace z
    letI : Jn
        (Qx 𝓘(ℝ, F) z →L[ℝ] Qx I (f z)) :=
      ContinuousLinearMap.toSeminormedAddCommGroup
    ‖mfderiv 𝓘(ℝ, F) I f z‖ₑ ≤ C := by
  have hp (v : F) :
      ‖mfderiv 𝓘(ℝ, F) I f z v‖ ≤ (C : ℝ) * ‖v‖ := by
    have hv := (mfderiv 𝓘(ℝ, F) I f z).le_opNorm v
    rw [norm_tangentSpace_vectorSpace (x := z) (v := v)] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  letI := normedAddCommGroupTangentSpaceVectorSpace z
  letI := normedSpaceTangentSpaceVectorSpace z
  letI : Jn
      (Qx 𝓘(ℝ, F) z →L[ℝ] Qx I (f z)) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hb : ‖mfderiv 𝓘(ℝ, F) I f z‖ ≤ (C : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg hp
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hb).trans_eq (by simp)
end PoincareMT.au6.Transport
end
end
section
open Function Set Filter Metric
open scoped Topology ContDiff NNReal unitInterval
namespace PoincareMT.au6.Transport
variable {E : Type*} [Qa E] [Qb ℝ E]
def bJF (β : E → ℝ) (v : E) (x : E) : E :=
  x + β x • v
theorem jZv {β : E → ℝ} (v : E) {x : E}
    (hx : β x = 0) : bJF β v x = x := by
  simp [bJF, hx]
theorem yv9 {β : E → ℝ} (v : E) {x : E}
    (hx : x ∉ tsupport β) : bJF β v =ᶠ[𝓝 x] id := by
  filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hx] with y hy
  exact jZv v (image_eq_zero_of_notMem_tsupport hy)
theorem ywa {β : E → ℝ} {a b : E}
    (ha : β a = 1) : bJF β (b - a) a = b := by
  simp only [bJF, ha, one_smul]
  abel
theorem ywb {β : E → ℝ} (hβ : Qs β) :
    Qs (fun p : E × E => bJF β p.1 p.2) :=
  continuous_snd.add ((hβ.comp continuous_snd).smul continuous_fst)
theorem ywc {β : E → ℝ} {n : ℕ∞}
    (hβ : Qn ℝ n β) (v : E) : Qn ℝ n (bJF β v) :=
  contDiff_id.add (hβ.smul contDiff_const)
theorem ywd {β : E → ℝ} (v x : E)
    (hβ0 : 0 ≤ β x) (hβ1 : β x ≤ 1) :
    dist (bJF β v x) x ≤ ‖v‖ := by
  simp only [bJF, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hβ0]
  exact mul_le_of_le_one_left (norm_nonneg v) hβ1
theorem ywe {β : E → ℝ}
    (hβ : Jc β) (v : E) :
    Jc (fun x => bJF β v x - x) := by
  simpa only [Pi.smul_def', bJF, add_sub_cancel_left] using
    (hβ.smul_right (f' := fun _ => v))
theorem ywf {β : E → ℝ} {x : E}
    (hβ : Qf ℝ β x) (v : E) :
    fderiv ℝ (bJF β v) x =
      ContinuousLinearMap.id ℝ E + (fderiv ℝ β x).smulRight v := by
  exact ((hasFDerivAt_id x).add (hβ.hasFDerivAt.smul_const v)).fderiv
def ywg {β : E → ℝ} (hβ : Qs β) (v : E) :
    (ContinuousMap.id E).Homotopy
      ⟨bJF β v, continuous_id.add (hβ.smul continuous_const)⟩ where
  toFun p := bJF β ((p.1 : ℝ) • v) p.2
  continuous_toFun := continuous_snd.add
    ((hβ.comp continuous_snd).smul
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
  map_zero_left x := by simp [bJF]
  map_one_left x := by
    change bJF β ((1 : ℝ) • v) x = bJF β v x
    rw [one_smul]
section ywh
variable [FiniteDimensional ℝ E]
theorem ywi
    {U K : Set E} (hU : IsOpen U) (hK : Qm K) (hKU : K ⊆ U)
    (N : E × E → ℝ) (hN : Qd N (U ×ˢ univ))
    (aF8 : ∀ x ∈ K, ∀ w : E, w ≠ 0 → 0 < N (x, w))
    (eyy : ∀ x ∈ U, ∀ (c : ℝ) (w : E), N (x, c • w) = |c| * N (x, w))
    (F : E × E → E) (A : E × E → E →L[ℝ] E)
    (hF : Qs F) (hA : Qs A)
    (hF0 : ∀ x ∈ K, F (0, x) = x)
    (hA0 : ∀ x ∈ K, A (0, x) = ContinuousLinearMap.id ℝ E)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : E, ‖v‖ < δ → ∀ x ∈ K,
      F (v, x) ∈ U ∧ ∀ w : E, N (F (v, x), A (v, x) w) ≤ (1 + η) * N (x, w) := by
  have hrange : ∀ᶠ v in 𝓝 (0 : E), ∀ x ∈ K, F (v, x) ∈ U := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact hF.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by rw [hF0 x hx]; exact hKU hx))
  have aaW : ∀ᶠ v in 𝓝 (0 : E), ∀ p ∈ K ×ˢ sphere (0 : E) 1,
      N (F (v, p.1), A (v, p.1) p.2) < (1 + η) * N p := by
    apply (hK.prod (isCompact_sphere (0 : E) 1)).eventually_forall_of_forall_eventually
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    have ywj : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
    have hw_ne : w ≠ 0 := by
      intro hw0
      simpa only [hw0, norm_zero, zero_ne_one] using ywj
    have hFx : F (0, x) ∈ U := by rw [hF0 x hx]; exact hKU hx
    have hleft : Qu
        (fun p : E × (E × E) => N (F (p.1, p.2.1), A (p.1, p.2.1) p.2.2))
        (0, (x, w)) :=
      (hN.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hFx, mem_univ _⟩)).comp
        (f := fun p : E × (E × E) => (F (p.1, p.2.1), A (p.1, p.2.1) p.2.2))
        ((hF.comp (continuous_fst.prodMk continuous_snd.fst)).continuousAt.prodMk
          ((hA.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply
            continuous_snd.snd).continuousAt)
    have hright : Qu
        (fun p : E × (E × E) => (1 + η) * N p.2) (0, (x, w)) :=
      continuousAt_const.mul
        ((hN.continuousAt ((hU.prod isOpen_univ).mem_nhds
          ⟨hKU hx, mem_univ w⟩)).comp
            (f := fun p : E × (E × E) => p.2) continuous_snd.continuousAt)
    apply hleft.eventually_lt hright
    simp only [hF0 x hx, hA0 x hx, ContinuousLinearMap.id_apply]
    nlinarith [aF8 x hx w hw_ne]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hrange.and aaW)
  refine ⟨δ, hδ, fun v hv x hx => ?_⟩
  have hv' : v ∈ ball (0 : E) δ := by simpa only [mem_ball, dist_zero_right] using hv
  obtain ⟨hr, hs⟩ := hball hv'
  refine ⟨hr x hx, fun w => ?_⟩
  by_cases hw : w = 0
  · have hzero (y : E) (hy : y ∈ U) : N (y, 0) = 0 := by
      simpa only [zero_smul, abs_zero, zero_mul] using eyy y hy 0 (0 : E)
    simp only [hw, map_zero, hzero _ (hr x hx), hzero _ (hKU hx), mul_zero, le_refl]
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let z : E := ‖w‖⁻¹ • w
    have hz : z ∈ sphere (0 : E) 1 := by
      simp only [z, mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
    have hs' := (hs (x, z) ⟨hx, hz⟩).le
    have jg : ‖w‖ • z = w := smul_inv_smul₀ hn.ne' w
    calc
      N (F (v, x), A (v, x) w) =
          ‖w‖ * N (F (v, x), A (v, x) z) := by
        conv_lhs => rw [← jg, map_smul, eyy _ (hr x hx), abs_of_pos hn]
      _ ≤ ‖w‖ * ((1 + η) * N (x, z)) := mul_le_mul_of_nonneg_left hs' hn.le
      _ = (1 + η) * N (x, w) := by
        calc
          ‖w‖ * ((1 + η) * N (x, z)) = (1 + η) * (‖w‖ * N (x, z)) := by ring
          _ = (1 + η) * N (x, w) := by
            congr 1
            simpa only [abs_of_pos hn, jg] using (eyy x (hKU hx) ‖w‖ z).symm
theorem ywk
    {U K : Set E} (hU : IsOpen U) (hK : Qm K) (hKU : K ⊆ U)
    (N : E × E → ℝ) (hN : Qd N (U ×ˢ univ))
    (aF8 : ∀ x ∈ K, ∀ w : E, w ≠ 0 → 0 < N (x, w))
    (eyy : ∀ x ∈ U, ∀ (c : ℝ) (w : E), N (x, c • w) = |c| * N (x, w))
    {β : E → ℝ} (hβ : Qn ℝ ∞ β) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : E, ‖v‖ < δ → ∀ x ∈ K,
      bJF β v x ∈ U ∧ ∀ w : E,
        N (bJF β v x, fderiv ℝ (bJF β v) x w) ≤
          (1 + η) * N (x, w) := by
  let A : E × E → E →L[ℝ] E := fun p =>
    ContinuousLinearMap.id ℝ E + (fderiv ℝ β p.2).smulRight p.1
  have hA : Qs A := by
    exact continuous_const.add
      (((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
        ((hβ.continuous_fderiv (by simp)).comp continuous_snd)).clm_apply continuous_fst)
  have aH8 (v x : E) : fderiv ℝ (bJF β v) x = A (v, x) :=
    ywf ((hβ.differentiable (by simp)) x) v
  simpa only [← aH8] using ywi hU hK hKU
    N hN aF8 eyy (fun p => bJF β p.1 p.2) A
    (ywb hβ.continuous) hA
    (fun x _ => by simp [bJF])
    (fun x _ => by ext w; simp [A]) hη
theorem ywl
    {U : Set E} (hU : IsOpen U)
    (N : E × E → ℝ) (hN : Qd N (U ×ˢ univ))
    (aF8 : ∀ x ∈ U, ∀ w : E, w ≠ 0 → 0 < N (x, w))
    (eyy : ∀ x ∈ U, ∀ (c : ℝ) (w : E), N (x, c • w) = |c| * N (x, w))
    {β : E → ℝ} (hβ : Qn ℝ ∞ β)
    (hcβ : Jc β) (hsβ : tsupport β ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : E, ‖v‖ < δ → ∀ x ∈ U,
      bJF β v x ∈ U ∧ ∀ w : E,
        N (bJF β v x, fderiv ℝ (bJF β v) x w) ≤
          (1 + η) * N (x, w) := by
  obtain ⟨δ, hδ, hbound⟩ := ywk hU hcβ hsβ
    N hN (fun x hx => aF8 x (hsβ hx)) eyy hβ hη
  refine ⟨δ, hδ, fun v hv x hx => ?_⟩
  by_cases hxs : x ∈ tsupport β
  · exact hbound v hv x hxs
  · have heq : bJF β v x = x :=
      jZv v (image_eq_zero_of_notMem_tsupport hxs)
    have hderiv : fderiv ℝ (bJF β v) x = ContinuousLinearMap.id ℝ E := by
      simpa only [fderiv_id] using (yv9 v hxs).fderiv_eq (𝕜 := ℝ)
    refine ⟨by simpa only [heq] using hx, fun w => ?_⟩
    rw [heq, hderiv, ContinuousLinearMap.id_apply]
    have hnonneg : 0 ≤ N (x, w) := by
      by_cases hw : w = 0
      · have hz : N (x, 0) = 0 := by
          simpa only [zero_smul, abs_zero, zero_mul] using eyy x hx 0 (0 : E)
        simp only [hw, hz, le_refl]
      · exact (aF8 x hx w hw).le
    nlinarith
theorem ywm
    {U : Set E} (hU : IsOpen U) {b : E} (hb : b ∈ U)
    (N : E × E → ℝ) (hN : Qd N (U ×ˢ univ))
    (aF8 : ∀ x ∈ U, ∀ w : E, w ≠ 0 → 0 < N (x, w))
    (eyy : ∀ x ∈ U, ∀ (c : ℝ) (w : E), N (x, c • w) = |c| * N (x, w))
    {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ ball b r, ∃ f : C(E, E),
      Qn ℝ ∞ f ∧ f a = b ∧ Jc (fun x => f x - x) ∧
      (∀ x ∉ U, f x = x) ∧ (∀ x, dist (f x) x ≤ dist a b) ∧
      (∀ x ∈ U, ∀ w : E, N (f x, fderiv ℝ f x w) ≤ (1 + η) * N (x, w)) ∧
      ∃ H : (ContinuousMap.id E).Homotopy f,
        (∀ t : unitInterval, MapsTo (fun x => H (t, x)) U U) ∧
        ∃ K : Set E, Qm K ∧ K ⊆ U ∧
          ∀ (t : unitInterval) (x : E), x ∉ K → H (t, x) = x := by
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hb)
  let β : Jh b := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hsβ : tsupport (β : E → ℝ) ⊆ U := by
    rw [β.tsupport_eq]
    exact hRU
  obtain ⟨δ, hδ, hbound⟩ := ywl hU N hN aF8
    eyy β.contDiff β.hasCompactSupport hsβ hη
  refine ⟨min (R / 2) δ, lt_min (half_pos hR) hδ, fun a ha => ?_⟩
  have ha' : dist a b < min (R / 2) δ := ha
  have hv : ‖b - a‖ < δ := by
    rw [← dist_eq_norm, dist_comm]
    exact ha'.trans_le (min_le_right _ _)
  have hβa : β a = 1 := β.one_of_mem_closedBall
    (ha'.le.trans (min_le_left _ _))
  let f : C(E, E) := ⟨bJF β (b - a),
    continuous_id.add (β.continuous.smul continuous_const)⟩
  refine ⟨f, ywc β.contDiff _, ywa hβa,
    ywe β.hasCompactSupport _, ?_, ?_, ?_,
    ⟨ywg β.continuous (b - a), ?_, tsupport (β : E → ℝ),
      β.hasCompactSupport, hsβ, ?_⟩⟩
  · intro x hx
    exact jZv _
      (image_eq_zero_of_notMem_tsupport (fun h => hx (hsβ h)))
  · intro x
    change dist (bJF β (b - a) x) x ≤ dist a b
    simpa only [← dist_eq_norm, dist_comm] using
      ywd (b - a) x β.nonneg β.le_one
  · intro x hx w
    exact (hbound (b - a) hv x hx).2 w
  · intro t x hx
    have htv : ‖(t : ℝ) • (b - a)‖ < δ := by
      apply lt_of_le_of_lt _ hv
      rw [norm_smul, Real.norm_of_nonneg t.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
    exact (hbound ((t : ℝ) • (b - a)) htv x hx).1
  · intro t x hx
    exact jZv _ (image_eq_zero_of_notMem_tsupport hx)
end ywh
end PoincareMT.au6.Transport
end
section
open Set Filter Metric
open scoped Topology ENNReal
universe uM uN uI
namespace PoincareMT.au6.Topology
variable {M : Type uM} [Qc M]
  {N : Type uN} [PseudoEMetricSpace N]
  {ι : Type uI} [Finite ι]
theorem eIF
    (K : ι → Set M) (V : ι → Set N) (f₀ : M → N)
    (hK : ∀ i, Qm (K i)) (hV : ∀ i, IsOpen (V i))
    (hf₀ : ∀ i, Qd f₀ (K i))
    (hmap : ∀ i, MapsTo f₀ (K i) (V i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : M → N,
      (∀ x, edist (f x) (f₀ x) < ENNReal.ofReal δ) →
      ∀ i, MapsTo f (K i) (V i) := by
  classical
  have bLB : ∀ i, ∃ r : ℝ, 0 < r ∧ thickening r (f₀ '' K i) ⊆ V i :=
    fun i => ((hK i).image_of_continuousOn (hf₀ i)).exists_thickening_subset_open
      (hV i) (hmap i).image_subset
  choose r hr hrange using bLB
  have cQ : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i, δ < r i :=
    eventually_all.mpr (fun i => eventually_lt_nhds (hr i))
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have aEn : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, δ < r i :=
    nhdsWithin_le_nhds cQ
  obtain ⟨δ, hδ, hδr⟩ := (hpos.and aEn).exists
  refine ⟨δ, hδ, ?_⟩
  intro f hf i x hx
  apply hrange i
  exact (mem_thickening_iff_exists_edist_lt _ _).mpr
    ⟨f₀ x, mem_image_of_mem f₀ hx,
      (hf x).trans_le (ENNReal.ofReal_le_ofReal (hδr i).le)⟩
end PoincareMT.au6.Topology
end
section
open Set Filter
open scoped Topology Manifold ContDiff
universe uE uH uM
namespace PoincareMT.au6.Topology
noncomputable section
variable {E : Type uE} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [Qc H]
  (I : Qz ℝ E H) {M : Type uM} [Qc M]
  [Qw H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
theorem ywB
    (U : M → Set M) (hU : ∀ x : M, U x ∈ 𝓝 x) :
    ∃ (n : ℕ) (c : Fin n → M) (ρ : ∀ i, SmoothBumpFunction I (c i)),
      (∀ i, tsupport (ρ i) ⊆ U (c i)) ∧
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (ρ i)) ∧
      (∀ x : M, ∃ i, (ρ i : M → ℝ) =ᶠ[𝓝 x] 1) := by
  obtain ⟨ι, b, hb⟩ := SmoothBumpCovering.exists_isSubordinate I
    (s := (Set.univ : Set M)) isClosed_univ (fun x _ => hU x)
  letI : Fintype ι := b.fintype
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, (fun i => b.c (e i)), (fun i => b (e i)),
    (fun i => hb (e i)), (fun i => (b (e i)).contMDiff), ?_⟩
  intro x
  obtain ⟨i, hi⟩ := b.eventuallyEq_one' x (Set.mem_univ x)
  obtain ⟨j, rfl⟩ := e.surjective i
  exact ⟨j, hi⟩
end
end PoincareMT.au6.Topology
end
section
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.au6.Transport
section Continuous
variable {M N F : Type*} [Qc M] [Qc N]
  [Qa F] [Qb ℝ F]
noncomputable def b9c (e : Qp N F) (U : Set M)
    (f : M → N) (δ : M → F) : M → N := by
  classical
  exact fun x => if x ∈ U then e.symm (e (f x) + δ x) else f x
theorem c7K (e : Qp N F) (U : Set M)
    (f : M → N) (δ : M → F) {x : M} (hx : x ∈ U) :
    b9c e U f δ x = e.symm (e (f x) + δ x) := by
  simp [b9c, hx]
theorem eIE (e : Qp N F) (U : Set M)
    (f : M → N) (δ : M → F) (hfU : MapsTo f U e.source)
    {x : M} (hδ : δ x = 0) : b9c e U f δ x = f x := by
  classical
  by_cases hx : x ∈ U
  · rw [c7K e U f δ hx, hδ, add_zero, e.left_inv (hfU hx)]
  · simp [b9c, hx]
theorem g9k (e : Qp N F) (U : Set M)
    (f : M → N) (δ : M → F) (hfU : MapsTo f U e.source)
    {x : M} (hx : x ∉ tsupport δ) : b9c e U f δ =ᶠ[𝓝 x] f := by
  filter_upwards [(isClosed_tsupport δ).isOpen_compl.mem_nhds hx] with y hy
  exact eIE e U f δ hfU (image_eq_zero_of_notMem_tsupport hy)
theorem mbO (e : Qp N F) {U : Set M}
    (hU : IsOpen U) {f : M → N} {δ : M → F}
    (hf : Qs f) (hδ : Qs δ) (hsupp : tsupport δ ⊆ U)
    (hfU : MapsTo f U e.source)
    (hrange : ∀ x ∈ U, e (f x) + δ x ∈ e.target) :
    Qs (b9c e U f δ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · have jU := ((e.continuousAt (hfU hx)).comp hf.continuousAt).add
      hδ.continuousAt
    have hinv : Qu e.symm (e (f x) + δ x) :=
      e.continuousAt_symm (hrange x hx)
    have hcomp : Qu (fun y => e.symm (e (f y) + δ y)) x :=
      hinv.comp (f := fun y => e (f y) + δ y) jU
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact c7K e U f δ hy
  · exact hf.continuousAt.congr_of_eventuallyEq
      (g9k e U f δ hfU (fun h => hx (hsupp h)))
noncomputable def yv8
    (e : Qp N F) {U : Set M} (hU : IsOpen U)
    (f : C(M, N)) (δ : M → F) (hδ : Qs δ) (hsupp : tsupport δ ⊆ U)
    (hfU : MapsTo f U e.source)
    (hrange : ∀ (t : unitInterval) (x : M), x ∈ U →
      e (f x) + (t : ℝ) • δ x ∈ e.target) :
    f.Homotopy ⟨b9c e U f δ,
      mbO e hU f.continuous hδ hsupp hfU
        (fun x hx => by simpa using hrange 1 x hx)⟩ where
  toFun p := b9c e U f (fun x => (p.1 : ℝ) • δ x) p.2
  continuous_toFun := by
    have hsupport : tsupport (fun p : unitInterval × M => (p.1 : ℝ) • δ p.2) ⊆
        Prod.snd ⁻¹' U :=
      (tsupport_smul_subset_right
        (f := fun p : unitInterval × M => (p.1 : ℝ)) (g := fun p => δ p.2)).trans
        ((tsupport_comp_subset_preimage δ continuous_snd).trans (preimage_mono hsupp))
    exact mbO e (hU.preimage continuous_snd)
      (f.continuous.comp continuous_snd)
      ((continuous_subtype_val.comp continuous_fst).smul (hδ.comp continuous_snd))
      hsupport (fun p hp => hfU hp) (fun p hp => hrange p.1 p.2 hp)
  map_zero_left x := eIE e U f _ hfU (by simp)
  map_one_left x := by
    change b9c e U f (fun y => (1 : ℝ) • δ y) x = b9c e U f δ x
    simp only [one_smul]
end Continuous
section Smooth
variable {E H F K M N : Type*}
  [Qa E] [Qb ℝ E] [Qc H]
  [Qa F] [Qb ℝ F] [Qc K]
  [Qc M] [Qw H M]
  [Qc N] [Qw K N]
  {I : Qz ℝ E H} {J : Qz ℝ F K}
theorem faz
    (e : Qp N F) {U : Set M} (hU : IsOpen U)
    {f : M → N} {δ : M → F} {x : M} (hx : x ∈ U)
    (jU : Jp I 𝓘(ℝ, F) ∞ (fun y => e (f y) + δ y) x)
    (he : Je 𝓘(ℝ, F) J ∞ e.symm e.target)
    (hrange : e (f x) + δ x ∈ e.target) :
    Jp I J ∞ (b9c e U f δ) x := by
  have ywI := (he _ hrange).contMDiffAt (e.open_target.mem_nhds hrange)
  apply (ywI.comp x jU).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  exact c7K e U f δ hy
end Smooth
end PoincareMT.au6.Transport
end
section
open Function Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Convolution Topology ContDiff NNReal
namespace PoincareMT.au6.Transport
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Jb E] [BorelSpace E]
  [Qa F] [Qb ℝ F] [Qt F]
  {μ : Measure E} [μ.IsAddHaarMeasure]
noncomputable def bzT (μ : Measure E)
    (φ : Jh (0 : E)) (f : E → F) : E → F :=
  fun x => (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f : E → F) x
omit [Qt F] in
theorem gmW (φ : Jh (0 : E))
    {f : E → F} (hf : LocallyIntegrable f μ) :
    Qn ℝ ∞ (bzT μ φ f) := by
  exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf
end PoincareMT.au6.Transport
end
section
open Set
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.au6.Transport
variable {E H F K M N : Type*}
  [Qa E] [Qb ℝ E] [Qc H]
  [Qa F] [Qb ℝ F] [Qc K]
  [Qc M] [Qw H M]
  [Qc N] [Qw K N]
  {I : Qz ℝ E H} {J : Qz ℝ F K}
theorem yvp
    {ι : Type*} [Finite ι] (W : ι → Set M)
    (hcover : ∀ x, ∃ i, x ∈ W i)
    (dM : M → M → ℝ≥0∞) (dN : N → N → ℝ≥0∞)
    (yvq : ∀ y, dN y y = 0)
    (yvr : ∀ x y z, dN x z ≤ dN x y + dN y z)
    (f₀ : C(M, N)) {L ε σ : ℝ} (hL : 0 ≤ L)
    (hε : 0 < ε) (hσ : 0 < σ)
    (hf₀ : ∀ x y, dN (f₀ x) (f₀ y) ≤ ENNReal.ofReal L * dM x y)
    (hstep : ∀ (i : ι) (f : C(M, N)) (B : ℝ), 0 ≤ B →
      (∀ x, dN (f x) (f₀ x) < ENNReal.ofReal ε) →
      (∀ x y, dN (f x) (f y) ≤ ENNReal.ofReal B * dM x y) →
      ∀ (s e : ℝ), 0 < s → 0 < e →
        ∃ g : C(M, N),
          (∀ x ∈ W i, Jp I J ∞ g x) ∧
          (∀ x, Jp I J ∞ f x → Jp I J ∞ g x) ∧
          ContinuousMap.Homotopic g f ∧
          (∀ x, dN (g x) (f x) < ENNReal.ofReal e) ∧
          (∀ x y, dN (g x) (g y) ≤ ENNReal.ofReal (B + s) * dM x y)) :
    ∃ g : C(M, N), ContMDiff I J ∞ g ∧ ContinuousMap.Homotopic g f₀ ∧
      (∀ x, dN (g x) (f₀ x) < ENNReal.ofReal ε) ∧
      (∀ x y, dN (g x) (g y) ≤ ENNReal.ofReal (L + σ) * dM x y) := by
  classical
  let := Fintype.ofFinite ι
  have hfinite : ∀ A : Finset ι, ∀ s e : ℝ, 0 < s → 0 < e → e ≤ ε →
      ∃ g : C(M, N),
        (∀ i ∈ A, ∀ x ∈ W i, Jp I J ∞ g x) ∧
        ContinuousMap.Homotopic g f₀ ∧
        (∀ x, dN (g x) (f₀ x) < ENNReal.ofReal e) ∧
        (∀ x y, dN (g x) (g y) ≤ ENNReal.ofReal (L + s) * dM x y) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro s e hs he _
      refine ⟨f₀, by simp, ContinuousMap.Homotopic.refl f₀, ?_, ?_⟩
      · intro x
        rw [yvq]
        exact ENNReal.ofReal_pos.mpr he
      · intro x y
        exact (hf₀ x y).trans (mul_le_mul'
          (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
    | @insert i A hi ih =>
      intro s e hs he heε
      have hs2 : 0 < s / 2 := by linarith
      have he2 : 0 < e / 2 := by linarith
      obtain ⟨f, buX, g81, dxI, aDS⟩ :=
        ih (s / 2) (e / 2) hs2 he2 (by linarith)
      have yvs : ∀ x, dN (f x) (f₀ x) < ENNReal.ofReal ε := fun x =>
        (dxI x).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
      obtain ⟨g, bR6, en0, g9o, d3O, aUM⟩ :=
        hstep i f (L + s / 2) (by linarith) yvs aDS
          (s / 2) (e / 2) hs2 he2
      refine ⟨g, ?_, g9o.trans g81, ?_, ?_⟩
      · intro j hj x hx
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact bR6 x hx
        · exact en0 x (buX j hj x hx)
      · intro x
        calc
          dN (g x) (f₀ x) ≤ dN (g x) (f x) + dN (f x) (f₀ x) :=
            yvr _ _ _
          _ < ENNReal.ofReal (e / 2) + ENNReal.ofReal (e / 2) :=
            ENNReal.add_lt_add (d3O x) (dxI x)
          _ = ENNReal.ofReal e := by
            rw [← ENNReal.ofReal_add he2.le he2.le]
            congr 1
            ring
      · have heq : L + s / 2 + s / 2 = L + s := by ring
        simpa only [heq] using aUM
  obtain ⟨g, bR6, g9o, d3O, aUM⟩ :=
    hfinite Finset.univ σ ε hσ hε le_rfl
  refine ⟨g, ?_, g9o, d3O, aUM⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  exact bR6 i (Finset.mem_univ i) x hi
end PoincareMT.au6.Transport
end
section
open Bundle Filter ContinuousLinearMap
open scoped Topology Manifold ContDiff
namespace PoincareMT.au6.Transport
section yv5
variable {X B₁ B₂ F₁ F₂ : Type*}
  [Qc X] [Qc B₁] [Qc B₂]
  [Qa F₁] [Qb ℝ F₁]
  [Qa F₂] [Qb ℝ F₂]
  {E₁ : B₁ → Type*} {E₂ : B₂ → Type*}
  [Qc (TotalSpace F₁ E₁)] [Qc (TotalSpace F₂ E₂)]
  [∀ x, Qa (E₁ x)] [∀ x, Qj ℝ (E₁ x)]
  [∀ x, Qa (E₂ x)] [∀ x, Qj ℝ (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [Jf F₁ E₁] [Jf F₂ E₂]
  {b₁ : X → B₁} {b₂ : X → B₂}
  {T : ∀ y, E₁ (b₁ y) →L[ℝ] E₂ (b₂ y)} {x : X} {C : ℝ}
theorem yv6
    (hb₁ : Qu b₁ x) (hb₂ : Qu b₂ x)
    (hT : Qu (fun y =>
      inCoordinates F₁ E₁ F₂ E₂ (b₁ x) (b₁ y) (b₂ x) (b₂ y) (T y)) x)
    (hC : ‖T x‖ < C) : ∀ᶠ y in 𝓝 x, ‖T y‖ < C := by
  let t₁ := trivializationAt F₁ E₁ (b₁ x)
  let t₂ := trivializationAt F₂ E₂ (b₂ x)
  have hx₁ : b₁ x ∈ t₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hx₂ : b₂ x ∈ t₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  let D : X → E₁ (b₁ x) →L[ℝ] E₂ (b₂ x) := fun y =>
    (t₂.symmL ℝ (b₂ x)).comp
      ((inCoordinates F₁ E₁ F₂ E₂ (b₁ x) (b₁ y) (b₂ x) (b₂ y) (T y)).comp
        (t₁.continuousLinearMapAt ℝ (b₁ x)))
  have hD : Qu D x := continuousAt_const.clm_comp
    (hT.clm_comp continuousAt_const)
  have hDx : D x = T x := by
    ext v
    simp only [D, inCoordinates, comp_apply]
    rw [t₁.symmL_continuousLinearMapAt hx₁,
      t₂.symmL_continuousLinearMapAt hx₂]
  have aed : ∀ᶠ s : ℝ in 𝓝 0,
      (1 + s) * (‖T x‖ + s) * (1 + s) < C := by
    have hc : Qu (fun s : ℝ => (1 + s) * (‖T x‖ + s) * (1 + s)) 0 := by
      fun_prop
    exact hc.eventually_lt continuousAt_const (by simpa using hC)
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have lgH : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (1 + s) * (‖T x‖ + s) * (1 + s) < C := nhdsWithin_le_nhds aed
  obtain ⟨s, hs, aed⟩ := (hpos.and lgH).exists
  have hr : 1 < 1 + s := by linarith
  have mbN : ∀ᶠ y in 𝓝 x, ‖D y‖ < ‖T x‖ + s :=
    hD.norm.eventually_lt continuousAt_const (by rw [hDx]; linarith)
  have hleft : ∀ᶠ y in 𝓝 x,
      ‖(t₂.symmL ℝ (b₂ y)).comp (t₂.continuousLinearMapAt ℝ (b₂ x))‖ < 1 + s :=
    hb₂.tendsto.eventually
      (eventually_norm_symmL_trivializationAt_comp_self_lt F₂ E₂ (b₂ x) hr)
  have hright : ∀ᶠ y in 𝓝 x,
      ‖(t₁.symmL ℝ (b₁ x)).comp (t₁.continuousLinearMapAt ℝ (b₁ y))‖ < 1 + s :=
    hb₁.tendsto.eventually
      (eventually_norm_symmL_trivializationAt_self_comp_lt F₁ E₁ (b₁ x) hr)
  filter_upwards [mbN, hleft, hright,
    hb₁.preimage_mem_nhds (t₁.open_baseSet.mem_nhds hx₁),
    hb₂.preimage_mem_nhds (t₂.open_baseSet.mem_nhds hx₂)] with y hyD hyl hyr hy₁ hy₂
  let A := (t₂.symmL ℝ (b₂ y)).comp (t₂.continuousLinearMapAt ℝ (b₂ x))
  let B := (t₁.symmL ℝ (b₁ x)).comp (t₁.continuousLinearMapAt ℝ (b₁ y))
  have xg : T y = (A.comp (D y)).comp B := by
    ext v
    simp only [A, B, D, inCoordinates, comp_apply]
    rw [t₁.continuousLinearMapAt_symmL hx₁,
      t₁.symmL_continuousLinearMapAt hy₁,
      t₂.continuousLinearMapAt_symmL hx₂,
      t₂.symmL_continuousLinearMapAt hy₂]
  calc
    ‖T y‖ = ‖(A.comp (D y)).comp B‖ := congrArg norm xg
    _ ≤ (‖A‖ * ‖D y‖) * ‖B‖ :=
      (opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (1 + s) * (‖T x‖ + s) * (1 + s) := by
      gcongr
    _ < C := aed
end yv5
section yv7
variable {E H F K M N : Type*}
  [Qa E] [Qb ℝ E] [Qc H]
  [Qa F] [Qb ℝ F] [Qc K]
  [Qc M] [Qw H M]
  [Qc N] [Qw K N]
  {I : Qz ℝ E H} {J : Qz ℝ F K}
  [IsManifold I 1 M] [IsManifold J 1 N]
  [RiemannianBundle (Qx I : M → Type _)]
  [RiemannianBundle (Qx J : N → Type _)]
  [Jf E (Qx I : M → Type _)]
  [Jf F (Qx J : N → Type _)]
theorem gne
    {f : M → N} {x : M} {C : ℝ} (hf : Jp I J 1 f x)
    (hC : ‖mfderiv I J f x‖ < C) :
    ∀ᶠ y in 𝓝 x, ‖mfderiv I J f y‖ < C := by
  apply yv6 (F₁ := E) (F₂ := F)
    continuousAt_id hf.continuousAt ?_ hC
  simpa +unfoldPartialApp only [inTangentCoordinates, id_eq] using
    (hf.mfderiv_const (m := 0) (by norm_num)).continuousAt
end yv7
end PoincareMT.au6.Transport
end
section
open Set
variable {X : Type*} [Qc X] [LocallyConnectedSpace X]
theorem IsOpen.jZo {F : Set X}
    (hF : IsOpen F) (x : X) :
    frontier (connectedComponentIn F x) ⊆ Fᶜ := by
  intro y hy hyF
  rw [hF.connectedComponentIn.frontier_eq] at hy
  obtain ⟨z, hzY, hzX⟩ := mem_closure_iff.mp hy.1
    (connectedComponentIn F y) hF.connectedComponentIn (mem_connectedComponentIn hyF)
  have hEq : connectedComponentIn F x = connectedComponentIn F y :=
    (connectedComponentIn_eq hzX).trans (connectedComponentIn_eq hzY).symm
  apply hy.2
  rw [hEq]
  exact mem_connectedComponentIn hyF
theorem yus [ConnectedSpace X]
    {S U N P : Set X} (hS : IsClosed S) (hSne : S.Nonempty)
    (hU : IsOpen U) (hSU : S ⊆ U) (ad6 : U \ S = N ∪ P)
    (hN : IsConnected N) (hP : IsConnected P)
    (hSN : S ⊆ closure N) (hSP : S ⊆ closure P)
    (hsep : ¬ IsConnected Sᶜ) :
    ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ IsConnected V ∧ IsConnected W ∧
      P ⊆ V ∧ N ⊆ W ∧ Disjoint V W ∧ V ∪ W = Sᶜ ∧
      frontier V = S ∧ frontier W = S := by
  have hNF : N ⊆ Sᶜ := fun _ hx => (ad6.symm.subset (Or.inl hx)).2
  have hPF : P ⊆ Sᶜ := fun _ hx => (ad6.symm.subset (Or.inr hx)).2
  obtain ⟨n, hn⟩ := hN.nonempty
  obtain ⟨p, hp⟩ := hP.nonempty
  let Cn := connectedComponentIn Sᶜ n
  let Cp := connectedComponentIn Sᶜ p
  have hNC : N ⊆ Cn := hN.isPreconnected.subset_connectedComponentIn hn hNF
  have hPC : P ⊆ Cp := hP.isPreconnected.subset_connectedComponentIn hp hPF
  have nZ : ∀ x ∈ Sᶜ, (U ∩ connectedComponentIn Sᶜ x).Nonempty := by
    intro x hx
    have kZ : connectedComponentIn Sᶜ x ≠ univ := by
      intro heq
      obtain ⟨s, hs⟩ := hSne
      have hsC : s ∈ connectedComponentIn Sᶜ x := heq.symm ▸ mem_univ s
      exact connectedComponentIn_subset Sᶜ x hsC hs
    obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr
      ⟨⟨x, mem_connectedComponentIn hx⟩, kZ⟩
    have hzS : z ∈ S := by
      simpa only [compl_compl] using
        hS.isOpen_compl.jZo x hz
    exact mem_closure_iff.mp (frontier_subset_closure hz) U hU (hSU hzS)
  have fSM : ∀ x ∈ Sᶜ,
      connectedComponentIn Sᶜ x = Cn ∨ connectedComponentIn Sᶜ x = Cp := by
    intro x hx
    obtain ⟨y, hyU, hyC⟩ := nZ x hx
    have hyS := connectedComponentIn_subset Sᶜ x hyC
    have yu7 : y ∈ N ∪ P := ad6.subset ⟨hyU, hyS⟩
    rcases yu7 with hyN | hyP
    · exact Or.inl ((connectedComponentIn_eq hyC).trans
        (connectedComponentIn_eq (hNC hyN)).symm)
    · exact Or.inr ((connectedComponentIn_eq hyC).trans
        (connectedComponentIn_eq (hPC hyP)).symm)
  have hne : Cn ≠ Cp := by
    intro heq
    apply hsep
    have hcover : Sᶜ = Cn := by
      apply subset_antisymm
      · intro x hx
        have hxC : connectedComponentIn Sᶜ x = Cn :=
          (fSM x hx).elim id (fun h => h.trans heq.symm)
        rw [← hxC]
        exact mem_connectedComponentIn hx
      · exact connectedComponentIn_subset Sᶜ n
    rw [hcover]
    exact isConnected_connectedComponentIn_iff.mpr (hNF hn)
  have hdisjoint : Disjoint Cp Cn := by
    apply Set.disjoint_left.mpr
    intro x hxP hxN
    exact hne ((connectedComponentIn_eq hxN).trans (connectedComponentIn_eq hxP).symm)
  have hcover : Cp ∪ Cn = Sᶜ := by
    apply subset_antisymm
    · exact union_subset (connectedComponentIn_subset Sᶜ p)
        (connectedComponentIn_subset Sᶜ n)
    · intro x hx
      rcases fSM x hx with hxn | hxp
      · exact Or.inr (hxn ▸ mem_connectedComponentIn hx)
      · exact Or.inl (hxp ▸ mem_connectedComponentIn hx)
  have afW : ∀ (a : X) (H : Set X), H ⊆ connectedComponentIn Sᶜ a →
      S ⊆ closure H → frontier (connectedComponentIn Sᶜ a) = S := by
    intro a H hHC hSH
    apply subset_antisymm
    · simpa only [compl_compl] using
        hS.isOpen_compl.jZo a
    · intro x hx
      rw [hS.isOpen_compl.connectedComponentIn.frontier_eq]
      exact ⟨closure_mono hHC (hSH hx), fun hxC =>
        connectedComponentIn_subset Sᶜ a hxC hx⟩
  exact ⟨Cp, Cn, hS.isOpen_compl.connectedComponentIn,
    hS.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (hPF hp),
    isConnected_connectedComponentIn_iff.mpr (hNF hn), hPC, hNC, hdisjoint,
    hcover, afW p P hPC hSP, afW n N hNC hSN⟩
end
section
open CategoryTheory Limits
universe w v u
namespace Poincare.Topology
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C]
noncomputable section
variable {X Y : TopCat.{w}}
theorem mbu
    (R : C) (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) R n) := by
  let f : TopCat.{w} := X
  let g : TopCat.{w} := Y
  let F : f ⟶ g := TopCat.ofHom e.toFun
  let G : g ⟶ f := TopCat.ofHom e.invFun
  have hleft : TopCat.Homotopy (F ≫ G) (𝟙 f) := by
    exact Classical.choice e.left_inv
  have hright : TopCat.Homotopy (G ≫ F) (𝟙 g) := by
    exact Classical.choice e.right_inv
  have bxs := SSet.Homotopy.congr_homologyMap hleft.toSSet R n
  have bN6 := SSet.Homotopy.congr_homologyMap hright.toSSet R n
  apply IsIso.mk
  refine ⟨SSet.homologyMap (TopCat.toSSet.map G) R n, ?_, ?_⟩
  · change SSet.homologyMap (TopCat.toSSet.map F) R n ≫
      SSet.homologyMap (TopCat.toSSet.map G) R n = 𝟙 _
    rw [← SSet.homologyMap_comp, ← TopCat.toSSet.map_comp]
    convert bxs using 1
    simp
  · change SSet.homologyMap (TopCat.toSSet.map G) R n ≫
      SSet.homologyMap (TopCat.toSSet.map F) R n = 𝟙 _
    rw [← SSet.homologyMap_comp, ← TopCat.toSSet.map_comp]
    convert bN6 using 1
    simp
noncomputable def yvc
    (R : C) (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    (TopCat.toSSet.obj X).homology R n ≅ (TopCat.toSSet.obj Y).homology R n :=
  @asIso _ _ _ _ (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) R n)
    (mbu R n e)
@[simp]
theorem afnu
    (R : C) (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    (yvc R n e).hom =
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) R n := by
  rfl
end
end Poincare.Topology
end
section
open Set Topology
universe u v
variable {X : Type u} [Qc X]
theorem IsPreconnected.yux
    {A V U : Set X} (hA : IsPreconnected A) (hAc : IsClosed A)
    (hV : IsOpen V) (hU : IsOpen U) (cW : frontier V ⊆ U)
    (kO : Disjoint (A ∩ V) U) (hout : (A \ V).Nonempty) :
    Disjoint A V := by
  have hclosed : IsClosed (A ∩ V) := by
    apply isClosed_of_closure_subset
    intro x hx
    have hxA : x ∈ A := hAc.closure_subset (closure_mono inter_subset_left hx)
    have an3 : x ∈ closure V := closure_mono inter_subset_right hx
    have yu4 : x ∈ Uᶜ :=
      closure_minimal (Set.disjoint_left.mp kO) hU.isClosed_compl hx
    refine ⟨hxA, ?_⟩
    by_contra hxV
    exact yu4 (cW ⟨an3, by simpa only [hV.interior_eq] using hxV⟩)
  have hcover : A ⊆ (A ∩ V) ∪ Vᶜ := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl ⟨hx, hxV⟩
    · exact Or.inr hxV
  have hdisj : Disjoint (A ∩ V) Vᶜ :=
    disjoint_compl_right.mono_left inter_subset_right
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hAc).mp hA
    (A ∩ V) Vᶜ hclosed hV.isClosed_compl hcover hdisj with hin | abY
  · obtain ⟨x, hxA, hxV⟩ := hout
    exact (hxV (hin hxA).2).elim
  · exact Set.disjoint_left.mpr (fun _ hxA hxV => abY hxA hxV)
theorem IsPreconnected.mbv
    {A V : Set X} (hA : IsPreconnected A) (hV : IsOpen V)
    (cW : Disjoint A (frontier V)) (nZ : (A ∩ V).Nonempty) : A ⊆ V := by
  have hcover : A ⊆ closure V ∪ Vᶜ := by
    intro x _
    by_cases hx : x ∈ V
    · exact Or.inl (subset_closure hx)
    · exact Or.inr hx
  have hdisj : A ∩ (closure V ∩ Vᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxA, an3, hxV⟩
    exact Set.disjoint_left.mp cW hxA
      ⟨an3, by simpa only [hV.interior_eq, mem_compl_iff] using hxV⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hA
    (closure V) Vᶜ isClosed_closure hV.isClosed_compl hcover hdisj with hin | hout
  · intro x hx
    by_contra hxV
    exact Set.disjoint_left.mp cW hx
      ⟨hin hx, by simpa only [hV.interior_eq] using hxV⟩
  · obtain ⟨x, hxA, hxV⟩ := nZ
    exact (hout hxA hxV).elim
theorem yuA
    {ι : Type v} {A : Set X} (V : ι → Set X)
    (hV : ∀ i, IsOpen (V i)) (hconn : ∀ i, IsPreconnected (V i))
    (hroot : ∀ i, Disjoint (V i) A)
    (cW : ∀ i, frontier (V i) ⊆ A)
    (hne : ∀ i, (frontier (V i)).Nonempty)
    (hdisj : Pairwise (fun i j => Disjoint (frontier (V i)) (frontier (V j)))) :
    Pairwise (fun i j => Disjoint (V i) (V j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have yu5 : V i ⊆ V j :=
    (hconn i).mbv (hV j)
      ((hroot i).mono_right (cW j)) ⟨x, hxi, hxj⟩
  have yu6 : V j ⊆ V i :=
    (hconn j).mbv (hV i)
      ((hroot j).mono_right (cW i)) ⟨x, hxj, hxi⟩
  have heq := subset_antisymm yu5 yu6
  obtain ⟨z, hz⟩ := hne i
  exact Set.disjoint_left.mp (hdisj hij) hz (heq ▸ hz)
theorem yuC [Ja X]
    {ι : Type v} [Finite ι] {A : Set X} (hA : IsClosed A) (hne : A.Nonempty)
    (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (cW : ∀ i, frontier (V i) ⊆ A)
    (ad6 : ∀ x ∈ frontier A, ∃ i, A ∪ V i ∈ 𝓝 x) :
    A ∪ ⋃ i, V i = univ := by
  let B := A ∪ ⋃ i, V i
  have hclosed : IsClosed B := by
    have heq : B = A ∪ ⋃ i, closure (V i) := by
      apply subset_antisymm
      · exact union_subset_union_right _ (iUnion_mono (fun _ => subset_closure))
      · rintro x (hx | hx)
        · exact Or.inl hx
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          rw [closure_eq_self_union_frontier] at hi
          exact hi.elim (fun hv => Or.inr (mem_iUnion.mpr ⟨i, hv⟩))
            (fun hf => Or.inl (cW i hf))
    rw [heq]
    exact hA.union (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
  have hopen : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x (hx | hx)
    · by_cases hi : x ∈ interior A
      · exact Filter.mem_of_superset (isOpen_interior.mem_nhds hi)
          (fun _ hz => Or.inl (interior_subset hz))
      · have hf : x ∈ frontier A := ⟨subset_closure hx, hi⟩
        obtain ⟨i, hni⟩ := ad6 x hf
        exact Filter.mem_of_superset hni
          (union_subset_union_right _ (subset_iUnion V i))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact Filter.mem_of_superset ((hV i).mem_nhds hi)
        (fun _ hz => Or.inr (mem_iUnion.mpr ⟨i, hz⟩))
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ (hne.mono subset_union_left)
end
section
noncomputable section
open scoped BigOperators
namespace PoincareMT.bJD
def a6L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 2, 1]
def a3j : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]
def byW : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal a3j
theorem fZY (i : Fin 3) : 0 ≤ a3j i := by
  fin_cases i <;> norm_num [a3j]
theorem pWO : ∑ i, a3j i = 2 := by
  norm_num [Fin.sum_univ_succ, a3j]
private theorem ydL
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1) (i j : Fin 3) :
    B i j = byW i j -
      a3j i * ∑ k, (A i k - a6L i k) * B k j := by
  have hD : byW * a6L = 1 := by
    rw [byW, a6L, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext a
    fin_cases a <;> norm_num [a3j]
  have hE : byW * (A - a6L) * B =
      byW - B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hAB, hD,
      Matrix.mul_one, Matrix.one_mul]
  have h := congrFun (congrFun hE i) j
  have hleft : (byW * (A - a6L) * B) i j =
      a3j i * ∑ k, (A i k - a6L i k) * B k j := by
    rw [Matrix.mul_apply]
    simp only [byW, Matrix.diagonal_mul, Matrix.sub_apply,
      Finset.mul_sum, mul_assoc]
  rw [hleft, Matrix.sub_apply] at h
  linarith
theorem jXI
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1) {δ : ℝ}
    (yJ : ∀ i j, |A i j - a6L i j| ≤ δ) (i j : Fin 3) :
    |B i j - byW i j| ≤
      a3j i * δ * ∑ k, |B k j| := by
  rw [ydL A B hAB i j]
  have hsum : |∑ k, (A i k - a6L i k) * B k j| ≤
      δ * ∑ k, |B k j| := by
    calc
      _ ≤ ∑ k, |(A i k - a6L i k) * B k j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, δ * |B k j| := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (yJ i k) (abs_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  simpa only [sub_sub_cancel_left, abs_neg, abs_mul,
    abs_of_nonneg (fZY i), mul_assoc] using
    mul_le_mul_of_nonneg_left hsum (fZY i)
theorem ydM
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1) {δ : ℝ}
    (_hδ : 0 ≤ δ) (cQ : 2 * δ < 1)
    (yJ : ∀ i j, |A i j - a6L i j| ≤ δ) :
    (∑ i, ∑ j, |B i j|) ≤ 2 / (1 - 2 * δ) := by
  let S := ∑ i, ∑ j, |B i j|
  have hentry (i j : Fin 3) : |B i j| ≤ |byW i j| +
      a3j i * δ * ∑ k, |B k j| := by
    have h := abs_add_le (B i j - byW i j)
      (byW i j)
    simp only [sub_add_cancel] at h
    exact h.trans (by linarith [jXI A B hAB yJ i j])
  have hdiag (i : Fin 3) : ∑ j, |byW i j| = a3j i := by
    simp [byW, Matrix.diagonal_apply, apply_ite abs, abs_zero,
      abs_of_nonneg (fZY i)]
  have hrow (i : Fin 3) : (∑ j, |B i j|) ≤
      a3j i + a3j i * δ * S := by
    calc
      _ ≤ ∑ j, (|byW i j| +
          a3j i * δ * ∑ k, |B k j|) :=
        Finset.sum_le_sum fun j _ => hentry i j
      _ = _ := by rw [Finset.sum_add_distrib, hdiag, ← Finset.mul_sum, Finset.sum_comm]
  have hS : S ≤ 2 + 2 * δ * S := by
    calc
      _ ≤ ∑ i, (a3j i + a3j i * δ * S) :=
        Finset.sum_le_sum fun i _ => hrow i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          pWO]
  exact (le_div_iff₀ (by linarith : 0 < 1 - 2 * δ)).mpr (by linarith)
theorem jXK
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1)
    (yJ : ∀ i j, |A i j - a6L i j| ≤ 1 / 100) :
    (∑ i, ∑ j, |B i j|) ≤ 41 / 20 := by
  exact (ydM A B hAB (by norm_num) (by norm_num) yJ).trans
    (by norm_num)
theorem jXL
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1)
    (yJ : ∀ i j, |A i j - a6L i j| ≤ 1 / 100)
    (i j : Fin 3) (hi : i ≠ 2) :
    |B i j - byW i j| ≤ 11 / 1000 := by
  have hw : a3j i = 1 / 2 := by
    fin_cases i
    · norm_num [a3j]
    · norm_num [a3j]
    · exact (hi rfl).elim
  have hcol : (∑ k, |B k j|) ≤ ∑ k, ∑ l, |B k l| := by
    apply Finset.sum_le_sum
    intro k _
    exact Finset.single_le_sum (fun l _ => abs_nonneg (B k l)) (Finset.mem_univ j)
  have h := jXI A B hAB yJ i j
  rw [hw] at h
  have hS := jXK A B hAB yJ
  linarith
end PoincareMT.bJD
end
end
section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.M48
theorem yse {J E : Set ℝ} {f : ℝ → ℝ} {q A : ℝ}
    (hJ : Convex ℝ J) (hne : J.Nontrivial) (hE : E.Finite)
    (hf : Qh ℝ ∞ f J)
    (ordinary : ∀ s ∈ interior J \ E, q < f s →
      ∃ d, Qe f d s ∧ |d| ≤ A * f s ^ 2)
    (t : ℝ) (ht : t ∈ J) (hq : q < f t) :
    ∃ d, Qi f d J t ∧ |d| ≤ A * f t ^ 2 := by
  have hi : (interior J).Nonempty := hJ.nontrivial_iff_nonempty_interior.mp hne
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_convex hJ hi
  let U := interior J \ E
  have hUJ : U ⊆ J := fun _ hs => interior_subset hs.1
  have hdense : J ⊆ closure U := by
    have hEc : Dense Eᶜ := by
      simpa only [sdiff_eq, univ_inter] using
        (dense_univ : Dense (univ : Set ℝ)).sdiff_finite hE
    have hsub : interior J ⊆ closure U :=
      hEc.open_subset_closure_inter isOpen_interior
    have lZ : closure (interior J) ⊆ closure U :=
      closure_minimal hsub isClosed_closure
    rw [hJ.closure_interior_eq_closure_of_nonempty_interior hi] at lZ
    exact subset_closure.trans lZ
  have : NeBot (𝓝[U] t) := mem_closure_iff_nhdsWithin_neBot.mp (hdense ht)
  have hc := (hf.continuousOn t ht).mono hUJ
  have hd := (hf.continuousOn_derivWithin hu (by simp) t ht).mono hUJ
  refine ⟨derivWithin f J t, ((hf t ht).differentiableWithinAt (by simp)).hasDerivWithinAt, ?_⟩
  apply le_of_tendsto_of_tendsto hd.abs (continuousWithinAt_const.mul (hc.pow 2))
  have tW : ∀ᶠ s in 𝓝[U] t, q < f s := hc.eventually (Ioi_mem_nhds hq)
  filter_upwards [self_mem_nhdsWithin, tW] with s hs hqs
  obtain ⟨d, hd, hb⟩ := ordinary s hs hqs
  change |derivWithin f J s| ≤ A * f s ^ 2
  simpa only [hd.hasDerivWithinAt.derivWithin (hu s (hUJ hs))] using hb
end PoincareMT.M48
end
section
open scoped BigOperators
namespace PoincareMT.gDb
theorem p1x
    {E : Type*} [Qa E] [Qj ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (b : Qy ι ℝ E) :
    (∑ i, B (b i) (b i)) =
      LinearMap.trace ℝ E (InnerProductSpace.continuousLinearMapOfBilin B).toLinearMap := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis]
  apply Finset.sum_congr rfl
  intro i _hi
  change B (b i) (b i) = (b.repr (InnerProductSpace.continuousLinearMapOfBilin B (b i))) i
  rw [OrthonormalBasis.repr_apply_apply, real_inner_comm,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
theorem ysN
    {E : Type*} [Qa E] [Qj ℝ E]
    [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (b : Qy ι ℝ E) (c : Qy κ ℝ E) :
    (∑ i, B (b i) (b i)) = ∑ i, B (c i) (c i) := by
  exact (p1x B b).trans (p1x B c).symm
end PoincareMT.gDb
end
section
open Set
namespace PoincareMT.Proofs.wI
private theorem pZp {a b : ℝ} {S : Set ℝ}
    (hab : a ≤ b) (hfinite : (S ∩ Ioc a b).Finite) (Q : ℝ → Prop) (ha : Q a)
    (b8P : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Disjoint S (Ioc s t) → Q s → Q t)
    (bi8 : ∀ t ∈ S ∩ Ioc a b, Q t) : Q b := by
  classical
  by_cases hn : (S ∩ Ioc a b).Nonempty
  · obtain ⟨t, ht, hmax⟩ := (S ∩ Ioc a b).exists_max_image id hfinite hn
    apply b8P t ⟨ht.2.1.le, ht.2.2⟩ b ⟨hab, le_rfl⟩ ht.2.2
    · apply Set.disjoint_left.mpr
      intro s hs hst
      exact (hmax s ⟨hs, ht.2.1.trans hst.1, hst.2⟩).not_gt hst.1
    · exact bi8 t ht
  · apply b8P a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
    · exact Set.disjoint_left.mpr (fun t ht htab => hn ⟨t, ht, htab⟩)
    · exact ha
theorem gJy {a b : ℝ} {S : Set ℝ}
    (hab : a ≤ b) (hfinite : (S ∩ Ioc a b).Finite) (Q : ℝ → Prop) (ha : Q a)
    (b8P : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Disjoint S (Ioc s t) → Q s → Q t)
    (ae3 : ∀ t ∈ S ∩ Ioc a b, (∀ s ∈ Ico a t, Q s) → Q t) :
    Q b := by
  have bi8 : ∀ t ∈ S ∩ Ioc a b, Q t := by
    intro t ht
    refine hfinite.isWF.induction ht ?_
    intro t ht ih
    apply ae3 t ht
    intro s hs
    have hsb : s ≤ b := hs.2.le.trans ht.2.2
    have cQ : (S ∩ Ioc a s).Finite := hfinite.subset
      (fun u hu => ⟨hu.1, hu.2.1, hu.2.2.trans hsb⟩)
    apply pZp hs.1 cQ Q ha
    · intro u hu v hv huv hfree hQu
      exact b8P u ⟨hu.1, hu.2.trans hsb⟩ v ⟨hv.1, hv.2.trans hsb⟩
        huv hfree hQu
    · intro u hu
      exact ih u ⟨hu.1, hu.2.1, hu.2.2.trans hsb⟩ (hu.2.2.trans_lt hs.2)
  exact pZp hab hfinite Q ha b8P bi8
end PoincareMT.Proofs.wI
end
section
open Set
universe u
namespace PoincareMT.Proofs.wI
theorem yiV
    {X : Type u} [Qc X] {clock : X → ℝ} {Z : Set X}
    {a b : ℝ} (lB : MapsTo clock Z (Icc a b))
    (hlocal : ∀ t ∈ Icc a b, ∃ N : Set X, Qm N ∧
      ∃ delta : ℝ, 0 < delta ∧ ∀ z ∈ Z, |clock z - t| < delta → z ∈ N) :
    ∃ K : Set X, Qm K ∧ Z ⊆ K := by
  classical
  choose N hN delta hdelta w7 using (fun t : Icc a b => hlocal t.val t.property)
  let U (t : Icc a b) : Set ℝ := Ioo (t.val - delta t) (t.val + delta t)
  obtain ⟨cover, hcover⟩ := isCompact_Icc.elim_finite_subcover U
    (fun _ => isOpen_Ioo) (by
      intro t ht
      apply mem_iUnion.mpr
      refine ⟨⟨t, ht⟩, ?_⟩
      constructor <;> linarith [hdelta ⟨t, ht⟩])
  refine ⟨⋃ t ∈ cover, N t, cover.isCompact_biUnion (fun t _ => hN t), ?_⟩
  intro z hz
  obtain ⟨t, ht, htime⟩ := mem_iUnion₂.mp (hcover (lB hz))
  apply mem_iUnion₂.mpr
  refine ⟨t, ht, w7 t z hz ?_⟩
  exact abs_lt.mpr ⟨by linarith [htime.1], by linarith [htime.2]⟩
end PoincareMT.Proofs.wI
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.Proofs.wI
theorem yit {f phi : ℝ → ℝ} {t d v : ℝ}
    (jw : Qe phi d t) (heq : phi t = f t)
    (iJ : ∀ᶠ s in 𝓝[>] t, f s ≤ phi s) (hd : d ≤ v) :
    ∀ r, v < r → ∃ᶠ s in 𝓝[>] t, slope f t s < r := by
  intro r hr
  have hslope : ∃ᶠ s in 𝓝[>] t, slope phi t s < r :=
    (jw.hasDerivWithinAt (s := Ici t)).liminf_right_slope_le (hd.trans_lt hr)
  apply (hslope.and_eventually (iJ.and self_mem_nhdsWithin)).mono
  intro s hs
  have hst : t < s := hs.2.2
  apply lt_of_le_of_lt _ hs.1
  rw [slope_def_field, slope_def_field, heq]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hs.2.1 _)
    (sub_pos.mpr hst).le
end PoincareMT.Proofs.wI
end
section
open Set
namespace PoincareMT.Proofs.wI
theorem fWW {a b : ℝ} {events : Set ℝ}
    (hab : a ≤ b) (hfinite : (events ∩ Ioc a b).Finite) (Q : ℝ → Prop)
    (hb : Q b)
    (b8P : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      Disjoint events (Ioc s t) → Q t → Q s)
    (ae3 : ∀ t ∈ events ∩ Ioc a b, Q t →
      ∃ s ∈ Icc a t, s < t ∧ Q s) :
    Q a := by
  classical
  have bi8 : ∀ t ∈ events ∩ Ioc a b, Q t → Q a := by
    intro t ht
    refine hfinite.isWF.induction (P := fun t => Q t → Q a) ht ?_
    intro t ht ih hQt
    obtain ⟨s, hs, hst, hQs⟩ := ae3 t ht hQt
    have hsb : s ≤ b := hs.2.trans ht.2.2
    have cQ : (events ∩ Ioc a s).Finite := hfinite.subset
      (fun u hu => ⟨hu.1, hu.2.1, hu.2.2.trans hsb⟩)
    by_cases hn : (events ∩ Ioc a s).Nonempty
    · obtain ⟨u, hu, hmax⟩ := (events ∩ Ioc a s).exists_max_image id cQ hn
      have hfree : Disjoint events (Ioc u s) := by
        apply Set.disjoint_left.mpr
        intro v hv hvI
        exact (hmax v ⟨hv, hu.2.1.trans hvI.1, hvI.2⟩).not_gt hvI.1
      exact ih u ⟨hu.1, hu.2.1, hu.2.2.trans hsb⟩ (hu.2.2.trans_lt hst)
        (b8P u ⟨hu.2.1.le, hu.2.2.trans hsb⟩ s ⟨hs.1, hsb⟩
          hu.2.2 hfree hQs)
    · exact b8P a ⟨le_rfl, hab⟩ s ⟨hs.1, hsb⟩ hs.1
        (Set.disjoint_left.mpr (fun u hu huI => hn ⟨u, hu, huI⟩)) hQs
  by_cases hn : (events ∩ Ioc a b).Nonempty
  · obtain ⟨t, ht, hmax⟩ := (events ∩ Ioc a b).exists_max_image id hfinite hn
    have hfree : Disjoint events (Ioc t b) := by
      apply Set.disjoint_left.mpr
      intro s hs hsI
      exact (hmax s ⟨hs, ht.2.1.trans hsI.1, hsI.2⟩).not_gt hsI.1
    exact bi8 t ht
      (b8P t ⟨ht.2.1.le, ht.2.2⟩ b ⟨hab, le_rfl⟩ ht.2.2 hfree hb)
  · exact b8P a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
      (Set.disjoint_left.mpr (fun t ht htI => hn ⟨t, ht, htI⟩)) hb
end PoincareMT.Proofs.wI
end
section
open Set Filter
open scoped Topology NNReal
universe u v
namespace PoincareMT.Proofs.wI
theorem ymO
    {E : Type u} [PseudoMetricSpace E] {ι : Type v}
    {S : Set E} {f : E → ℝ} {g : ι → E → ℝ} {K : ℝ≥0}
    (j4 : ∀ z ∈ S, ∀ i, f z ≤ g i z)
    (cek : ∀ z ∈ S, ∃ i, f z = g i z)
    (zO : ∀ i, Jm K (g i) S) : Jm K f S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  obtain ⟨i, hi⟩ := cek z hz
  obtain ⟨j, hj⟩ := cek w hw
  have pZT := (zO i).dist_le_mul z hz w hw
  have pZU := (zO j).dist_le_mul z hz w hw
  rw [Real.dist_eq] at pZT pZU ⊢
  have hzi := j4 z hz j
  have hwi := j4 w hw i
  have hleft := (abs_le.mp pZT).1
  have hright := (abs_le.mp pZU).2
  apply abs_le.mpr
  constructor <;> linarith
theorem ymP
    {E : Type u} [Qa E] [Qb ℝ E]
    {ι : Type v} [Finite ι] {f : E → ℝ} {g : ι → E → ℝ}
    {z : E} {N : Set E} (hN : N ∈ 𝓝 z)
    (j4 : ∀ w ∈ N, ∀ i, f w ≤ g i w)
    (cek : ∀ w ∈ N, ∃ i, f w = g i w)
    (hsm : ∀ i, Ql ℝ 1 (g i) z) :
    ∃ S : Set E, IsOpen S ∧ z ∈ S ∧ S ⊆ N ∧
      ∃ K : ℝ≥0, Jm K f S := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose K U hU zO using fun i => (hsm i).exists_lipschitzOnWith
  let C : ℝ≥0 := Finset.univ.sup K
  have hK (i : ι) : K i ≤ C := Finset.le_sup (Finset.mem_univ i)
  have agh : N ∩ ⋂ i, U i ∈ 𝓝 z :=
    inter_mem hN (Filter.iInter_mem.mpr hU)
  obtain ⟨S, hSsub, hS, hzS⟩ := mem_nhds_iff.mp agh
  have hSN : S ⊆ N := fun _ hw => (hSsub hw).1
  refine ⟨S, hS, hzS, hSN, C, ?_⟩
  exact ymO
    (fun w hw => j4 w (hSN hw)) (fun w hw => cek w (hSN hw))
    (fun i => ((zO i).mono (fun w hw => mem_iInter.mp (hSsub hw).2 i)).weaken (hK i))
end PoincareMT.Proofs.wI
end
section
open scoped BigOperators
theorem Fintype.iBA {I V : Type*} [Fintype I] [AddCommMonoid V]
    (f : (Fin 4 → I) → V) :
    ∑ a, f a = ∑ i, ∑ j, ∑ k, ∑ l, f ![i, j, k, l] := by
  classical
  let e : (I × I × I × I) ≃ (Fin 4 → I) :=
    { toFun := fun a => ![a.1, a.2.1, a.2.2.1, a.2.2.2]
      invFun := fun a => (a 0, a 1, a 2, a 3)
      left_inv := fun _ => rfl
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl
namespace PoincareMT.M45
theorem yrd {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : I → K → ℝ) (B : J → K → ℝ) :
    (∑ i, ∑ j, (∑ k, A i k * B j k) ^ 2) ≤
      (∑ i, ∑ k, A i k ^ 2) * (∑ j, ∑ k, B j k ^ 2) := by
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * (∑ k, B j k ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (B j)
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
theorem jY0 {I : Type*} [Fintype I]
    (R B : I → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hR : ∑ i, R i ^ 2 = N ^ 2) (hB : ∑ i, B i ^ 2 ≤ N ^ 4) :
    |∑ i, R i * B i| ≤ N ^ 3 := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ R B
  rw [hR] at hCS
  have hbound := hCS.trans (mul_le_mul_of_nonneg_left hB (sq_nonneg N))
  have hsq : |∑ i, R i * B i| ^ 2 ≤ (N ^ 3) ^ 2 := by
    rw [sq_abs]
    nlinarith only [hbound]
  nlinarith only [hsq, abs_nonneg (∑ i, R i * B i), pow_nonneg hN 3]
theorem yre {I : Type*} [Fintype I]
    (R B₁ B₂ B₃ B₄ : I → ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hR : ∑ i, R i ^ 2 = N ^ 2)
    (h₁ : ∑ i, B₁ i ^ 2 ≤ N ^ 4) (h₂ : ∑ i, B₂ i ^ 2 ≤ N ^ 4)
    (h₃ : ∑ i, B₃ i ^ 2 ≤ N ^ 4) (h₄ : ∑ i, B₄ i ^ 2 ≤ N ^ 4) :
    4 * (∑ i, R i * (B₁ i - B₂ i - B₃ i + B₄ i)) ≤ 16 * N ^ 3 := by
  have h1 := abs_le.mp (jY0 R B₁ hN hR h₁)
  have h2 := abs_le.mp (jY0 R B₂ hN hR h₂)
  have h3 := abs_le.mp (jY0 R B₃ hN hR h₃)
  have h4 := abs_le.mp (jY0 R B₄ hN hR h₄)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith
theorem yrf {I : Type*} [Fintype I]
    (R : I → I → I → I → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, (∑ p, ∑ q, R i p j q * R k p l q) ^ 2) ≤
      (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) ^ 2 := by
  have h := yrd
    (fun (i p : I × I) => R i.1 p.1 i.2 p.2)
    (fun (i p : I × I) => R i.1 p.1 i.2 p.2)
  simp only [Fintype.sum_prod_type] at h
  have heq : (∑ i, ∑ j, ∑ p, ∑ q, R i p j q ^ 2) =
      ∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [heq] at h
  simpa only [pow_two] using h
end PoincareMT.M45
end
section
open Set
namespace Poincare.Topology
variable {X : Type*} [Qc X]
theorem maG
    {K V : Set X} (hK : IsClosed K) (hV : IsPreconnected V)
    (kO : Disjoint V (frontier K)) : V ⊆ interior K ∨ V ⊆ Kᶜ := by
  apply IsPreconnected.subset_or_subset isOpen_interior hK.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) _ hV
  intro x hx
  by_cases hxK : x ∈ K
  · left
    by_contra hnot
    exact Set.disjoint_left.mp kO hx
      ((mem_frontier_iff_notMem_interior hxK).mpr hnot)
  · exact Or.inr hxK
theorem ypU [Ja X]
    {K U V W : Set X} (hK : IsClosed K) (hU : IsOpen U)
    (hinterior : (interior K).Nonempty) (kZ : K ≠ univ)
    (fq : frontier K ⊆ U) (hcover : U ⊆ V ∪ frontier K ∪ W)
    (hV : IsPreconnected V) (hW : IsPreconnected W)
    (hVB : Disjoint V (frontier K)) (hWB : Disjoint W (frontier K)) :
    (V ⊆ interior K ∧ W ⊆ Kᶜ) ∨ (V ⊆ Kᶜ ∧ W ⊆ interior K) := by
  have afW : (frontier K).Nonempty := nonempty_frontier_iff.mpr
    ⟨hinterior.mono interior_subset, kZ⟩
  have yra (hVK : V ⊆ interior K) (hWK : W ⊆ interior K) : False := by
    have hUK : U ⊆ K := by
      intro x hx
      rcases hcover hx with (hx | hx) | hx
      · exact interior_subset (hVK hx)
      · exact hK.frontier_subset hx
      · exact interior_subset (hWK hx)
    obtain ⟨x, hx⟩ := afW
    exact hx.2 (interior_maximal hUK hU (fq hx))
  have yrb (hVK : V ⊆ Kᶜ) (hWK : W ⊆ Kᶜ) : False := by
    have hdisjoint : Disjoint U (interior K) := by
      apply Set.disjoint_left.mpr
      intro x hx hxK
      rcases hcover hx with (hx | hx) | hx
      · exact hVK hx (interior_subset hxK)
      · exact hx.2 hxK
      · exact hWK hx (interior_subset hxK)
    have yrc : interior K ≠ univ := by
      intro h
      exact kZ (eq_univ_of_univ_subset (h ▸ interior_subset))
    obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hinterior, yrc⟩
    exact Set.disjoint_left.mp (hdisjoint.closure_right hU)
      (fq (frontier_interior_subset hx)) (frontier_subset_closure hx)
  rcases maG hK hV hVB with hVK | hVK
  · rcases maG hK hW hWB with hWK | hWK
    · exact (yra hVK hWK).elim
    · exact Or.inl ⟨hVK, hWK⟩
  · rcases maG hK hW hWB with hWK | hWK
    · exact Or.inr ⟨hVK, hWK⟩
    · exact (yrb hVK hWK).elim
end Poincare.Topology
end
section
open scoped ContDiff Topology
namespace PoincareMT.adY
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
theorem xkY (L : E ≃L[ℝ] E)
    (f : E → F) (x : E) (j : ℕ) :
    iteratedFDeriv ℝ j (f ∘ L) x =
      (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap
        (fun _ => L.toContinuousLinearMap) := by
  have h := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (Set.mem_univ (L x)) j
  simpa only [Set.preimage_univ, iteratedFDerivWithin_univ] using h
theorem xkZ (f : E → F) {a : ℝ}
    (ha : a ≠ 0) (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (a • y)) x‖ ≤
      |a| ^ j * ‖iteratedFDeriv ℝ j f (a • x)‖ := by
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  have hL (y : E) : L y = a • y := rfl
  have hnorm : ‖L.toContinuousLinearMap‖ ≤ |a| := by
    apply L.toContinuousLinearMap.opNorm_le_bound (abs_nonneg a)
    intro y
    change ‖a • y‖ ≤ |a| * ‖y‖
    rw [norm_smul, Real.norm_eq_abs]
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ _
  rw [xkY]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * ‖L.toContinuousLinearMap‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ j f (L x)).norm_compContinuousLinearMap_le
          (fun _ => L.toContinuousLinearMap)
    _ ≤ ‖iteratedFDeriv ℝ j f (L x)‖ * |a| ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm j) (norm_nonneg _)
    _ = _ := by rw [hL, mul_comm]
theorem xky {f : E → F} {a b : ℝ} {x : E} {j m : ℕ}
    (ha : 0 < a) (ha2 : a ≤ 2) (hf : Ql ℝ ∞ f (a • x))
    (hb : 0 ≤ b) (nQ : ‖iteratedFDeriv ℝ j f (a • x)‖ ≤ b) (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun y => a ^ 2 • f (a • y)) x‖ ≤ (2 : ℝ) ^ (m + 2) * b := by
  have hcomp : Ql ℝ ∞ (fun y => f (a • y)) x :=
    hf.comp x (contDiffAt_id.const_smul a)
  rw [iteratedFDeriv_const_smul_apply' (hcomp.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a)]
  calc
    _ ≤ a ^ 2 * (|a| ^ j * ‖iteratedFDeriv ℝ j f (a • x)‖) :=
      mul_le_mul_of_nonneg_left (xkZ f ha.ne' x j) (sq_nonneg a)
    _ ≤ a ^ 2 * (a ^ j * b) := by
      rw [abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left nQ (pow_nonneg ha.le _)) (sq_nonneg a)
    _ = a ^ (j + 2) * b := by rw [pow_add]; ring
    _ ≤ (2 : ℝ) ^ (j + 2) * b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha2 _) hb
    _ ≤ (2 : ℝ) ^ (m + 2) * b := by gcongr; norm_num
end PoincareMT.adY
end
section
namespace PoincareMT.adY
theorem xgl {t R bGl X eUD : ℝ}
    (jR7 : 0 ≤ bGl) (hR : R ≤ bGl) (pBQ : 0 < eUD) (hX : eUD ≤ X)
    (ab5 : 0 < X → 2 * X * (Real.log X + Real.log (1 + t) - 3) ≤ R) :
    2 * eUD * (Real.log eUD + Real.log (1 + t) - 3) ≤ bGl := by
  by_cases xg : Real.log eUD + Real.log (1 + t) - 3 ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * eUD) xg).trans jR7
  · have cBf : 0 < X := lt_of_lt_of_le pBQ hX
    have hlog : Real.log eUD ≤ Real.log X := Real.log_le_log pBQ hX
    have hprod : 2 * eUD * (Real.log eUD + Real.log (1 + t) - 3) ≤
        2 * X * (Real.log X + Real.log (1 + t) - 3) :=
      mul_le_mul (by linarith) (by linarith) (le_of_lt (lt_of_not_ge xg))
        (by positivity)
    exact hprod.trans ((ab5 cBf).trans hR)
theorem xgj {t R : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ R) :
    -6 / (1 + 4 * t) ≤ R :=
  (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-6 : ℝ) ≤ 0)
    (by linarith : 0 ≤ 1 + 4 * t)).trans hR
end PoincareMT.adY
end
section
open scoped ContDiff
namespace PoincareMT.adY
noncomputable def aPf (C q epsilon s : ℝ) : ℝ :=
  C * epsilon * expNegInvGlue (s / q)
theorem gGS (C q epsilon : ℝ) :
    Qn ℝ ∞ (aPf C q epsilon) :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const q))
theorem lUn {C q epsilon s : ℝ} (hq : 0 < q) (hs : s ≤ 0) :
    aPf C q epsilon s = 0 := by
  rw [aPf, expNegInvGlue.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hs hq.le), mul_zero]
theorem xgy {C q epsilon s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    aPf C q epsilon s = C * epsilon * Real.exp (-q / s) := by
  have hsq : ¬ s / q ≤ 0 := not_le.mpr (div_pos hs hq)
  simp only [aPf, expNegInvGlue, if_neg hsq, inv_div]
  rw [neg_div]
theorem xhb {C q epsilon : ℝ}
    (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon) (s : ℝ) :
    0 ≤ aPf C q epsilon s :=
  mul_nonneg (mul_nonneg hC hepsilon) (expNegInvGlue.nonneg _)
theorem pBY {C q epsilon s : ℝ}
    (hC : 0 < C) (hq : 0 < q) (hepsilon : 0 < epsilon) (hs : 0 < s) :
    0 < aPf C q epsilon s :=
  mul_pos (mul_pos hC hepsilon) (expNegInvGlue.pos_of_pos (div_pos hs hq))
noncomputable def aAf (C q epsilon s : ℝ) : ℝ :=
  Real.exp (-2 * aPf C q epsilon s)
theorem xhc (C q epsilon : ℝ) :
    Qn ℝ ∞ (aAf C q epsilon) :=
  (contDiff_const.mul (gGS C q epsilon)).exp
theorem jSm (C q epsilon s : ℝ) :
    0 < aAf C q epsilon s := Real.exp_pos _
theorem pCj {C q epsilon : ℝ}
    (hC : 0 ≤ C) (hepsilon : 0 ≤ epsilon) (s : ℝ) :
    aAf C q epsilon s ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hf := xhb (q := q) hC hepsilon s
  linarith
theorem xhd {C q epsilon s : ℝ}
    (hq : 0 < q) (hs : s ≤ 0) : aAf C q epsilon s = 1 := by
  simp [aAf, lUn hq hs]
noncomputable def chG (s : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * s - 5 / 2)
theorem iuw : Qn ℝ ∞ chG :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))
theorem xhe (s : ℝ) : 0 ≤ chG s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)
theorem xhf (s : ℝ) : chG s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)
theorem lUm {s : ℝ} (hs : s ≤ 5 / 4) : chG s = 1 := by
  rw [chG, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
theorem lUs {s : ℝ} (hs : 7 / 4 ≤ s) : chG s = 0 := by
  rw [chG, Real.smoothTransition.one_of_one_le (by linarith), sub_self]
noncomputable def ddk (A r s : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * (s - (A - 3 * r / 4)) / r)
theorem pCk (A r : ℝ) : Qn ℝ ∞ (ddk A r) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const r))
theorem pCl (A r s : ℝ) : 0 ≤ ddk A r s :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)
theorem pCm (A r s : ℝ) : ddk A r s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)
theorem pCn {A r s : ℝ} (hr : 0 < r) (hs : s ≤ A - 3 * r / 4) :
    ddk A r s = 1 := by
  rw [ddk, Real.smoothTransition.zero_of_nonpos ?_, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
theorem pCo {A r s : ℝ} (hr : 0 < r) (hs : A - r / 2 ≤ s) :
    ddk A r s = 0 := by
  rw [ddk, Real.smoothTransition.one_of_one_le ?_, sub_self]
  apply (le_div_iff₀ hr).mpr
  linarith
end PoincareMT.adY
end
section
open Filter MeasureTheory
open scoped ENNReal
namespace ENNReal
theorem yJ4 {ι κ : Type*} {l : Filter ι} [IsCountablyGenerated l]
    (f : ι → κ → ℝ≥0∞) :
    (∑' k, liminf (fun t => f t k) l) ≤ liminf (fun t => ∑' k, f t k) l := by
  let : Jb κ := ⊤
  simpa only [lintegral_count] using
    (lintegral_liminf_le (μ := Measure.count) (f := f) (u := l)
      (fun _ => measurable_from_top))
end ENNReal
end
