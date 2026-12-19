/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors
Copyright (c) 2025 Yizheng Zhu. All rights reserved. -/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Data.Set.UnionLift
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.Connected.TotallyDisconnected
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => AddCircle
local notation:max "Qd" => HasDerivAt
local notation:max "Qe" => Continuous
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => TopologicalSpace
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => IntervalIntegrable
local notation:max "Qj" => ContDiff
local notation:max "Qk" => InnerProductSpace
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => ContDiffAt
local notation:max "Qn" => HasFDerivAt
local notation:max "Qo" => MeasurableSpace
local notation:max "Qp" => CompleteSpace
local notation:max "Qq" => HasCompactSupport
local notation:max "Qr" => AbsolutelyContinuousOnInterval
local notation:max "Qs" => DifferentiableAt
local notation:max "Qt" => IsCompact
local notation:max "Qu" => NontriviallyNormedField
local notation:max "Qv" => MeasurableSet
local notation:max "Qw" => Measurable
local notation:max "Qx" => ContinuousAt
local notation:max "Qy" => StrictMono
local notation:max "Qz" => IsCompactOperator
local notation:max "Ja" => PseudoMetricSpace
local notation:max "Jb" => OpenPartialHomeomorph
local notation:max "Jc" => MonotoneOn
local notation:max "Jd" => AntitoneOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
noncomputable section
open MeasureTheory Set
open scoped Topology ENNReal
namespace PoincareMT.r7p
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem adW4 {F : E → E} {U K : Set E}
    (hU : IsOpen U) (hF : Ql ℝ 1 F U) (hK : Qt K) (hKU : K ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ A : Set E, Qv A → A ⊆ K →
      volume (F '' A) ≤ ENNReal.ofReal B * volume A := by
  have hdet : Qh (fun x => |(fderiv ℝ F x).det|) U :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen hU (by norm_num))).abs
  obtain ⟨B, hB⟩ := hK.bddAbove_image (hdet.mono hKU)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro A hA hAK
  calc
    volume (F '' A) ≤ ∫⁻ x in A, ENNReal.ofReal |(fderiv ℝ F x).det| := by
      apply addHaar_image_le_lintegral_abs_det_fderiv volume hA
      intro x hx
      exact (((hF.differentiableOn (by norm_num)) x (hKU (hAK hx))).differentiableAt
        (hU.mem_nhds (hKU (hAK hx)))).hasFDerivAt.hasFDerivWithinAt
    _ ≤ ∫⁻ _x in A, ENNReal.ofReal (max B 0) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      exact ENNReal.ofReal_le_ofReal ((hB (mem_image_of_mem _ (hAK hx))).trans (le_max_left _ _))
    _ = _ := by simp
end PoincareMT.r7p
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory FourierTransform
open scoped Topology BoundedContinuousFunction
namespace PoincareMT.gtD
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
abbrev cmM (n : ℕ) := Lp ℂ 2 (volume : Measure (Qf ℝ (Fin n)))
abbrev adXm (n : ℕ) := Lp ℂ 1 (volume : Measure (Qf ℝ (Fin n)))
def g3a (w : cmM n) : cmM n →L[ℂ] adXm n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1 w
theorem r7u (w u : cmM n) :
    g3a w u =ᵐ[volume] (fun x => w x * u x) :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder w u
theorem adXn (w u : cmM n) :
    ‖g3a w u‖ ≤ ‖w‖ * ‖u‖ := by
  calc
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖w‖ * ‖u‖ :=
      (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le w u
    _ ≤ 1 * ‖w‖ * ‖u‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℂ ℂ) (norm_nonneg w))
      (norm_nonneg u)
    _ = _ := by rw [one_mul]
def ny5 (w : cmM n) : cmM n →L[ℂ] E →ᵇ ℂ :=
  (Real.Lp.fourierTransformInvCLM E ℂ).comp (g3a w)
theorem r7v (w u : cmM n) (x : E) :
    ny5 w u x = 𝓕⁻ (fun y => w y * u y) x := by
  change Real.Lp.fourierTransformInvCLM E ℂ (g3a w u) x = _
  rw [Real.Lp.fourierTransformInvCLM_apply, Real.Lp.fourierTransformInv_apply]
  exact Real.fourierInv_congr_ae (r7u w u) x
theorem adXo (w u : cmM n) {f : E → ℂ}
    (hf : Qe f) (hfi : Integrable f) (hF : Integrable (𝓕 f))
    (jU : (fun y => w y * u y) =ᵐ[volume] 𝓕 f) :
    (ny5 w u : E → ℂ) = f := by
  funext x
  rw [r7v]
  exact (Real.fourierInv_congr_ae jU x).trans
    (hfi.fourierInv_fourier_eq hF hf.continuousAt)
def cFB (s : ℝ) (x : E) : ℝ := (1 + ‖x‖ ^ 2) ^ (-s / 2)
theorem ny6 (s : ℝ) (x : E) : 0 < cFB s x := by
  unfold cFB
  positivity
theorem ny7 (s : ℝ) : Qe (cFB (n := n) s) := by
  unfold cFB
  apply (continuous_const.add (continuous_norm.pow 2)).rpow_const
  intro x
  exact Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2))
theorem r7w {s : ℝ} (hs : (n : ℝ) < 2 * s) :
    MemLp (cFB (n := n) s) 2 volume := by
  apply (memLp_two_iff_integrable_sq (μ := (volume : Measure E))
    (ny7 s).aestronglyMeasurable).mpr
  have hint : Integrable (fun x : E => (1 + ‖x‖ ^ 2) ^ (-(2 * s) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hs)
  apply hint.congr
  filter_upwards with x
  unfold cFB
  rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)]
  congr 1
  ring
def ny8 {s : ℝ} (hs : (n : ℝ) < 2 * s) : cmM n :=
  (r7w hs).ofReal.toLp (fun x => (cFB s x : ℂ))
theorem r7x {s : ℝ} (hs : (n : ℝ) < 2 * s) :
    ny8 hs =ᵐ[volume] (fun x : E => (cFB s x : ℂ)) :=
  (r7w hs).ofReal.coeFn_toLp
def fAH {s : ℝ} (hs : (n : ℝ) < 2 * s) : cmM n →L[ℂ] E →ᵇ ℂ :=
  ny5 (ny8 hs)
theorem adXp {s : ℝ} (hs : (n : ℝ) < 2 * s)
    (u : cmM n) (x : E) :
    fAH hs u x = 𝓕⁻ (fun y => (cFB s y : ℂ) * u y) x := by
  rw [fAH, r7v]
  apply Real.fourierInv_congr_ae _ x
  filter_upwards [r7x hs] with y hy
  rw [hy]
theorem adW8 {s : ℝ} (hs : (n : ℝ) < 2 * s)
    (u : cmM n) {f : E → ℂ} (hf : Qe f)
    (hfi : Integrable f) (hF : Integrable (𝓕 f))
    (jU : (fun y => (cFB s y : ℂ) * u y) =ᵐ[volume] 𝓕 f) :
    (fAH hs u : E → ℂ) = f := by
  apply adXo (ny8 hs) u hf hfi hF
  filter_upwards [r7x hs, jU] with y hy hc
  rw [hy, hc]
def jIn {s : ℝ} (hs : (n : ℝ) < 2 * s) :
    cmM n →L[ℝ] E →ᵇ ℝ :=
  (Complex.reCLM.compLeftContinuousBounded E).comp ((fAH hs).restrictScalars ℝ)
@[simp] theorem adXh {s : ℝ} (hs : (n : ℝ) < 2 * s)
    (u : cmM n) (x : E) :
    jIn hs u x = (fAH hs u x).re := rfl
end PoincareMT.gtD
end
end
section
open Set Metric Filter
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.dO1
universe u v
variable (K : Type v) [Qg K] [CompactSpace K]
  {E F : Type u} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
def c9g (A : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun s => A s (h s), A.continuous.clm_apply h.continuous⟩
      map_add' := by intros; ext s; simp
      map_smul' := by intros; ext s; simp }
    ‖A‖ (fun h => (ContinuousMap.norm_le _ (by positivity)).mpr fun s => by
      exact (A s).le_opNorm (h s) |>.trans
        (mul_le_mul (A.norm_coe_le_norm s) (h.norm_coe_le_norm s)
          (norm_nonneg (h s)) (norm_nonneg A)))
@[simp] theorem qgh (A : C(K, E →L[ℝ] F))
    (h : C(K, E)) (s : K) : c9g K A h s = A s (h s) := rfl
theorem adYq (A : C(K, E →L[ℝ] F)) :
    ‖c9g K A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro h
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  exact (A s).le_opNorm (h s) |>.trans
    (mul_le_mul (A.norm_coe_le_norm s) (h.norm_coe_le_norm s)
      (norm_nonneg (h s)) (norm_nonneg A))
def lB0 :
    C(K, E →L[ℝ] F) →L[ℝ] (C(K, E) →L[ℝ] C(K, F)) :=
  LinearMap.mkContinuous
    { toFun := c9g K
      map_add' := by intros; ext h s; simp
      map_smul' := by intros; ext h s; simp }
    1 (fun A => by simpa using adYq K A)
@[simp] theorem v4Z (A : C(K, E →L[ℝ] F)) :
    lB0 K A = c9g K A := rfl
set_option backward.isDefEq.respectTransparency false in
theorem mlN (f : C(E, F)) (f' : C(E, E →L[ℝ] F))
    (hf : ∀ x, Qn f (f' x) x) (u : C(K, E)) :
    Qn (fun v : C(K, E) => f.comp v)
      (c9g K (f'.comp u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, lZ⟩ := (Metric.continuousAt_iff
    (f := fun v : C(K, E) => f'.comp v) (a := u)).mp
      (f'.continuous_postcomp (X := K)).continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro s
  have heval : ‖(ContinuousMap.evalCLM ℝ s : C(K, E) →L[ℝ] E)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro h
    simpa using h.norm_coe_le_norm s
  have hbound : ∀ z ∈ ball u δ,
      ‖(f' (z s)).comp (ContinuousMap.evalCLM ℝ s) -
        (f' (u s)).comp (ContinuousMap.evalCLM ℝ s)‖ ≤ ε := by
    intro z hz
    have aaL : ‖f' (z s) - f' (u s)‖ ≤ ε := by
      have h := (f'.comp z - f'.comp u).norm_coe_le_norm s
      have hnorm : ‖f'.comp z - f'.comp u‖ < ε := by
        have hdist := lZ (mem_ball.mp hz)
        rw [dist_eq_norm (f'.comp z) (f'.comp u)] at hdist
        exact hdist
      exact h.trans hnorm.le
    calc
      ‖(f' (z s)).comp (ContinuousMap.evalCLM ℝ s) -
          (f' (u s)).comp (ContinuousMap.evalCLM ℝ s)‖ =
          ‖(f' (z s) - f' (u s)).comp (ContinuousMap.evalCLM ℝ s)‖ := rfl
      _ ≤ ‖f' (z s) - f' (u s)‖ *
          ‖(ContinuousMap.evalCLM ℝ s : C(K, E) →L[ℝ] E)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ε * 1 := mul_le_mul aaL heval (norm_nonneg _) hε.le
      _ = ε := mul_one ε
  have awd := (convex_ball u δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun z : C(K, E) => f (z s))
    (f' := fun z => (f' (z s)).comp (ContinuousMap.evalCLM ℝ s))
    (φ := (f' (u s)).comp (ContinuousMap.evalCLM ℝ s))
    (fun z _ => by
      have h := (hf (z s)).comp z
        ((ContinuousMap.evalCLM ℝ s : C(K, E) →L[ℝ] E).hasFDerivAt (x := z))
      simpa only [Function.comp_def, ContinuousMap.evalCLM_apply] using
        h.hasFDerivWithinAt (s := ball u δ))
    hbound (mem_ball_self hδ) hv
  simpa only [ContinuousMap.sub_apply, ContinuousMap.comp_apply,
    qgh, ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply] using awd
theorem mlO (k : ℕ) (f : C(E, F))
    (hf : Qj ℝ k (f : E → F)) :
    Qj ℝ k (fun u : C(K, E) => f.comp u) := by
  induction k generalizing F with
  | zero => exact contDiff_zero.mpr (f.continuous_postcomp (X := K))
  | succ k ih =>
    obtain ⟨f', hf', hder⟩ := contDiff_succ_iff_hasFDerivAt.mp hf
    let A : C(E, E →L[ℝ] F) := ⟨f', hf'.continuous⟩
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨fun u => c9g K (A.comp u), ?_, ?_⟩
    · exact (lB0 K).contDiff.comp (ih A hf')
    · intro u
      exact mlN K f A hder u
theorem h1E {k : ℕ∞} (f : C(E, F))
    (hf : Qj ℝ k (f : E → F)) :
    Qj ℝ k (fun u : C(K, E) => f.comp u) := by
  apply contDiff_iff_forall_nat_le.mpr
  intro m hm
  exact mlO K m f ((contDiff_iff_forall_nat_le.mp hf) m hm)
theorem gCb (f : C(E, F)) (hf : Qj ℝ ∞ (f : E → F)) :
    Qj ℝ ∞ (fun u : C(K, E) => f.comp u) :=
  h1E K f hf
end PoincareMT.dO1
end
end
section
namespace PoincareMT
open Filter Set
open MeasureTheory
open scoped ENNReal NNReal _root_.Topology
theorem adYp
    {E : Type*} [MetricSpace E] [Qp E]
    (center : E) {radius : ℝ} (hr : 0 ≤ radius) (F : E → E)
    {K : ℝ≥0}
    (hF : MapsTo F (Metric.closedBall center radius)
      (Metric.closedBall center radius))
    (hK : ContractingWith K
      (Set.MapsTo.restrict F (Metric.closedBall center radius)
        (Metric.closedBall center radius) hF)) :
    ∃ y ∈ Metric.closedBall center radius, Function.IsFixedPt F y ∧
      Tendsto (fun m : ℕ ↦ F^[m] center) atTop (𝓝 y) ∧
        ∀ m : ℕ,
          edist (F^[m] center) y ≤
            edist center (F center) * (K : ℝ≥0∞) ^ m / (1 - K) := by
  have hcenter : center ∈ Metric.closedBall center radius := by
    rw [Metric.mem_closedBall]
    simpa using hr
  exact ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hF hK hcenter (edist_ne_top _ _)
end PoincareMT
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
namespace PoincareMT.g29
variable {X H : Type*} [Qg X] [CompactSpace X]
  [Qa H] [Qk ℝ H]
def dwd (k : C(X, H)) (u : H) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => inner ℝ (k x) u, k.continuous.inner continuous_const⟩
@[simp] theorem r8f (k : C(X, H)) (u : H) (x : X) :
    dwd k u x = inner ℝ (k x) u := rfl
theorem r8g (k : C(X, H)) (u : H) :
    ‖dwd k u‖ ≤ ‖k‖ * ‖u‖ := by
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  exact (norm_inner_le_norm (k x) u).trans
    (mul_le_mul_of_nonneg_right (k.norm_coe_le_norm x) (norm_nonneg u))
def adZO (k : C(X, H)) : H →ₗ[ℝ] (X →ᵇ ℝ) where
  toFun := dwd k
  map_add' u v := by
    apply BoundedContinuousFunction.ext
    intro x
    exact inner_add_right (k x) u v
  map_smul' a u := by
    apply BoundedContinuousFunction.ext
    intro x
    exact inner_smul_right (k x) u a
def i9f (k : C(X, H)) : H →L[ℝ] (X →ᵇ ℝ) :=
  (adZO k).mkContinuous ‖k‖ (fun u => by
    change ‖dwd k u‖ ≤ ‖k‖ * ‖u‖
    exact r8g k u)
@[simp] theorem afFJ (k : C(X, H)) (u : H) :
    i9f k u = dwd k u := rfl
theorem adZP (k : C(X, H)) (u : H) (x y : X) :
    dist (dwd k u x) (dwd k u y) ≤ ‖k x - k y‖ * ‖u‖ := by
  rw [dist_eq_norm, r8f, r8f, ← inner_sub_left]
  exact norm_inner_le_norm _ _
theorem adZQ (k : C(X, H)) :
    Equicontinuous ((↑) : (dwd k '' Metric.closedBall (0 : H) 1) → X → ℝ) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hk : Tendsto (fun y => ‖k x - k y‖) (𝓝 x) (𝓝 (0 : ℝ)) := by
    have hc : Qx (fun y => ‖k x - k y‖) x :=
      (continuous_const.sub k.continuous).norm.continuousAt
    simpa only [sub_self, norm_zero] using
      hc.tendsto
  filter_upwards [hk.eventually (gt_mem_nhds hε)] with y hy
  rintro ⟨f, u, hu, rfl⟩
  have hun : ‖u‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  exact ((adZP k u x y).trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hun (norm_nonneg (k x - k y)))).trans_lt hy
theorem adZR (k : C(X, H)) :
    Qt (closure (dwd k '' Metric.closedBall (0 : H) 1)) := by
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) ‖k‖)
    (isCompact_closedBall _ _) _ _ (adZQ k)
  intro f x hf
  obtain ⟨u, hu, rfl⟩ := hf
  rw [Metric.mem_closedBall, dist_zero_right]
  have hun : ‖u‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  calc
    ‖dwd k u x‖ ≤ ‖dwd k u‖ :=
      (dwd k u).norm_coe_le_norm x
    _ ≤ ‖k‖ * ‖u‖ := r8g k u
    _ ≤ ‖k‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hun (norm_nonneg k)
theorem adYo (k : C(X, H)) :
    Qz (i9f k) := by
  apply (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image
    (i9f k)).mpr
  exact ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ (by norm_num),
    adZR k⟩
end PoincareMT.g29
end
end
section
noncomputable section
namespace PoincareMT.amv
open Filter
open scoped _root_.Topology
variable {iota : Type*}
abbrev State (iota : Type*) : Type _ := lp (fun _ : iota => ℝ) 2
private theorem r8p (m : iota → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) (x : State iota) :
    Memℓp (fun i => m i * x i) 2 := by
  apply ((lp.memℓp x).const_smul C).mono'
  intro i
  simpa only [norm_mul, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul,
    abs_mul, abs_of_nonneg hC] using
    mul_le_mul_of_nonneg_right (hm i) (abs_nonneg (x i))
def multiplier (m : iota → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) : State iota →L[ℝ] State iota :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => m i * x i, r8p m hC hm x⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        change m i * (c * x i) = c * (m i * x i)
        ring }
    C (by
      intro x
      calc
        ‖(⟨fun i => m i * x i, r8p m hC hm x⟩ : State iota)‖
            ≤ ‖C • x‖ := by
          apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
          intro i
          simpa only [norm_mul, Real.norm_eq_abs, lp.coeFn_smul,
            Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC] using
            mul_le_mul_of_nonneg_right (hm i) (abs_nonneg (x i))
        _ = C * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC])
@[simp] theorem eIy (m : iota → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) (x : State iota) (i : iota) :
    multiplier m C hC hm x i = m i * x i := rfl
theorem nzE (m : iota → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) (x : State iota) :
    ‖multiplier m C hC hm x‖ ≤ C * ‖x‖ := by
  calc
    ‖multiplier m C hC hm x‖ ≤ ‖C • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
      intro i
      simp only [eIy, norm_mul, Real.norm_eq_abs,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hm i) (abs_nonneg (x i))
    _ = C * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
private theorem kA7 (lambda : iota → NNReal) (t : NNReal)
    (i : iota) : |Real.exp (-(t : ℝ) * (lambda i : ℝ))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg)
    (lambda i).coe_nonneg
def aKK (lambda : iota → NNReal) (t : NNReal) :
    State iota →L[ℝ] State iota :=
  multiplier (fun i => Real.exp (-(t : ℝ) * (lambda i : ℝ))) 1
    zero_le_one (kA7 lambda t)
@[simp] theorem fIj (lambda : iota → NNReal) (t : NNReal)
    (x : State iota) (i : iota) :
    aKK lambda t x i = Real.exp (-(t : ℝ) * (lambda i : ℝ)) * x i := rfl
theorem jp4 (lambda : iota → NNReal) (t : NNReal)
    (x : State iota) : ‖aKK lambda t x‖ ≤ ‖x‖ := by
  simpa only [aKK, one_mul] using nzE _ 1 zero_le_one
    (kA7 lambda t) x
@[simp] theorem hD7 (lambda : iota → NNReal) :
    aKK lambda 0 = ContinuousLinearMap.id ℝ (State iota) := by
  ext x i
  simp
theorem g3i (x : State iota) :
    ‖x‖ ^ 2 = ∑' i, |x i| ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
theorem grM (lambda : iota → NNReal) (x : State iota) :
    Qe (fun t : NNReal => aKK lambda t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsum : Summable (fun i => |x i| ^ 2) := by
    simpa using (lp.memℓp x).summable
      (by norm_num : 0 < (2 : ENNReal).toReal)
  have hconv : Tendsto
      (fun s : NNReal => ∑' i,
        |(Real.exp (-(s : ℝ) * lambda i) -
          Real.exp (-(t : ℝ) * lambda i)) * x i| ^ 2)
      (𝓝 t) (𝓝 (∑' _i : iota, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro i
      have hc : Qe (fun s : NNReal =>
          |(Real.exp (-(s : ℝ) * lambda i) -
            Real.exp (-(t : ℝ) * lambda i)) * x i| ^ 2) := by
        fun_prop
      simpa using (hc.continuousAt (x := t)).tendsto
    · apply Filter.Eventually.of_forall
      intro s i
      have hs := kA7 lambda s i
      have ht := kA7 lambda t i
      have hd : |Real.exp (-(s : ℝ) * lambda i) -
          Real.exp (-(t : ℝ) * lambda i)| ≤ 1 := by
        rw [abs_le]
        rw [abs_of_pos (Real.exp_pos _)] at hs ht
        constructor <;> linarith [Real.exp_pos (-(s : ℝ) * lambda i),
          Real.exp_pos (-(t : ℝ) * lambda i)]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_mul]
      apply pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hd (abs_nonneg (x i))
  have hnorm : ∀ s : NNReal,
      ‖aKK lambda s x - aKK lambda t x‖ ^ 2 =
        ∑' i, |(Real.exp (-(s : ℝ) * lambda i) -
          Real.exp (-(t : ℝ) * lambda i)) * x i| ^ 2 := by
    intro s
    rw [g3i]
    congr 1
    funext i
    simp only [lp.coeFn_sub, Pi.sub_apply, fIj, sub_mul]
  simp only [tsum_zero] at hconv
  have yT := Real.continuous_sqrt.continuousAt.tendsto.comp hconv
  simpa only [Function.comp_def, ← hnorm, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_zero] using yT
theorem ojd {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    |a * Real.exp (-t * a)| ≤ t⁻¹ := by
  rw [abs_of_nonneg (mul_nonneg ha (Real.exp_nonneg _)), inv_eq_one_div,
    le_div_iff₀ ht]
  have h := (Real.mul_exp_neg_le_exp_neg_one (t * a)).trans
    (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  calc
    a * Real.exp (-t * a) * t = (t * a) * Real.exp (-(t * a)) := by
      rw [neg_mul]
      ring
    _ ≤ 1 := h
def kZa (lambda : iota → NNReal) (t : ℝ) (ht : 0 < t) :
    State iota →L[ℝ] State iota :=
  multiplier (fun i => (lambda i : ℝ) * Real.exp (-t * lambda i))
    t⁻¹ (inv_nonneg.mpr ht.le)
    (fun i => ojd ht (lambda i).coe_nonneg)
@[simp] theorem ohm (lambda : iota → NNReal) (t : ℝ)
    (ht : 0 < t) (x : State iota) (i : iota) :
    kZa lambda t ht x i =
      (lambda i : ℝ) * Real.exp (-t * lambda i) * x i := rfl
theorem adZ5 {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (k : ℕ) : |a ^ k * Real.exp (-t * a)| ≤ (k.factorial : ℝ) / t ^ k := by
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have am5 := (div_le_iff₀ hf).mp
    (Real.pow_div_factorial_le_exp (t * a) (mul_nonneg ht.le ha) k)
  have h := mul_le_mul_of_nonneg_right am5 (Real.exp_nonneg (-(t * a)))
  have hcancel : (Real.exp (t * a) * (k.factorial : ℝ)) *
      Real.exp (-(t * a)) = k.factorial := by
    rw [mul_right_comm, ← Real.exp_add]
    simp
  rw [hcancel] at h
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg ha k) (Real.exp_nonneg _)),
    le_div_iff₀ (pow_pos ht k)]
  calc
    a ^ k * Real.exp (-t * a) * t ^ k =
        (t * a) ^ k * Real.exp (-(t * a)) := by
      rw [neg_mul, mul_pow]
      ring
    _ ≤ k.factorial := h
def b42 (lambda : iota → NNReal) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    State iota →L[ℝ] State iota :=
  multiplier (fun i => (lambda i : ℝ) ^ k * Real.exp (-t * lambda i))
    ((k.factorial : ℝ) / t ^ k) (by positivity)
    (fun i => adZ5 ht (lambda i).coe_nonneg k)
@[simp] theorem afFN (lambda : iota → NNReal) (k : ℕ) (t : ℝ)
    (ht : 0 < t) (x : State iota) (i : iota) :
    b42 lambda k t ht x i =
      (lambda i : ℝ) ^ k * Real.exp (-t * lambda i) * x i := rfl
end PoincareMT.amv
end
end
section
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace PoincareMT.caw
variable {X ι : Type*} [Qo X] [Fintype ι] (μ : Measure X)
def b5x (i : ι) : Lp (Qf ℝ ι) 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 μ
def d6x (i : ι) : Lp ℝ 2 μ →L[ℝ] Lp (Qf ℝ ι) 2 μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun ι ℝ i)).compLpL 2 μ
theorem fKj (i : ι) (F : Lp (Qf ℝ ι) 2 μ) :
    b5x μ i F =ᵐ[μ] fun x => F x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL F
theorem lBh (i : ι) (F : Lp ℝ 2 μ) :
    d6x μ i F =ᵐ[μ] fun x => F x • EuclideanSpace.basisFun ι ℝ i :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun ι ℝ i)).coeFn_compLpL F
theorem fAI (i : ι) (F : Lp (Qf ℝ ι) 2 μ) :
    MemLp (fun x => F x i) 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp F
theorem lBi (v : Qf ℝ ι) :
    (∑ i, v i • EuclideanSpace.basisFun ι ℝ i) = v :=
  (EuclideanSpace.basisFun ι ℝ).sum_repr v
theorem k8O (F : Lp (Qf ℝ ι) 2 μ) :
    (∑ i, d6x μ i (b5x μ i F)) = F := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : ι => d6x μ i (b5x μ i F)),
    ae_all_iff.mpr (fun i : ι => lBh μ i (b5x μ i F)),
    ae_all_iff.mpr (fun i : ι => fKj μ i F)] with x hsum hins jU
  rw [hsum]
  calc
    _ = ∑ i, F x i • EuclideanSpace.basisFun ι ℝ i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hins i, jU i]
    _ = _ := lBi (F x)
theorem eqZ {V : Type*} [Qa V] [Qk ℝ V]
    [Qp V] (F : Lp V 2 μ) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  calc
    _ = inner ℝ F F := (real_inner_self_eq_norm_sq F).symm
    _ = ∫ x, inner ℝ (F x) (F x) ∂μ := L2.inner_def F F
    _ = _ := by simp only [real_inner_self_eq_norm_sq]
theorem adXD (i : ι) (F : Lp (Qf ℝ ι) 2 μ) :
    ‖b5x μ i F‖ ^ 2 = ∫ x, (F x i) ^ 2 ∂μ := by
  rw [eqZ]
  apply integral_congr_ae
  filter_upwards [fKj μ i F] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]
theorem r7A (F : Lp (Qf ℝ ι) 2 μ) :
    (∑ i, ‖b5x μ i F‖ ^ 2) = ‖F‖ ^ 2 := by
  simp_rw [adXD]
  rw [← integral_finsetSum Finset.univ (fun i _ => (fAI μ i F).integrable_sq),
    eqZ]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => (EuclideanSpace.real_norm_sq_eq (F x)).symm)
theorem adXE (i : ι) (F : Lp (Qf ℝ ι) 2 μ) :
    ‖b5x μ i F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  rw [← r7A μ F]
  exact Finset.single_le_sum (f := fun j : ι => ‖b5x μ j F‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
theorem adXF {κ : Type*} [Fintype κ]
    (j : κ) (F : Lp (Qf ℝ (ι × κ)) 2 μ) :
    (∑ i : ι, ‖b5x μ (i, j) F‖ ^ 2) ≤ ‖F‖ ^ 2 := by
  classical
  calc
    _ ≤ ∑ i : ι, ∑ k : κ, ‖b5x μ (i, k) F‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (f := fun k : κ => ‖b5x μ (i, k) F‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    _ = ∑ ik : ι × κ, ‖b5x μ ik F‖ ^ 2 :=
      (Fintype.sum_prod_type (fun ik : ι × κ => ‖b5x μ ik F‖ ^ 2)).symm
    _ = _ := r7A μ F
theorem unp (i : ι) {f : X → Qf ℝ ι} (hf : MemLp f 2 μ) :
    b5x μ i (hf.toLp f) =ᵐ[μ] fun x => f x i := by
  filter_upwards [fKj μ i (hf.toLp f), hf.coeFn_toLp] with x r8 aeh
  rw [r8, aeh]
end PoincareMT.caw
end
end
section
noncomputable section
namespace PoincareMT.c1P
variable {V H : Type*}
  [Qa V] [Qk ℝ V] [Qp V]
  [Qa H] [Qk ℝ H] [Qp H]
def solution (J : V →L[ℝ] H) : H →L[ℝ] V := J.adjoint
theorem kBi (J : V →L[ℝ] H) (f : H) (v : V) :
    inner ℝ v (solution J f) = inner ℝ (J v) f :=
  J.adjoint_inner_right v f
theorem nzV (J : V →L[ℝ] H) (f : H) (u : V)
    (hu : ∀ v : V, inner ℝ v u = inner ℝ (J v) f) : u = solution J f := by
  apply ext_inner_left ℝ
  intro v
  exact (hu v).trans (kBi J f v).symm
def operator (J : V →L[ℝ] H) : H →L[ℝ] H := J.comp (solution J)
@[simp] theorem afFW (J : V →L[ℝ] H) (f : H) :
    operator J f = J (J.adjoint f) := rfl
theorem r8U (J : V →L[ℝ] H) (f g : H) :
    inner ℝ (operator J f) g = inner ℝ (J.adjoint f) (J.adjoint g) :=
  (J.adjoint_inner_right (J.adjoint f) g).symm
theorem kBh (J : V →L[ℝ] H) (f g : H) :
    inner ℝ f (operator J g) = inner ℝ (J.adjoint f) (J.adjoint g) :=
  (J.adjoint_inner_left (J.adjoint g) f).symm
theorem r8S (J : V →L[ℝ] H) : (operator J).IsSymmetric := by
  intro f g
  change inner ℝ (operator J f) g = inner ℝ f (operator J g)
  rw [r8U, kBh]
theorem ad1O (J : V →L[ℝ] H) : ‖operator J‖ = ‖J‖ ^ 2 := by
  simpa only [operator, solution, ContinuousLinearMap.adjoint_adjoint,
    LinearIsometryEquiv.norm_map, pow_two] using
      ContinuousLinearMap.norm_adjoint_comp_self J.adjoint
theorem ad1P (J : V →L[ℝ] H) (hJ : ‖J‖ ≤ 1) :
    ‖operator J‖ ≤ 1 := by
  rw [ad1O]
  nlinarith [norm_nonneg J]
theorem r8Y (J : V →L[ℝ] H) (hJ : DenseRange J) :
    Function.Injective J.adjoint := by
  intro f g hfg
  have heq : (fun y : H => inner ℝ y f) = (fun y : H => inner ℝ y g) := by
    apply hJ.equalizer (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    funext v
    change inner ℝ (J v) f = inner ℝ (J v) g
    rw [← J.adjoint_inner_right, ← J.adjoint_inner_right, hfg]
  exact ext_inner_left ℝ (congrFun heq)
theorem ad1J (J : V →L[ℝ] H) (hJ : DenseRange J) :
    Function.Injective (operator J) :=
  J.self_comp_adjoint_injective_iff.mpr (r8Y J hJ)
theorem ad1Q (J : V →L[ℝ] H) (hJ : DenseRange J)
    (f : H) (hf : f ≠ 0) : 0 < inner ℝ f (operator J f) := by
  rw [kBh]
  apply real_inner_self_pos.mpr
  intro hzero
  exact hf (r8Y J hJ (by simpa using hzero))
theorem r8Z (J : V →L[ℝ] H) (hJ : Qz J) :
    Qz (operator J) := hJ.comp_clm J.adjoint
theorem r8V (J : V →L[ℝ] H) (hJ : DenseRange J)
    {f : H} (hf : f ≠ 0) {mu : ℝ} (dnI : operator J f = mu • f) : 0 < mu := by
  have hp := ad1Q J hJ f hf
  rw [dnI, inner_smul_right, real_inner_self_eq_norm_sq] at hp
  exact (mul_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hf))).mp hp
theorem ad1M (J : V →L[ℝ] H) (hJ : DenseRange J)
    (hnorm : ‖J‖ ≤ 1) {f : H} (hf : f ≠ 0) {mu : ℝ}
    (dnI : operator J f = mu • f) : mu ≤ 1 := by
  have hmu := r8V J hJ hf dnI
  have hbound : ‖operator J f‖ ≤ 1 * ‖f‖ :=
    ((operator J).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (ad1P J hnorm) (norm_nonneg f))
  rw [dnI, norm_smul, Real.norm_eq_abs, abs_of_pos hmu] at hbound
  nlinarith [norm_pos_iff.mpr hf]
def parameter (mu : ℝ) (hmu : 0 < mu) (hle : mu ≤ 1) : NNReal :=
  ⟨mu⁻¹ - 1, by
    have hinv := inv_nonneg.mpr hmu.le
    have hmul := mul_inv_cancel₀ hmu.ne'
    have hle' := mul_le_mul_of_nonneg_right hle hinv
    nlinarith⟩
@[simp] theorem ad1R (mu : ℝ) (hmu : 0 < mu) (hle : mu ≤ 1) :
    (parameter mu hmu hle : ℝ) = mu⁻¹ - 1 := rfl
theorem ad1S (mu : ℝ) (hmu : 0 < mu) (hle : mu ≤ 1) :
    (1 + (parameter mu hmu hle : ℝ)) * mu = 1 := by
  simp only [ad1R]
  field_simp
  ring
theorem ad1L (J : V →L[ℝ] H) (hJ : Qz J) :
    (⨆ mu : ℝ, Module.End.eigenspace (operator J).toLinearMap mu)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (r8Z J hJ) (r8S J)
theorem ad1G (J : V →L[ℝ] H) (hJ : Qz J)
    (mu : ℝ) (hmu : mu ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace (operator J).toLinearMap mu) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (r8Z J hJ) mu hmu
end PoincareMT.c1P
end
end
section
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace Poincare.acI
variable {E : Type*} [Qa E] [Qb ℝ E]
lemma r6d (f : E → ℝ) (r : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (r • y))) x =
      r ^ 2 • fderiv ℝ (fderiv ℝ f) (r • x) := by
  have h : fderiv ℝ (fun y ↦ f (r • y)) =
      r • (fun y ↦ fderiv ℝ f (r • y)) := by
    funext y
    exact fderiv_comp_smul r
  rw [h, fderiv_const_smul_field]
  simp only [Pi.smul_apply, fderiv_comp_smul, smul_smul, pow_two]
lemma adTS (f : E → ℝ) {r B : ℝ} (hr : 0 < r)
    (hbound : ‖fderiv ℝ (fderiv ℝ (fun y ↦ f (r • y))) 0‖ ≤ B) :
    ‖fderiv ℝ (fderiv ℝ f) 0‖ ≤ B / r ^ 2 := by
  rw [r6d, smul_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hbound
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  simpa only [mul_comm] using hbound
lemma fAy (x : E) {r R : ℝ} (hr : 0 < r) (hx : x ∈ Metric.ball 0 R) :
    r • x ∈ Metric.ball 0 (r * R) := by
  simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr] at hx ⊢
  exact mul_lt_mul_of_pos_left hx hr
lemma adTT {n : ℕ}
    (f : Qf ℝ (Fin n) → ℝ → ℝ)
    (a : Qf ℝ (Fin n) → Fin n → Fin n → ℝ)
    {r t : ℝ} (hr : r ≠ 0) (x : Qf ℝ (Fin n))
    (alz : Qd (fun s ↦ f (r • x) s)
      (∑ i, ∑ j, a (r • x) i j * fderiv ℝ (fderiv ℝ (fun y ↦ f y t)) (r • x)
        (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)) t) :
    Qd (fun s ↦ f (r • x) s)
      (∑ i, ∑ j, (a (r • x) i j / r ^ 2) *
        fderiv ℝ (fderiv ℝ (fun y ↦ f (r • y) t)) x
          (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) t := by
  convert alz using 1
  rw [r6d (fun y ↦ f y t) r x]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_apply, smul_eq_mul]
  field_simp
end Poincare.acI
end
section
set_option autoImplicit true
namespace Poincare.Analysis.acI.aq7
abbrev Euclid (n : ℕ) := Qf ℝ (Fin n)
abbrev l9 (n : ℕ) := Euclid n × ℝ
end Poincare.Analysis.acI.aq7
end
section
noncomputable section
open MeasureTheory
namespace Poincare.Analysis.Sobolev.nz0
def split (m : ℕ) :
    Qf ℝ (Fin (m + 1)) ≃L[ℝ] Qf ℝ (Fin m) × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).trans
    ((Fin.consEquivL ℝ (fun _ : Fin (m + 1) => ℝ)).symm.trans
      ((ContinuousLinearEquiv.prodComm ℝ ℝ (Fin m → ℝ)).trans
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.prodCongr
          (ContinuousLinearEquiv.refl ℝ ℝ))))
@[simp] theorem afIN (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    (split m x).1 i = x i.succ := rfl
@[simp] theorem afIO (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (split m x).2 = x 0 := rfl
@[simp] theorem afIP (m : ℕ) (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    (split m).symm p 0 = p.2 := rfl
@[simp] theorem afIQ (m : ℕ) (p : EuclideanSpace ℝ (Fin m) × ℝ) (i : Fin m) :
    (split m).symm p i.succ = p.1 i := rfl
theorem r9M (m : ℕ) :
    MeasurePreserving (split m) volume
      ((volume : Measure (Qf ℝ (Fin m))).prod (volume : Measure ℝ)) := by
  have hsplit : MeasurePreserving
      (fun x : Fin (m + 1) → ℝ => (x 0, fun i : Fin m => x i.succ))
      volume volume := by
    convert! volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 using 1
  have hpair := ((PiLp.volume_preserving_toLp (Fin m)).prod
    (MeasurePreserving.id (volume : Measure ℝ))).comp
      (Measure.measurePreserving_swap.comp
        (hsplit.comp (PiLp.volume_preserving_ofLp (Fin (m + 1)))))
  convert! hpair using 1
end Poincare.Analysis.Sobolev.nz0
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace Poincare.Analysis.Sobolev.eM0
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem aew3 {ψ : E → ℝ}
    (hψ : Qj ℝ (⊤ : ℕ∞) ψ) (hc : Qq ψ)
    (n8 : ∀ x : E, x 0 = 0 → ψ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, 0 ≤ x 0 → ‖ψ x‖ ≤ C * x 0 := by
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hψ.continuous_fderiv (by simp))
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  let y : E := x - x 0 • EuclideanSpace.single 0 1
  have hy : y 0 = 0 := by simp [y]
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ (univ : Set E)) => hψ.differentiable (by simp) z)
    (fun z (_ : z ∈ (univ : Set E)) => (hC z).trans (le_max_left C 0))
    (convex_univ : Convex ℝ (univ : Set E)) (mem_univ y) (mem_univ x)
  rw [n8 y hy, sub_zero] at hmv
  simpa [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx] using hmv
end Poincare.Analysis.Sobolev.eM0
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Poincare.Analysis.Sobolev
variable {α : Type*} [Qo α] {μ : Measure α} {f : α → ℝ}
theorem jg4 (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, pow_two]
theorem cYk (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← Lp.norm_toLp f hf]
  exact jg4 hf
theorem i9Z (hf : MemLp f 2 μ)
    {C : ℝ} (hC : ∫ x, f x ^ 2 ∂μ ≤ C) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt C) := by
  have hC0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg (f x)).trans hC
  have hb : (eLpNorm f 2 μ).toReal ≤ Real.sqrt C := by
    apply (sq_le_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg C)).mp
    rw [cYk hf, Real.sq_sqrt hC0]
    exact hC
  simpa only [ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne] using
    ENNReal.ofReal_le_ofReal hb
end Poincare.Analysis.Sobolev
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise
namespace Poincare.Analysis.Sobolev
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private theorem aeti
    {φ : E → ℝ} (hφ : Qj ℝ 1 φ) (x h : E) :
    φ x - φ (x - h) =
      ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ φ (x - h + s • h)) h := by
  have c6B : Differentiable ℝ φ := hφ.differentiable_one
  set γ : ℝ → E := fun t => x - h + t • h with nFd
  have nFe : ∀ t, Qd γ h t := by
    intro t
    have hsmul : Qd (fun s : ℝ => s • h) h t := by
      simpa using (hasDerivAt_id t).smul_const h
    have hadd : Qd (fun s : ℝ => (x - h) + s • h) h t :=
      hsmul.const_add (x - h)
    simpa [γ, add_comm] using hadd
  have hcomp : ∀ t, Qd (φ ∘ γ) ((fderiv ℝ φ (γ t)) h) t := by
    intro t
    have nBB : Qn φ (fderiv ℝ φ (γ t)) (γ t) :=
      (c6B (γ t)).hasFDerivAt
    exact nBB.comp_hasDerivAt t (nFe t)
  have b8C :
      Qe (fun s : ℝ => (fderiv ℝ φ (γ s)) h) := by
    have d1S : Qe γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have dLs : Qe (fun s : ℝ => fderiv ℝ φ (γ s)) :=
      (hφ.continuous_fderiv one_ne_zero).comp d1S
    exact dLs.clm_apply continuous_const
  have d4X :
      ∫ s in (0 : ℝ)..1, (fderiv ℝ φ (γ s)) h =
        (φ ∘ γ) 1 - (φ ∘ γ) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := φ ∘ γ) (f' := fun t => (fderiv ℝ φ (γ t)) h)
      (a := 0) (b := 1) (fun t _ => hcomp t) ?_
    exact b8C.intervalIntegrable _ _
  have hγ0 : γ 0 = x - h := by simp [γ]
  have hγ1 : γ 1 = x := by simp [γ]
  have hint :
      ∫ s in (0 : ℝ)..1, (fderiv ℝ φ (γ s)) h =
        ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ φ (γ s)) h := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  calc
    φ x - φ (x - h)
        = (φ ∘ γ) 1 - (φ ∘ γ) 0 := by simp [Function.comp, hγ0, hγ1]
    _ = ∫ s in (0 : ℝ)..1, (fderiv ℝ φ (γ s)) h := d4X.symm
    _ = ∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ φ (γ s)) h := hint
omit [NeZero d] in
private theorem aetj
    {φ : E → ℝ} (hφ : Qj ℝ 1 φ)
    {p : ℝ} (hp_one : 1 ≤ p) (x h : E) :
    |φ x - φ (x - h)| ^ p ≤
      ‖h‖ ^ p *
        ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x - h + s • h)‖ ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp_one
  have hrep := aeti (d := d) hφ x h
  set γ : ℝ → E := fun t => x - h + t • h with nFd
  have d1S : Qe γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have dLs : Qe (fun s : ℝ => fderiv ℝ φ (γ s)) :=
    (hφ.continuous_fderiv one_ne_zero).comp d1S
  have jbu :
      Qe (fun s : ℝ => ‖fderiv ℝ φ (γ s)‖) :=
    dLs.norm
  have ja2 :
      ‖∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ φ (γ s)) h‖ ≤
        ∫ s in Set.Ioc (0 : ℝ) 1, ‖(fderiv ℝ φ (γ s)) h‖ := by
    simpa using
      (norm_integral_le_integral_norm
        (μ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
        (f := fun s => (fderiv ℝ φ (γ s)) h))
  have nFk :
      ∀ s, ‖(fderiv ℝ φ (γ s)) h‖ ≤ ‖fderiv ℝ φ (γ s)‖ * ‖h‖ :=
    fun s => (fderiv ℝ φ (γ s)).le_opNorm h
  have aetk :
      Qe (fun s : ℝ => ‖fderiv ℝ φ (γ s)‖ * ‖h‖) :=
    jbu.mul continuous_const
  have aetl :
      IntegrableOn (fun s : ℝ => ‖fderiv ℝ φ (γ s)‖ * ‖h‖)
        (Set.Ioc (0 : ℝ) 1) volume :=
    aetk.integrableOn_Ioc (a := 0) (b := 1)
  have aetm :
      Qe (fun s : ℝ => ‖(fderiv ℝ φ (γ s)) h‖) :=
    (dLs.clm_apply continuous_const).norm
  have aetn :
      IntegrableOn (fun s : ℝ => ‖(fderiv ℝ φ (γ s)) h‖)
        (Set.Ioc (0 : ℝ) 1) volume :=
    aetm.integrableOn_Ioc (a := 0) (b := 1)
  have aeto :
      ∫ s in Set.Ioc (0 : ℝ) 1, ‖(fderiv ℝ φ (γ s)) h‖ ≤
        ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖ * ‖h‖ := by
    refine integral_mono_ae ?_ ?_ ?_
    · exact aetn
    · exact aetl
    · filter_upwards with s using nFk s
  have aetp :
      ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖ * ‖h‖ =
        (∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖) * ‖h‖ := by
    simp [integral_mul_const]
  have hbound :
      |φ x - φ (x - h)| ≤
        ‖h‖ * ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖ := by
    calc
      |φ x - φ (x - h)|
          = ‖φ x - φ (x - h)‖ := (Real.norm_eq_abs _).symm
      _ = ‖∫ s in Set.Ioc (0 : ℝ) 1, (fderiv ℝ φ (γ s)) h‖ := by rw [hrep]
      _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, ‖(fderiv ℝ φ (γ s)) h‖ := ja2
      _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖ * ‖h‖ := aeto
      _ = (∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖) * ‖h‖ := aetp
      _ = ‖h‖ * ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖ := by ring
  have aetq :
      0 ≤
        ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖ := by
    refine integral_nonneg ?_
    intro s
    exact norm_nonneg _
  have aetr : 0 ≤ |φ x - φ (x - h)| := abs_nonneg _
  have aets :
      |φ x - φ (x - h)| ^ p ≤
        (‖h‖ * ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖) ^ p :=
    Real.rpow_le_rpow aetr hbound hp_pos.le
  have ja9 :
      (∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖) ^ p ≤
        ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖ ^ p := by
    have aer3 :
        IsProbabilityMeasure
          ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ]
      simp [Real.volume_Ioc]
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ p) :=
      convexOn_rpow hp_one
    have nFf :
        Qh (fun t : ℝ => t ^ p) (Set.Ici (0 : ℝ)) :=
      continuousOn_id.rpow_const (by intro t _; exact Or.inr hp_pos.le)
    have hf_int :
        Integrable (fun s : ℝ => ‖fderiv ℝ φ (γ s)‖)
          ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
      jbu.integrableOn_Ioc (a := 0) (b := 1)
    have aett :
        Integrable
          (fun s : ℝ => ‖fderiv ℝ φ (γ s)‖ ^ p)
          ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
      have hcont :
          Qe
            (fun s : ℝ => ‖fderiv ℝ φ (γ s)‖ ^ p) :=
        jbu.rpow_const (fun _ => Or.inr hp_pos.le)
      exact hcont.integrableOn_Ioc (a := 0) (b := 1)
    have hfs :
        ∀ᵐ s : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)),
          ‖fderiv ℝ φ (γ s)‖ ∈ Set.Ici (0 : ℝ) := by
      filter_upwards with s
      exact norm_nonneg _
    exact hconv.map_integral_le nFf isClosed_Ici hfs hf_int aett
  calc
    |φ x - φ (x - h)| ^ p
        ≤ (‖h‖ * ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖) ^ p := aets
    _ = ‖h‖ ^ p *
          (∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖) ^ p := by
          rw [Real.mul_rpow (norm_nonneg _) aetq]
    _ ≤ ‖h‖ ^ p *
          ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (γ s)‖ ^ p := by
          have aetu : 0 ≤ ‖h‖ ^ p :=
            Real.rpow_nonneg (norm_nonneg _) p
          exact mul_le_mul_of_nonneg_left ja9 aetu
omit [NeZero d] in
private theorem aetv
    {φ : E → ℝ} (hφ : Qj ℝ (⊤ : ℕ∞) φ)
    {pr : ℝ} (d1Z : 1 ≤ pr) (h : E) :
    ∫⁻ x : E, (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr ≤
      ENNReal.ofReal ‖h‖ ^ pr *
        ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr := by
  classical
  have c6I : 0 < pr := lt_of_lt_of_le zero_lt_one d1Z
  have g31 : ContDiff ℝ 1 φ := hφ.of_le (by norm_cast)
  have c6B : Differentiable ℝ φ := g31.differentiable_one
  have hφ_cont : Qe φ := c6B.continuous
  have kCW : Qe (fun x => fderiv ℝ φ x) :=
    g31.continuous_fderiv one_ne_zero
  have aetw : Qe (fun x => ‖fderiv ℝ φ x‖) :=
    kCW.norm
  have afIz : Qw (fun x : E => ‖fderiv ℝ φ x‖) :=
    aetw.measurable
  have ibA :
      ∀ x : E,
        |φ x - φ (x - h)| ^ pr ≤
          ‖h‖ ^ pr *
            ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr :=
    fun x => aetj (d := d) g31 d1Z x h
  have aetx :
      ∀ x : E,
        (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr ≤
          ENNReal.ofReal ‖h‖ ^ pr *
            ∫⁻ s in Set.Ioc (0 : ℝ) 1,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
    intro x
    have hreal := ibA x
    have cFG :
        (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr =
          ENNReal.ofReal (|φ x - φ (x - h)| ^ pr) := by
      rw [Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) c6I.le]
    have afIA :
        0 ≤ ‖h‖ ^ pr *
          ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr := by
      refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) pr) ?_
      refine integral_nonneg ?_
      intro s
      exact Real.rpow_nonneg (norm_nonneg _) pr
    have adx :
        ENNReal.ofReal (|φ x - φ (x - h)| ^ pr) ≤
          ENNReal.ofReal (‖h‖ ^ pr *
            ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) :=
      ENNReal.ofReal_le_ofReal hreal
    have aety :
        ENNReal.ofReal (‖h‖ ^ pr *
            ∫ s in Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) =
          ENNReal.ofReal ‖h‖ ^ pr *
            ENNReal.ofReal
              (∫ s in Set.Ioc (0 : ℝ) 1,
                ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) pr)]
      congr 1
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) c6I.le]
    have hint :
        Integrable (fun s : ℝ => ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr)
          ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
      have d1S : Qe (fun s : ℝ => x - h + s • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hcont :
          Qe (fun s : ℝ => ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) :=
        ((kCW.comp d1S).norm).rpow_const
          (fun _ => Or.inr c6I.le)
      exact hcont.integrableOn_Ioc (a := 0) (b := 1)
    have aetz :
        ∀ s : ℝ,
          (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
            ENNReal.ofReal (‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) := by
      intro s
      rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) c6I.le]
    have aetA :
        ENNReal.ofReal
            (∫ s in Set.Ioc (0 : ℝ) 1,
              ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) =
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun s =>
          Real.rpow_nonneg (norm_nonneg _) pr)]
      refine lintegral_congr_ae ?_
      filter_upwards with s
      exact (aetz s).symm
    calc
      (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr
          = ENNReal.ofReal (|φ x - φ (x - h)| ^ pr) := cFG
      _ ≤ ENNReal.ofReal (‖h‖ ^ pr *
            ∫ s in Set.Ioc (0 : ℝ) 1,
              ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) := adx
      _ = ENNReal.ofReal ‖h‖ ^ pr *
            ENNReal.ofReal
              (∫ s in Set.Ioc (0 : ℝ) 1,
                ‖fderiv ℝ φ (x - h + s • h)‖ ^ pr) := aety
      _ = ENNReal.ofReal ‖h‖ ^ pr *
            ∫⁻ s in Set.Ioc (0 : ℝ) 1,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
            rw [aetA]
  have nFm :
      Qw
        (Function.uncurry
          fun (x : E) (s : ℝ) =>
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr) := by
    have hp1 : Qw (fun p : E × ℝ => p.1) := measurable_fst
    have hp2 : Qw (fun p : E × ℝ => p.2) := measurable_snd
    have hp1' : Qw (fun p : E × ℝ => p.1 - h) := hp1.sub_const _
    have hp2' : Qw (fun p : E × ℝ => p.2 • h) :=
      hp2.smul measurable_const
    have hpos : Qw (fun p : E × ℝ => p.1 - h + p.2 • h) :=
      hp1'.add hp2'
    have aetB : Qw (fun x : E => fderiv ℝ φ x) :=
      kCW.measurable
    have aetC :
        Qw (fun p : E × ℝ => fderiv ℝ φ (p.1 - h + p.2 • h)) :=
      aetB.comp hpos
    have d4i :
        Qw (fun p : E × ℝ =>
          (‖fderiv ℝ φ (p.1 - h + p.2 • h)‖ₑ : ℝ≥0∞)) :=
      aetC.enorm
    exact d4i.pow_const pr
  have nBs :
      ∫⁻ x : E, (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr ≤
        ∫⁻ x : E,
          ENNReal.ofReal ‖h‖ ^ pr *
            ∫⁻ s in Set.Ioc (0 : ℝ) 1,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
    refine lintegral_mono_ae ?_
    filter_upwards with x
    exact aetx x
  have aetD :
      ∫⁻ x : E,
        ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
      ENNReal.ofReal ‖h‖ ^ pr *
        ∫⁻ x : E,
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
    rw [lintegral_const_mul']
    exact ENNReal.rpow_ne_top_of_nonneg c6I.le ENNReal.ofReal_ne_top
  have aetE :
      ∫⁻ x : E,
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
        ∫⁻ s in Set.Ioc (0 : ℝ) 1,
          ∫⁻ x : E,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
    exact lintegral_lintegral_swap nFm.aemeasurable
  have aetF :
      ∀ s : ℝ,
        ∫⁻ x : E, (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
          ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr := by
    intro s
    set y : E := -h + s • h with hy_def
    have aetG : MeasurePreserving (fun x : E => x + y) volume volume :=
      measurePreserving_add_right volume y
    have heq :
        ∀ x : E,
          (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
            (‖fderiv ℝ φ (x + y)‖ₑ : ℝ≥0∞) ^ pr := by
      intro x
      congr 2
      simp [y, sub_eq_add_neg, add_comm, add_left_comm]
    have hcongr :
        (fun x : E => (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr) =
          (fun x : E => (‖fderiv ℝ φ (x + y)‖ₑ : ℝ≥0∞) ^ pr) := by
      funext x
      exact heq x
    rw [hcongr]
    have hf_meas : Qw (fun x : E => (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr) :=
      kCW.measurable.enorm.pow_const pr
    exact aetG.lintegral_comp hf_meas
  have aetH :
      (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) = 1 := by
    simp [Real.volume_Ioc]
  have aetI :
      ∫⁻ s in Set.Ioc (0 : ℝ) 1,
        ∫⁻ x : E, (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr =
      ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr := by
    have hcongr :
        (fun s : ℝ =>
          ∫⁻ x : E, (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr) =
        (fun _ => ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr) := by
      funext s
      exact aetF s
    rw [hcongr]
    rw [lintegral_const]
    rw [Measure.restrict_apply MeasurableSet.univ]
    simp [aetH]
  calc
    ∫⁻ x : E, (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr
        ≤
      ∫⁻ x : E,
        ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := nBs
    _ = ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ x : E,
            ∫⁻ s in Set.Ioc (0 : ℝ) 1,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := aetD
    _ = ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ s in Set.Ioc (0 : ℝ) 1,
            ∫⁻ x : E,
              (‖fderiv ℝ φ (x - h + s • h)‖ₑ : ℝ≥0∞) ^ pr := by
          rw [aetE]
    _ = ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr := by
          rw [aetI]
omit [NeZero d] in
theorem ji4
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {φ : E → ℝ} (hφ : Qj ℝ (⊤ : ℕ∞) φ)
    (h : E) :
    eLpNorm (fun x => φ x - φ (x - h)) p volume ≤
      ENNReal.ofReal ‖h‖ *
        eLpNorm (fun x => ‖fderiv ℝ φ x‖) p volume := by
  classical
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hp_one
    exact absurd hp_one (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0)
  set pr : ℝ := p.toReal with nFn
  have c6I : 0 < pr := ENNReal.toReal_pos hp_ne hp_top
  have d1Z : 1 ≤ pr := by
    have := ENNReal.toReal_mono hp_top hp_one
    simpa using this
  have hp_eq : p = ENNReal.ofReal pr := by
    rw [nFn]
    exact (ENNReal.ofReal_toReal hp_top).symm
  have jbv : ENNReal.ofReal pr ≠ 0 :=
    (ENNReal.ofReal_pos.mpr c6I).ne'
  have jbw : ENNReal.ofReal pr ≠ ∞ := ENNReal.ofReal_ne_top
  have jbx : (ENNReal.ofReal pr).toReal = pr :=
    ENNReal.toReal_ofReal c6I.le
  have hLHS :
      eLpNorm (fun x => φ x - φ (x - h)) p volume =
        (∫⁻ x : E, (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr) ^ (1 / pr) := by
    rw [hp_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal jbv jbw]
    simp [jbx]
  have hRHS :
      eLpNorm (fun x => ‖fderiv ℝ φ x‖) p volume =
        (∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr) ^ (1 / pr) := by
    rw [hp_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal jbv jbw]
    have hcongr :
        ∀ x : E, (‖‖fderiv ℝ φ x‖‖ₑ : ℝ≥0∞) = (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) := by
      intro x
      rw [Real.enorm_eq_ofReal (norm_nonneg _), ofReal_norm]
    rw [jbx]
    have aetJ :
        (∫⁻ x : E, (‖‖fderiv ℝ φ x‖‖ₑ : ℝ≥0∞) ^ pr) =
          ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr := by
      refine lintegral_congr_ae ?_
      filter_upwards with x
      rw [hcongr x]
    rw [aetJ]
  rw [hLHS, hRHS]
  have hLR := aetv (d := d) hφ d1Z h
  have kCX : 0 ≤ 1 / pr := by positivity
  have hPow :
      (∫⁻ x : E, (‖φ x - φ (x - h)‖ₑ : ℝ≥0∞) ^ pr) ^ (1 / pr) ≤
        (ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr) ^ (1 / pr) :=
    ENNReal.rpow_le_rpow hLR kCX
  have aetK :
      (ENNReal.ofReal ‖h‖ ^ pr *
          ∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr) ^ (1 / pr) =
        ENNReal.ofReal ‖h‖ *
          (∫⁻ x : E, (‖fderiv ℝ φ x‖ₑ : ℝ≥0∞) ^ pr) ^ (1 / pr) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ kCX,
      ← ENNReal.rpow_mul]
    have hcancel : pr * (1 / pr) = 1 := by
      field_simp
    rw [hcancel, ENNReal.rpow_one]
  exact hPow.trans aetK.le
end Poincare.Analysis.Sobolev
end
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
noncomputable section
namespace Poincare.Analysis.Sobolev.bgM
def aLL {F : Type*} [Qa F] [Qb ℝ F]
    (u : ℕ → F) (v : F) : Prop :=
  ∀ L : StrongDual ℝ F, Tendsto (fun n => L (u n)) atTop (𝓝 (L v))
section Hilbert
variable {F : Type*} [Qa F] [Qk ℝ F] [Qp F]
private theorem aev6 {u : ℕ → F} {v : F} :
    aLL u v ↔ ∀ z : F,
      Tendsto (fun n => inner ℝ (u n) z) atTop (𝓝 (inner ℝ v z)) := by
  constructor
  · intro hu z
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      hu ((InnerProductSpace.toDual ℝ F) z)
  · intro hu A
    let z := (InnerProductSpace.toDual ℝ F).symm A
    simpa only [← InnerProductSpace.toDual_symm_apply, real_inner_comm] using hu z
private theorem sfm (u : ℕ → F) (hu : Bornology.IsBounded (range u)) :
    ∃ v : F, ∃ k : ℕ → ℕ, Qy k ∧ aLL (fun n => u (k n)) v := by
  let S : Submodule ℝ F := (Submodule.span ℝ (range u)).topologicalClosure
  have huS (n : ℕ) : u n ∈ S :=
    subset_closure (Submodule.subset_span ⟨n, rfl⟩)
  let uS : ℕ → S := fun n => ⟨u n, huS n⟩
  letI : IsClosed (S : Set F) := Submodule.isClosed_topologicalClosure _
  letI : Qp S := IsClosed.completeSpace_coe
  have hsep : TopologicalSpace.IsSeparable (S : Set F) := by
    rw [show (S : Set F) = closure (Submodule.span ℝ (range u) : Set F) from
      Submodule.topologicalClosure_coe _]
    exact (Set.countable_range u).isSeparable.span.closure
  letI : TopologicalSpace.SeparableSpace S := hsep.separableSpace
  have hb : Bornology.IsBounded (range uS) := by
    rw [Metric.isBounded_range_iff] at hu ⊢
    obtain ⟨B, hB⟩ := hu
    exact ⟨B, fun i j => hB i j⟩
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : S)).mp hb
  let a : ℕ → WeakDual ℝ S := fun n =>
    StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ S) (uS n))
  have ha : ∀ n, a n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 B := by
    intro n
    change dist ((InnerProductSpace.toDual ℝ S) (uS n)) 0 ≤ B
    simpa only [LinearIsometryEquiv.norm_map, Metric.mem_closedBall, dist_zero_right]
      using hB ⟨n, rfl⟩
  obtain ⟨L, -, k, hk, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℝ S 0 B) ha
  let v : S := (InnerProductSpace.toDual ℝ S).symm (WeakDual.toStrongDual L)
  have hv (z : S) : Tendsto (fun n => inner ℝ (uS (k n)) z) atTop
      (𝓝 (inner ℝ v z)) := by
    have hz := tendsto_iff_forall_eval_tendsto_topDualPairing.mp hlim z
    change Tendsto (fun n => ((InnerProductSpace.toDual ℝ S) (uS (k n))) z)
      atTop (𝓝 ((WeakDual.toStrongDual L) z)) at hz
    simpa only [InnerProductSpace.toDual_apply_apply, v,
      InnerProductSpace.toDual_symm_apply] using hz
  refine ⟨v, k, hk, fun A => ?_⟩
  have hw := aev6.mpr hv (A.comp S.subtypeL)
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, uS] using hw
theorem r9x {u : ℕ → F} {v : F} (hw : aLL u v)
    {B : ℝ} (hB : ∀ n, ‖u n‖ ^ 2 ≤ B) :
    ‖v‖ ^ 2 ≤ liminf (fun n => ‖u n‖ ^ 2) atTop := by
  have ht := (hw ((InnerProductSpace.toDual ℝ F) v)).const_mul 2
  have ht' : Tendsto (fun n => 2 * inner ℝ v (u n) - ‖v‖ ^ 2) atTop
      (𝓝 (‖v‖ ^ 2)) := by
    have heq : 2 * ((InnerProductSpace.toDual ℝ F) v) v - ‖v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
      ring
    have hh := ht.sub_const (‖v‖ ^ 2)
    rw [heq] at hh
    exact hh
  have hle : ∀ n, 2 * inner ℝ v (u n) - ‖v‖ ^ 2 ≤ ‖u n‖ ^ 2 := by
    intro n
    have h := sq_nonneg ‖v - u n‖
    rw [norm_sub_sq_real] at h
    linarith
  rw [← ht'.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hle) ht'.isBoundedUnder_ge
    ((isBoundedUnder_of_eventually_le (Eventually.of_forall hB)).isCoboundedUnder_ge)
end Hilbert
section Pairing
variable {X : Type*} [Qo X] {μ : Measure X}
  {F : Type*} [Qa F] [Qk ℝ F] [Qp F]
def bqv (phi : X → ℝ) (jw : MemLp phi 2 μ) : Lp F 2 μ →L[ℝ] F :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ 2 2 (jw.toLp phi)
theorem dmu (phi : X → ℝ) (jw : MemLp phi 2 μ) (u : Lp F 2 μ) :
    bqv phi jw u = ∫ x, phi x • u x ∂μ := by
  rw [bqv, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [jw.coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.lsmul_apply, hx]
theorem dPN (phi : X → ℝ) (jw : MemLp phi 2 μ)
    (u : X → F) (hu : MemLp u 2 μ) :
    bqv phi jw (hu.toLp u) = ∫ x, phi x • u x ∂μ := by
  rw [dmu]
  exact integral_congr_ae (hu.coeFn_toLp.mono fun x hx =>
    congrArg (fun v => phi x • v) hx)
theorem h7e {u v : ℕ → Lp F 2 μ} {u0 v0 : Lp F 2 μ}
    (hu : aLL u u0) (hv : aLL v v0)
    (A B : Lp F 2 μ →L[ℝ] F) (hid : ∀ n, A (v n) = -B (u n)) :
    A v0 = -B u0 := by
  apply ext_inner_left ℝ
  intro z
  let L := (InnerProductSpace.toDual ℝ F) z
  have ha := hv (L.comp A)
  have hb := (hu (L.comp B)).neg
  have heq : (fun n => L (A (v n))) = (fun n => -L (B (u n))) := by
    funext n; rw [hid, map_neg]
  change Tendsto (fun n => L (A (v n))) atTop (𝓝 (L (A v0))) at ha
  rw [heq] at ha
  have hh := tendsto_nhds_unique ha hb
  simpa only [L, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    inner_neg_right] using hh
end Pairing
variable {D : Type*} [Qa D] [Qk ℝ D]
  [FiniteDimensional ℝ D] [Qo D] [BorelSpace D]
  {E : Type*} [Qa E] [Qk ℝ E] [Qp E]
omit [Qp E] in
theorem enJ {s : Set D} (hs : IsOpen s)
    {phi : D → ℝ} (jw : Qe phi) (hc : Qq phi)
    (hsub : tsupport phi ⊆ s) {u : D → E} (hu : Qh u s) :
    Integrable (fun x => phi x • u x) := by
  have hcont : Qe (fun x => phi x • u x) :=
    (jw.continuousOn.smul hu).continuous_of_tsupport_subset hs
      ((tsupport_smul_subset_left phi u).trans hsub)
  exact hcont.integrable_of_hasCompactSupport hc.smul_right
omit [Qp E] in
theorem kLl {s : Set D} (hs : IsOpen s) {u : D → E}
    (hu : Ql ℝ 1 u s) {phi : D → ℝ} (jw : Qj ℝ ∞ phi)
    (hc : Qq phi) (hsub : tsupport phi ⊆ s) (v : D) :
    (∫ x, phi x • fderiv ℝ u x v) = -(∫ x, fderiv ℝ phi x v • u x) := by
  have hdu : Qh (fun x => fderiv ℝ u x v) s :=
    (hu.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const
  have c7M : Qe (fun x => fderiv ℝ phi x v) :=
    (jw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact enJ hs c7M (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ v).trans hsub) hu.continuousOn
  · exact enJ hs jw.continuous hc hsub hdu
  · exact enJ hs jw.continuous hc hsub hu.continuousOn
  · intro x _
    exact jw.differentiable (by norm_num) x
  · intro x hx
    exact (hu.contDiffAt (hs.mem_nhds (hsub hx))).differentiableAt (by norm_num)
omit [Qp E] in
theorem enI {s : Set D} (hs : IsOpen s) {u : D → E}
    (hu : Ql ℝ 1 u s) {phi : D → ℝ} (jw : Qj ℝ ∞ phi)
    (hc : Qq phi) (hsub : tsupport phi ⊆ s) (v : D) :
    (∫ x in s, phi x • fderiv ℝ u x v) = -(∫ x in s, fderiv ℝ phi x v • u x) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hsub ht)), zero_smul])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport
      (fun ht => hx (hsub (tsupport_fderiv_apply_subset ℝ v ht))), zero_smul])]
  exact kLl hs hu jw hc hsub v
theorem aev7 {s : Set D} (hs : IsOpen s)
    (f : ℕ → D → E) (hf : ∀ n, Ql ℝ 1 (f n) s) (v : D)
    (hU : ∀ n, MemLp (f n) 2 (volume.restrict s))
    (hV : ∀ n, MemLp (fun x => fderiv ℝ (f n) x v) 2 (volume.restrict s))
    {u V : Lp E 2 (volume.restrict s)}
    (hu : aLL (fun n => (hU n).toLp (f n)) u)
    (hv : aLL (fun n => (hV n).toLp (fun x => fderiv ℝ (f n) x v)) V)
    {phi : D → ℝ} (jw : Qj ℝ ∞ phi) (hc : Qq phi)
    (hsub : tsupport phi ⊆ s) :
    (∫ x in s, phi x • V x) = -(∫ x in s, fderiv ℝ phi x v • u x) := by
  have cYv : MemLp phi 2 (volume.restrict s) :=
    jw.continuous.memLp_of_hasCompactSupport hc
  have fKO : MemLp (fun x => fderiv ℝ phi x v) 2 (volume.restrict s) :=
    ((jw.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hh := h7e hu hv
    (bqv phi cYv) (bqv (fun x => fderiv ℝ phi x v) fKO)
    (fun n => by
      rw [dPN, dPN]
      exact enI hs (hf n) jw hc hsub v)
  simpa only [dmu] using hh
theorem sSz {s : Set D} (hs : IsOpen s)
    (f : ℕ → D → E) (hf : ∀ n, Ql ℝ 1 (f n) s)
    {ι : Type*} [Fintype ι] (b : ι → D)
    (hU : ∀ n, MemLp (f n) 2 (volume.restrict s))
    (hV : ∀ n i, MemLp (fun x => fderiv ℝ (f n) x (b i)) 2 (volume.restrict s))
    {A B : ℝ} (hA : ∀ n, ‖(hU n).toLp (f n)‖ ≤ A)
    (hB : ∀ n, (∑ i, ‖(hV n i).toLp (fun x => fderiv ℝ (f n) x (b i))‖ ^ 2) ≤ B) :
    ∃ u : Lp E 2 (volume.restrict s), ∃ V : ι → Lp E 2 (volume.restrict s),
      ∃ k : ℕ → ℕ, Qy k ∧
        aLL (fun n => (hU (k n)).toLp (f (k n))) u ∧
        (∀ i, aLL
          (fun n => (hV (k n) i).toLp (fun x => fderiv ℝ (f (k n)) x (b i))) (V i)) ∧
        (∀ i (phi : D → ℝ), Qj ℝ ∞ phi → Qq phi → tsupport phi ⊆ s →
          (∫ x in s, phi x • V i x) = -(∫ x in s, fderiv ℝ phi x (b i) • u x)) ∧
        (∑ i, ‖V i‖ ^ 2) ≤ liminf
          (fun n => ∑ i, ‖(hV (k n) i).toLp (fun x => fderiv ℝ (f (k n)) x (b i))‖ ^ 2) atTop ∧
        (∑ i, ‖V i‖ ^ 2) ≤ B := by
  let U := fun n => (hU n).toLp (f n)
  have hUb : Bornology.IsBounded (range U) :=
    (Metric.isBounded_iff_subset_closedBall (0 : Lp E 2 (volume.restrict s))).mpr
      ⟨A, by rintro _ ⟨n, rfl⟩; simpa only [Metric.mem_closedBall, dist_zero_right] using hA n⟩
  obtain ⟨u, k0, hk0, hu⟩ := sfm U hUb
  let W : ℕ → PiLp 2 (fun _ : ι => Lp E 2 (volume.restrict s)) := fun n =>
    WithLp.toLp 2 (fun i => (hV (k0 n) i).toLp (fun x => fderiv ℝ (f (k0 n)) x (b i)))
  have fvn : ∀ n, ‖W n‖ ^ 2 ≤ B := by
    intro n
    rw [PiLp.norm_sq_eq_of_L2]
    exact hB (k0 n)
  have hWb : Bornology.IsBounded (range W) :=
    (Metric.isBounded_iff_subset_closedBall (0 : PiLp 2 (fun _ : ι => Lp E 2 (volume.restrict s)))).mpr
      ⟨Real.sqrt B, by
        rintro _ ⟨n, rfl⟩
        simpa only [Metric.mem_closedBall, dist_zero_right] using Real.le_sqrt_of_sq_le (fvn n)⟩
  obtain ⟨V, k1, hk1, hv⟩ := sfm W hWb
  have hu' : aLL (fun n => U (k0 (k1 n))) u :=
    fun L => (hu L).comp hk1.tendsto_atTop
  have hv' (i : ι) : aLL
      (fun n => (hV (k0 (k1 n)) i).toLp
        (fun x => fderiv ℝ (f (k0 (k1 n))) x (b i))) (V i) := by
    intro L
    exact hv (L.comp (PiLp.proj 2 (fun _ : ι => Lp E 2 (volume.restrict s)) i))
  have hls := r9x hv (fun n => fvn (k1 n))
  simp only [PiLp.norm_sq_eq_of_L2] at hls
  refine ⟨u, fun i => V i, k0 ∘ k1, hk0.comp hk1, hu', hv', ?_, hls, ?_⟩
  · intro i phi jw hc hsub
    exact aev7 hs (fun n => f (k0 (k1 n)))
      (fun n => hf _) (b i) (fun n => hU _) (fun n => hV _ i) hu' (hv' i) jw hc hsub
  · apply hls.trans
    apply liminf_le_of_le (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (fun n => Finset.sum_nonneg (fun i _ => sq_nonneg _))))
    intro a ha
    obtain ⟨n, hn⟩ := ha.exists
    exact hn.trans (hB (k0 (k1 n)))
end Poincare.Analysis.Sobolev.bgM
end
end
section
noncomputable section
open Filter Topology
namespace Poincare.Alexandrov
theorem nPt
    {X : Type*} [MetricSpace X] {p y : X} (hpy : p ≠ y) (K : ℝ)
    {c c' : ℝ} (hcc' : c < c')
    (aLC : ∀ s : ℝ, 0 < s → ∃ q : X, dist y q < s ∧
      c' * dist y q < dist p q - dist p y) :
    ∃ q : X, 0 < dist y q ∧ dist y q < dist p y ∧
      c < (dist p q - dist p y) / dist y q -
        (4 / (3 * (dist p y - dist y q)) + K * (dist p y + dist y q) / 4) *
          dist y q / 2 := by
  let a := dist p y
  have ha : 0 < a := dist_pos.mpr hpy
  let E : ℝ → ℝ := fun t => (4 / (3 * (a - t)) + K * (a + t) / 4) * t / 2
  have hE : Qx E 0 := by
    dsimp only [E]
    fun_prop (disch := positivity)
  have hE0 : E 0 = 0 := by simp [E]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), E t < c' - c :=
    hE.eventually_lt continuousAt_const (by rw [hE0]; linarith)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨q, b8V, nPu⟩ := aLC (min r a) (lt_min hr ha)
  have hqpos : 0 < dist y q := by
    apply dist_pos.mpr
    intro hq
    subst q
    simp only [dist_self, mul_zero, sub_self, lt_self_iff_false] at nPu
  have hqr : dist y q < r := b8V.trans_le (min_le_left _ _)
  have hqa : dist y q < a := b8V.trans_le (min_le_right _ _)
  have yJ : E (dist y q) < c' - c := by
    apply hball
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hqpos] using hqr
  have hratio : c' < (dist p q - dist p y) / dist y q :=
    (lt_div_iff₀ hqpos).mpr nPu
  refine ⟨q, hqpos, hqa, ?_⟩
  change c < (dist p q - dist p y) / dist y q - E (dist y q)
  linarith only [hratio, yJ]
end Poincare.Alexandrov
end
end
section
noncomputable section
open Filter Topology
namespace Poincare.Alexandrov
def aLG (r s t : ℝ) : ℝ :=
  Real.arccos ((Real.cosh r * Real.cosh s - Real.cosh t) /
    (Real.sinh r * Real.sinh s))
theorem g7l (r s t : ℝ) : 0 ≤ aLG r s t :=
  Real.arccos_nonneg _
theorem szY (r s t : ℝ) : aLG r s t ≤ Real.pi :=
  Real.arccos_le_pi _
theorem jfy (r s t : ℝ) :
    aLG r s t = aLG s r t := by
  simp only [aLG, mul_comm]
theorem nPi {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t)
    (hrs : |r - s| ≤ t) (htop : t ≤ r + s) :
    (Real.cosh r * Real.cosh s - Real.cosh t) / (Real.sinh r * Real.sinh s) ∈
      Set.Icc (-1 : ℝ) 1 := by
  have hden : 0 < Real.sinh r * Real.sinh s :=
    mul_pos (Real.sinh_pos_iff.mpr hr) (Real.sinh_pos_iff.mpr hs)
  have j4 : Real.cosh t ≤ Real.cosh (r + s) :=
    Real.cosh_le_cosh.mpr (by
      simpa only [abs_of_nonneg ht, abs_of_pos (add_pos hr hs)] using htop)
  have jG : Real.cosh (r - s) ≤ Real.cosh t :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg ht] using hrs)
  rw [Real.cosh_add] at j4
  rw [Real.cosh_sub] at jG
  constructor
  · apply (le_div_iff₀ hden).mpr
    linarith
  · apply (div_le_iff₀ hden).mpr
    linarith
theorem g7m {r s t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t)
    (hrs : |r - s| ≤ t) (htop : t ≤ r + s) :
    Real.cos (aLG r s t) =
      (Real.cosh r * Real.cosh s - Real.cosh t) / (Real.sinh r * Real.sinh s) := by
  exact Real.cos_arccos (nPi hr hs ht hrs htop).1
    (nPi hr hs ht hrs htop).2
theorem g7i {ι : Type*} {l : Filter ι}
    {r s t : ι → ℝ} {r₀ s₀ t₀ : ℝ}
    (hr : Tendsto r l (𝓝 r₀)) (hs : Tendsto s l (𝓝 s₀))
    (ht : Tendsto t l (𝓝 t₀)) (hr₀ : 0 < r₀) (hs₀ : 0 < s₀) :
    Tendsto (fun i => aLG (r i) (s i) (t i)) l
      (𝓝 (aLG r₀ s₀ t₀)) := by
  exact Real.continuous_arccos.continuousAt.tendsto.comp
    (((Real.continuous_cosh.tendsto _ |>.comp hr).mul
      (Real.continuous_cosh.tendsto _ |>.comp hs) |>.sub
      (Real.continuous_cosh.tendsto _ |>.comp ht)).div
      ((Real.continuous_sinh.tendsto _ |>.comp hr).mul
        (Real.continuous_sinh.tendsto _ |>.comp hs))
      (mul_ne_zero (ne_of_gt (Real.sinh_pos_iff.mpr hr₀))
        (ne_of_gt (Real.sinh_pos_iff.mpr hs₀))))
end Poincare.Alexandrov
end
end
section
open scoped BigOperators
namespace Poincare.Geometry.avP.aIX
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def bRO (x : ℝ) : ℝ := max 0 (-x)
lemma jfn (x : ℝ) : 0 ≤ bRO x := by
  exact le_max_left _ _
lemma sy4 (x : ℝ) : -x ≤ bRO x := by
  exact le_max_right _ _
lemma sy5
    (κ : ι → ℝ) (i : ι) (H β : ℝ) {m : ℕ}
    (htrace : H = ∑ j, κ j)
    (_hupper : ∀ j, κ j ≤ β)
    (hrest : (∑ j ∈ Finset.univ.erase i, κ j) ≤ (m : ℝ) * β)
    (_hm : 0 ≤ β) :
    -(bRO H) - (m : ℝ) * β ≤ κ i := by
  have hsum : (∑ j, κ j) = κ i + ∑ j ∈ Finset.univ.erase i, κ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi : κ i = H - ∑ j ∈ Finset.univ.erase i, κ j := by
    rw [htrace, hsum]
    ring
  rw [hi]
  linarith [hrest, sy4 H]
lemma nOT
    {m : ℕ} (κ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (H β : ℝ)
    (htrace : H = ∑ j, κ j)
    (j4 : ∀ j, κ j ≤ β) (hm : 0 ≤ β) :
    -(bRO H) - (m : ℝ) * β ≤ κ i := by
  apply sy5 κ i H β htrace j4
  · calc
      (∑ j ∈ Finset.univ.erase i, κ j) ≤
          (∑ _j ∈ Finset.univ.erase i, β) :=
        Finset.sum_le_sum fun j hj => j4 j
      _ = (m : ℝ) * β := by
        rw [Finset.sum_const]
        simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  · exact hm
lemma sy6
    {a b H β : ℝ} {m : ℕ}
    (ha : -(bRO H) - (m : ℝ) * β ≤ a) (ha' : a ≤ β)
    (hb : -(bRO H) - (m : ℝ) * β ≤ b) (hb' : b ≤ β)
    (hm : 0 ≤ β) :
    -(bRO H + (m : ℝ) * β) * β ≤ a * b := by
  have hL : -(bRO H) - (m : ℝ) * β ≤ 0 := by
    have hm' : 0 ≤ (m : ℝ) * β := mul_nonneg (Nat.cast_nonneg m) hm
    linarith [jfn H, hm']
  by_cases hb0 : 0 ≤ b
  · by_cases ha0 : 0 ≤ a
    · have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
      have htarget : -(bRO H + (m : ℝ) * β) * β ≤ 0 := by
        have hsum : 0 ≤ bRO H + (m : ℝ) * β := by
          exact add_nonneg (jfn H)
            (mul_nonneg (Nat.cast_nonneg m) hm)
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsum) hm
      linarith
    · have hmul : (-(bRO H) - (m : ℝ) * β) * b ≤ a * b :=
        mul_le_mul_of_nonneg_right ha hb0
      have hmul' : -(bRO H + (m : ℝ) * β) * β ≤
          (-(bRO H) - (m : ℝ) * β) * b := by
        nlinarith [hb', hm, jfn H]
      exact hmul'.trans hmul
  · have bl4 : b ≤ 0 := le_of_not_ge hb0
    have hmul : β * b ≤ a * b :=
      mul_le_mul_of_nonpos_right ha' bl4
    have hmul' : -(bRO H + (m : ℝ) * β) * β ≤ β * b := by
      nlinarith [hb, hm, jfn H]
    exact hmul'.trans hmul
lemma sy7
    {m : ℕ} (κ : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) (H β : ℝ)
    (htrace : H = ∑ k, κ k) (j4 : ∀ k, κ k ≤ β) (hβ : 0 ≤ β) :
    -(bRO H + (m : ℝ) * β) * β ≤ κ i * κ j := by
  apply sy6
  · exact nOT κ i H β htrace j4 hβ
  · exact j4 i
  · exact nOT κ j H β htrace j4 hβ
  · exact j4 j
  · exact hβ
lemma nOU
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ u v : ι → ℝ) :
    (∑ i, κ i * u i ^ 2) * (∑ j, κ j * v j ^ 2) -
        (∑ i, κ i * u i * v i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        κ i * κ j * (u i * v j - u j * v i) ^ 2 := by
  have hprod (f g : ι → ℝ) :
      (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hswap (f : ι → ι → ℝ) :
      (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f j i := by
    rw [Finset.sum_comm]
  have hA := hswap (fun i j => κ i * u i ^ 2 * (κ j * v j ^ 2))
  have mD :
      (∑ i, ∑ j, (κ i * u i * v i) * (κ j * u j * v j)) =
        ∑ i, ∑ j, κ i * κ j * (u i * v j * (u j * v i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hA0 :
      (∑ i, ∑ j, (κ i * u i ^ 2) * (κ j * v j ^ 2)) =
        ∑ i, ∑ j, κ i * κ j * (u i * v j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hB0 :
      (∑ i, ∑ j, (κ j * u j ^ 2) * (κ i * v i ^ 2)) =
        ∑ i, ∑ j, κ i * κ j * (u j * v i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have kF (i j : ι) :
      (1 / 2 : ℝ) * (κ i * κ j * (u i * v j - u j * v i) ^ 2) =
        (1 / 2 : ℝ) * (κ i * κ j * (u i * v j) ^ 2) -
          (κ i * κ j * (u i * v j * (u j * v i))) +
            (1 / 2 : ℝ) * (κ i * κ j * (u j * v i) ^ 2) := by
    ring
  calc
    _ = (∑ i, ∑ j, (κ i * u i ^ 2) * (κ j * v j ^ 2)) -
          (∑ i, ∑ j, (κ i * u i * v i) * (κ j * u j * v j)) := by
      simp only [pow_two]
      rw [hprod, hprod]
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j,
          κ i * κ j * (u i * v j - u j * v i) ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      simp_rw [kF]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hA0]
      rw [hA0, hB0] at hA
      rw [mD]
      simp only [← Finset.mul_sum]
      linear_combination (1 / 2 : ℝ) * hA
lemma sy8
    {m : ℕ} (κ u v : Fin (m + 1) → ℝ) (H β : ℝ)
    (htrace : H = ∑ i, κ i) (j4 : ∀ i, κ i ≤ β) (hβ : 0 ≤ β)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1)
    (huv : ∑ i, u i * v i = 0) :
    -(bRO H + (m : ℝ) * β) * β ≤
      (∑ i, κ i * u i ^ 2) * (∑ j, κ j * v j ^ 2) -
        (∑ i, κ i * u i * v i) ^ 2 := by
  have hpair (i j : Fin (m + 1)) :
      -(bRO H + (m : ℝ) * β) * β ≤ κ i * κ j :=
    sy7 κ i j H β htrace j4 hβ
  have hterm (i j : Fin (m + 1)) :
      (-(bRO H + (m : ℝ) * β) * β) *
          (u i * v j - u j * v i) ^ 2 ≤
        κ i * κ j * (u i * v j - u j * v i) ^ 2 := by
    exact mul_le_mul_of_nonneg_right (hpair i j) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i hi =>
    Finset.sum_le_sum (s := Finset.univ) fun j hj => hterm i j
  have sy9 :
      ∑ i, ∑ j, (u i * v j - u j * v i) ^ 2 = 2 := by
    have hid := nOU (fun _ => 1) u v
    simp only [one_mul, hu, hv, huv] at hid
    linarith
  rw [nOU]
  have abK := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [← Finset.mul_sum] at abK
  rw [sy9] at abK
  nlinarith
end Poincare.Geometry.avP.aIX
end
section
open scoped InnerProductSpace
namespace Poincare.Geometry.avP.aIX
theorem sy2
    {E : Type*} [Qa E] [Qk ℝ E]
    [FiniteDimensional ℝ E] (T : Submodule ℝ E)
    (hdim : Module.finrank ℝ T + 1 = Module.finrank ℝ E)
    (N : E) (hN : ⟪N, N⟫_ℝ = 1) (hNT : N ∈ Tᗮ)
    (w : E) (hw : w ∈ Tᗮ) : w = ⟪w, N⟫_ℝ • N := by
  have hN0 : N ≠ 0 := by
    intro hz
    simp [hz] at hN
  have hd : Module.finrank ℝ Tᗮ = 1 :=
    Submodule.finrank_add_finrank_orthogonal' hdim
  have hspan : Tᗮ = ℝ ∙ N :=
    eq_span_singleton_of_mem_of_finrank_eq_one hd hNT hN0
  rw [hspan, Submodule.mem_span_singleton] at hw
  obtain ⟨a, rfl⟩ := hw
  simp only [real_inner_smul_left, hN, mul_one]
theorem sy3
    {E : Type*} [Qa E] [Qk ℝ E]
    [FiniteDimensional ℝ E] (T : Submodule ℝ E)
    (hdim : Module.finrank ℝ T + 1 = Module.finrank ℝ E)
    (N : E) (hN : ⟪N, N⟫_ℝ = 1) (hNT : N ∈ Tᗮ)
    (v w : E) (hw : w ∈ Tᗮ) :
    ⟪v, w⟫_ℝ = ⟪v, N⟫_ℝ * ⟪w, N⟫_ℝ := by
  conv_lhs => rw [sy2 T hdim N hN hNT w hw]
  simp [real_inner_smul_right, mul_comm]
end Poincare.Geometry.avP.aIX
end
section
open Set
namespace Poincare.apI
theorem stn
    {X : Type*} [MetricSpace X] {K : Set X} (hK : Qt K) (p : X)
    {A B r0 : ℝ} (hA : 0 < A) (hAB : A < B) (hr0 : 0 < r0)
    (hsub : K ⊆ {x | 0 < dist p x ∧ dist p x < B * r0}) :
    ∃ F : Finset ℝ, (∀ r ∈ F, 0 < r ∧ r ≤ r0) ∧
      K ⊆ ⋃ r ∈ F, {x | A * r < dist p x ∧ dist p x < B * r} := by
  classical
  have hB : 0 < B := hA.trans hAB
  have hcover : K ⊆ ⋃ r ∈ Ioc (0 : ℝ) r0,
      {x | A * r < dist p x ∧ dist p x < B * r} := by
    intro x hx
    obtain ⟨hd, stJ⟩ := hsub hx
    have nW : dist p x / B < min r0 (dist p x / A) := by
      apply lt_min
      · exact (div_lt_iff₀ hB).mpr (by simpa only [mul_comm] using stJ)
      · exact div_lt_div_of_pos_left hd hA hAB
    obtain ⟨r, hr, hr'⟩ := exists_between
      (max_lt (lt_min hr0 (div_pos hd hA)) nW)
    have hpos : 0 < r := (le_max_left _ _).trans_lt hr
    have hBr : dist p x / B < r := (le_max_right _ _).trans_lt hr
    have hrA : r < dist p x / A := hr'.trans_le (min_le_right _ _)
    refine mem_iUnion₂.mpr ⟨r, ⟨hpos, hr'.le.trans (min_le_left _ _)⟩, ?_, ?_⟩
    · simpa only [mul_comm] using (lt_div_iff₀ hA).mp hrA
    · simpa only [mul_comm] using (div_lt_iff₀ hB).mp hBr
  obtain ⟨S, hS, hfinite, hcover⟩ := hK.elim_finite_subcover_image
    (b := Ioc (0 : ℝ) r0)
    (c := fun r => {x | A * r < dist p x ∧ dist p x < B * r})
    (fun _ _ => (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const)) hcover
  refine ⟨hfinite.toFinset, ?_, ?_⟩
  · intro r hr
    exact hS (hfinite.mem_toFinset.mp hr)
  · simpa only [hfinite.mem_toFinset] using hcover
end Poincare.apI
end
section
open Set
namespace Poincare.apI
theorem nNg
    {X : Type*} [MetricSpace X] {K : Set X} (hK : Qt K)
    (b : X → ℝ) (hb : ∀ x, 0 < b x) :
    ∃ F S : Finset X,
      (S : Set X) = {x | x ∈ K ∧ ∀ y, y ≠ x → b y ≤ dist y x} ∧
      K \ (S : Set X) ⊆ ⋃ y ∈ F, Metric.ball y (b y) \ {y} := by
  classical
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x => Metric.ball x (b x))
    (fun _ => Metric.isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hb x)⟩)
  let S : Set X := {x | x ∈ K ∧ ∀ y, y ≠ x → b y ≤ dist y x}
  have hSF : S ⊆ (F : Set X) := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF hx.1)
    by_contra hxF
    have hyx : y ≠ x := by
      intro hyx
      exact hxF (hyx ▸ hyF)
    have hle := hx.2 y hyx
    exact (not_lt_of_ge hle) (by simpa only [Metric.mem_ball, dist_comm] using hxy)
  have hS : S.Finite := F.finite_toSet.subset hSF
  have hw : ∀ x : X, ∃ y : X,
      ¬ (∀ z, z ≠ x → b z ≤ dist z x) → x ∈ Metric.ball y (b y) \ {y} := by
    intro x
    by_cases hx : ∀ z, z ≠ x → b z ≤ dist z x
    · exact ⟨x, fun h => False.elim (h hx)⟩
    · push Not at hx
      obtain ⟨y, hyx, hxy⟩ := hx
      refine ⟨y, fun _ => ⟨?_, ?_⟩⟩
      · simpa only [Metric.mem_ball, dist_comm] using hxy
      · exact fun h => hyx (mem_singleton_iff.mp h).symm
  choose c hc using hw
  refine ⟨F ∪ F.image c, hS.toFinset, hS.coe_toFinset, ?_⟩
  intro x hx
  have hxS : x ∉ S := by simpa only [hS.coe_toFinset] using hx.2
  have bpT : ¬ (∀ z, z ≠ x → b z ≤ dist z x) := by
    exact fun h => hxS ⟨hx.1, h⟩
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF hx.1)
  by_cases hxy' : x = y
  · subst y
    refine mem_iUnion₂.mpr ⟨c x, Finset.mem_union_right _ ?_, hc x bpT⟩
    exact Finset.mem_image.mpr ⟨x, hyF, rfl⟩
  · exact mem_iUnion₂.mpr
      ⟨y, Finset.mem_union_left _ hyF, hxy, fun h => hxy' (mem_singleton_iff.mp h)⟩
end Poincare.apI
end
section
open Set MeasureTheory Filter
open scoped Topology
namespace Poincare.apI
theorem nM7
    {X : Type*} [MetricSpace X] [Qo X] [BorelSpace X]
    {μ : Measure X} [NullSingletonClass μ] {E : Set X}
    (hE : Qv E) {h : X → ℝ} (hi : IntegrableOn h E μ)
    (p : X) {C : ℝ}
    (hbound : ∀ a : ℝ, 0 < a → (∫ x in E \ Metric.ball p a, h x ∂μ) ≤ C) :
    (∫ x in E, h x ∂μ) ≤ C := by
  let S : ℕ → Set X := fun j => E \ Metric.ball p ((1 / 2 : ℝ) ^ j)
  have hSm (j : ℕ) : Qv (S j) := hE.diff Metric.isOpen_ball.measurableSet
  have hmono : Monotone S := by
    intro i j hij x hx
    refine ⟨hx.1, ?_⟩
    intro hxj
    apply hx.2
    exact (Metric.ball_subset_ball (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij)) hxj
  have hUnion : (⋃ j, S j) = E \ {p} := by
    ext x
    constructor
    · intro hx
      rcases mem_iUnion.mp hx with ⟨j, hxj⟩
      refine ⟨hxj.1, ?_⟩
      intro hxp
      have heq : x = p := mem_singleton_iff.mp hxp
      apply hxj.2
      simp only [heq, Metric.mem_ball, dist_self]
      positivity
    · intro hx
      have hxp : x ≠ p := by simpa only [mem_singleton_iff] using hx.2
      obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).eventually_lt_const
          (dist_pos.mpr hxp)).exists
      apply mem_iUnion.mpr
      exact ⟨j, hx.1, fun hb => (not_lt_of_ge hj.le) (Metric.mem_ball.mp hb)⟩
  have ssG : IntegrableOn h (⋃ j, S j) μ := by
    rw [hUnion]
    exact hi.mono_set sdiff_subset
  have hlim := tendsto_setIntegral_of_monotone hSm hmono ssG
  have heq : (∫ x in ⋃ j, S j, h x ∂μ) = ∫ x in E, h x ∂μ := by
    rw [hUnion]
    exact setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton p))
  rw [heq] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall (fun j => hbound _ (by positivity)))
end Poincare.apI
end
section
set_option autoImplicit true
open Set Filter
namespace Poincare.apI
theorem ssq
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (abo : ∀ k, ∀ C : ℝ, ∃ j : ℕ, C < a k j) :
    ∃ phi : ℕ → ℕ, Qy phi ∧ ∀ k, b k < a k (phi k) := by
  classical
  have hnext (i k : ℕ) : ∃ j : ℕ, i < j ∧ b k < a k j := by
    obtain ⟨C, hC⟩ := ((Set.finite_Iic i).image (a k)).bddAbove
    obtain ⟨j, hj⟩ := abo k (max C (b k))
    refine ⟨j, ?_, (le_max_right _ _).trans_lt hj⟩
    by_contra hji
    have := hC ⟨j, not_lt.mp hji, rfl⟩
    exact (not_le_of_gt ((le_max_left _ _).trans_lt hj)) this
  choose next hindex hvalue using hnext
  let phi : ℕ → ℕ := fun k => Nat.rec (next 0 0) (fun i j => next j (i + 1)) k
  refine ⟨phi, strictMono_nat_of_lt_succ (fun k => hindex (phi k) (k + 1)), ?_⟩
  intro k
  cases k with
  | zero => exact hvalue 0 0
  | succ k => exact hvalue (phi k) (k + 1)
theorem nMQ
    (a b : ℕ → ℝ) (abo : ∀ C : ℝ, ∃ j : ℕ, C < a j) :
    ∃ phi : ℕ → ℕ, Qy phi ∧ ∀ k, b k < a (phi k) :=
  ssq (fun _ => a) b (fun _ => abo)
end Poincare.apI
end
section
open scoped InnerProductSpace BigOperators
namespace Poincare.apI
theorem e8S
    {E : Type*} [Qa E] [Qk ℝ E]
    (v w : E) {δ : ℝ} (hw : ‖w‖ ≤ 1)
    (atY : ⟪v, w⟫_ℝ ≤ -1 + 2 * δ) :
    1 - 2 * δ ≤ ‖v‖ := by
  have hCS := abs_real_inner_le_norm v w
  have j4 := mul_le_mul_of_nonneg_left hw (norm_nonneg v)
  nlinarith [neg_le_abs ⟪v, w⟫_ℝ]
theorem g6R (k : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (cQ : δ ≤ 1 / (8 * ((k : ℝ) + 1))) :
    δ < 1 / 2 ∧ (k : ℝ) * δ < (1 - 2 * δ) ^ 2 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((k : ℝ) + 1))).mp cQ
  have ad7 : 0 ≤ (k : ℝ) * δ := mul_nonneg hk hδ
  constructor <;> nlinarith [sq_nonneg δ]
theorem sxf
    {E ι : Type*} [Qa E] [Qk ℝ E] [Fintype ι]
    (v w : ι → E) {δ : ℝ} (hδ : 0 ≤ δ) (aqE : δ < 1 / 2)
    (cQ : (Fintype.card ι : ℝ) * δ < (1 - 2 * δ) ^ 2)
    (hw : ∀ i, ‖w i‖ ≤ 1)
    (atY : ∀ i, ⟪v i, w i⟫_ℝ ≤ -1 + 2 * δ)
    (mD : ∀ i j, i ≠ j → |⟪v i, v j⟫_ℝ| ≤ δ) :
    LinearIndependent ℝ v := by
  classical
  have hnorm (i : ι) : 1 - 2 * δ ≤ ‖v i‖ :=
    e8S (v i) (w i) (hw i) (atY i)
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hsum : (∑ j ∈ Finset.univ.erase i, ‖Matrix.gram ℝ v i j‖) ≤
      (Fintype.card ι : ℝ) * δ := by
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset i (Finset.univ : Finset ι))
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, δ := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [Matrix.gram_apply, Real.norm_eq_abs] using
          mD i j (Ne.symm (Finset.mem_erase.mp hj).1)
      _ = ((Finset.univ.erase i).card : ℝ) * δ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hδ
  have hdiag : (1 - 2 * δ) ^ 2 ≤ ‖Matrix.gram ℝ v i i‖ := by
    simpa only [Matrix.gram_apply, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v i‖)] using
      (sq_le_sq₀ (by linarith : 0 ≤ 1 - 2 * δ) (norm_nonneg (v i))).mpr (hnorm i)
  exact (hsum.trans_lt cQ).trans_le hdiag
theorem sxg
    {E ι : Type*} [Qa E] [Qk ℝ E] [Fintype ι]
    {v : ι → E} (hv : LinearIndependent ℝ v) :
    Function.Surjective (fun x : E => fun i => ⟪v i, x⟫_ℝ) := by
  classical
  have hunit : IsUnit (Matrix.gram ℝ v) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv))
  intro a
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit a
  refine ⟨∑ i, c i • v i, ?_⟩
  funext i
  simpa [Matrix.mulVec, dotProduct, Matrix.gram_apply, inner_sum, inner_smul_right,
    mul_comm] using congrFun hc i
end Poincare.apI
end
section
set_option autoImplicit true
open Set
namespace Poincare.apI
theorem sx8 (d : ℕ) {ℓ V H : ℝ}
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hV : 0 ≤ V) (hH : 0 ≤ H) :
    ∃ α : ℝ, 0 < α ∧ 1 / α ≤ 1 / 2 ∧
      ∀ r : ℝ, 0 < r → ∀ t ∈ Icc (3 * (ℓ * r) / 64) (15 * (ℓ * r) / 128),
        V * r ^ d ≤ α * t ^ d ∧ 2 * H / r ≤ α / t := by
  let c := 64 / (3 * ℓ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let α := 2 + 2 * H + V * c ^ d
  have hα2 : 2 ≤ α := by dsimp [α]; nlinarith [mul_nonneg hV (pow_nonneg hc d)]
  have hα : 0 < α := lt_of_lt_of_le (by norm_num) hα2
  refine ⟨α, hα, (one_div_le_one_div_of_le (by norm_num) hα2), ?_⟩
  intro r hr t ht
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have htr : t ≤ r := by
    have hh := mul_le_mul_of_nonneg_right hℓ1 hr.le
    nlinarith [ht.2]
  have hrc : r ≤ c * t := by
    have hden : 0 < 3 * ℓ := by positivity
    have hh : r * (3 * ℓ) ≤ 64 * t := by linarith [ht.1]
    dsimp [c]
    simpa only [div_mul_eq_mul_div] using (le_div_iff₀ hden).mpr hh
  constructor
  · calc
      V * r ^ d ≤ V * (c * t) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrc d) hV
      _ = V * c ^ d * t ^ d := by rw [mul_pow]; ring
      _ ≤ α * t ^ d := mul_le_mul_of_nonneg_right (by dsimp [α]; linarith)
        (pow_nonneg htpos.le d)
  · apply (div_le_div_iff₀ hr htpos).mpr
    have hh := mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ 2 * H)
    have hh' : 2 * H ≤ α := by dsimp [α]; nlinarith [mul_nonneg hV (pow_nonneg hc d)]
    nlinarith [mul_le_mul_of_nonneg_right hh' hr.le]
theorem sx9
    {m : ℕ} (hm : 1 ≤ m) {α C D P b r : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hb : 0 ≤ b) (hbr : 3 * b / 2 ≤ r) (N : ℕ) :
    3 * α * C * ((N : ℝ) * (D * r) ^ (m - 1)) * b +
        2 * P * (3 * b / 2) ^ m + 4 * α * b ^ m ≤
      (3 * α * C * (N : ℝ) * D ^ (m - 1) + 2 * P + 4 * α) * r ^ m := by
  have hr : 0 ≤ r := (by positivity : 0 ≤ 3 * b / 2).trans hbr
  have glj : b ≤ r := by linarith
  have sya : b ^ m ≤ r ^ m := pow_le_pow_left₀ hb glj m
  have syb : (3 * b / 2) ^ m ≤ r ^ m :=
    pow_le_pow_left₀ (by positivity) hbr m
  have fO : (D * r) ^ (m - 1) * b ≤ D ^ (m - 1) * r ^ m := by
    calc
      _ ≤ (D * r) ^ (m - 1) * r :=
        mul_le_mul_of_nonneg_left glj (by positivity)
      _ = _ := by
        rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
  have h1 := mul_le_mul_of_nonneg_left fO
    (by positivity : 0 ≤ 3 * α * C * (N : ℝ))
  have h2 := mul_le_mul_of_nonneg_left syb (by positivity : 0 ≤ 2 * P)
  have h3 := mul_le_mul_of_nonneg_left sya (by positivity : 0 ≤ 4 * α)
  nlinarith only [h1, h2, h3]
end Poincare.apI
end
section
set_option autoImplicit true
open Set
namespace Poincare.apI
theorem sye
    {ε C δ r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hC : 0 ≤ C) (_hδ : 0 ≤ δ) (aqC : δ ≤ (ε / 32) ^ 2)
    (hr : 0 < r) (azm : r ≤ ε / (32 * (C + 1))) :
    let q := ε / 64 * r
    let σ := ε ^ 2 / 2048
    0 < q ∧ δ ≤ ε ∧
      4 * Real.sqrt δ + 3 * q / r + 2 * C * r + σ ^ 2 / 8 ≤ ε / 2 := by
  dsimp only
  have yT : Real.sqrt δ ≤ ε / 32 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, aqC⟩
  have cX6 : δ ≤ ε := by nlinarith
  have hCr : 2 * C * r ≤ ε / 16 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 32 * (C + 1))).mp azm
    nlinarith
  have hσ : 0 ≤ ε ^ 2 / 2048 := by positivity
  have d2R : ε ^ 2 / 2048 ≤ ε / 2048 := by nlinarith
  have kHK : ε ^ 2 / 2048 ≤ 1 := by nlinarith
  have hσσ : (ε ^ 2 / 2048) ^ 2 / 8 ≤ ε / 16 := by nlinarith
  have hq : 3 * (ε / 64 * r) / r = 3 * ε / 64 := by field_simp
  refine ⟨by positivity, cX6, ?_⟩
  rw [hq]
  nlinarith
theorem nOH
    {k : ℕ} {Δ δ r : ℝ} (hΔ : 0 < Δ)
    (cQ : Δ ≤ 1 / (16 * ((k : ℝ) + 1)))
    (_hδ : 0 ≤ δ)
    (aqC : δ ≤ ((Δ / (8 * ((k : ℝ) + 1))) / 256) ^ 2)
    (hr : 0 < r) :
    let ε := Δ / (8 * ((k : ℝ) + 1))
    let σ := ε ^ 2 / 2048
    let τ := 1 / (1 + σ ^ 2 / 8)
    4 * (Δ / 4) * Real.sqrt δ * r ≤ (τ * r / 1024) / 256 := by
  let ε := Δ / (8 * ((k : ℝ) + 1))
  let σ := ε ^ 2 / 2048
  let τ := 1 / (1 + σ ^ 2 / 8)
  change 4 * (Δ / 4) * Real.sqrt δ * r ≤ (τ * r / 1024) / 256
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have g60 : Δ ≤ 1 / 16 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16 * ((k : ℝ) + 1))).mp cQ
    nlinarith [mul_nonneg hk hΔ.le]
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have cyd : ε * (8 * ((k : ℝ) + 1)) = Δ := by
    dsimp [ε]
    exact div_mul_cancel₀ _ (by positivity)
  have nOs : ε ≤ 1 / 128 := by nlinarith [mul_nonneg hε hk]
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hσ1 : σ ≤ 1 := by dsimp [σ]; nlinarith
  have hτ : 3 / 4 ≤ τ := by
    dsimp [τ]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hroot : Real.sqrt δ ≤ 1 / 32768 := by
    have hh : Real.sqrt δ ≤ ε / 256 :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, aqC⟩
    linarith
  have hp : Δ * Real.sqrt δ ≤ 1 / 524288 := by
    nlinarith [mul_le_mul g60 hroot (Real.sqrt_nonneg δ)
      (by norm_num : (0 : ℝ) ≤ 1 / 16)]
  have hpr := mul_le_mul_of_nonneg_right hp hr.le
  have htr := mul_le_mul_of_nonneg_right hτ hr.le
  nlinarith
theorem syf
    {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (cqQ : Δ ≤ 1 / (16 * ((k : ℝ) + 1))) :
    let ε := Δ / (8 * ((k : ℝ) + 1))
    let σ := ε ^ 2 / 2048
    let τ := 1 / (1 + σ ^ 2 / 8)
    ∃ δ₀ μ η : ℝ, 0 < δ₀ ∧ 0 < μ ∧ 0 < η ∧
      ∀ C : ℝ, 0 ≤ C →
      ∃ r₀ H : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ 0 ≤ H ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ r : ℝ, 0 < r → r ≤ r₀ →
        δ ≤ (ε / 256) ^ 2 ∧ δ ≤ ε ∧
        (4 * Real.sqrt δ + 3 * (μ * r) / r + 2 * C * r + σ ^ 2 / 8 ≤ ε / 2) ∧
        4 * (Δ / 4) * Real.sqrt δ * r ≤ (τ * r / 1024) / 256 ∧
        min ((τ * r / 1024) / 96) ((μ * r) / 2) = η * r ∧
        max C (3 / (τ * r / 1024)) ≤ H / r := by
  dsimp only
  let ε := Δ / (8 * ((k : ℝ) + 1))
  let σ := ε ^ 2 / 2048
  let τ := 1 / (1 + σ ^ 2 / 8)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hh := (le_div_iff₀ (by positivity : 0 < 16 * ((k : ℝ) + 1))).mp cqQ
    have heq : ε * (8 * ((k : ℝ) + 1)) = Δ := by
      dsimp [ε]; exact div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hk hΔ.le, mul_nonneg hk hε.le]
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let μ := ε / 64
  let η := min (τ / 98304) (μ / 2)
  refine ⟨(ε / 256) ^ 2, μ, η, by positivity, by dsimp [μ]; positivity,
    by dsimp [η, μ]; positivity, ?_⟩
  intro C hC
  let r₀ := min (1 / 2) (ε / (32 * (C + 1)))
  let H := max C (3072 / τ)
  refine ⟨r₀, H, by dsimp [r₀]; positivity, min_le_left _ _,
    le_max_of_le_left hC, ?_⟩
  intro δ hδ aqC r hr azm
  have hr1 : r ≤ 1 := (azm.trans (min_le_left _ _)).trans (by norm_num)
  have syg : δ ≤ (ε / 32) ^ 2 := by nlinarith
  have aed := sye hε hε1 hC hδ
    syg hr (azm.trans (min_le_right _ _))
  refine ⟨aqC, aed.2.1, aed.2.2,
    nOH hΔ cqQ hδ aqC hr, ?_, ?_⟩
  · change min ((τ * r / 1024) / 96) ((μ * r) / 2) = min (τ / 98304) (μ / 2) * r
    rw [min_mul_of_nonneg _ _ hr.le]
    congr 1 <;> ring
  · apply max_le
    · apply (le_div_iff₀ hr).mpr
      exact (mul_le_of_le_one_right hC hr1).trans (le_max_left _ _)
    · have heq : 3 / (τ * r / 1024) = (3072 / τ) / r := by field_simp; norm_num
      rw [heq]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hr.le
end Poincare.apI
end
section
set_option autoImplicit true
open Set
theorem IsProperMap.nOJ
    {X : Type*} [Qg X] {f : X → ℝ} {b s : ℝ}
    (h : IsProperMap ((Ioo (b - s / 16) (b + s / 16)).restrictPreimage f)) :
    IsProperMap ((Ioo (0 : ℝ) (s / 8)).restrictPreimage
      (fun x => f x - b + s / 16)) := by
  have ahM (x : ℝ) :
      x ∈ Ioo (b - s / 16) (b + s / 16) ↔
        x - b + s / 16 ∈ Ioo (0 : ℝ) (s / 8) := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith
  let target : Ioo (b - s / 16) (b + s / 16) ≃ₜ Ioo (0 : ℝ) (s / 8) :=
    ((Homeomorph.subRight b).trans (Homeomorph.addRight (s / 16))).subtype ahM
  let source :
      ((fun x => f x - b + s / 16) ⁻¹' Ioo (0 : ℝ) (s / 8)) ≃ₜ
        (f ⁻¹' Ioo (b - s / 16) (b + s / 16)) :=
    (Homeomorph.refl X).subtype (fun x => (ahM (f x)).symm)
  exact (target.isProperMap.comp h).comp source.isProperMap
end
section
set_option autoImplicit true
open Set
namespace Poincare.apI
theorem nOE :
    ∃ T : Finset (Icc (7 / 12 : ℝ) (3 / 5)),
      ∀ τ r v : ℝ, 0 < τ → 0 < r →
        v / (2 * τ * r) ∈ Icc (7 / 12 : ℝ) (3 / 5) →
        ∃ t ∈ T, |v - 2 * τ * ((t : ℝ) * r)| ≤ (τ * r / 1024) / 128 := by
  classical
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc (7 / 12 : ℝ) (3 / 5) => Metric.ball (t : ℝ) (1 / 262144))
    (fun _ => Metric.isOpen_ball)
    (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simp⟩)
  refine ⟨T, ?_⟩
  intro τ r v hτ hr hv
  obtain ⟨t, ht, hdist⟩ := mem_iUnion₂.mp (hT hv)
  rw [Metric.mem_ball, Real.dist_eq] at hdist
  refine ⟨t, ht, ?_⟩
  have heq : v - 2 * τ * ((t : ℝ) * r) =
      (2 * τ * r) * (v / (2 * τ * r) - (t : ℝ)) := by field_simp
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * τ * r)]
  have hh := mul_le_mul_of_nonneg_left hdist.le (by positivity : 0 ≤ 2 * τ * r)
  nlinarith
noncomputable def gli : Finset (Icc (7 / 12 : ℝ) (3 / 5)) :=
  Classical.choose nOE
theorem sx6 (τ r v : ℝ) (hτ : 0 < τ) (hr : 0 < r)
    (hv : v / (2 * τ * r) ∈ Icc (7 / 12 : ℝ) (3 / 5)) :
    ∃ t ∈ gli,
      |v - 2 * τ * ((t : ℝ) * r)| ≤ (τ * r / 1024) / 128 :=
  Classical.choose_spec nOE τ r v hτ hr hv
theorem sx7 {τ r d v : ℝ}
    (hτ : 0 < τ) (hr : 0 < r)
    (hd : d ∈ Icc (113 * r / 96) (19 * r / 16))
    (hv : |v - τ * d| ≤ τ * (r / 65536)) :
    v / (2 * τ * r) ∈ Icc (7 / 12 : ℝ) (3 / 5) := by
  have hden : 0 < 2 * τ * r := by positivity
  have hlo := mul_le_mul_of_nonneg_left hd.1 hτ.le
  have hhi := mul_le_mul_of_nonneg_left hd.2 hτ.le
  rcases abs_le.mp hv with ⟨hl, hu⟩
  constructor
  · apply (le_div_iff₀ hden).mpr
    nlinarith
  · apply (div_le_iff₀ hden).mpr
    nlinarith
end Poincare.apI
end
section
set_option autoImplicit true
open Matrix
open scoped BigOperators ContDiff NNReal
noncomputable section
local instance : Qa (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.normedAddCommGroup
local instance : Qb ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.normedSpace
namespace Poincare.Geometry.avP.Operator
def aMV (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • (A * A + Matrix.adjugate A)
end Poincare.Geometry.avP.Operator
end
end
section
set_option autoImplicit true
open scoped BigOperators
namespace Poincare.Geometry.avP.Operator
def aFG : Fin 3 → Fin 3 := ![1, 2, 0]
def aFH : Fin 3 → Fin 3 := ![2, 0, 1]
def bxm (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => R (aFG i) (aFH i) (aFG j) (aFH j)
noncomputable def bBQ (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Qf ℝ (Fin 3) →ₗ[ℝ] Qf ℝ (Fin 3) :=
  (bxm R).toEuclideanLin
theorem nO9
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hpair : ∀ i j k l, R i j k l = R k l i j) :
    (bxm R).IsSymm := by
  ext i j
  exact hpair _ _ _ _
theorem eHy
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hpair : ∀ i j k l, R i j k l = R k l i j) :
    (bBQ R).IsSymmetric := by
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (nO9 R hpair))
theorem jfr
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (v : Qf ℝ (Fin 3)) :
    inner ℝ v (bBQ R v) =
      dotProduct v ((bxm R).mulVec v) := by
  simp [bBQ, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
  exact dotProduct_comm _ _
private theorem nPa (f : Fin 3 → Fin 3 → ℝ)
    (bgF : ∀ i j, f i j = -f j i) :
    (∑ i, ∑ j, f i j ^ 2) = 2 * ∑ a, f (aFG a) (aFH a) ^ 2 := by
  have hdiag (i) : f i i = 0 := by linarith [bgF i i]
  simp [Fin.sum_univ_succ, aFG, aFH, hdiag]
  rw [bgF 1 0, bgF 0 2, bgF 2 1]
  ring
theorem szt
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k) :
    (∑ i, ∑ j, R i j i j) = 2 * Matrix.trace (bxm R) := by
  have hdiag (i) : R i i i i = 0 := by linarith [fO i i i i]
  have hswap (i j) : R i j i j = R j i j i := by
    rw [fO i j i j, hlast j i i j, neg_neg]
  simp [Matrix.trace, bxm, Fin.sum_univ_succ, aFG, aFH, hdiag]
  rw [hswap 1 0, hswap 0 2, hswap 2 1]
  ring
theorem szu
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k) :
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) =
      4 * ∑ i, ∑ j, bxm R i j ^ 2 := by
  have kHX (i j) := nPa (fun k l => R i j k l) (hlast i j)
  have g7g (a) := nPa
    (fun i j => R i j (aFG a) (aFH a))
    (fun i j => fO i j (aFG a) (aFH a))
  calc
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) =
        2 * ∑ a, ∑ i, ∑ j, R i j (aFG a) (aFH a) ^ 2 := by
      simp_rw [kHX]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      ring
    _ = 4 * ∑ i, ∑ j, bxm R i j ^ 2 := by
      simp_rw [g7g]
      simp only [bxm, Fin.sum_univ_succ, Fin.sum_univ_zero]
      ring
theorem szv (A : Matrix (Fin 3) (Fin 3) ℝ) :
    LinearMap.trace ℝ (Qf ℝ (Fin 3)) A.toEuclideanLin = A.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
theorem szw
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm)
    (b : OrthonormalBasis (Fin 3) ℝ (Qf ℝ (Fin 3))) :
    (∑ i, ∑ j, A i j ^ 2) = ∑ i, ‖A.toEuclideanLin (b i)‖ ^ 2 := by
  have hsym : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  have zQ (c : OrthonormalBasis (Fin 3) ℝ (Qf ℝ (Fin 3))) :
      LinearMap.trace ℝ (Qf ℝ (Fin 3))
          (A.toEuclideanLin * A.toEuclideanLin) =
        ∑ i, ‖A.toEuclideanLin (c i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ c]
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.End.mul_apply, ← hsym]
    exact real_inner_self_eq_norm_sq _
  rw [← zQ b, zQ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply,
    EuclideanSpace.basisFun_apply, Matrix.mulVec_single, Matrix.col]
  exact Finset.sum_comm
theorem gll
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    LinearMap.trace ℝ (Qf ℝ (Fin 3)) (bBQ R) =
      Matrix.trace (bxm R) := by
  exact szv (bxm R)
theorem szx
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hpair : ∀ i j k l, R i j k l = R k l i j)
    (b : OrthonormalBasis (Fin 3) ℝ (Qf ℝ (Fin 3))) :
    (∑ i, ‖bBQ R (b i)‖ ^ 2) =
      ∑ i, ∑ j, (bxm R i j) ^ 2 := by
  symm
  exact szw (bxm R)
    (nO9 R hpair) b
theorem nO8
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k) :
    (∑ i, ∑ j, R i j i j) =
      2 * LinearMap.trace ℝ (Qf ℝ (Fin 3)) (bBQ R) := by
  rw [szt R fO hlast, gll]
theorem szn
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (fO : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hpair : ∀ i j k l, R i j k l = R k l i j)
    (b : OrthonormalBasis (Fin 3) ℝ (Qf ℝ (Fin 3))) :
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) =
      4 * ∑ i, ‖bBQ R (b i)‖ ^ 2 := by
  rw [szu R fO hlast,
    szx R hpair b]
end Poincare.Geometry.avP.Operator
end
section
set_option warningAsError true
open Set
namespace PoincareMT
theorem urr
    {X : Type*} [Ja X] {f g : ℝ → X} {a b : ℝ}
    (hf : Qr f a b) (heq : EqOn f g (uIcc a b)) :
    Qr g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hbound⟩ := hf epsilon hepsilon
  refine ⟨delta, hdelta, fun E hE hlen => ?_⟩
  have hsum : (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) =
      ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq (hE.1 i hi).1, heq (hE.1 i hi).2]
  rw [← hsum]
  exact hbound E hE hlen
end PoincareMT
end
section
noncomputable section
set_option warningAsError true
open Set
namespace PoincareMT.M64
variable {E F G : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
  [Qa G] [Qb ℝ G]
theorem oBf (f : F → G) (e : E ≃L[ℝ] F)
    (a : F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (a + e z))) x v w =
      fderiv ℝ (fderiv ℝ f) (a + e x) (e v) (e w) := by
  have h := e.iteratedFDerivWithin_comp_right (fun z => f (a + z))
    uniqueDiffOn_univ (mem_univ (e x)) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_left] at h
  have hh := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) G =>
    T ![v, w]) h
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, ContinuousLinearEquiv.coe_coe,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Function.comp_def] using hh
end PoincareMT.M64
end
end
section
noncomputable section
set_option warningAsError true
open Set Metric Filter
open scoped Topology ContDiff
namespace PoincareMT
private theorem uzX {N K : ℕ}
    {h : Qf ℝ (Fin N) → Qf ℝ (Fin K)}
    {a : Qf ℝ (Fin N)} (hh : Qm ℝ 2 h a) :
    ∃ g : Qf ℝ (Fin N) → Qf ℝ (Fin K),
      Qj ℝ 2 g ∧ Qq g ∧
      g =ᶠ[𝓝 a] h := by
  obtain ⟨r, hr, hrc⟩ := Metric.mem_nhds_iff.mp (hh.eventually (by norm_num))
  let oF : ContDiffBump a :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let g (y : Qf ℝ (Fin N)) := oF y • h y
  have alb : Qj ℝ 2 oF := oF.contDiff
  have hg : Qj ℝ 2 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ ball a r
    · exact alb.contDiffAt.smul (hrc hy)
    · have hys : y ∉ tsupport oF := by
        rw [oF.tsupport_eq]
        exact fun h => hy ((closedBall_subset_ball (by dsimp only [oF]; linarith)) h)
      have hz : g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hys] with z hz
        change oF z • h z = 0
        simp only [hz, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hgc : Qq g := oF.hasCompactSupport.smul_right
  refine ⟨g, hg, hgc, ?_⟩
  filter_upwards [oF.eventuallyEq_one] with y hy
  change oF y • h y = h y
  simp only [hy, Pi.one_apply, one_smul]
private theorem oCN
    {E F : Type*} [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F] {g : E → F}
    (hg : Qj ℝ 1 g) (hgc : Qq g) :
    ∃ C : ℝ, ∀ y, ‖fderiv ℝ g y‖ ≤ C :=
  (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
private theorem uzY
    {E F : Type*} [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F] {g : E → F}
    (hg : Qj ℝ 2 g) (hgc : Qq g) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, ‖fderiv ℝ g y‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C := by
  have hD : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hDc : Qq (fderiv ℝ g) := hgc.fderiv ℝ
  obtain ⟨C1, hC1⟩ := oCN (hg.of_le (by norm_num)) hgc
  obtain ⟨C2, hC2⟩ := oCN hD hDc
  refine ⟨max (max C1 C2) 0 + 1, by positivity, ?_⟩
  intro y
  constructor
  · exact (hC1 y).trans (by linarith [le_max_left C1 C2, le_max_left (max C1 C2) 0])
  · exact (hC2 y).trans (by linarith [le_max_right C1 C2, le_max_left (max C1 C2) 0])
theorem ueY {N K : ℕ}
    {h : Qf ℝ (Fin N) → Qf ℝ (Fin K)}
    {a : Qf ℝ (Fin N)} (hh : Qm ℝ 2 h a) :
    ∃ (g : Qf ℝ (Fin N) → Qf ℝ (Fin K)) (C : ℝ),
      0 < C ∧ Qj ℝ 2 g ∧ Qq g ∧
      (∀ y, ‖fderiv ℝ g y‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C) ∧
      g =ᶠ[𝓝 a] h := by
  obtain ⟨g, hg, hgc, heq⟩ := uzX hh
  obtain ⟨C, hC, hbounds⟩ := uzY hg hgc
  exact ⟨g, C, hC, hg, hgc, hbounds, heq⟩
end PoincareMT
end
end
section
open Set Filter
open scoped Topology
theorem uzP
    {X : Type*} [Qg X] {gamma : ℝ → X} {L : ℝ} {C : Set X}
    (hc : Qh gamma (Icc 0 L)) (hC : IsClosed C) (hzero : gamma 0 ∉ C)
    (hlocal : ∀ u ∈ Ioo 0 L, gamma u ∈ C → ∀ᶠ t in 𝓝 u, gamma t ∈ C) :
    ∀ u ∈ Ioo 0 L, gamma u ∉ C := by
  let O := Ioo (0 : ℝ) L ∩ interior (gamma ⁻¹' C)
  have hO : IsOpen O := isOpen_Ioo.inter isOpen_interior
  have hclosed : IsClosed (Icc (0 : ℝ) L ∩ gamma ⁻¹' C) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc hC
  have hclosure : closure O ⊆ Icc 0 L ∩ gamma ⁻¹' C := by
    apply closure_minimal _ hclosed
    intro t ht
    exact ⟨Ioo_subset_Icc_self ht.1, interior_subset ht.2⟩
  have abE : closure O ∩ Ico 0 L ⊆ O := by
    intro t ht
    have hmem : gamma t ∈ C := (hclosure ht.1).2
    have htpos : 0 < t := by
      rcases ht.2.1.eq_or_lt with heq | hlt
      · exact False.elim (hzero (heq.symm ▸ hmem))
      · exact hlt
    exact ⟨⟨htpos, ht.2.2⟩, mem_interior_iff_mem_nhds.mpr (hlocal t ⟨htpos, ht.2.2⟩ hmem)⟩
  intro u hu hmem
  have huO : u ∈ O :=
    ⟨hu, mem_interior_iff_mem_nhds.mpr (hlocal u hu hmem)⟩
  have hall : Ico (0 : ℝ) L ⊆ O :=
    isPreconnected_Ico.subset_of_closure_inter_subset
      hO ⟨u, ⟨hu.1.le, hu.2⟩, huO⟩ abE
  exact (lt_irrefl (0 : ℝ)) (hall ⟨le_rfl, hu.1.trans hu.2⟩).1.1
end
section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem uzS
    {X : Type*} [Qg X] {q : ℝ → X} {A : ℝ} (hA : 0 < A)
    (hq : Qh q (Icc 0 A)) {K : Set X} (hK : IsClosed K)
    (hzero : q 0 ∈ K) (c99 : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ K)
    (hout : q A ∉ K) :
    ∃ b ∈ Ioo 0 A, q b ∈ frontier K ∧ MapsTo q (Icc 0 b) K := by
  obtain ⟨eta, jh, hprefix⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp c99
  let S := {t ∈ Icc (0 : ℝ) A | q t ∉ K}
  have hS : S.Nonempty := ⟨A, ⟨hA.le, le_rfl⟩, hout⟩
  have hbound : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  let b := sInf S
  have hbl : min eta A ≤ b := le_csInf hS (by
    intro t ht
    by_contra hn
    have bLf : t < min eta A := lt_of_not_ge hn
    have htpos : 0 < t := lt_of_le_of_ne ht.1.1 (by
      intro heq
      exact ht.2 (heq ▸ hzero))
    exact ht.2 (hprefix ⟨htpos, bLf.trans_le (min_le_left _ _)⟩))
  have hbpos : 0 < b := (lt_min jh hA).trans_le hbl
  have hbA : b ≤ A := csInf_le hbound ⟨⟨hA.le, le_rfl⟩, hout⟩
  have hpre : MapsTo q (Ico 0 b) K := by
    intro t ht
    by_contra hnot
    exact ht.2.not_ge (csInf_le hbound ⟨⟨ht.1, ht.2.le.trans hbA⟩, hnot⟩)
  have jwD : MapsTo q (Icc 0 b) K := by
    have hc : Qh q (closure (Ico 0 b)) := by
      rw [closure_Ico hbpos.ne]
      exact hq.mono (Icc_subset_Icc le_rfl hbA)
    have h := hpre.closure_of_continuousOn hc
    simpa only [closure_Ico hbpos.ne, hK.closure_eq] using h
  have hbK : q b ∈ K := jwD ⟨hbpos.le, le_rfl⟩
  have eNl : q b ∈ closure Kᶜ := by
    have hsub : closure S ⊆ Icc 0 A :=
      closure_minimal (fun _ ht => ht.1) isClosed_Icc
    have hmap : MapsTo q S Kᶜ := fun _ ht => ht.2
    exact hmap.closure_of_continuousOn (hq.mono hsub) (csInf_mem_closure hS hbound)
  refine ⟨b, ⟨hbpos, lt_of_le_of_ne hbA ?_⟩, ?_, jwD⟩
  · intro heq
    exact hout (heq ▸ hbK)
  · rw [frontier_eq_closure_inter_closure, hK.closure_eq]
    exact ⟨hbK, eNl⟩
end PoincareMT
end
section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem uAI
    {X Y Z : Type*} [Qg X] [Qg Y]
    [Qg Z] [T2Space Z]
    {S : Set X} {T : Set Y} (hS : Qt S) (hT : Qt T)
    {f : Y → Z} {c : X → Z} {g : X → Y}
    (hf : Qh f T) (hc : Qh c S) (hg : Qh g S)
    (hlift : ∀ x ∈ S, f (g x) = c x)
    (hlocal : ∀ x ∈ S, ∃ W ∈ 𝓝 (g x), InjOn f W) :
    Qt {p : X × Y | p.1 ∈ S ∧ p.2 ∈ T ∧ f p.2 = c p.1 ∧ p.2 ≠ g p.1} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let C : Set (S × T) := {p | f p.2 = c p.1 ∧ (p.2 : Y) ≠ g p.1}
  have hfc : Qe (fun p : S × T => f p.2) :=
    hf.domRestrict.comp continuous_snd
  have hcc : Qe (fun p : S × T => c p.1) :=
    hc.domRestrict.comp continuous_fst
  have hgc : Qe (fun p : S × T => g p.1) :=
    hg.domRestrict.comp continuous_fst
  have hclosed : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    change ¬ (f p.2 = c p.1 ∧ (p.2 : Y) ≠ g p.1) at hp
    by_cases he : f p.2 = c p.1
    · have heq : (p.2 : Y) = g p.1 := by tauto
      obtain ⟨W, hW, hi⟩ := hlocal p.1 p.1.property
      have hgW : ∀ᶠ q : S × T in 𝓝 p, g q.1 ∈ W := hgc.continuousAt hW
      have hyW : ∀ᶠ q : S × T in 𝓝 p, (q.2 : Y) ∈ W :=
        (continuous_subtype_val.comp continuous_snd).continuousAt (by
          change W ∈ 𝓝 (p.2 : Y)
          rwa [heq])
      filter_upwards [hgW, hyW] with q hqg hqy
      change ¬ (f q.2 = c q.1 ∧ (q.2 : Y) ≠ g q.1)
      rintro ⟨hqe, hqn⟩
      exact hqn (hi hqy hqg (hqe.trans (hlift q.1 q.1.property).symm))
    · filter_upwards [(isOpen_ne_fun hfc hcc).mem_nhds he] with q hq
      exact fun h => hq h.1
  have himage : (fun p : S × T => ((p.1 : X), (p.2 : Y))) '' C =
      {p : X × Y | p.1 ∈ S ∧ p.2 ∈ T ∧ f p.2 = c p.1 ∧ p.2 ≠ g p.1} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1.property, q.2.property, hq⟩
    · rintro ⟨hpS, hpT, hp⟩
      exact ⟨(⟨p.1, hpS⟩, ⟨p.2, hpT⟩), hp, rfl⟩
  rw [← himage]
  exact hclosed.isCompact.image
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
end PoincareMT
end
section
open Set Metric
open scoped Topology
namespace PoincareMT
theorem oCU
    {E X : Type*} [Qa E] [Qb ℝ E] [ProperSpace E]
    [Qg X] {e : E → X} {R : ℝ}
    (he : Qh e (closedBall 0 R)) {B : Set X} (hB : IsClosed B) :
    Qt {v : E | ‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ B} := by
  have hclosed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsClosed (closedBall (0 : E) R ∩ (fun v => e (t • v)) ⁻¹' B) := by
    have hmap : MapsTo (fun v : E => t • v) (closedBall 0 R) (closedBall 0 R) := by
      intro v hv
      rw [mem_closedBall, dist_zero_right] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans (by simpa using hv)
    have hc := he.comp (continuous_const.smul continuous_id).continuousOn hmap
    exact hc.preimage_isClosed_of_isClosed isClosed_closedBall hB
  have heq : {v : E | ‖v‖ ≤ R ∧ ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) ∈ B} =
      ⋂ t ∈ Icc (0 : ℝ) 1, closedBall 0 R ∩ (fun v : E => e (t • v)) ⁻¹' B := by
    ext v
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage,
      mem_closedBall, dist_zero_right]
    constructor
    · intro hv t ht
      exact ⟨hv.1, hv.2 t ht⟩
    · intro hv
      exact ⟨(hv 0 ⟨le_rfl, zero_le_one⟩).1, fun t ht => (hv t ht).2⟩
  apply (isCompact_closedBall (0 : E) R).of_isClosed_subset
  · rw [heq]
    exact isClosed_biInter hclosed
  · intro v hv
    simpa only [mem_closedBall, dist_zero_right] using hv.1
end PoincareMT
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT
theorem uAm
    {E : Type*} [Qg E] [SMul ℝ E] [ContinuousSMul ℝ E]
    {O : Set E} (hO : IsOpen O) {v : E}
    (ahG : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ O) :
    ∃ A > (1 : ℝ), ∃ W ∈ 𝓝 v, ∀ w ∈ W, ∀ t ∈ Icc (0 : ℝ) A, t • w ∈ O := by
  have hpre : IsOpen {p : ℝ × E | p.1 • p.2 ∈ O} :=
    hO.preimage (continuous_fst.smul continuous_snd)
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({v} : Set E) ⊆ {p : ℝ × E | p.1 • p.2 ∈ O} := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    have hwv : w = v := hw
    change t • w ∈ O
    simpa only [hwv] using ahG t ht
  obtain ⟨X, W, hX, hW, hIX, hvW, hXW⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hpre hsub
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp
    (hX.mem_nhds (hIX (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)))
  refine ⟨1 + delta / 2, by linarith, W, hW.mem_nhds (hvW (mem_singleton v)), ?_⟩
  intro w hw t ht
  change (t, w) ∈ {p : ℝ × E | p.1 • p.2 ∈ O}
  apply hXW
  refine ⟨?_, hw⟩
  by_cases ht1 : t ≤ 1
  · exact hIX ⟨ht.1, ht1⟩
  · apply hball
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge ht1))]
    linarith [ht.2]
end PoincareMT
end
section
open Set
private theorem uAJ
    {E : Type*} [Qa E] [Qk ℝ E] {v w : E}
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hne : ‖v‖ = 1 → ‖w‖ = 1 → w ≠ -v) : ‖w - v‖ < 2 := by
  by_contra h
  have htwo : 2 ≤ ‖w - v‖ := le_of_not_gt h
  have htri := norm_sub_le w v
  have hv' : ‖v‖ = 1 := by linarith
  have hw' : ‖w‖ = 1 := by linarith
  have hd : ‖w - v‖ = 2 := by linarith
  have heq : ‖(-v) + w‖ = ‖-v‖ + ‖w‖ := by
    simpa only [sub_eq_add_neg, add_comm, norm_neg, hv', hw', one_add_one_eq_two] using hd
  have aap := (norm_add_eq_iff_real.mp heq).symm
  exact hne hv' hw' (by simpa only [norm_neg, hv', hw', one_smul] using aap)
theorem oCG
    {E : Type*} [Qa E] [Qk ℝ E]
    {S T : Set E} (hS : Qt S) (hT : Qt T)
    (feO : S.Nonempty) (lbC : T.Nonempty)
    (bER : ∀ v ∈ S, ‖v‖ ≤ 1) (gve : ∀ w ∈ T, ‖w‖ ≤ 1)
    (a7r : ∀ v ∈ S, ∀ w ∈ T, ‖v‖ = 1 → ‖w‖ = 1 → w ≠ -v) :
    ∃ d : ℝ, 0 ≤ d ∧ d < 2 ∧ ∀ v ∈ S, ∀ w ∈ T, ‖w - v‖ ≤ d := by
  obtain ⟨p, hp, hmax⟩ := (hS.prod hT).exists_isMaxOn (feO.prod lbC)
    (show ContinuousOn (fun q : E × E => ‖q.2 - q.1‖) (S ×ˢ T) from
      (continuous_snd.sub continuous_fst).norm.continuousOn)
  refine ⟨‖p.2 - p.1‖, norm_nonneg _,
    uAJ (bER _ hp.1) (gve _ hp.2)
      (a7r _ hp.1 _ hp.2), ?_⟩
  intro v hv w hw
  exact hmax (show (v, w) ∈ S ×ˢ T from ⟨hv, hw⟩)
end
section
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
theorem jwF
    {X Y : Type*} [Qo X] [Qg Y]
    [Qo Y] [BorelSpace Y] {mu : Measure X}
    {K : Set Y} (hK : Qt K) {q : X → Y} (hq : Qw q)
    (hqK : ∀ᵐ x ∂mu, q x ∈ K) {w : X → ℝ} (hw : Integrable w mu)
    {g : ℕ → Y → ℝ} {f : Y → ℝ}
    (hg : ∀ j, Qe (g j)) (hf : Qe f)
    (lZ : ∀ j, ∀ y ∈ K, dist (g j y) (f y) ≤ (1 / 2 : ℝ) ^ j) :
    Tendsto (fun j => ∫ x, g j (q x) * w x ∂mu) atTop
      (𝓝 (∫ x, f (q x) * w x ∂mu)) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hpow : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply tendsto_integral_of_dominated_convergence (fun x => (1 + B) * ‖w x‖)
  · intro j
    exact ((hg j).measurable.comp hq).aestronglyMeasurable.mul hw.aestronglyMeasurable
  · exact hw.norm.const_mul (1 + B)
  · intro j
    filter_upwards [hqK] with x hx
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖g j (q x)‖ ≤ ‖g j (q x) - f (q x)‖ + ‖f (q x)‖ := norm_le_norm_sub_add _ _
      _ ≤ (1 / 2 : ℝ) ^ j + B := add_le_add (by
        simpa only [dist_eq_norm] using lZ j (q x) hx) (hB _ hx)
      _ ≤ 1 + B := add_le_add
        (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := j)) le_rfl
  · filter_upwards [hqK] with x hx
    have hdist : Tendsto (fun j => dist (g j (q x)) (f (q x))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) (fun j => lZ j (q x) hx) hpow
    exact (tendsto_iff_dist_tendsto_zero.mpr hdist).mul_const (w x)
end PoincareMT
end
end
section
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem uAK
    {X Y Z : Type*} [Qg X] [T2Space X]
    [Qg Y] [T2Space Y] [Qg Z]
    {K : Set X} (hK : Qt K) {f : X → Y} (hf : Qh f K)
    {J : Set Z} (hJ : Qt J) {g : Z → Y} (hg : Qh g J)
    (hunique : ∀ z ∈ J, ∃! x, x ∈ K ∧ f x = g z) :
    ∃ u : J → X, Qe u ∧ ∀ z : J, u z ∈ K ∧ f (u z) = g z := by
  classical
  let C : Set X := K ∩ f ⁻¹' (g '' J)
  have hC : Qt C := hK.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hK.isClosed
      (hJ.image_of_continuousOn hg).isClosed) inter_subset_left
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let F : C → Y := fun x => f x
  have hF : Qe F := (hf.mono inter_subset_left).domRestrict
  have hFi : Function.Injective F := by
    intro x y hxy
    obtain ⟨z, hz, hzx⟩ := x.property.2
    apply Subtype.ext
    exact (hunique z hz).unique ⟨x.property.1, hzx.symm⟩
      ⟨y.property.1, hxy.symm.trans hzx.symm⟩
  choose u hu using (fun z : J => (hunique z z.property).exists)
  let v : J → C := fun z => ⟨u z, (hu z).1, ⟨z, z.property, (hu z).2.symm⟩⟩
  have hv : Qe v := (hF.isClosedEmbedding hFi).isEmbedding.continuous_iff.mpr
    (hg.domRestrict.congr (fun z => (hu z).2.symm))
  exact ⟨u, continuous_subtype_val.comp hv, hu⟩
end PoincareMT
end
end
section
set_option warningAsError true
noncomputable section
namespace PoincareMT
open Classical in
theorem utH {ι : Type*} [Fintype ι]
    (G : Qf ℝ ι →L[ℝ] Qf ℝ ι →L[ℝ] ℝ)
    (hsymm : ∀ v w, G v w = G w v) {lower upper : ℝ}
    (jG : 0 < lower) (j4 : 0 ≤ upper)
    (hlo : ∀ z : Qf ℝ ι, lower * ‖z‖ ^ 2 ≤ G z z)
    (hhi : ∀ z : Qf ℝ ι, G z z ≤ upper * ‖z‖ ^ 2)
    (j : ι) (v w : Qf ℝ ι)
    (hdiag : G v v = G w w) (aIE : G v w = 0) :
    ‖v‖ ^ 2 + ‖w‖ ^ 2 ≤ (2 * upper / lower) *
      ∑ i : ι, if i = j then 0 else v i ^ 2 + w i ^ 2 := by
  classical
  let A := v j ^ 2 + w j ^ 2
  let T := ∑ i : ι, if i = j then 0 else v i ^ 2 + w i ^ 2
  have hA : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdecomp : ‖v‖ ^ 2 + ‖w‖ ^ 2 = A + T := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ i : ι, ((if i = j then A else 0) +
          (if i = j then 0 else v i ^ 2 + w i ^ 2)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hij : i = j <;> simp only [hij, ite_true, ite_false, A,
          add_zero, zero_add]
      _ = A + T := by rw [Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq',
          Finset.mem_univ, if_true, T]
  have xg : G v v ≤ upper * T := by
    by_cases hzero : A = 0
    · have hv : ‖v‖ ^ 2 ≤ T := by
        rw [hzero, zero_add] at hdecomp
        nlinarith [sq_nonneg ‖w‖]
      exact (hhi v).trans (mul_le_mul_of_nonneg_left hv j4)
    · have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hzero)
      let q : Qf ℝ ι := w j • v - v j • w
      have hrev : G w v = 0 := (hsymm w v).trans aIE
      have hq : G q q = A * G v v := by
        dsimp only [q, A]
        simp only [map_sub, map_smul, sub_apply, smul_apply,
          smul_eq_mul, ← hdiag, aIE, hrev]
        ring
      have hqi (i : ι) : q i ^ 2 ≤ A * (if i = j then 0 else v i ^ 2 + w i ^ 2) := by
        change (w j * v i - v j * w i) ^ 2 ≤ _
        by_cases hij : i = j
        · subst i
          simp only [ite_true, mul_comm (w j) (v j), sub_self, zero_pow two_ne_zero,
            mul_zero, le_refl]
        · rw [if_neg hij]
          dsimp only [A]
          nlinarith [sq_nonneg (v j * v i + w j * w i)]
      have bHB : ‖q‖ ^ 2 ≤ A * T := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc
          _ ≤ ∑ i : ι, A * (if i = j then 0 else v i ^ 2 + w i ^ 2) :=
            Finset.sum_le_sum fun i _ => hqi i
          _ = A * T := (Finset.mul_sum _ _ _).symm
      have hh : A * G v v ≤ A * (upper * T) := by
        calc
          _ = G q q := hq.symm
          _ ≤ upper * ‖q‖ ^ 2 := hhi q
          _ ≤ upper * (A * T) := mul_le_mul_of_nonneg_left bHB j4
          _ = _ := by ring
      nlinarith
  have hsum := add_le_add (hlo v) (hlo w)
  rw [← hdiag] at hsum
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ jG).mpr
  change (‖v‖ ^ 2 + ‖w‖ ^ 2) * lower ≤ 2 * upper * T
  nlinarith
end PoincareMT
end
end
section
open Set
namespace PoincareMT
def jwH
    {E F : Type*} [Qg E] [Qg F]
    [AddCommGroup F] [IsTopologicalAddGroup F]
    {h : E → F} {X : Set E} (hX : IsOpen X) (hh : Qh h X) :
    Jb (E × F) (E × F) where
  toFun q := (q.1, h q.1 + q.2)
  invFun q := (q.1, q.2 - h q.1)
  source := X ×ˢ univ
  target := X ×ˢ univ
  map_source' _ hq := ⟨hq.1, mem_univ _⟩
  map_target' _ hq := ⟨hq.1, mem_univ _⟩
  left_inv' _ _ := by simp
  right_inv' _ _ := by simp
  open_source := hX.prod isOpen_univ
  open_target := hX.prod isOpen_univ
  continuousOn_toFun := continuousOn_fst.prodMk
    ((hh.comp continuousOn_fst (fun _ hq => hq.1)).add continuousOn_snd)
  continuousOn_invFun := continuousOn_fst.prodMk
    (continuousOn_snd.sub (hh.comp continuousOn_fst (fun _ hq => hq.1)))
end PoincareMT
end
section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set
namespace PoincareMT
theorem uAH
    {a b : ℝ} {f v q : ℝ → ℝ}
    (hf : Qh f (Icc a b))
    (hfv : ∀ x ∈ Ioo a b, Qd f (v x) x)
    (hvq : ∀ x ∈ Ioo a b, Qd v (q x * f x) x)
    (hq : ∀ x ∈ Ioo a b, 0 ≤ q x) (ha : f a = 0) (hb : f b = 0) :
    EqOn f (fun _ => 0) (Icc a b) := by
  have fO (x : ℝ) (hx : x ∈ Ioo a b) :
      Qd (fun t => f t ^ 2) (2 * (f x * v x)) x := by
    have hd : Qd (fun t => f t * f t) (v x * f x + f x * v x) x :=
      (hfv x hx).mul (hfv x hx)
    have heq : v x * f x + f x * v x = 2 * (f x * v x) := by ring
    simpa only [heq, pow_two] using hd
  have kJ (x : ℝ) (hx : x ∈ Ioo a b) :
      Qd (fun t => 2 * (f t * v t))
        (2 * (v x ^ 2 + q x * f x ^ 2)) x := by
    have hd : Qd (fun t => 2 * (f t * v t))
        (2 * (v x * v x + f x * (q x * f x))) x :=
      ((hfv x hx).mul (hvq x hx)).const_mul 2
    convert hd using 1
    ring
  have hconv : ConvexOn ℝ (Icc a b) (fun x => f x ^ 2) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (hf.pow 2)
      (f' := fun x => 2 * (f x * v x))
      (f'' := fun x => 2 * (v x ^ 2 + q x * f x ^ 2))
    · intro x hx
      exact (fO x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt
    · intro x hx
      exact (kJ x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt
    · intro x hx
      have hqx := hq x (by simpa only [interior_Icc] using hx)
      positivity
  intro x hx
  have hab := hx.1.trans hx.2
  have hle := hconv.le_max_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hx
  simp only [ha, hb, zero_pow (by decide : 2 ≠ 0), max_self] at hle
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
end PoincareMT
end
section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
private def step (j : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (((j : ℝ) + 1) * x - 1)
private theorem jwE (j : ℕ) : Qj ℝ ∞ (step j) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
private theorem oCH (j : ℕ) (x : ℝ) :
    deriv (step j) x = ((j : ℝ) + 1) *
      deriv Real.smoothTransition (((j : ℝ) + 1) * x - 1) := by
  have h := ((Real.smoothTransition.contDiff : Qj ℝ ∞ _).differentiable
    (by simp) _).hasDerivAt.comp x (((hasDerivAt_id x).const_mul ((j : ℝ) + 1)).sub_const 1)
  change deriv (fun y : ℝ => Real.smoothTransition (((j : ℝ) + 1) * y - 1)) x = _
  simpa only [Function.comp_def, id_eq, mul_one, one_mul, mul_comm] using h.deriv
private theorem lbn {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx | hx
  · apply IsLocalMin.deriv_eq_zero
    filter_upwards [] with y
    rw [Real.smoothTransition.zero_of_nonpos hx]
    exact Real.smoothTransition.nonneg y
  · apply IsLocalMax.deriv_eq_zero
    filter_upwards [] with y
    rw [Real.smoothTransition.one_of_one_le hx]
    exact Real.smoothTransition.le_one y
private theorem uzT :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hc := (Real.smoothTransition.contDiff : ContDiff ℝ ∞ _).continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc : Qt (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hB x hx).trans (le_max_left _ _)
  · have hz : x ≤ 0 ∨ 1 ≤ x := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      grind
    rw [lbn hz, abs_zero]
    exact le_max_right _ _
private theorem oCI {C L x z : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hbound : ∀ t, |deriv Real.smoothTransition t| ≤ C)
    (hz : |z| ≤ L * |x|) (j : ℕ) :
    |deriv (step j) x * z| ≤ 2 * C * L := by
  have hk : 0 < (j : ℝ) + 1 := by positivity
  rw [oCH]
  by_cases hx : ((j : ℝ) + 1) * x - 1 ∈ Ioo (0 : ℝ) 1
  · have hx0 : 0 ≤ x := by nlinarith [hx.1]
    rw [abs_mul, abs_mul, abs_of_pos hk]
    calc
      _ ≤ (((j : ℝ) + 1) * C) * (L * |x|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbound _) hk.le) hz
          (abs_nonneg _) (mul_nonneg hk.le hC)
      _ = C * L * (((j : ℝ) + 1) * x) := by rw [abs_of_nonneg hx0]; ring
      _ ≤ 2 * C * L := by
        have hh := mul_le_mul_of_nonneg_left (show ((j : ℝ) + 1) * x ≤ 2 by
          linarith [hx.2]) (mul_nonneg hC hL)
        nlinarith
  · have hz' : ((j : ℝ) + 1) * x - 1 ≤ 0 ∨ 1 ≤ ((j : ℝ) + 1) * x - 1 := by
      simpa only [mem_Ioo, not_and_or, not_lt] using hx
    rw [lbn hz', mul_zero, zero_mul, abs_zero]
    positivity
private theorem oCJ {x : ℝ} (hx : 0 < x) :
    ∀ᶠ j : ℕ in atTop, step j x = 1 ∧ deriv (step j) x = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / x)
  filter_upwards [eventually_ge_atTop N] with j hj
  have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
  have hh : 1 ≤ ((j : ℝ) + 1) * x - 1 := by
    have := (div_lt_iff₀ hx).mp hN
    nlinarith
  exact ⟨Real.smoothTransition.one_of_one_le hh, by
    rw [oCH, lbn (Or.inr hh), mul_zero]⟩
def daa (a b : ℝ) (f : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  f x * step j (x - a) * step j (b - x)
theorem k7G {a b : ℝ} {f : ℝ → ℝ}
    (hf : Qj ℝ ∞ f) (j : ℕ) : Qj ℝ ∞ (daa a b f j) :=
  (hf.mul ((jwE j).comp (contDiff_id.sub contDiff_const))).mul
    ((jwE j).comp (contDiff_const.sub contDiff_id))
theorem oCK {a b : ℝ} {f : ℝ → ℝ} (j : ℕ) :
    tsupport (daa a b f j) ⊆
      Icc (a + 1 / ((j : ℝ) + 1)) (b - 1 / ((j : ℝ) + 1)) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hk : 0 < (j : ℝ) + 1 := by positivity
  have hl : 0 < ((j : ℝ) + 1) * (x - a) - 1 := by
    by_contra! hh
    apply hx
    simp only [daa, step, Real.smoothTransition.zero_of_nonpos hh,
      mul_zero, zero_mul]
  have hr : 0 < ((j : ℝ) + 1) * (b - x) - 1 := by
    by_contra! hh
    apply hx
    simp only [daa, step, Real.smoothTransition.zero_of_nonpos hh, mul_zero]
  constructor
  · have h := (div_le_iff₀ hk).mpr (show 1 ≤ (x - a) * ((j : ℝ) + 1) by nlinarith)
    linarith
  · have h := (div_le_iff₀ hk).mpr (show 1 ≤ (b - x) * ((j : ℝ) + 1) by nlinarith)
    linarith
theorem ufT {a b : ℝ} {f : ℝ → ℝ} (j : ℕ) :
    Qq (daa a b f j) ∧
      tsupport (daa a b f j) ⊆ Ioo a b := by
  refine ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (oCK j), ?_⟩
  intro x hx
  have hh := oCK j hx
  have hk : 0 < 1 / ((j : ℝ) + 1) := by positivity
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
private theorem oCL {a b : ℝ} {f : ℝ → ℝ}
    (hf : Qj ℝ ∞ f) (j : ℕ) (x : ℝ) :
    deriv (daa a b f j) x =
      deriv f x * step j (x - a) * step j (b - x) +
      (deriv (step j) (x - a) * f x) * step j (b - x) -
      (deriv (step j) (b - x) * f x) * step j (x - a) := by
  have hl := ((jwE j).differentiable (by simp) (x - a)).hasDerivAt.comp x
    ((hasDerivAt_id x).sub_const a)
  have hr := ((jwE j).differentiable (by simp) (b - x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_sub b)
  have h := (((hf.differentiable (by simp) x).hasDerivAt.mul hl).mul hr).deriv
  change deriv (daa a b f j) x = _ at h
  rw [h]
  simp only [Function.comp_apply, Pi.mul_apply, id_eq]
  ring
theorem oCM {a b x : ℝ} {f : ℝ → ℝ}
    (hf : Qj ℝ ∞ f) (hx : x ∈ Ioo a b) :
    ∀ᶠ j : ℕ in atTop, daa a b f j x = f x ∧
      deriv (daa a b f j) x = deriv f x := by
  filter_upwards [oCJ (sub_pos.mpr hx.1),
    oCJ (sub_pos.mpr hx.2)] with j hl hr
  rw [oCL hf]
  simp only [daa, hl.1, hl.2, hr.1, hr.2, mul_one, zero_mul,
    add_zero, sub_zero, and_self]
theorem uzU {a b : ℝ} {f : ℝ → ℝ}
    (hf : Qj ℝ ∞ f) (ha : f a = 0) (hb : f b = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j x, x ∈ Icc a b →
      |daa a b f j x| ≤ C ∧
        |deriv (daa a b f j) x| ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_Icc : Qt (Icc a b)).exists_bound_of_continuousOn
    ((hf.continuous.norm.add (hf.continuous_deriv (by simp)).norm).continuousOn)
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc a b) isCompact_Icc
  obtain ⟨D, hD, hd⟩ := uzT
  refine ⟨max B 0 + 4 * D * L, by positivity, ?_⟩
  intro j x hx
  have hab := hx.1.trans hx.2
  have hleft : |f x| ≤ L * |x - a| := by
    simpa only [Real.dist_eq, ha, sub_zero] using hL.dist_le_mul x hx a (left_mem_Icc.mpr hab)
  have hright : |f x| ≤ L * |b - x| := by
    simpa only [Real.dist_eq, hb, zero_sub, abs_neg] using
      hL.dist_le_mul b (right_mem_Icc.mpr hab) x hx
  have hsum : |f x| + |deriv f x| ≤ B := by
    have h := hB x hx
    change ‖‖f x‖ + ‖deriv f x‖‖ ≤ B at h
    simp only [Real.norm_eq_abs] at h
    rwa [abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (abs_nonneg (deriv f x)))] at h
  have hs (y : ℝ) : |step j y| ≤ 1 := by
    change |Real.smoothTransition _| ≤ 1
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hmul (z y : ℝ) : |z * step j y| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hs y)
  constructor
  · exact ((hmul _ _).trans (hmul _ _)).trans (by
      linarith [le_max_left B 0, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hD)
        L.coe_nonneg, abs_nonneg (deriv f x)])
  · rw [oCL hf]
    have hl := (hmul (deriv (step j) (x - a) * f x) (b - x)).trans
      (oCI hD L.coe_nonneg hd hleft j)
    have hr := (hmul (deriv (step j) (b - x) * f x) (x - a)).trans
      (oCI hD L.coe_nonneg hd hright j)
    have hv := (hmul (deriv f x * step j (x - a)) (b - x)).trans
      (hmul (deriv f x) (x - a))
    calc
      _ ≤ |deriv f x * step j (x - a) * step j (b - x)| +
          |deriv (step j) (x - a) * f x * step j (b - x)| +
          |deriv (step j) (b - x) * f x * step j (x - a)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ |deriv f x| + 2 * D * L + 2 * D * L := add_le_add (add_le_add hv hl) hr
      _ ≤ max B 0 + 4 * D * L := by
        nlinarith [le_max_left B 0, abs_nonneg (f x)]
end PoincareMT
end
end
section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem uAL
    {X Y : Type*} [Qg X] [T2Space X] [Qg Y]
    {f : X → Y} {S : Set X} {x : X}
    (hf : Qx f x) (hinj : InjOn f S) (hx : x ∈ closure S)
    (F : Jb X Y) (hF : EqOn F f F.source)
    (hsource : F.source ⊆ S) (htarget : f x ∈ F.target) :
    x = F.symm (f x) := by
  have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hlim : Tendsto f (𝓝[S] x) (𝓝 (f x)) :=
    hf.tendsto.mono_left nhdsWithin_le_nhds
  have lbD : ∀ᶠ y in 𝓝[S] x, f y ∈ F.target :=
    hlim.eventually (F.open_target.mem_nhds htarget)
  have heq : (fun y => F.symm (f y)) =ᶠ[𝓝[S] x] id := by
    filter_upwards [self_mem_nhdsWithin, lbD] with y hy hfy
    have hpre : F.symm (f y) ∈ F.source := F.map_target hfy
    exact hinj (hsource hpre) hy ((hF hpre).symm.trans (F.right_inv hfy))
  have yQ : Tendsto (fun y => F.symm (f y)) (𝓝[S] x) (𝓝 (F.symm (f x))) :=
    (F.continuousAt_symm htarget).tendsto.comp hlim
  exact tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds)
    (yQ.congr' heq)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff intervalIntegral
namespace PoincareMT
theorem uz4
    {E : Type*} [Qa E] [Qb ℝ E] [Qp E]
    {a b : ℝ} (hab : a < b) {f d : ℝ → E}
    (hd : ∀ s ∈ Ioo a b, Qd f (d s) s)
    (hi : Qi d volume a b) :
    ∃ c : E, ∀ s ∈ Ioo a b, f s = c + ∫ t in a..s, d t := by
  let z := (a + b) / 2
  have hz : z ∈ Ioo a b := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  refine ⟨f z - ∫ t in a..z, d t, ?_⟩
  intro s hs
  have hsub : uIcc z s ⊆ Ioo a b := by
    rcases le_total z s with h | h
    · rw [uIcc_of_le h]
      exact Icc_subset_Ioo hz.1 hs.2
    · rw [uIcc_of_ge h]
      exact Icc_subset_Ioo hs.1 hz.2
  have hsub' : uIcc z s ⊆ uIcc a b := hsub.trans (Ioo_subset_Icc_self.trans Icc_subset_uIcc)
  have haz : Qi d volume a z :=
    hi.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ⟨hz.1.le, hz.2.le⟩))
  have hzs := hi.mono_set hsub'
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (hsub ht)) hzs
  have hadd := intervalIntegral.integral_add_adjacent_intervals haz hzs
  rw [avp] at hadd
  rw [← hadd]
  abel
theorem ufu {f d : ℝ → ℝ}
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, Qd f (d s) s)
    (hi : Qi d volume 0 1) :
    ∃ F : ℝ → ℝ,
      Qr F 0 1 ∧ EqOn F f (Ioo (0 : ℝ) 1) ∧
      (∀ s, F s = F 0 + ∫ t in (0 : ℝ)..s, d t) ∧
      (∫ s in Icc (0 : ℝ) 1, f s + (s - 1) * d s) = F 0 ∧
      (∫ s in Icc (0 : ℝ) 1, f s + s * d s) = F 1 := by
  obtain ⟨c, hc⟩ := uz4 (by norm_num : (0 : ℝ) < 1) hd hi
  let F := fun s : ℝ => c + ∫ t in (0 : ℝ)..s, d t
  have hconst : Qr (fun _ : ℝ => c) 0 1 :=
    (contDiff_const : Qj ℝ 1 (fun _ : ℝ => c)).contDiffOn.absolutelyContinuousOnInterval
  have hF : Qr F 0 1 :=
    hconst.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  have hFeq : F =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hc s hs).symm
  have hderiv : deriv F =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] d := by
    filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Icc] with s hs hsI
    exact ((hs (by simpa only [uIcc_of_le zero_le_one] using hsI)
      0 left_mem_uIcc).const_add c).deriv
  have hFi : IntegrableOn F (Icc (0 : ℝ) 1) volume :=
    (hF.continuousOn.mono (by rw [uIcc_of_le zero_le_one])).integrableOn_compact isCompact_Icc
  have hdi : IntegrableOn d (Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hi
  have havg (q : ℝ) :
      (∫ s in Icc (0 : ℝ) 1, f s + (s + q) * d s) =
        F 1 * (1 + q) - F 0 * q := by
    let phi := fun s : ℝ => s + q
    have jw : Qj ℝ 1 phi :=
      ((contDiff_id : Qj ℝ 1 (id : ℝ → ℝ)).add
        (contDiff_const : Qj ℝ 1 (fun _ : ℝ => q)))
    have h5y (s : ℝ) : deriv phi s = 1 := ((hasDerivAt_id s).add_const q).deriv
    have hb := hF.integral_mul_deriv_eq_deriv_mul jw.contDiffOn.absolutelyContinuousOnInterval
    have heq : (∫ s in (0 : ℝ)..1, deriv F s * phi s) =
        ∫ s in (0 : ℝ)..1, d s * phi s := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le zero_le_one]
      exact (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hderiv).mono
        (fun s hs => congrArg (fun z => z * phi s) hs)
    rw [heq] at hb
    simp only [h5y, mul_one, phi, zero_add, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at hb
    have hprod : IntegrableOn (fun s => (s + q) * d s) (Icc (0 : ℝ) 1) volume :=
      hdi.continuousOn_mul (continuous_id.add continuous_const).continuousOn isCompact_Icc
    calc
      _ = ∫ s in Icc (0 : ℝ) 1, F s + (s + q) * d s :=
        integral_congr_ae (hFeq.mono fun s hs => congrArg (fun z => z + (s + q) * d s) hs.symm)
      _ = (∫ s in Icc (0 : ℝ) 1, F s) + ∫ s in Icc (0 : ℝ) 1, d s * (s + q) := by
        rw [integral_add hFi hprod]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun s => mul_comm _ _)
      _ = _ := by linarith
  refine ⟨F, hF, (fun s hs => (hc s hs).symm), ?_, ?_, ?_⟩
  · intro s
    simp only [F, intervalIntegral.integral_same, add_zero]
  · simpa only [sub_eq_add_neg, add_neg_cancel, mul_zero, mul_neg, mul_one,
      zero_sub, neg_neg, zero_add] using havg (-1)
  · simpa only [add_zero, mul_one, mul_zero, sub_zero] using havg 0
end PoincareMT
end
end
section
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
theorem uAw
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc 0 T))
    (lbB : ∀ j : ℤ, (∫ x in Icc 0 T, fourier j (x : Qc T) * f x) = 0)
    (g : C(Qc T, ℂ)) :
    (∫ x in Icc 0 T, g (x : Qc T) * f x) = 0 := by
  let : Fact (0 < T) := ⟨hT⟩
  have hi (v : C(Qc T, ℂ)) :
      IntegrableOn (fun x : ℝ => v (x : Qc T) * f x) (Icc 0 T) :=
    hf.bdd_mul (v.continuous.comp (AddCircle.continuous_mk' T)).aestronglyMeasurable
      (Eventually.of_forall fun x => v.norm_coe_le_norm (x : AddCircle T))
  let L : C(Qc T, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ x in Icc 0 T, v (x : Qc T) * f x
      map_add' := fun v w => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (hi v) (hi w)
      map_smul' := fun z v => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact integral_const_mul z _ }
  have hbound (v : C(Qc T, ℂ)) :
      ‖L v‖ ≤ (∫ x in Icc 0 T, ‖f x‖) * ‖v‖ := by
    calc
      ‖L v‖ ≤ ∫ x in Icc 0 T, ‖v (x : Qc T) * f x‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x in Icc 0 T, ‖v‖ * ‖f x‖ :=
        integral_mono (hi v).norm (hf.norm.const_mul _) fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm _) (norm_nonneg _)
      _ = (∫ x in Icc 0 T, ‖f x‖) * ‖v‖ := by rw [integral_const_mul, mul_comm]
  let A : C(Qc T, ℂ) →L[ℂ] ℂ := L.mkContinuous _ hbound
  have hspan : Submodule.span ℂ (range (@fourier T)) ≤ A.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact lbB j
  have kL := (Submodule.span ℂ (range (@fourier T))).topologicalClosure_minimal
    hspan A.isClosed_ker
  rw [span_fourier_closure_eq_top] at kL
  exact kL (Submodule.mem_top : g ∈ (⊤ : Submodule ℂ C(Qc T, ℂ)))
theorem uAx
    {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hf : IntegrableOn f (Icc 0 T))
    (lbB : ∀ j : ℤ, (∫ x in Icc 0 T, fourier j (x : Qc T) * f x) = 0) :
    f =ᵐ[volume.restrict (Icc 0 T)] (fun _ => 0) := by
  let : Fact (0 < T) := ⟨hT⟩
  have hzero : ∀ᵐ x ∂volume, x ∈ Ioo 0 T → f x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.mono_set Ioo_subset_Icc_self).locallyIntegrableOn
    intro phi jw _ hsupp
    have aW0 : phi 0 = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => (hsupp h).1.false
    have eLV : phi T = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => (hsupp h).2.false
    let g : C(Qc T, ℂ) :=
      ⟨AddCircle.liftIco T 0 (fun x => (phi x : ℂ)),
        AddCircle.liftIco_zero_continuous (by rw [aW0, eLV])
          (Complex.continuous_ofReal.comp jw.continuous).continuousOn⟩
    have h := uAw hT hf lbB g
    have heq : (∫ x in Icc 0 T, g (x : Qc T) * f x) =
        ∫ x in Icc 0 T, phi x • f x := by
      rw [← restrict_Ico_eq_restrict_Icc]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      change AddCircle.liftIco T 0 (fun x => (phi x : ℂ)) (x : Qc T) * f x = _
      rw [AddCircle.liftIco_zero_coe_apply hx]
      exact Complex.real_smul.symm
    rw [heq] at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at h
    · exact h
    · intro x hx
      have hp : phi x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (Ioo_subset_Icc_self (hsupp h))
      rw [hp, zero_smul]
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem measurableSet_Ioo] with x hx hm
  exact hx hm
end PoincareMT
end
end
section
open Set
theorem uAM
    {X : Type*} [Qg X] {gamma : ℝ → X} {L : ℝ} {C : Set X}
    (hc : Qh gamma (Icc 0 L)) (hC : IsClosed C)
    (j6 : gamma L ∉ C) (kS : ∃ t ∈ Ioo 0 L, gamma t ∈ C) :
    ∃ u ∈ Ioo 0 L, gamma u ∈ C ∧ ∀ t ∈ Ioc u L, gamma t ∉ C := by
  let S := Icc (0 : ℝ) L ∩ gamma ⁻¹' C
  obtain ⟨t, ht, htc⟩ := kS
  have htS : t ∈ S := ⟨Ioo_subset_Icc_self ht, htc⟩
  have hcompact : Qt S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hC) inter_subset_left
  obtain ⟨u, hu, dmL⟩ := hcompact.exists_isGreatest ⟨t, htS⟩
  have hu0 : 0 < u := ht.1.trans_le (dmL htS)
  have huL : u < L := lt_of_le_of_ne hu.1.2 (fun heq => j6 (heq ▸ hu.2))
  refine ⟨u, ⟨hu0, huL⟩, hu.2, ?_⟩
  intro s hs hsc
  exact (not_le_of_gt hs.1) (dmL ⟨⟨hu0.le.trans hs.1.le, hs.2⟩, hsc⟩)
end
section
noncomputable section
set_option warningAsError true
open Set MeasureTheory
namespace PoincareMT
theorem uul {E : Type*} [Qa E] [Qb ℝ E]
    {f g : ℝ → E} {P x r : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x - r) (hP : x + r ≤ P)
    (hf : IntegrableOn f (Icc (0 : ℝ) P)) (hg : IntegrableOn g (Icc (0 : ℝ) P))
    (heq : EqOn f g (Icc 0 P \ Icc (x - r) (x + r))) :
    (∫ y in Icc (0 : ℝ) P, f y) - (∫ y in Icc (0 : ℝ) P, g y) =
      (∫ s in (-r)..r, f (s + x)) - ∫ s in (-r)..r, g (s + x) := by
  have hsub : Icc (x - r) (x + r) ⊆ Icc (0 : ℝ) P := Icc_subset_Icc hx hP
  have hab : x - r ≤ x + r := by linarith
  have hfi : Qi f volume (x - r) (x + r) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf.mono_set hsub)
  have hgi : Qi g volume (x - r) (x + r) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hg.mono_set hsub)
  calc
    _ = ∫ y in Icc (0 : ℝ) P, f y - g y := (integral_sub hf hg).symm
    _ = ∫ y in Icc (x - r) (x + r), f y - g y :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
        (fun y hy => sub_eq_zero.mpr (heq hy))
    _ = ∫ y in (x - r)..(x + r), f y - g y := by
      rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    _ = (∫ y in (x - r)..(x + r), f y) - ∫ y in (x - r)..(x + r), g y :=
      intervalIntegral.integral_sub hfi hgi
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
      congr 2 <;> ring
end PoincareMT
end
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT
theorem uAh
    {E X : Type*} [Qa E] [Qg X] [T2Space X]
    (F : Jb E X) {v : E} (hv : v ∈ F.source)
    {beta : ℝ → X} {s : ℝ} (hs : 0 ≤ s)
    (hb : Qh beta (Icc 0 s)) (hi : InjOn beta (Icc 0 s))
    (j6 : F v = beta s)
    (tO : ∀ᶠ b in 𝓝[<] s, ‖F.symm (beta b)‖ < ‖v‖) :
    ∀ᶠ w in 𝓝 v, ∀ b ∈ Icc 0 s, F w = beta b → ‖w‖ ≤ ‖v‖ := by
  obtain ⟨l, hls, hbound⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp tO
  have hsub : Icc 0 l ⊆ Icc 0 s := Icc_subset_Icc le_rfl hls.le
  have htail : IsClosed (beta '' Icc 0 l) :=
    (isCompact_Icc.image_of_continuousOn (hb.mono hsub)).isClosed
  have kO : F v ∉ beta '' Icc 0 l := by
    rintro ⟨b, hbI, heq⟩
    have hbs := hi (hsub hbI) ⟨hs, le_rfl⟩ (heq.trans j6)
    exact hls.not_ge (hbs ▸ hbI.2)
  have iJ : ∀ᶠ w in 𝓝 v, F w ∉ beta '' Icc 0 l :=
    ((F.continuousOn v hv).continuousAt (F.open_source.mem_nhds hv)).eventually
      (htail.isOpen_compl.mem_nhds kO)
  filter_upwards [iJ, F.open_source.mem_nhds hv] with w hw hws
  intro b hbI heq
  rcases hbI.2.eq_or_lt with rfl | hbs
  · have hwv : w = v := F.injOn hws hv (heq.trans j6.symm)
    exact hwv ▸ le_rfl
  · have hlb : l < b := by
      by_contra hn
      exact hw ⟨b, ⟨hbI.1, le_of_not_gt hn⟩, heq.symm⟩
    have h : ‖F.symm (beta b)‖ < ‖v‖ := hbound ⟨hlb, hbs⟩
    rw [← heq, F.left_inv hws] at h
    exact h.le
theorem uAi
    {E X : Type*} [Qa E] [Qb ℝ E]
    {S : Set E} (hS : IsOpen S) {v : E} (hv : v ≠ 0) {R : ℝ} (hR : ‖v‖ ≤ R)
    (ahG : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ S)
    {e : E → X} {beta : ℝ → X} {s : ℝ}
    (hlocal : ∀ᶠ w in 𝓝 v, ∀ b ∈ Icc 0 s, e w = beta b → ‖w‖ ≤ ‖v‖) :
    ∃ O : Set E, IsOpen O ∧ O ⊆ S ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ O) ∧
      ∀ w ∈ O, ∀ b ∈ Icc 0 s, e w = beta b → ‖w‖ ≤ R := by
  obtain ⟨V, asj, hV, hvV⟩ := _root_.mem_nhds_iff.mp hlocal
  refine ⟨S ∩ (ball 0 R ∪ V), hS.inter (isOpen_ball.union hV), inter_subset_left, ?_, ?_⟩
  · intro t ht
    refine ⟨ahG t ht, ?_⟩
    rcases ht.2.eq_or_lt with rfl | ht1
    · rw [one_smul]
      exact Or.inr hvV
    · left
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_lt_mul_of_pos_right ht1 (norm_pos_iff.mpr hv)).trans_le (by simpa using hR)
  · intro w hw b hb heq
    rcases hw.2 with hball | hVw
    · exact (show ‖w‖ < R by simpa only [mem_ball, dist_zero_right] using hball).le
    · exact (asj hVw b hb heq).trans hR
end PoincareMT
end
section
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
namespace PoincareMT
theorem ur8 {rho : ℝ} (jD : 0 < rho) {q : ℝ → Prop}
    (hq : ∀ᵐ r ∂volume.restrict (Icc (rho * Real.exp (-1)) rho), q r) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), q (rho * Real.exp (-s)) := by
  classical
  let f := fun s : ℝ => rho * Real.exp (-s)
  let d := fun s : ℝ => -(rho * Real.exp (-s))
  let F := fun r : ℝ => if q r then (0 : ℝ) else 1
  have hf (s : ℝ) : Qd f (d s) s := by
    simpa [f, d] using
      (((hasDerivAt_id s).neg.exp).const_mul rho)
  have hinj : InjOn f (Icc (0 : ℝ) 1) := by
    intro s _ t _ h
    exact neg_injective (Real.exp_injective (mul_left_cancel₀ jD.ne' h))
  have hsub : f '' Icc (0 : ℝ) 1 ⊆ Icc (rho * Real.exp (-1)) rho := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.2])) jD.le,
      mul_le_of_le_one_right jD.le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))⟩
  have hz : F =ᵐ[volume.restrict (f '' Icc (0 : ℝ) 1)] (fun _ => (0 : ℝ)) :=
    (ae_restrict_of_ae_restrict_of_subset hsub hq).mono (fun r hr => by simp [F, hr])
  have hi : IntegrableOn F (f '' Icc (0 : ℝ) 1) := (integrable_zero _ _ _).congr hz.symm
  have hwi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
    (fun s _ => (hf s).hasDerivWithinAt) hinj F).mp hi
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun s _ => (hf s).hasDerivWithinAt) hinj F
  have hzero : (∫ s in Icc (0 : ℝ) 1, |d s| * F (f s)) = 0 := by
    rw [← show (∫ s in Icc (0 : ℝ) 1, |d s| • F (f s)) =
        ∫ s in Icc (0 : ℝ) 1, |d s| * F (f s) from rfl, ← heq]
    simpa only [integral_zero] using integral_congr_ae hz
  have hpos (r : ℝ) : 0 ≤ F r := by dsimp only [F]; split_ifs <;> norm_num
  have adX := (integral_eq_zero_iff_of_nonneg
    (fun s => mul_nonneg (abs_nonneg _) (hpos _)) hwi).mp hzero
  filter_upwards [adX] with s hs
  by_contra hnot
  change ¬ q (f s) at hnot
  have hd : 0 < |d s| := abs_pos.mpr (neg_ne_zero.mpr (mul_ne_zero jD.ne' (Real.exp_ne_zero _)))
  simp only [F, if_neg hnot, mul_one, Pi.zero_apply] at hs
  exact hd.ne' hs
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Filter
open scoped Topology
namespace PoincareMT.M64
theorem oBu {E F : Type*}
    [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    (e : E ≃L[ℝ] F) (a : F) {c : ℝ} (hc : c ≠ 0)
    {rho : F → ℝ} {lam : E → ℝ} {z : E}
    (jD : Qs ℝ rho (a + e z)) (hpos : rho (a + e z) ≠ 0)
    (heq : lam =ᶠ[𝓝 z] fun w => c * rho (a + e w)) (v : E) :
    fderiv ℝ (fun w => Real.log (lam w)) z v =
      fderiv ℝ (fun p => Real.log (rho p)) (a + e z) (e v) := by
  have hP : Qn (fun w => a + e w) e.toContinuousLinearMap z :=
    e.hasFDerivAt.const_add a
  have iJ : ∀ᶠ w in 𝓝 z, rho (a + e w) ≠ 0 :=
    (jD.continuousAt.comp (f := fun w => a + e w) hP.continuousAt).eventually_ne hpos
  have hlog : (fun w => Real.log (lam w)) =ᶠ[𝓝 z]
      fun w => Real.log c + Real.log (rho (a + e w)) := by
    filter_upwards [heq, iJ] with w hw hne
    rw [hw, Real.log_mul hc hne]
  have hd := ((jD.hasFDerivAt.log hpos).comp z hP).const_add (Real.log c)
  change Qn (fun w => Real.log c + Real.log (rho (a + e w))) _ z at hd
  rw [hlog.fderiv_eq, hd.fderiv, (jD.hasFDerivAt.log hpos).fderiv]
  rfl
end PoincareMT.M64
end
end
section
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
namespace PoincareMT
theorem ouL
    {X Y E F ι : Type*} [Qo X] [Qo Y]
    [Qa E] [Qa F] [Fintype ι]
    {mu : Measure X} {nu : Measure Y} {T : X → Y} {S : Set X} {O : Set Y}
    (hT : MeasurePreserving T mu nu) (hTe : MeasurableEmbedding T)
    (hS : Qv S) (hSO : MapsTo T S O)
    (V : ι → Y → F) (W : ι → X → E)
    (hV : ∀ i, MemLp (V i) 2 (nu.restrict O))
    (hW : ∀ i, MemLp (W i) 2 (mu.restrict S))
    {L : ℝ}
    (hbound : ∀ i, ∀ x ∈ S, ‖W i x‖ ≤ L * ‖V i (T x)‖) :
    (∫ x in S, ∑ i, ‖W i x‖ ^ 2 ∂mu) ≤
      L ^ 2 * ∫ y in O, ∑ i, ‖V i y‖ ^ 2 ∂nu := by
  have hsub : S ⊆ T ⁻¹' O := hSO
  have hcomp (i : ι) : MemLp (V i ∘ T) 2 (mu.restrict (T ⁻¹' O)) :=
    (hV i).comp_measurePreserving (hT.restrict_preimage_emb hTe O)
  have hsum : IntegrableOn (fun x => ∑ i, ‖V i (T x)‖ ^ 2) (T ⁻¹' O) mu :=
    integrable_finsetSum _ (fun i _ => (hcomp i).norm.integrable_sq)
  have hw : IntegrableOn (fun x => ∑ i, ‖W i x‖ ^ 2) S mu :=
    integrable_finsetSum _ (fun i _ => (hW i).norm.integrable_sq)
  calc
    _ ≤ ∫ x in S, L ^ 2 * ∑ i, ‖V i (T x)‖ ^ 2 ∂mu := by
      apply integral_mono_ae hw ((hsum.mono_set hsub).const_mul _)
      filter_upwards [ae_restrict_mem hS] with x hx
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖W i x‖ ^ 2 ≤ (L * ‖V i (T x)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hbound i x hx) 2
        _ = _ := mul_pow _ _ _
    _ = L ^ 2 * ∫ x in S, ∑ i, ‖V i (T x)‖ ^ 2 ∂mu := integral_const_mul _ _
    _ ≤ L ^ 2 * ∫ x in T ⁻¹' O, ∑ i, ‖V i (T x)‖ ^ 2 ∂mu := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg L)
      exact setIntegral_mono_set hsum
        (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (Eventually.of_forall fun x hx => hsub hx)
    _ = _ := congrArg (fun z : ℝ => L ^ 2 * z)
      (hT.setIntegral_preimage_emb hTe (fun y => ∑ i, ‖V i y‖ ^ 2) O)
end PoincareMT
end
end
section
set_option warningAsError true
noncomputable section
open Set
namespace PoincareMT
theorem uAc
    {P D : ℝ} (hP : 0 < P) (f : ℝ → ℝ)
    (hc : Qh f (Icc 0 P)) (hm : Jc f (Icc 0 P))
    (rP : f P = f 0 + D) :
    ∃ F : ℝ → ℝ, Qe F ∧ Monotone F ∧
      (∀ x, F (x + P) = F x + D) ∧ EqOn F f (Icc 0 P) := by
  let : Fact (0 < P) := ⟨hP⟩
  let g := fun x => f x - D / P * x
  have erp : g 0 = g P := by
    dsimp only [g]
    rw [rP, div_mul_cancel₀ _ hP.ne']
    ring
  have hgc : ContinuousOn g (Icc 0 P) := hc.sub (by fun_prop)
  let U := fun x : ℝ => AddCircle.liftIco P 0 g (x : Qc P)
  have hUc : Qe U := (AddCircle.liftIco_zero_continuous erp hgc).comp
    (AddCircle.continuous_mk' P)
  have hUp : Function.Periodic U P := fun x =>
    congrArg (AddCircle.liftIco P 0 g) (AddCircle.coe_add_period P x)
  have hUeq : EqOn U g (Icc 0 P) := by
    intro x hx
    by_cases hxp : x = P
    · subst x
      change AddCircle.liftIco P 0 g (P : Qc P) = g P
      rw [AddCircle.coe_period, ← erp]
      exact AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hP⟩
    · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1, lt_of_le_of_ne hx.2 hxp⟩
  let F := fun x => U x + D / P * x
  have hFeq : EqOn F f (Icc 0 P) := by
    intro x hx
    dsimp only [F]
    rw [hUeq hx]
    dsimp only [g]
    ring
  have hFp (x : ℝ) : F (x + P) = F x + D := by
    dsimp only [F]
    rw [hUp x, mul_add, div_mul_cancel₀ _ hP.ne']
    ring
  have hshift (x : ℝ) (z : ℤ) : F (x + (z : ℝ) * P) = F x + (z : ℝ) * D := by
    dsimp only [F]
    rw [hUp.int_mul z x]
    field_simp
    ring
  have hD : 0 ≤ D := by
    have h := hm ⟨le_rfl, hP.le⟩ ⟨hP.le, le_rfl⟩ hP.le
    linarith
  refine ⟨F, hUc.add (by fun_prop), ?_, hFp, hFeq⟩
  intro x y hxy
  let ix : ℤ := ⌊x / P⌋
  let iy : ℤ := ⌊y / P⌋
  let rx := x - (ix : ℝ) * P
  let ry := y - (iy : ℝ) * P
  have awd (z : ℝ) : z - (⌊z / P⌋ : ℤ) * P ∈ Icc (0 : ℝ) P := by
    have hlo := (le_div_iff₀ hP).mp (Int.floor_le (z / P))
    have hhi := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (z / P))
    constructor <;> linarith
  have hrx : rx ∈ Icc 0 P := awd x
  have hry : ry ∈ Icc 0 P := awd y
  have hFx : F x = f rx + (ix : ℝ) * D := by
    have h := hshift rx ix
    rw [hFeq hrx] at h
    simpa only [rx, sub_add_cancel] using h
  have hFy : F y = f ry + (iy : ℝ) * D := by
    have h := hshift ry iy
    rw [hFeq hry] at h
    simpa only [ry, sub_add_cancel] using h
  rw [hFx, hFy]
  have hij : ix ≤ iy := Int.floor_mono (div_le_div_of_nonneg_right hxy hP.le)
  rcases eq_or_lt_of_le hij with heq | hlt
  · have dAz : rx ≤ ry := by dsimp only [rx, ry]; rw [heq]; linarith
    rw [heq]
    linarith [hm hrx hry dAz]
  · have hij' : (ix : ℝ) + 1 ≤ (iy : ℝ) := by
      exact_mod_cast (show ix + 1 ≤ iy by omega)
    have hxP := hm hrx ⟨hP.le, le_rfl⟩ hrx.2
    have h0y := hm ⟨le_rfl, hP.le⟩ hry hry.1
    have hmul := mul_le_mul_of_nonneg_right hij' hD
    rw [rP] at hxP
    nlinarith
end PoincareMT
end
end
section
set_option warningAsError true
noncomputable section
open Set
namespace PoincareMT
theorem uAb
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Qe f) (hg : Qe g) (hmf : Monotone f) (hmg : Monotone g)
    (ha : g a = f a) (hb : g b = f b) [DecidablePred (· ∈ Icc a b)] :
    Qe ((Icc a b).piecewise g f) ∧ Monotone ((Icc a b).piecewise g f) := by
  constructor
  · apply hg.piecewise _ hf
    intro x hx
    rw [frontier_Icc hab] at hx
    rcases hx with (rfl | rfl) <;> assumption
  · intro x y hxy
    by_cases hx : x ∈ Icc a b
    · rw [piecewise_eq_of_mem _ _ _ hx]
      by_cases hy : y ∈ Icc a b
      · rw [piecewise_eq_of_mem _ _ _ hy]
        exact hmg hxy
      · rw [piecewise_eq_of_notMem _ _ _ hy]
        have hby : b ≤ y := by
          by_contra h
          exact hy ⟨hx.1.trans hxy, (lt_of_not_ge h).le⟩
        exact (hmg hx.2).trans (hb ▸ hmf hby)
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      by_cases hy : y ∈ Icc a b
      · rw [piecewise_eq_of_mem _ _ _ hy]
        have hxa : x ≤ a := by
          by_contra h
          exact hx ⟨(lt_of_not_ge h).le, hxy.trans hy.2⟩
        exact (hmf hxa).trans (ha ▸ hmg hy.1)
      · rw [piecewise_eq_of_notMem _ _ _ hy]
        exact hmf hxy
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Set
open scoped NNReal
namespace PoincareMT
theorem ouA
    {f : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hm : Monotone f)
    (hshift : ∀ x, f (x + P) = f x + P) {K : ℝ≥0}
    (zO : LipschitzOnWith K f (Icc 0 P)) : LipschitzWith K f := by
  have hbound {x y : ℝ} (hx : x ∈ Icc 0 P) (hy : y ∈ Icc 0 P) (hxy : x ≤ y) :
      f y - f x ≤ (K : ℝ) * (y - x) := by
    have h := zO.dist_le_mul y hy x hx
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)] using h
  have hKP : P ≤ (K : ℝ) * P := by
    have h := hbound ⟨le_rfl, hP.le⟩ ⟨hP.le, le_rfl⟩ hP.le
    have j6 : f P = f 0 + P := by simpa only [zero_add] using hshift 0
    simpa only [j6, add_sub_cancel_left, sub_zero] using h
  have hK : (1 : ℝ) ≤ K := (mul_le_mul_iff_left₀ hP).mp (by simpa using hKP)
  have p8 : Function.Periodic (fun x => f x - x) P := by
    intro x
    change f (x + P) - (x + P) = f x - x
    rw [hshift]
    ring
  have aj4 (x y : ℝ) (hxy : x ≤ y) : f y - f x ≤ (K : ℝ) * (y - x) := by
    let x0 := toIcoMod hP 0 x
    let y0 := toIcoMod hP 0 y
    let i := toIcoDiv hP 0 x
    let j := toIcoDiv hP 0 y
    have hx0 : x0 ∈ Ico 0 P := toIcoMod_mem_Ico' hP x
    have hy0 : y0 ∈ Ico 0 P := toIcoMod_mem_Ico' hP y
    have hx : x0 + (i : ℝ) * P = x := toIcoMod_add_toIcoDiv_mul hP 0 x
    have hy : y0 + (j : ℝ) * P = y := toIcoMod_add_toIcoDiv_mul hP 0 y
    have hfx : f x = f x0 + (i : ℝ) * P := by
      have h := p8.zsmul i x0
      simp only [zsmul_eq_mul] at h
      rw [hx] at h
      linarith
    have hfy : f y = f y0 + (j : ℝ) * P := by
      have h := p8.zsmul j y0
      simp only [zsmul_eq_mul] at h
      rw [hy] at h
      linarith
    have hij : i ≤ j := by
      dsimp [i, j]
      simp only [toIcoDiv_eq_floor, sub_zero]
      exact Int.floor_mono (div_le_div_of_nonneg_right hxy hP.le)
    by_cases heq : i = j
    · have hxy0 : x0 ≤ y0 := by rw [heq] at hx; linarith
      have h := hbound (Ico_subset_Icc_self hx0) (Ico_subset_Icc_self hy0) hxy0
      rw [heq] at hx hfx
      rw [hfx, hfy]
      nlinarith
    · have o8 : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) - 1 := by
        have hij' : i + 1 ≤ j := Int.add_one_le_iff.mpr (lt_of_le_of_ne hij heq)
        exact_mod_cast (show (0 : ℤ) ≤ j - i - 1 by omega)
      have hmid : ((j : ℝ) - (i : ℝ) - 1) * P ≤
          (K : ℝ) * (((j : ℝ) - (i : ℝ) - 1) * P) := by
        exact le_mul_of_one_le_left (mul_nonneg o8 hP.le) hK
      have hlo := hbound (Ico_subset_Icc_self hx0) ⟨hP.le, le_rfl⟩ hx0.2.le
      have hhi := hbound ⟨le_rfl, hP.le⟩ (Ico_subset_Icc_self hy0) hy0.1
      have j6 : f P = f 0 + P := by simpa only [zero_add] using hshift 0
      rw [j6] at hlo
      rw [hfx, hfy]
      nlinarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases le_total x y with hxy | hyx
  · simpa only [Real.dist_eq, abs_sub_comm (f x) (f y), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (hm hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
      using aj4 x y hxy
  · simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hm hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)] using aj4 y x hyx
end PoincareMT
end
end
section
open Set
namespace PoincareMT
theorem uzV
    {𝕜 E F : Type*} [Qu 𝕜]
    [Qa E] [Qb 𝕜 E]
    [Qa F] [Qb 𝕜 F]
    {f g : E → F} {D : E →L[𝕜] F} {x : E}
    (hf : Qn f D x) (hg : Qn g D x) (hval : f x = g x)
    (S : Set E) [DecidablePred (fun y => y ∈ S)] :
    Qn (S.piecewise f g) D x := by
  have hleft : HasFDerivWithinAt (S.piecewise f g) D S x :=
    hf.hasFDerivWithinAt.congr (fun y hy => piecewise_eq_of_mem S f g hy)
      (by by_cases hx : x ∈ S <;> simp [hx, hval])
  have hright : HasFDerivWithinAt (S.piecewise f g) D Sᶜ x :=
    hg.hasFDerivWithinAt.congr (fun y hy => piecewise_eq_of_notMem S f g hy)
      (by by_cases hx : x ∈ S <;> simp [hx, hval])
  have h := hleft.union hright
  rwa [union_compl_self, hasFDerivWithinAt_univ] at h
theorem uzW
    {𝕜 F : Type*} [Qu 𝕜]
    [Qa F] [Qb 𝕜 F]
    {f g : 𝕜 → F} {v : F} {x : 𝕜}
    (hf : Qd f v x) (hg : Qd g v x) (hval : f x = g x)
    (S : Set 𝕜) [DecidablePred (fun y => y ∈ S)] :
    Qd (S.piecewise f g) v x :=
  uzV hf.hasFDerivAt hg.hasFDerivAt hval S
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
namespace PoincareMT
theorem oCS
    {E F : Type*} [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    {e : E → F} (he : Qs ℝ e 0)
    {gamma : ℝ → F} (hg : Qs ℝ gamma 0)
    {w : E} {T : ℝ} (hT : 0 < T)
    (hvalue : ∀ t ∈ Icc 0 T, gamma t = e (t • w)) :
    deriv gamma 0 = fderiv ℝ e 0 w := by
  have abf : Qd (fun t : ℝ => t • w) w 0 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hderiv : Qd (fun t : ℝ => e (t • w)) (fderiv ℝ e 0 w) 0 := by
    have he' : Qn e (fderiv ℝ e 0) ((0 : ℝ) • w) := by
      simpa only [zero_smul] using he.hasFDerivAt
    exact he'.comp_hasDerivAt 0 abf
  have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have ars : HasDerivWithinAt gamma (fderiv ℝ e 0 w) (Icc 0 T) 0 :=
    hderiv.hasDerivWithinAt.congr_of_mem hvalue hz
  exact (hg.derivWithin (uniqueDiffOn_Icc hT 0 hz)).symm.trans
    (ars.derivWithin (uniqueDiffOn_Icc hT 0 hz))
theorem uAv
    {E F : Type*} [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    {e : E → F} {v : E} (he : Qs ℝ e v)
    {gamma : ℝ → F} (hg : Qs ℝ gamma 0) {T : ℝ}
    (hvalue : ∀ t ∈ Icc (0 : ℝ) 1, e (t • v) = gamma (T - T * t)) :
    fderiv ℝ e v v = -T • deriv gamma 0 := by
  have w8 : Qd (fun t : ℝ => t • v) v 1 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (1 : ℝ)).smul_const v
  have he' : Qn e (fderiv ℝ e v) ((1 : ℝ) • v) := by
    simpa only [one_smul] using he.hasFDerivAt
  have hrad : Qd (fun t : ℝ => e (t • v)) (fderiv ℝ e v v) 1 :=
    he'.comp_hasDerivAt 1 w8
  have hscalar : Qd (fun t : ℝ => T - T * t) (-T) 1 := by
    simpa only [id_eq, Pi.sub_apply, mul_one, zero_sub] using!
      (hasDerivAt_const (1 : ℝ) T).sub ((hasDerivAt_id (1 : ℝ)).const_mul T)
  have hg' : Qd gamma (deriv gamma 0) (T - T * 1) := by
    simpa only [mul_one, sub_self] using hg.hasDerivAt
  have hrev : Qd (fun t : ℝ => gamma (T - T * t)) (-T • deriv gamma 0) 1 :=
    hg'.scomp 1 hscalar
  have ars : HasDerivWithinAt (fun t : ℝ => e (t • v))
      (-T • deriv gamma 0) (Icc 0 1) 1 :=
    hrev.hasDerivWithinAt.congr_of_mem hvalue ⟨zero_le_one, le_rfl⟩
  have huniq := uniqueDiffOn_Icc zero_lt_one 1 (show (1 : ℝ) ∈ Icc 0 1 from
    ⟨zero_le_one, le_rfl⟩)
  exact (hrad.hasDerivWithinAt.derivWithin huniq).symm.trans (ars.derivWithin huniq)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace PoincareMT
private theorem lbA
    {f : ℝ → ℝ} {d a : ℝ} (hd : Qd f d a) (hpos : 0 < d) :
    ∀ᶠ t in 𝓝[>] a, f a < f t := by
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [hlim.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht hat
  exact (slope_pos_iff hat).mp ht
theorem uAp
    {E X : Type*} [Qa E] [Qb ℝ E]
    {e : E → X} {K : Set X} {phi : E → ℝ × ℝ} {J : E →L[ℝ] ℝ × ℝ}
    (jw : Qn phi J 0) (hzero : phi 0 = 0)
    (aij : ∀ᶠ z in 𝓝 (0 : E), 0 ≤ (phi z).1 ∧ 0 ≤ (phi z).2 → e z ∈ K)
    {w : E} (hw : 0 < (J w).1 ∧ 0 < (J w).2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), e (t • w) ∈ K := by
  have abf : Qd (fun t : ℝ => t • w) w 0 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hd : Qd (fun t : ℝ => phi (t • w)) (J w) 0 := by
    have hd' : Qn phi J ((0 : ℝ) • w) := by
      simpa only [zero_smul] using jw
    exact hd'.comp_hasDerivAt 0 abf
  have hd1 : Qd (fun t : ℝ => (phi (t • w)).1) (J w).1 0 := by
    convert! hasFDerivAt_fst.comp_hasDerivAt 0 hd using 1
  have hd2 : Qd (fun t : ℝ => (phi (t • w)).2) (J w).2 0 := by
    convert! hasFDerivAt_snd.comp_hasDerivAt 0 hd using 1
  have kH : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ (phi (t • w)).1 ∧ 0 ≤ (phi (t • w)).2 → e (t • w) ∈ K :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ w)).eventually
      aij |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [kH, lbA hd1 hw.1,
    lbA hd2 hw.2] with t ht h1 h2
  apply ht
  simpa only [zero_smul, hzero, Prod.fst_zero, Prod.snd_zero] using And.intro h1.le h2.le
theorem uAr
    {E X : Type*} [Qa E] [Qb ℝ E]
    {e : E → X} {K : Set X} {f : E → ℝ} {L : E →L[ℝ] ℝ} {v : E}
    (hf : Qn f L v) (hzero : f v = 0) (hneg : L v < 0)
    (aij : ∀ᶠ z in 𝓝 v, e z ∈ K → 0 ≤ f z) :
    ∀ᶠ a in 𝓝[>] (1 : ℝ), e (a • v) ∉ K := by
  have abf : Qd (fun a : ℝ => a • v) v 1 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hd : Qd (fun a : ℝ => f (a • v)) (L v) 1 := by
    have hd' : Qn f L ((1 : ℝ) • v) := by
      simpa only [one_smul] using hf
    exact hd'.comp_hasDerivAt 1 abf
  have kH : ∀ᶠ a in 𝓝[>] (1 : ℝ), e (a • v) ∈ K → 0 ≤ f (a • v) :=
    ((continuous_id.smul continuous_const).tendsto' 1 v (one_smul ℝ v)).eventually
      aij |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [kH, lbA hd.neg (neg_pos.mpr hneg)] with a ha cev
  have hfneg : f (a • v) < 0 := by
    simpa only [Pi.neg_apply, one_smul, hzero, neg_zero, neg_pos] using cev
  exact fun hmem => hfneg.not_ge (ha hmem)
end PoincareMT
end
section
open Set
namespace PoincareMT
theorem uAs
    {E X : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E → X) {theta : E} {B : ℝ} (hB : 0 < B)
    (hi : InjOn (fun t : ℝ => e (t • B • theta)) (Icc (0 : ℝ) 1)) :
    InjOn (fun s : ℝ => e (s • theta)) (Icc 0 B) := by
  intro s hs t ht heq
  have abK := hi
    ⟨div_nonneg hs.1 hB.le, (div_le_one hB).mpr hs.2⟩
    ⟨div_nonneg ht.1 hB.le, (div_le_one hB).mpr ht.2⟩
    (by simpa only [smul_smul, div_mul_cancel₀ _ hB.ne'] using heq)
  exact (div_left_inj' hB.ne').mp abK
theorem uAt
    {E X : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E → X) {theta v : E} {B s c : ℝ}
    (hs : s ∈ Icc 0 B) (hc : 0 < c) (hv : v = c • theta)
    (hi : InjOn (fun t : ℝ => e (t • v)) (Icc (0 : ℝ) 1))
    (hj : InjOn (fun t : ℝ => e (t • theta)) (Icc (0 : ℝ) B))
    (he : e v = e (s • theta)) : v = s • theta := by
  rcases le_total c s with hcs | hsc
  · have h : c = s := hj ⟨hc.le, hcs.trans hs.2⟩ hs (by simpa only [← hv] using he)
    simpa only [h] using hv
  · have ht : s / c ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 hc.le, (div_le_one hc).mpr hsc⟩
    have abK : (s / c) • v = s • theta := by
      rw [hv, smul_smul, div_mul_cancel₀ _ hc.ne']
    have heq : s / c = 1 := hi ht ⟨zero_le_one, le_rfl⟩ (by
      simpa only [abK, one_smul] using he.symm)
    have h : s = c := (div_eq_one_iff_eq hc.ne').mp heq
    simpa only [h] using hv
theorem uAu
    {E X : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E → X) {theta v : E} {B s t u : ℝ}
    (hs : s ∈ Icc 0 B) (ht : 0 < t) (hu : 0 < u)
    (hi : InjOn (fun a : ℝ => e (a • v)) (Icc (0 : ℝ) 1))
    (hj : InjOn (fun a : ℝ => e (a • theta)) (Icc (0 : ℝ) B))
    (he : e v = e (s • theta)) (hne : v ≠ s • theta) : t • v ≠ u • theta := by
  intro heq
  have hv : v = (u / t) • theta := by
    have h := congrArg (fun w : E => t⁻¹ • w) heq
    simpa only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      div_eq_mul_inv, mul_comm] using h
  exact hne (uAt e hs (div_pos hu ht) hv hi hj he)
end PoincareMT
end
section
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped ENNReal
namespace PoincareMT
variable {X Y E : Type*} [Qo X] [Qo Y]
  [Qa E] {mu : Measure X} {nu : Measure Y}
  {T : X → Y} {K : Set X} {O : Set Y} {p : ℝ≥0∞}
theorem h7L
    (hT : MeasurePreserving T mu nu) (hO : Qv O)
    (hbase : ∀ᵐ x ∂mu.restrict K, T x ∈ O)
    {u : Y → E} (hu : MemLp u p (nu.restrict O)) :
    MemLp (u ∘ T) p (mu.restrict K) ∧
      eLpNorm (u ∘ T) p (mu.restrict K) ≤ eLpNorm u p (nu.restrict O) := by
  classical
  let U := O.indicator u
  have hU : MemLp U p nu := (memLp_indicator_iff_restrict hO).mpr hu
  have heq : U ∘ T =ᵐ[mu.restrict K] u ∘ T := by
    filter_upwards [hbase] with x hx
    exact indicator_of_mem hx u
  refine ⟨((hU.comp_measurePreserving hT).restrict K).ae_eq heq, ?_⟩
  calc
    _ = eLpNorm (U ∘ T) p (mu.restrict K) := eLpNorm_congr_ae heq.symm
    _ ≤ eLpNorm (U ∘ T) p mu := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm U p nu := eLpNorm_comp_measurePreserving hU.aestronglyMeasurable hT
    _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hO
theorem h7O
    (hT : MeasurePreserving T mu nu) (hO : Qv O)
    (hbase : ∀ᵐ x ∂mu.restrict K, T x ∈ O)
    {P : Y → Prop} (hP : ∀ᵐ y ∂nu.restrict O, P y) :
    ∀ᵐ x ∂mu.restrict K, P (T x) := by
  have hall := hT.quasiMeasurePreserving.ae ((ae_restrict_iff' hO).mp hP)
  filter_upwards [ae_restrict_of_ae hall, hbase] with x hx hb
  exact hx hb
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Set MeasureTheory
namespace PoincareMT.M64
theorem oBo {a b r x : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {f F : ℝ → ℝ}
    (hf : Qh f (Icc ((a - x) / r) ((b - x) / r)))
    (heq : ∀ t ∈ Icc ((a - x) / r) ((b - x) / r), f t = F (x + r * t)) :
    Qi F volume a b := by
  have hmap : MapsTo (fun s => (s - x) / r) (Icc a b)
      (Icc ((a - x) / r) ((b - x) / r)) := by
    intro s hs
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right hs.1 x) hr.le,
      div_le_div_of_nonneg_right (sub_le_sub_right hs.2 x) hr.le⟩
  have hc : Qh F (Icc a b) := by
    have aad : Qe (fun s : ℝ => (s - x) / r) :=
      (continuous_id.sub continuous_const).div_const r
    apply (hf.comp aad.continuousOn hmap).congr
    intro s hs
    have hh := heq ((s - x) / r) (hmap hs)
    simpa only [Function.comp_apply, mul_div_cancel₀ _ hr.ne', add_sub_cancel] using hh.symm
  exact hc.intervalIntegrable_of_Icc hab
theorem oBp {N : ℕ} (v : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ k < N, Qi f volume (v k) (v (k + 1))) :
    Qi f volume (v 0) (v N) := by
  induction N with
  | zero => exact IntervalIntegrable.refl
  | succ N ih =>
    exact (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))).trans (hf N (Nat.lt_succ_self N))
end PoincareMT.M64
end
end
section
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
theorem lbo
    {E F : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    {n : ℕ∞} {f : E → F} {K U : Set E}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Ql ℝ n f U) :
    ∃ g : E → F, Qj ℝ n g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨oF, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, E))
      hU.isClosed_compl hK
      (show Disjoint Uᶜ K from disjoint_left.mpr (fun _ hx hk => hx (hKU hk)))
      (n := n)
  refine ⟨fun x => oF x • f x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact oF.contMDiff.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hz : ∀ᶠ y in 𝓝 x, oF y = 0 := hzero.filter_mono (nhds_le_nhdsSet hx)
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      exact hy ▸ zero_smul ℝ (f y)
  · intro x hx
    have ho : ∀ᶠ y in 𝓝 x, oF y = 1 := hone.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [ho] with y hy
    exact hy ▸ one_smul ℝ (f y)
end PoincareMT
end
end
section
namespace Submodule
theorem uAg
    {k E : Type*} [Field k] [Finite E] (K L : Submodule k (E → k))
    (aFM : ∀ x ∈ K, x ≠ 0 →
      (∀ y ∈ K, y ≠ 0 → Function.support y ⊆ Function.support x →
        Function.support x ⊆ Function.support y) → x ∈ L) :
    K ≤ L := by
  classical
  suffices h : ∀ n : ℕ, ∀ x ∈ K, (Function.support x).ncard = n → x ∈ L by
    exact fun x hx => h _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx hn
    by_cases amE : x = 0
    · simpa only [amE] using L.zero_mem
    by_cases hmin : ∀ y ∈ K, y ≠ 0 → Function.support y ⊆ Function.support x →
        Function.support x ⊆ Function.support y
    · exact aFM x hx amE hmin
    push Not at hmin
    obtain ⟨y, hy, hyzero, hyx, gvd⟩ := hmin
    have lbz : (Function.support y).ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard ⟨hyx, gvd⟩
    have hyL : y ∈ L := ih _ lbz y hy rfl
    obtain ⟨e, he⟩ : ∃ e, y e ≠ 0 := by
      by_contra h
      apply hyzero
      funext e
      push Not at h
      exact h e
    let c := x e / y e
    let z := x - c • y
    have hzK : z ∈ K := K.sub_mem hx (K.smul_mem c hy)
    have hzx : Function.support z ⊆ Function.support x := by
      intro i hzi
      by_contra hxi
      have dac : x i = 0 := not_not.mp hxi
      have hyi : y i = 0 := by
        by_contra hyi
        exact hxi (hyx hyi)
      exact hzi (by simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        dac, hyi, mul_zero, sub_self])
    have hze : z e = 0 := by
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c,
        div_mul_cancel₀ _ he, sub_self]
    have cy5 : (Function.support z).ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨hzx, ?_⟩ (Set.toFinite _)
      intro hxz
      exact hxz (hyx he) hze
    have hzL : z ∈ L := ih _ cy5 z hzK rfl
    have hsum : z + c • y = x := sub_add_cancel x (c • y)
    exact hsum ▸ L.add_mem hzL (L.smul_mem c hyL)
end Submodule
end
section
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
variable {d : ℕ} {E : Type*} [Qa E]
  {J : Type*} {l : Filter J}
local notation "X" => EuclideanSpace ℝ (Fin d)
theorem uAD {u : X → E} (hu : MemLp u 2 volume)
    {h : J → X} {a : X} (hh : Tendsto h l (𝓝 a)) :
    Tendsto (fun j => eLpNorm (fun x => u (x + h j) - u (x + a)) 2 volume)
      l (𝓝 0) := by
  let shift : C(X, C(X, X)) :=
    (⟨fun p : X × X => p.2 + p.1, continuous_snd.add continuous_fst⟩ : C(X × X, X)).curry
  have hc : Qe (fun v : X =>
      Lp.compMeasurePreserving (fun x => x + v)
        (measurePreserving_add_right volume v) (hu.toLp u)) :=
    continuous_const.compMeasurePreservingLp shift.continuous
      (fun v => measurePreserving_add_right volume v) (by norm_num)
  have hlim := (hc.tendsto a).comp hh
  have hmem (v : X) : MemLp (fun x => u (x + v)) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_add_right volume v)
  have heq (v : X) : Lp.compMeasurePreserving (fun x => x + v)
      (measurePreserving_add_right volume v) (hu.toLp u) =
        (hmem v).toLp (fun x => u (x + v)) :=
    Lp.toLp_compMeasurePreserving hu (measurePreserving_add_right volume v)
  simp_rw [heq] at hlim
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j x => u (x + h j)) (fun j => hmem (h j))
    (fun x => u (x + a)) (hmem a)).mp hlim
theorem oCQ {O K : Set X}
    (hO : Qv O) (hK : Qv K)
    {u : X → E} (hu : MemLp u 2 (volume.restrict O))
    {h : J → X} {a : X} (hh : Tendsto h l (𝓝 a))
    (hbase : ∀ᵐ x ∂volume.restrict K, x + a ∈ O)
    (hshift : ∀ j, MapsTo (fun x => x + h j) K O) :
    Tendsto (fun j => eLpNorm (fun x => u (x + h j) - u (x + a))
      2 (volume.restrict K)) l (𝓝 0) := by
  classical
  let U := O.indicator u
  have hU : MemLp U 2 volume := (memLp_indicator_iff_restrict hO).mpr hu
  have hlim := uAD hU hh
  have hb (j : J) :
      eLpNorm (fun x => u (x + h j) - u (x + a)) 2 (volume.restrict K) ≤
        eLpNorm (fun x => U (x + h j) - U (x + a)) 2 volume := by
    calc
      _ = eLpNorm (fun x => U (x + h j) - U (x + a)) 2 (volume.restrict K) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem hK, hbase] with x hx ha
        simp only [U, indicator_of_mem (hshift j hx), indicator_of_mem ha]
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hb
end PoincareMT
end
end
section
set_option warningAsError true
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
open Classical in
def b0M (j : ι) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (EuclideanSpace.proj j).smulRight (EuclideanSpace.single j 1)
open Classical in
theorem guP (j : ι) (v : E) (i : ι) :
    b0M j v i = if i = j then 0 else v i := by
  classical
  change v i - v j * (EuclideanSpace.single j 1) i = _
  by_cases hij : i = j
  · subst i
    simp only [PiLp.single_apply, ite_true, mul_one, sub_self]
  · simp only [PiLp.single_apply, hij, ite_false, mul_zero, sub_zero]
theorem lac (j : ι) (v : E) : ‖b0M j v‖ ≤ ‖v‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [guP]
  split_ifs
  · simpa only [zero_pow two_ne_zero] using sq_nonneg (v i)
  · exact le_rfl
open Classical in
theorem utG {κ : Type*} [Fintype κ] (j : ι) (V : κ → E) :
    (∑ i : κ, ‖b0M j (V i)‖ ^ 2) =
      ∑ a : ι, if a = j then 0 else ∑ i : κ, (V i a) ^ 2 := by
  classical
  simp_rw [EuclideanSpace.real_norm_sq_eq, guP]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases haj : a = j
  · simp only [if_pos haj, zero_pow two_ne_zero, Finset.sum_const_zero]
  · simp only [if_neg haj]
theorem lad
    {X : Type*} [Qa X] [Qb ℝ X]
    (j : ι) {f : X → E} {x : X} (hf : Qs ℝ f x) :
    fderiv ℝ (b0M j ∘ f) x =
      (b0M j).comp (fderiv ℝ f x) :=
  ((b0M j).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
theorem utI
    {X : Type*} [Qa X] [Qb ℝ X]
    (j : ι) {f : X → E} {U : Set X} (hU : IsOpen U) (hf : Ql ℝ 2 f U)
    {x : X} (hx : x ∈ U) (v w : X) :
    fderiv ℝ (fderiv ℝ (b0M j ∘ f)) x v w =
      b0M j (fderiv ℝ (fderiv ℝ f) x v w) := by
  have iJ : fderiv ℝ (b0M j ∘ f) =ᶠ[𝓝 x]
      fun z => (b0M j).comp (fderiv ℝ f z) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact lad j
      ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  have hD : Qs ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen (m := 1) hU (by norm_num)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [iJ.fderiv_eq]
  have hh := (ContinuousLinearMap.compL ℝ X E E
    (b0M j)).hasFDerivAt.comp x hD.hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply] using
      congrArg (fun A : X →L[ℝ] X →L[ℝ] E => A v w) hh.fderiv
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
open Set
open scoped ENNReal
namespace PoincareMT
theorem uzZ
    {X : Type*} [PseudoEMetricSpace X] {f g : ℝ → X}
    (hf : Qh f (Icc 0 1)) (hg : Qh g (Icc 0 1))
    (hjoin : f 1 = g 0) :
    ∃ q : ℝ → X, Qh q (Icc 0 1) ∧ q 0 = f 0 ∧ q 1 = g 1 ∧
      (∀ t ∈ Icc 0 1, q t ∈ f '' Icc 0 1 ∪ g '' Icc 0 1) ∧
      eVariationOn q (Icc 0 1) = eVariationOn f (Icc 0 1) + eVariationOn g (Icc 0 1) := by
  let q := fun t : ℝ => if t ≤ 1 / 2 then f (2 * t) else g (2 * t - 1)
  have hl (t : ℝ) (ht : t ∈ Icc 0 (1 / 2)) : 2 * t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hr (t : ℝ) (ht : t ∈ Icc (1 / 2) 1) : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hleft : EqOn q (fun t => f (2 * t)) (Icc 0 (1 / 2)) := by
    intro t ht
    exact if_pos ht.2
  have hright : EqOn q (fun t => g (2 * t - 1)) (Icc (1 / 2) 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with heq | hlt
    · subst t
      norm_num only [q, le_refl, if_true, mul_div_cancel₀, OfNat.ofNat_ne_zero,
        sub_self]
      exact hjoin
    · exact if_neg (not_le_of_gt hlt)
  have hqc : Qh q (Icc 0 1) := by
    apply ContinuousOn.if
    · intro t ht
      have heq : t = 1 / 2 := by
        have hh := ht.2
        change t ∈ frontier (Iic (1 / 2 : ℝ)) at hh
        simpa only [frontier_Iic, mem_singleton_iff] using hh
      subst t
      norm_num only [mul_div_cancel₀, OfNat.ofNat_ne_zero, sub_self]
      exact hjoin
    · apply hf.comp (continuous_const.mul continuous_id).continuousOn
      intro t ht
      have ht' : t ≤ 1 / 2 := by
        simpa only [show {t : ℝ | t ≤ 1 / 2} = Iic (1 / 2) from rfl,
          isClosed_Iic.closure_eq, mem_Iic] using ht.2
      exact hl t ⟨ht.1.1, ht'⟩
    · apply hg.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      intro t ht
      have ht' : 1 / 2 ≤ t := by
        have hh := ht.2
        simp only [not_le] at hh
        change t ∈ closure (Ioi (1 / 2 : ℝ)) at hh
        simpa only [closure_Ioi, mem_Ici] using hh
      exact hr t ⟨ht', ht.1.2⟩
  refine ⟨q, hqc, by norm_num [q], by norm_num [q], ?_, ?_⟩
  · intro t ht
    by_cases h : t ≤ 1 / 2
    · exact Or.inl ⟨2 * t, hl t ⟨ht.1, h⟩, (if_pos h).symm⟩
    · exact Or.inr ⟨2 * t - 1, hr t ⟨(le_of_not_ge h), ht.2⟩, (if_neg h).symm⟩
  · have hsplit := eVariationOn.Icc_add_Icc q (s := univ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (mem_univ _)
    simp only [univ_inter] at hsplit
    rw [← hsplit, eVariationOn.eq_of_eqOn hleft, eVariationOn.eq_of_eqOn hright]
    have uz0 : (fun t : ℝ => 2 * t) '' Icc 0 (1 / 2) = Icc (0 : ℝ) 1 := by
      norm_num [image_mul_left_Icc' (by norm_num : (0 : ℝ) < 2)]
    have uz1 : (fun t : ℝ => 2 * t - 1) '' Icc (1 / 2) 1 = Icc (0 : ℝ) 1 := by
      have hcont : Continuous (fun t : ℝ => 2 * t - 1) := by fun_prop
      have hmono : Jc (fun t : ℝ => 2 * t - 1) (Icc (1 / 2) 1) := by
        intro x _ y _ hxy
        linarith
      convert hcont.continuousOn.image_Icc_of_monotoneOn
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hmono using 1
      norm_num
    change eVariationOn (f ∘ fun t => 2 * t) (Icc 0 (1 / 2)) +
      eVariationOn (g ∘ fun t => 2 * t - 1) (Icc (1 / 2) 1) = _
    rw [eVariationOn.comp_eq_of_monotoneOn f _ (by intro x _ y _ hxy; linarith), uz0,
      eVariationOn.comp_eq_of_monotoneOn g _ (by intro x _ y _ hxy; linarith), uz1]
end PoincareMT
end
end
section
noncomputable section
open Set MeasureTheory
namespace PoincareMT
theorem uAF
    {E : Type*} [Qa E] [Qb ℝ E] [Qp E]
    {f : ℝ → E} {a b c : ℝ} (hf : Qi f volume a b)
    (hc : c ∈ uIcc a b) :
    Qr (fun x => ∫ t in c..x, f t) a b := by
  have hnorm : Qr
      (fun x => ∫ t in c..x, ‖f t‖) a b :=
    hf.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  rw [absolutelyContinuousOnInterval_iff] at hnorm ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hnorm ε hε
  refine ⟨δ, hδ, fun I hI hlen => ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (hbound I hI hlen)
  have hcu : Qi f volume c (I.2 i).1 :=
    hf.mono_set (uIcc_subset_uIcc hc (hI.1 i hi).1)
  have hcv : Qi f volume c (I.2 i).2 :=
    hf.mono_set (uIcc_subset_uIcc hc (hI.1 i hi).2)
  rw [dist_eq_norm, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hcu hcv,
    intervalIntegral.integral_interval_sub_left hcu.norm hcv.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm
end PoincareMT
end
end
section
noncomputable section
open Set
namespace PoincareMT
theorem oyk
    {E : ℝ → ℝ} {rho q D : ℝ} (jD : 0 < rho) (hq : 0 < q) (hq1 : q < 1)
    (hD : 0 ≤ D) (hmono : Jc E (Ioc 0 rho)) (hbase : E rho ≤ D)
    (hstep : ∀ r ∈ Ioc 0 rho, E (r * Real.exp (-1)) ≤ q * E r)
    {r : ℝ} (hr : r ∈ Ioc 0 rho) :
    E r ≤ (D / (q * rho ^ (-Real.log q))) * r ^ (-Real.log q) := by
  let a := Real.exp (-1)
  let beta := -Real.log q
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have aam : 0 < beta := neg_pos.mpr (Real.log_neg hq hq1)
  have haq : a ^ beta = q := by
    rw [Real.rpow_def_of_pos ha]
    simp only [a, beta, Real.log_exp, neg_mul_neg, one_mul, Real.exp_log hq]
  have jg (j : ℕ) : rho * a ^ j ∈ Ioc 0 rho := by
    refine ⟨mul_pos jD (pow_pos ha _), ?_⟩
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ ha.le ha1.le) jD.le).trans_eq
      (mul_one rho)
  have hiter (j : ℕ) : E (rho * a ^ j) ≤ D * q ^ j := by
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      calc
        E (rho * a ^ (j + 1)) = E ((rho * a ^ j) * Real.exp (-1)) := by
          rw [pow_succ, mul_assoc]
        _ ≤ q * E (rho * a ^ j) := hstep _ (jg j)
        _ ≤ q * (D * q ^ j) := mul_le_mul_of_nonneg_left ih hq.le
        _ = D * q ^ (j + 1) := by rw [pow_succ]; ring
  have hratio : 0 < r / rho := div_pos hr.1 jD
  have uof : r / rho ≤ 1 := (div_le_one jD).mpr hr.2
  obtain ⟨j, cku, cGq⟩ := exists_nat_pow_near_of_lt_one hratio uof ha ha1
  have hrj : r ≤ rho * a ^ j := by
    simpa only [mul_comm] using (div_le_iff₀ jD).mp cGq
  have j4 : E r ≤ D * q ^ j := (hmono hr (jg j) hrj).trans (hiter j)
  have aoK : q ^ (j + 1) < (r / rho) ^ beta := by
    have hh := Real.rpow_lt_rpow (pow_nonneg ha.le _) cku aam
    simpa only [← Real.rpow_pow_comm ha.le, haq] using hh
  have bj8 : q ^ j ≤ r ^ beta / (q * rho ^ beta) := by
    apply (le_div_iff₀ (mul_pos hq (Real.rpow_pos_of_pos jD _))).mpr
    rw [Real.div_rpow hr.1.le jD.le] at aoK
    have hh := (lt_div_iff₀ (Real.rpow_pos_of_pos jD beta)).mp aoK
    rw [pow_succ] at hh
    exact (by simpa only [mul_assoc] using hh.le)
  exact j4.trans ((mul_le_mul_of_nonneg_left bj8 hD).trans_eq (by ring))
theorem oyl
    {rho q D : ℝ} (jD : 0 < rho) (hq : 0 < q) (hq1 : q < 1) (hD : 0 ≤ D) :
    ∃ beta : ℝ, 0 < beta ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ E : ℝ → ℝ, Jc E (Ioc 0 rho) → E rho ≤ D →
        (∀ r ∈ Ioc 0 rho, E (r * Real.exp (-1)) ≤ q * E r) →
        ∀ r ∈ Ioc 0 rho, E r ≤ K * r ^ beta := by
  refine ⟨-Real.log q, neg_pos.mpr (Real.log_neg hq hq1),
    D / (q * rho ^ (-Real.log q)), by positivity, ?_⟩
  intro E hmono hbase hstep r hr
  exact oyk jD hq hq1 hD hmono hbase hstep hr
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
theorem uog
    {X Y : Type*} [Qg X] [SecondCountableTopology X]
    [Qo X] [OpensMeasurableSpace X] {mu : Measure X}
    [mu.IsOpenPosMeasure] [Qg Y] [T2Space Y]
    {O : Set X} {u : X → Y}
    (hlocal : ∀ a ∈ O, ∃ S : Set X, IsOpen S ∧ a ∈ S ∧ S ⊆ O ∧
      ∃ v : X → Y, Qh v S ∧ v =ᵐ[mu.restrict S] u) :
    ∃ U : X → Y, Qh U O ∧ U =ᵐ[mu.restrict O] u := by
  classical
  choose S hS hmem hsub v hv hae using fun a : O => hlocal a a.property
  have hagree (a b : O) : EqOn (v a) (v b) (S a ∩ S b) := by
    have h1 : v a =ᵐ[mu.restrict (S a ∩ S b)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae a)
    have h2 : v b =ᵐ[mu.restrict (S a ∩ S b)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae b)
    exact Measure.eqOn_open_of_ae_eq (h1.trans h2.symm)
      ((hS a).inter (hS b)) ((hv a).mono inter_subset_left) ((hv b).mono inter_subset_right)
  let U : X → Y := fun x => if hx : x ∈ O then v ⟨x, hx⟩ x else u x
  have hUv (a : O) : EqOn U (v a) (S a) := by
    intro x hx
    dsimp only [U]
    rw [dif_pos (hsub a hx)]
    exact hagree ⟨x, hsub a hx⟩ a ⟨hmem ⟨x, hsub a hx⟩, hx⟩
  have hcont : Qh U O := by
    intro x hx
    let a : O := ⟨x, hx⟩
    apply ContinuousAt.continuousWithinAt
    apply ((hv a).continuousAt ((hS a).mem_nhds (hmem a))).congr_of_eventuallyEq
    exact Filter.mem_of_superset ((hS a).mem_nhds (hmem a)) (hUv a)
  have bKY (a : O) : U =ᵐ[mu.restrict (S a)] u := by
    have hh : U =ᵐ[mu.restrict (S a)] v a :=
      Filter.mem_of_superset (ae_restrict_mem (hS a).measurableSet) (hUv a)
    exact hh.trans (hae a)
  obtain ⟨T, hT, hcover⟩ := (HereditarilyLindelofSpace.isLindelof O).elim_countable_subcover
    S hS (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  refine ⟨U, hcont, ae_restrict_of_ae_restrict_of_subset hcover ?_⟩
  exact (ae_eq_restrict_biUnion_iff S hT U u).mpr fun a _ => bKY a
end PoincareMT
end
end
section
open Set
namespace PoincareMT
theorem uol
    {E K R r beta gamma : ℝ} (hE : E ≤ K * r ^ beta)
    (hK : 0 ≤ K) (hR : 0 < R) (hr : 0 < r) (hrr : r ≤ R)
    (_hgamma : 0 < gamma) (uom : gamma ≤ beta) :
    E ≤ (K * R ^ (beta - gamma)) * r ^ gamma := by
  have hR0 : 0 ≤ R := hR.le
  have hr0 : 0 ≤ r := hr.le
  have hbg : 0 ≤ beta - gamma := sub_nonneg.mpr uom
  have uon : r ^ (beta - gamma) ≤ R ^ (beta - gamma) :=
    Real.rpow_le_rpow hr0 hrr hbg
  have uoo : 0 ≤ r ^ gamma := Real.rpow_nonneg hr0 gamma
  have hpow : r ^ beta ≤ R ^ (beta - gamma) * r ^ gamma := by
    calc
      r ^ beta = r ^ (beta - gamma + gamma) := by congr 1; linarith
      _ = r ^ (beta - gamma) * r ^ gamma :=
        Real.rpow_add hr (beta - gamma) gamma
      _ ≤ R ^ (beta - gamma) * r ^ gamma :=
        mul_le_mul_of_nonneg_right uon uoo
  calc
    E ≤ K * r ^ beta := hE
    _ ≤ K * (R ^ (beta - gamma) * r ^ gamma) :=
      mul_le_mul_of_nonneg_left hpow hK
    _ = (K * R ^ (beta - gamma)) * r ^ gamma := by ring
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
theorem oyo
    {E : Type*} [Qa E] {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (p8 : Function.Periodic f T) (hf : IntegrableOn f (Icc (0 : ℝ) T) volume)
    (a : ℝ) : IntegrableOn (fun x => f (x + a)) (Icc (0 : ℝ) T) volume := by
  have hi : Qi f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hf
  have ha := (p8.intervalIntegrable₀ hT.ne' hi a (a + T)).comp_add_right a
  have ha' : Qi (fun x => f (x + a)) volume 0 T := by
    simpa only [sub_self, add_sub_cancel_left] using ha
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp ha'
theorem umX
    {E : Type*} [Qa E] {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (p8 : Function.Periodic f T) (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) T)))
    (a : ℝ) : MemLp (fun x => f (x + a)) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  have hi := oyo hT p8 (hf.integrable (by norm_num)) a
  have hs : Function.Periodic (fun x => ‖f x‖ ^ 2) T :=
    fun x => congrArg (fun z : E => ‖z‖ ^ 2) (p8 x)
  have hsq := oyo hT hs
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf) a
  exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hsq
theorem oxR
    {E : Type*} [Qa E] [Qb ℝ E]
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (p8 : Function.Periodic f T) (a : ℝ) :
    (∫ x in Icc (0 : ℝ) T, f (x + a)) = ∫ x in Icc (0 : ℝ) T, f x := by
  have hshift := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := T) f a
  have oyp := p8.intervalIntegral_add_eq a 0
  rw [zero_add, add_comm T a] at hshift
  rw [zero_add] at oyp
  have h := hshift.trans oyp
  simpa only [intervalIntegral.integral_of_le hT.le,
    ← integral_Icc_eq_integral_Ioc] using h
theorem oxQ
    {E : Type*} [Qa E] [Qb ℝ E]
    {f : ℝ → E} {T : ℝ} (p8 : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  have heq : (fun x => f (x + T)) = f := funext p8
  intro x
  rw [← deriv_comp_add_const, heq]
end PoincareMT
end
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
variable {X E : Type*} [Qo X] [Qa E]
  [Qb ℝ E] {mu : Measure X}
theorem ufI
    (f : ℕ → X → E) (hf : ∀ j, MemLp (f j) 2 mu)
    (a : X → ℝ) (ha : AEStronglyMeasurable a mu)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂mu, ‖a x‖ ≤ C)
    (hlim : Tendsto (fun j => ∫ x, ‖f j x‖ ^ 2 ∂mu) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖a x • f j x‖ ^ 2 ∂mu) atTop (𝓝 0) := by
  have hat : MemLp a ∞ mu := memLp_top_of_bound ha C hb
  have hi (j : ℕ) : Integrable (fun x => ‖f j x‖ ^ 2) mu :=
    (memLp_two_iff_integrable_sq_norm (hf j).aestronglyMeasurable).mp (hf j)
  have hai (j : ℕ) : Integrable (fun x => ‖a x • f j x‖ ^ 2) mu := by
    have hh : MemLp (fun x => a x • f j x) 2 mu := MemLp.smul (hf j) hat
    exact (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have bound (j : ℕ) : (∫ x, ‖a x • f j x‖ ^ 2 ∂mu) ≤
      C ^ 2 * ∫ x, ‖f j x‖ ^ 2 ∂mu := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hai j) ((hi j).const_mul _)
    filter_upwards [hb] with x hx
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hC).mpr hx) (sq_nonneg _)
  have hl := hlim.const_mul (C ^ 2)
  simp only [mul_zero] at hl
  exact squeeze_zero (fun j => integral_nonneg (fun x => sq_nonneg _)) bound hl
omit [Qb ℝ E] in
theorem ufJ
    (f g : ℕ → X → E) (hf : ∀ j, MemLp (f j) 2 mu) (hg : ∀ j, MemLp (g j) 2 mu)
    (hf0 : Tendsto (fun j => ∫ x, ‖f j x‖ ^ 2 ∂mu) atTop (𝓝 0))
    (hg0 : Tendsto (fun j => ∫ x, ‖g j x‖ ^ 2 ∂mu) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖f j x + g j x‖ ^ 2 ∂mu) atTop (𝓝 0) := by
  have hfi (j : ℕ) := (memLp_two_iff_integrable_sq_norm
    (hf j).aestronglyMeasurable).mp (hf j)
  have hgi (j : ℕ) := (memLp_two_iff_integrable_sq_norm
    (hg j).aestronglyMeasurable).mp (hg j)
  have hfg (j : ℕ) := (memLp_two_iff_integrable_sq_norm
    ((hf j).add (hg j)).aestronglyMeasurable).mp ((hf j).add (hg j))
  have bound (j : ℕ) : (∫ x, ‖f j x + g j x‖ ^ 2 ∂mu) ≤
      2 * ((∫ x, ‖f j x‖ ^ 2 ∂mu) + ∫ x, ‖g j x‖ ^ 2 ∂mu) := by
    rw [← integral_add (hfi j) (hgi j), ← integral_const_mul]
    apply integral_mono (hfg j) ((hfi j).add (hgi j) |>.const_mul 2)
    intro x
    have hsq := (sq_le_sq₀ (norm_nonneg (f j x + g j x))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_add_le (f j x) (g j x))
    simp only [Pi.add_apply] at *
    nlinarith [sq_nonneg (‖f j x‖ - ‖g j x‖)]
  have hl := (hf0.add hg0).const_mul 2
  simp only [add_zero, mul_zero] at hl
  exact squeeze_zero (fun j => integral_nonneg (fun x => sq_nonneg _)) bound hl
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
variable {E : Type*} [Qa E] [Qb ℝ E] [Qp E]
omit [Qp E] in
theorem uob
    {X : Type*} {S : Set X} {f : ℕ → X → E} {u : X → E}
    (hlim : TendstoUniformlyOn f u atTop S) (b : X → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x ∈ S, ‖b x‖ ≤ C) :
    TendstoUniformlyOn (fun j x => b x • f j x) (fun x => b x • u x) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  have hCp : 0 < C + 1 := by linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim
    (epsilon / (C + 1)) (div_pos hepsilon hCp)] with j hj
  intro x hx
  rw [dist_eq_norm, ← smul_sub, norm_smul]
  have hn := hj x hx
  rw [dist_eq_norm] at hn
  calc
    _ ≤ (C + 1) * ‖u x - f j x‖ :=
      mul_le_mul_of_nonneg_right ((hb x hx).trans (by linarith)) (norm_nonneg _)
    _ < (C + 1) * (epsilon / (C + 1)) := mul_lt_mul_of_pos_left hn hCp
    _ = epsilon := mul_div_cancel₀ _ hCp.ne'
omit [Qp E] in
theorem k8R
    {f : ℕ → ℝ → E} {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ j, Qh (f j) (Icc a b))
    (hlim : TendstoUniformlyOn f u atTop (Icc a b))
    (w : ℝ → ℝ) (hw : Qh w (Icc a b)) :
    Tendsto (fun j => ∫ x in Icc a b, w x • f j x) atTop
      (𝓝 (∫ x in Icc a b, w x • u x)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have huni := uob hlim w
    (le_max_left 0 C) (fun x hx => (hC x hx).trans (le_max_right 0 C))
  have hconv := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := volume) (a := a) (b := b)
    (Eventually.of_forall (fun j => by simpa only [uIcc_of_le hab] using hw.smul (hf j)))
    (by simpa +instances only [uIcc_of_le hab, Pi.smul_apply] using! huni)
  simpa +instances only [intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, Pi.smul_apply] using! hconv
end PoincareMT
end
section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace PoincareMT
theorem uOC
    {ι : Type*} (T : Set ι) (center radius : ι → ℝ)
    (ν : Measure ℝ) {A τ R : ℝ} (hτ : 3 < τ)
    (aao : ∀ i ∈ T, 0 < radius i ∧ radius i ≤ R)
    (hfocus : ∀ i ∈ T,
      volume (closedBall (center i) (radius i)) ≤
        ENNReal.ofReal A * ν (closedBall (center i) (radius i))) :
    ∃ B : Set ℝ, Qv B ∧
      (∀ i ∈ T, closedBall (center i) (radius i) ⊆ B) ∧
      volume B ≤ ENNReal.ofReal (τ * A) * ν univ := by
  obtain ⟨S, hST, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      T center radius R (fun i hi => (aao i hi).2) τ hτ
  have hcount : S.Countable := hdisj.countable_of_nonempty_interior (by
    intro i hi
    exact ⟨center i, ball_subset_interior_closedBall
      (mem_ball_self (aao i (hST hi)).1)⟩)
  let := hcount.toEncodable
  let B : Set ℝ := ⋃ i : S, closedBall (center i) (τ * radius i)
  have hB : Qv B := MeasurableSet.iUnion (fun _ => measurableSet_closedBall)
  have bOD : 0 ≤ τ := by linarith
  refine ⟨B, hB, ?_, ?_⟩
  · intro i hi x hx
    obtain ⟨j, hj, hsub⟩ := hcover i hi
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hsub hx⟩
  · calc
      volume B ≤ ∑' i : S, volume (closedBall (center i) (τ * radius i)) :=
        measure_iUnion_le _
      _ = ∑' i : S, ENNReal.ofReal τ *
          volume (closedBall (center i) (radius i)) := by
        congr 1
        ext i
        rw [Real.volume_closedBall, Real.volume_closedBall, ← ENNReal.ofReal_mul bOD]
        congr 1
        ring
      _ ≤ ∑' i : S, ENNReal.ofReal τ *
          (ENNReal.ofReal A * ν (closedBall (center i) (radius i))) := by
        exact ENNReal.tsum_le_tsum (fun i =>
          mul_le_mul_right (hfocus i (hST i.2)) _)
      _ = ENNReal.ofReal (τ * A) *
          ∑' i : S, ν (closedBall (center i) (radius i)) := by
        rw [ENNReal.ofReal_mul bOD, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_left, mul_assoc]
      _ ≤ ENNReal.ofReal (τ * A) * ν univ := by
        gcongr
        apply tsum_measure_le_measure_univ (fun _ => measurableSet_closedBall.nullMeasurableSet)
        intro i j hij
        exact (hdisj i.2 j.2 (fun h => hij (Subtype.ext h))).aedisjoint
theorem uNk
    (T : Set (ℝ × ℝ)) (ν : Measure ℝ) {A τ P : ℝ}
    (hτ : 3 < τ)
    (hT : ∀ p ∈ T, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ P)
    (hfocus : ∀ p ∈ T,
      ENNReal.ofReal (p.2 - p.1) ≤ ENNReal.ofReal A * ν (Icc p.1 p.2)) :
    ∃ B : Set ℝ, Qv B ∧
      (∀ p ∈ T, Icc p.1 p.2 ⊆ B) ∧
      volume B ≤ ENNReal.ofReal (τ * A) * ν univ := by
  have hball (p : ℝ × ℝ) :
      closedBall ((p.1 + p.2) / 2) ((p.2 - p.1) / 2) = Icc p.1 p.2 := by
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> ring
  obtain ⟨B, hB, hcover, hbound⟩ := uOC
    T (fun p => (p.1 + p.2) / 2) (fun p => (p.2 - p.1) / 2) ν hτ
    (R := P) (by
      intro p hp
      obtain ⟨ha, hab, hb⟩ := hT p hp
      constructor <;> linarith)
    (by intro p hp; simpa only [hball, Real.volume_Icc] using hfocus p hp)
  exact ⟨B, hB, fun p hp => by simpa only [hball] using hcover p hp, hbound⟩
end PoincareMT
end
end
section
open Set Metric
open scoped Topology
universe u v
namespace PoincareMT
theorem uBN
    {X : Type u} {Y : Type v} [Qg X] [CompactSpace X]
    [Ja Y] [CompactSpace Y]
    (V : X × Y → Set (X × Y))
    (hV : ∀ w, IsOpen (V w)) (hself : ∀ w, w ∈ V w) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ w : X × Y,
      ∃ q : X × Y, ∀ y : Y, dist y w.2 < delta → (w.1, y) ∈ V q := by
  classical
  have afm (w : X × Y) :
      ∃ U : Set X, IsOpen U ∧ w.1 ∈ U ∧
        ∃ r : ℝ, 0 < r ∧ U ×ˢ ball w.2 (2 * r) ⊆ V w := by
    obtain ⟨U, W, hU, hwU, hW, hwW, hprod⟩ :=
      mem_nhds_prod_iff'.mp ((hV w).mem_nhds (hself w))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hwW)
    refine ⟨U, hU, hwU, r / 2, half_pos hr, ?_⟩
    have heq : 2 * (r / 2) = r := by ring
    rw [heq]
    exact (Set.prod_mono Subset.rfl hball).trans hprod
  choose U hU hmem r hr afm using afm
  let W : X × Y → Set (X × Y) := fun w => U w ×ˢ ball w.2 (r w)
  have hW (w : X × Y) : IsOpen (W w) := (hU w).prod isOpen_ball
  have fKW (w : X × Y) : w ∈ W w := ⟨hmem w, mem_ball_self (hr w)⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun w _ => mem_iUnion.mpr ⟨w, fKW w⟩)
  have hmin : ∀ S : Finset (X × Y),
      ∃ delta : ℝ, 0 < delta ∧ ∀ w ∈ S, delta ≤ r w := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert w T hw ih =>
      obtain ⟨delta, hdelta, hle⟩ := ih
      refine ⟨min delta (r w), lt_min hdelta (hr w), ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle v hv)
  obtain ⟨delta, hdelta, hle⟩ := hmin S
  refine ⟨delta, hdelta, ?_⟩
  intro w
  obtain ⟨q, hqS, hwq⟩ := mem_iUnion₂.mp (hS (mem_univ w))
  refine ⟨q, ?_⟩
  intro y hy
  apply afm q
  refine ⟨hwq.1, ?_⟩
  have hdist := dist_triangle y w.2 q.2
  have iJ : dist w.2 q.2 < r q := hwq.2
  change dist y q.2 < 2 * r q
  linarith only [hdist, hy, iJ, hle q hqS]
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology intervalIntegral
namespace PoincareMT.M65
theorem t7J {v : ℝ → ℝ} {P : ℝ}
    (hv : Qj ℝ ∞ v) (hv0 : ∀ x, 0 < v x)
    (hP : 0 < P) (p8 : Function.Periodic v P) :
    ∃ phi : ℝ ≃o ℝ, phi 0 = 0 ∧
      (∀ x, phi (x + P) = phi x + P) ∧
      Qj ℝ ∞ (phi : ℝ → ℝ) ∧
      (∀ x, Qd (phi : ℝ → ℝ)
        ((∫ y in (0 : ℝ)..P, v y) / (P * v (phi x))) x) ∧
      (∀ x, 0 < deriv (phi : ℝ → ℝ) x) ∧
      ∀ x, deriv (phi : ℝ → ℝ) x * v (phi x) = (∫ y in (0 : ℝ)..P, v y) / P := by
  let L := ∫ y in (0 : ℝ)..P, v y
  have hL : 0 < L := intervalIntegral.intervalIntegral_pos_of_pos
    (hv.continuous.intervalIntegrable _ _) hv0 hP
  let tau : ℝ → ℝ := fun x => P / L * ∫ y in (0 : ℝ)..x, v y
  have gtF (x : ℝ) : Qd tau (P / L * v x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hv.continuous.intervalIntegrable 0 x)
      hv.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hv.continuous.continuousAt).const_mul (P / L)
  have k5R (x : ℝ) : 0 < P / L * v x := mul_pos (div_pos hP hL) (hv0 x)
  have t7K : Qe tau := continuous_iff_continuousAt.mpr
    (fun x => (gtF x).continuousAt)
  have t7L : Qj ℝ ∞ tau := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (gtF x).differentiableAt, ?_⟩
    rw [show deriv tau = (fun x => P / L * v x) from funext (fun x => (gtF x).deriv)]
    exact contDiff_const.mul hv
  have t7M : Qy tau := strictMono_of_hasDerivAt_pos gtF k5R
  have t7N : Function.Surjective tau :=
    t7K.surjective
      ((p8.tendsto_atTop_intervalIntegral_of_pos hL hP).const_mul_atTop (div_pos hP hL))
      ((p8.tendsto_atBot_intervalIntegral_of_pos hL hP).const_mul_atBot (div_pos hP hL))
  let S : ℝ ≃o ℝ := t7M.orderIsoOfSurjective tau t7N
  let phi : ℝ ≃o ℝ := S.symm
  have jt1 (x : ℝ) : tau (phi x) = x := S.apply_symm_apply x
  have t7O : tau 0 = 0 := by simp [tau]
  have t7P (x : ℝ) : tau (x + P) = tau x + P := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hv.continuous.intervalIntegrable 0 x) (hv.continuous.intervalIntegrable x (x + P))
    have hshift := p8.intervalIntegral_add_eq x 0
    rw [zero_add] at hshift
    dsimp only [tau]
    rw [← hadd, hshift, mul_add]
    change P / L * (∫ y in (0 : ℝ)..x, v y) + P / L * L = _
    field_simp [hL.ne']
  have t7Q : phi 0 = 0 := by
    apply S.injective
    change tau (phi 0) = tau 0
    rw [jt1, t7O]
  have t7R (x : ℝ) : phi (x + P) = phi x + P := by
    apply S.injective
    change tau (phi (x + P)) = tau (phi x + P)
    rw [jt1, t7P, jt1]
  have k5S : Qj ℝ ∞ (phi : ℝ → ℝ) :=
    S.toHomeomorph.contDiff_symm_deriv (fun x => (k5R x).ne') gtF t7L
  have h6n (x : ℝ) : Qd (phi : ℝ → ℝ) (L / (P * v (phi x))) x := by
    have yQ := (gtF (phi x)).of_local_left_inverse
      phi.continuous.continuousAt (k5R (phi x)).ne'
      (Eventually.of_forall jt1)
    apply yQ.congr_deriv
    field_simp
  refine ⟨phi, t7Q, t7R, k5S, h6n, ?_, ?_⟩
  · intro x
    rw [(h6n x).deriv]
    exact div_pos hL (mul_pos hP (hv0 (phi x)))
  · intro x
    rw [(h6n x).deriv]
    change L / (P * v (phi x)) * v (phi x) = L / P
    field_simp [(hv0 (phi x)).ne']
end PoincareMT.M65
end
section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT.M65
theorem t7S {f v : ℝ → ℝ} {a b K : ℝ}
    (hf : Differentiable ℝ f) (hv : Qe v) (hK : 0 ≤ K)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hv0 : ∀ x ∈ Icc a b, 0 ≤ v x)
    (hderiv : ∀ x ∈ Icc a b, |deriv f x| ≤ K * v x)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x ^ 2 - f y ^ 2| ≤ 2 * K * ∫ z in a..b, f z * v z := by
  have hnonneg : ∀ z ∈ Icc a b, 0 ≤ 2 * K * (f z * v z) := by
    intro z hz
    exact mul_nonneg (by positivity) (mul_nonneg (hf0 z hz) (hv0 z hz))
  have hcont : Qe (fun z => 2 * K * (f z * v z)) :=
    continuous_const.mul (hf.continuous.mul hv)
  have hbound : ∀ z ∈ Icc a b, ‖deriv (fun r => f r ^ 2) z‖ ≤
      2 * K * (f z * v z) := by
    intro z hz
    have hfz := hf0 z hz
    have heq : deriv (fun r => f r ^ 2) z = 2 * f z * deriv f z := by
      simpa using ((hf z).hasDerivAt.fun_pow 2).deriv
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * f z)]
    calc
      2 * f z * |deriv f z| ≤ 2 * f z * (K * v z) :=
        mul_le_mul_of_nonneg_left (hderiv z hz) (by positivity)
      _ = 2 * K * (f z * v z) := by ring
  have aj4 : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → p ≤ q →
      |f q ^ 2 - f p ^ 2| ≤ 2 * K * ∫ z in a..b, f z * v z := by
    intro p q hp hq hpq
    have hsub : Icc p q ⊆ Icc a b := Icc_subset_Icc hp.1 hq.2
    have fO := norm_sub_le_integral_of_norm_deriv_le_of_le hpq
      (hf.continuous.fun_pow 2).continuousOn (hf.fun_pow 2).differentiableOn
      (Filter.Eventually.of_forall (fun z hz => hbound z (hsub (Ioo_subset_Icc_self hz))))
      (hcont.intervalIntegrable p q)
    have kJ := intervalIntegral.integral_mono_interval (μ := volume) hp.1 hpq hq.2
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall (fun z hz => hnonneg z (Ioc_subset_Icc_self hz))))
      (hcont.intervalIntegrable a b)
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_const_mul] using
      fO.trans kJ
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm]
    exact aj4 hx hy hxy
  · exact aj4 hy hx hyx
theorem t7T {f v : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hf : Differentiable ℝ f) (hv : Qe v) (hK : 0 ≤ K)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hv0 : ∀ x ∈ Icc a b, 0 ≤ v x)
    (hderiv : ∀ x ∈ Icc a b, |deriv f x| ≤ K * v x)
    (hL : 0 < ∫ z in a..b, v z) {x : ℝ} (hx : x ∈ Icc a b) :
    f x ^ 2 ≤ ((∫ z in a..b, f z * v z) / (∫ z in a..b, v z)) ^ 2 +
      2 * K * ∫ z in a..b, f z * v z := by
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    hf.continuous.continuousOn
  have k5T := intervalIntegral.integral_mono_on (μ := volume) hab
    (((continuous_const : Qe (fun _ : ℝ => f y)).mul hv).intervalIntegrable a b)
    ((hf.continuous.mul hv).intervalIntegrable a b)
    (fun z hz => mul_le_mul_of_nonneg_right (hmin hz) (hv0 z hz))
  change (∫ u in a..b, f y * v u) ≤ ∫ u in a..b, f u * v u at k5T
  rw [intervalIntegral.integral_const_mul] at k5T
  have havg : f y ≤ (∫ z in a..b, f z * v z) / (∫ z in a..b, v z) :=
    (le_div_iff₀ hL).mpr k5T
  have aek := pow_le_pow_left₀ (hf0 y hy) havg 2
  have aE5 := t7S hf hv hK hf0 hv0 hderiv hx hy
  linarith [le_abs_self (f x ^ 2 - f y ^ 2)]
end PoincareMT.M65
end
section
namespace PoincareMT.M65
theorem tWq {a b K : ℝ} (hab : a < b)
    (f : Set.Icc a b → ℝ) (hf : Qe f)
    (hbound : ∀ (s t : ℝ) (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b), s ≤ t →
      |f ⟨t, Set.Ioo_subset_Icc_self ht⟩ - f ⟨s, Set.Ioo_subset_Icc_self hs⟩| ≤ K * (t - s))
    (s t : Set.Icc a b) : |f t - f s| ≤ K * |(t : ℝ) - s| := by
  let f' : ℝ → ℝ := fun r => f (Set.projIcc a b hab.le r)
  have hf' : Qe f' := hf.comp continuous_projIcc
  have hlocal : ∀ p ∈ (Set.Ioo a b).prod (Set.Ioo a b),
      |f' p.2 - f' p.1| ≤ K * |p.2 - p.1| := by
    intro p hp
    dsimp only [f']
    rw [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hp.2),
      Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hp.1)]
    rcases le_total p.1 p.2 with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hbound p.1 p.2 hp.1 hp.2 h
    · rw [abs_sub_comm (f _), abs_sub_comm p.2,
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact hbound p.2 p.1 hp.2 hp.1 h
  have hclosed := le_on_closure hlocal
    (((hf'.comp continuous_snd).sub (hf'.comp continuous_fst)).abs.continuousOn)
    ((continuous_const.mul ((continuous_snd.sub continuous_fst).abs)).continuousOn)
  have hp : ((s : ℝ), (t : ℝ)) ∈ closure ((Set.Ioo a b).prod (Set.Ioo a b)) := by
    have hs : (s : ℝ) ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]; exact s.2
    have ht : (t : ℝ) ∈ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]; exact t.2
    exact (closure_prod_eq (s := Set.Ioo a b) (t := Set.Ioo a b)).symm ▸ ⟨hs, ht⟩
  simpa only [f', Set.projIcc_val] using hclosed hp
end PoincareMT.M65
end
section
open MeasureTheory Set
open scoped intervalIntegral
namespace PoincareMT.M65
theorem oq4 {energy : ℝ → ℝ} {a b C B : ℝ}
    (hab : a ≤ b) (hnonneg : ∀ t, 0 ≤ energy t)
    (cN8 : Qi energy volume a b)
    (hbound : (∫ t in a..b, energy t) ≤ C) (hB : 0 < B) :
    volume.real {t | t ∈ Icc a b ∧ B < energy t} ≤ C / B := by
  have hint : Integrable energy (volume.restrict (Icc a b)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp cN8
  have oq5 := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hnonneg : 0 ≤ᵐ[volume.restrict (Icc a b)] energy)
    hint B
  rw [measureReal_restrict_apply' measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] at oq5
  have aaj : volume.real ({t | B ≤ energy t} ∩ Icc a b) ≤ C / B := by
    apply (le_div_iff₀ hB).mpr
    simpa only [mul_comm] using oq5.trans hbound
  apply le_trans (measureReal_mono ?_ ?_) aaj
  · intro t ht
    exact ⟨ht.2.le, ht.1⟩
  · apply ne_top_of_le_ne_top _ (measure_mono inter_subset_right)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
end PoincareMT.M65
end
section
namespace Real
theorem tWo {x L : ℝ} (hx : 0 ≤ x) (hL : x ≤ L) :
    exp x - 1 ≤ x * exp L := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_nonneg x)
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  have hmono := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hL) hx
  nlinarith
end Real
end
section
namespace PoincareMT.M65
theorem t56 {a T epsilon : ℝ} (haT : a < T) (hepsilon : 0 < epsilon) :
    ∃ n : ℕ, ∃ step : ℝ, 0 < step ∧ step < epsilon ∧ a + ((n : ℝ) + 2) * step = T := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - a) / epsilon)
  have hden : 0 < (n : ℝ) + 2 := by positivity
  let step := (T - a) / ((n : ℝ) + 2)
  refine ⟨n, step, div_pos (sub_pos.mpr haT) hden, ?_, ?_⟩
  · apply (div_lt_iff₀ hden).mpr
    have h := (div_lt_iff₀ hepsilon).mp hn
    nlinarith
  · dsimp [step]
    field_simp
    ring
end PoincareMT.M65
end
section
namespace ContinuousLinearMap
theorem tWe {E : Type*}
    [Qg E] [AddCommGroup E] [Module ℝ E]
    (g h : E →L[ℝ] E →L[ℝ] ℝ)
    (t57 : ∀ u v, g u v = g v u) (hsymm : ∀ u v, h u v = h v u)
    (gpos : ∀ u, u ≠ 0 → 0 < g u u) (hnonneg : ∀ u, 0 ≤ h u u)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ u, h u u ≤ C * g u u) (u v : E) :
    h u u * h v v - (h u v) ^ 2 ≤ C ^ 2 * (g u u * g v v - (g u v) ^ 2) := by
  by_cases hu : u = 0
  · simp [hu]
  have hgu := gpos u hu
  let k := g u v / g u u
  let w := v - k • u
  have shear (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) :
      B u u * B v v - (B u v) ^ 2 = B u u * B w w - (B u w) ^ 2 := by
    simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hsymm v u]
    ring
  have horth : g u w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul, k]
    rw [div_mul_cancel₀ _ hgu.ne', sub_self]
  have acN : g u u * g w w = g u u * g v v - (g u v) ^ 2 := by
    simpa only [horth, zero_pow two_ne_zero, sub_zero] using (shear g t57).symm
  calc
    _ = h u u * h w w - (h u w) ^ 2 := shear h hsymm
    _ ≤ h u u * h w w := sub_le_self _ (sq_nonneg _)
    _ ≤ (C * g u u) * (C * g w w) :=
      mul_le_mul (hbound u) (hbound w) (hnonneg w) (mul_nonneg hC hgu.le)
    _ = C ^ 2 * (g u u * g w w) := by ring
    _ = _ := by rw [acN]
end ContinuousLinearMap
end
section
open Set
namespace Metric
theorem t1m
    {X I : Type*} [Ja X] (u : I → X)
    (akM : ∀ eps : ℝ, 0 < eps → ∃ v : I → X,
      TotallyBounded (range v) ∧ ∀ i, dist (u i) (v i) < eps) :
    TotallyBounded (range u) := by
  apply totallyBounded_iff.mpr
  intro eps oQ
  obtain ⟨v, hv, zL⟩ := akM (eps / 2) (half_pos oQ)
  obtain ⟨C, emO, hC⟩ := totallyBounded_iff.mp hv (eps / 2) (half_pos oQ)
  refine ⟨C, emO, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := mem_iUnion.mp (hC (mem_range_self i))
  obtain ⟨hcC, hci⟩ := mem_iUnion.mp hc
  apply mem_iUnion.mpr
  refine ⟨c, mem_iUnion.mpr ⟨hcC, ?_⟩⟩
  rw [mem_ball] at hci ⊢
  calc
    dist (u i) c ≤ dist (u i) (v i) + dist (v i) c := dist_triangle _ _ _
    _ < eps / 2 + eps / 2 := add_lt_add (zL i) hci
    _ = eps := add_halves eps
end Metric
end
section
open Set Metric
open scoped Topology ContDiff
namespace Complex
def c9Q (b c : ℝ) (z : ℂ) : ℂ :=
  (z + 1) - c * (1 - z) + I * b * (1 - z)
def dmj (b c : ℝ) (z : ℂ) : ℂ :=
  (z + 1) + c * (1 - z) + I * b * (1 - z)
noncomputable def csD (b c : ℝ) (z : ℂ) : ℂ :=
  c9Q b c z / dmj b c z
theorem k5x (b c : ℝ) (z : ℂ) :
    normSq (dmj b c z) - normSq (c9Q b c z) =
      4 * c * (1 - normSq z) := by
  simp only [dmj, c9Q, normSq_apply,
    add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im,
    one_re, one_im, I_re, I_im]
  ring
theorem gtB (b : ℝ) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : dmj b c z ≠ 0 := by
  intro hzero
  have bZG : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact (sq_le_one_iff_abs_le_one _).mpr (by simpa only [abs_norm] using hz)
  have hdiff := k5x b c z
  rw [hzero, normSq_zero] at hdiff
  have hn : c9Q b c z = 0 := normSq_eq_zero.mp (by
    nlinarith [normSq_nonneg (c9Q b c z)])
  have hsub : (2 : ℂ) * c * (1 - z) = 0 := by
    calc
      _ = dmj b c z - c9Q b c z := by
        dsimp only [dmj, c9Q]
        ring
      _ = 0 := by rw [hzero, hn, sub_self]
  have hz1 : z = 1 := by
    have hcz : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (mul_ne_zero (by norm_num) hcz))).symm
  simp only [dmj, hz1, sub_self, mul_zero, add_zero,
    one_add_one_eq_two, OfNat.ofNat_ne_zero] at hzero
theorem k5y (b : ℝ) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖csD b c z‖ ≤ 1 := by
  have hD := gtB b hc hz
  have bZG : ‖z‖ ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (by simpa only [abs_norm] using hz)
  have hdiff := k5x b c z
  simp only [normSq_eq_norm_sq] at hdiff
  have hnorm : ‖c9Q b c z‖ ≤ ‖dmj b c z‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith)
  rw [csD, norm_div]
  exact (div_le_one (norm_pos_iff.mpr hD)).mpr hnorm
theorem oq6 (b : ℝ) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖csD b c z‖ = 1 := by
  have hD := gtB b hc hz.le
  have hdiff := k5x b c z
  simp only [normSq_eq_norm_sq, hz, one_pow, sub_self, mul_zero] at hdiff
  have heq : ‖c9Q b c z‖ = ‖dmj b c z‖ := by
    nlinarith [norm_nonneg (c9Q b c z),
      norm_pos_iff.mpr hD]
  rw [csD, norm_div, heq, div_self (norm_ne_zero_iff.mpr hD)]
theorem oq7 (b : ℝ) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    csD (-b / c) (1 / c) (csD b c z) = z := by
  have hD := gtB b hc hz
  have hD' := gtB (-b / c) (one_div_pos.mpr hc)
    (k5y b hc hz)
  apply (div_eq_iff hD').mpr
  let N := c9Q b c z
  let D := dmj b c z
  change (N / D + 1) - (↑(1 / c) : ℂ) * (1 - N / D) +
      I * (↑(-b / c) : ℂ) * (1 - N / D) =
    z * ((N / D + 1) + (↑(1 / c) : ℂ) * (1 - N / D) +
      I * (↑(-b / c) : ℂ) * (1 - N / D))
  push_cast
  field_simp [show D ≠ 0 from hD, ofReal_ne_zero.mpr hc.ne']
  dsimp only [N, D, c9Q, dmj]
  ring
theorem oq8 (b : ℝ) {c : ℝ} (hc : 0 < c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Qm ℂ ∞ (csD b c) z := by
  have hD := gtB b hc hz
  unfold csD c9Q dmj
  fun_prop (disch := exact hD)
end Complex
end
section
noncomputable section
open MeasureTheory FourierTransform Filter Set Metric
open scoped Topology ComplexConjugate RealInnerProductSpace SchwartzMap
namespace Complex
private theorem jtY (f : 𝓢(ℂ, ℂ)) :
    Integrable (fun z => f z / z) := by
  have hm : AEStronglyMeasurable (fun z => f z / z) volume :=
    (f.continuous.measurable.div measurable_id).aestronglyMeasurable
  have hi : IntegrableOn (fun z => f z / z) (ball 0 1) := by
    apply integrableOn_ball_of_norm_le_rpow (C := SchwartzMap.seminorm ℝ 0 0 f)
      (α := 1) (by simp [finrank_real_complex]) (by simp [finrank_real_complex])
    · filter_upwards with z
      rw [norm_div, Real.rpow_neg_one, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (f.norm_le_seminorm ℝ z) (inv_nonneg.mpr (norm_nonneg _))
    · exact hm
  have ho : IntegrableOn (fun z => f z / z) (ball (0 : ℂ) 1)ᶜ := by
    apply f.integrable.norm.integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have hz' : 1 ≤ ‖z‖ := by simpa using hz
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hz'
  have hu := integrableOn_union.mpr ⟨hi, ho⟩
  simpa using hu
private theorem jtZ (f : 𝓢(ℂ, ℂ)) (n : ℕ) :
    Integrable (fun z => ‖z‖ ^ n * ‖f z / z‖) := by
  cases n with
  | zero => simpa using (jtY f).norm
  | succ n =>
    apply (f.integrable_pow_mul volume n).congr
    filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
    rw [norm_div, pow_succ]
    field_simp [norm_ne_zero_iff.mpr hz]
def bLw (h : 𝓢(ℂ, ℂ)) (z : ℂ) : ℂ :=
  (Real.pi * I)⁻¹ * 𝓕⁻ (fun ξ => (𝓕 h : 𝓢(ℂ, ℂ)) ξ / ξ) z
theorem ong (h : 𝓢(ℂ, ℂ)) :
    Qj ℝ (⊤ : ℕ∞) (bLw h) := by
  have hf : Qj ℝ (⊤ : ℕ∞) (𝓕 (fun ξ => (𝓕 h : 𝓢(ℂ, ℂ)) ξ / ξ)) :=
    Real.contDiff_fourier fun n _ => jtZ (𝓕 h) n
  change Qj ℝ (⊤ : ℕ∞) (fun z => (Real.pi * I)⁻¹ *
    𝓕⁻ (fun ξ => (𝓕 h : 𝓢(ℂ, ℂ)) ξ / ξ) z)
  simpa only [Real.fourierInv_eq_fourier_neg, Function.comp_def] using
    contDiff_const.mul (hf.comp contDiff_neg)
theorem onh (h : 𝓢(ℂ, ℂ)) :
    Tendsto (bLw h) (cocompact ℂ) (𝓝 0) := by
  have hf : Tendsto (𝓕 (fun ξ => (𝓕 h : 𝓢(ℂ, ℂ)) ξ / ξ))
      (cocompact ℂ) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  have hn : Tendsto (fun z : ℂ => -z) (cocompact ℂ) (cocompact ℂ) :=
    le_of_eq (Homeomorph.neg ℂ).map_cocompact
  change Tendsto (fun z => (Real.pi * I)⁻¹ *
    𝓕⁻ (fun ξ => (𝓕 h : 𝓢(ℂ, ℂ)) ξ / ξ) z) _ _
  simpa only [Real.fourierInv_eq_fourier_neg, Function.comp_def, mul_zero] using
    (hf.comp hn).const_mul ((Real.pi * I)⁻¹)
private def eqK (s : ℂ) : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.apply ℝ ℂ 1 +
    s • ContinuousLinearMap.apply ℝ ℂ I)
private theorem jt0 (s : ℂ) (D : ℂ →L[ℝ] ℂ) :
    eqK s D = (D 1 + s * D I) / 2 := by
  simp only [eqK, smul_apply, add_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring
private theorem k5Q (s a : ℂ) (D : ℂ →L[ℝ] ℂ) :
    eqK s (a • D) = a * eqK s D := by
  simp only [jt0, smul_apply, smul_eq_mul]
  ring
private theorem orL (s z : ℂ)
    {g : ℂ → ℂ →L[ℝ] ℂ} (hg : Integrable g) :
    eqK s (𝓕⁻ g z) = 𝓕⁻ (fun ξ => eqK s (g ξ)) z := by
  have hgi : Integrable (fun ξ => Real.fourierChar (inner ℝ ξ z) • g ξ) := by
    apply hg.norm.mono'
      ((Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable.fun_smul
          hg.aestronglyMeasurable)
    exact Eventually.of_forall fun ξ => (Circle.norm_smul _ (g ξ)).le
  rw [Real.fourierInv_eq, Real.fourierInv_eq,
    ← (eqK s).integral_comp_comm hgi]
  apply integral_congr_ae
  filter_upwards with ξ
  simpa only [Circle.smul_def, smul_eq_mul] using
    k5Q s (Real.fourierChar (inner ℝ ξ z) : ℂ) (g ξ)
private theorem orN
    {f : ℂ → ℂ} (hf : Integrable f)
    (hf' : Integrable (fun ξ => ‖ξ‖ * ‖f ξ‖)) :
    Integrable (VectorFourier.fourierSMulRight
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) f) := by
  apply (hf'.const_mul (2 * Real.pi * ‖-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)‖)).mono'
    hf.aestronglyMeasurable.fourierSMulRight
  filter_upwards with ξ
  simpa only [_root_.norm_neg, mul_assoc] using
    VectorFourier.norm_fourierSMulRight_le
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) f ξ
private theorem orO (h : 𝓢(ℂ, ℂ)) (z : ℂ) :
    fderiv ℝ (bLw h) z = (Real.pi * I)⁻¹ •
      𝓕⁻ (VectorFourier.fourierSMulRight
        (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ))
        (fun ξ => (𝓕 h : 𝓢(ℂ, ℂ)) ξ / ξ)) z := by
  have hf := jtY (𝓕 h)
  have hf' : Integrable (fun ξ => ‖ξ‖ * ‖(𝓕 h : 𝓢(ℂ, ℂ)) ξ / ξ‖) := by
    simpa using jtZ (𝓕 h) 1
  exact ((VectorFourier.hasFDerivAt_fourierIntegral
    (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) hf hf' z).const_smul
    ((Real.pi * I)⁻¹)).fderiv
private theorem orP (s ξ : ℂ) (f : ℂ → ℂ) :
    eqK s (VectorFourier.fourierSMulRight
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)) f ξ) =
      (Real.pi * I) * (ξ.re + s * ξ.im) * f ξ := by
  have hx : (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ξ 1 = ξ.re := by
    change (1 * conj ξ).re = ξ.re
    simp
  have hy : (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) ξ I = ξ.im := by
    change (I * conj ξ).re = ξ.im
    simp
  simp only [jt0, VectorFourier.fourierSMulRight_apply,
    neg_apply, smul_eq_mul, real_smul, hx, hy]
  push_cast
  ring
private theorem orQ (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    𝓕⁻ (fun ξ => a * f ξ) z = a * 𝓕⁻ f z := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext ξ
  ring
theorem k3b (h : 𝓢(ℂ, ℂ)) (z : ℂ) :
    (fderiv ℝ (bLw h) z 1 +
      I * fderiv ℝ (bLw h) z I) / 2 = h z := by
  rw [← jt0, orO, k5Q]
  have hf' : Integrable (fun ξ => ‖ξ‖ * ‖(𝓕 h : 𝓢(ℂ, ℂ)) ξ / ξ‖) := by
    simpa using jtZ (𝓕 h) 1
  rw [orL I z
    (orN (jtY (𝓕 h)) hf')]
  have hfreq : (fun ξ => eqK I (VectorFourier.fourierSMulRight
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ))
      (fun η => (𝓕 h : 𝓢(ℂ, ℂ)) η / η) ξ)) =ᵐ[volume]
      fun ξ => (Real.pi * I) * (𝓕 h : 𝓢(ℂ, ℂ)) ξ := by
    filter_upwards [volume.ae_ne (0 : ℂ)] with ξ hξ
    rw [orP, mul_comm I, re_add_im]
    field_simp
  rw [Real.fourierInv_congr_ae hfreq z, orQ]
  have hinv : 𝓕⁻ (fun ξ => (𝓕 h : 𝓢(ℂ, ℂ)) ξ) z = h z := by
    exact congrFun (h.continuous.fourierInv_fourier_eq h.integrable (𝓕 h).integrable) z
  rw [hinv, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
theorem orz (h : 𝓢(ℂ, ℂ)) (z : ℂ) :
    (fderiv ℝ (bLw h) z 1 -
      I * fderiv ℝ (bLw h) z I) / 2 =
        𝓕⁻ (fun ξ => (conj ξ / ξ) * (𝓕 h : 𝓢(ℂ, ℂ)) ξ) z := by
  rw [sub_eq_add_neg, ← neg_mul, ← jt0]
  rw [orO, k5Q]
  have hf' : Integrable (fun ξ => ‖ξ‖ * ‖(𝓕 h : 𝓢(ℂ, ℂ)) ξ / ξ‖) := by
    simpa using jtZ (𝓕 h) 1
  rw [orL (-I) z
    (orN (jtY (𝓕 h)) hf')]
  have hfreq : (fun ξ => eqK (-I) (VectorFourier.fourierSMulRight
      (-(innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ))
      (fun η => (𝓕 h : 𝓢(ℂ, ℂ)) η / η) ξ)) =
      fun ξ => (Real.pi * I) * ((conj ξ / ξ) * (𝓕 h : 𝓢(ℂ, ℂ)) ξ) := by
    funext ξ
    rw [orP, RCLike.conj_eq_re_sub_im]
    change _ = (Real.pi * I) * (((ξ.re : ℂ) - ξ.im * I) / ξ * (𝓕 h : 𝓢(ℂ, ℂ)) ξ)
    ring
  rw [hfreq, orQ, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
end Complex
end
end
section
open Filter Set Metric
open scoped Topology
namespace InnerProductSpace
theorem t1D
    {E : Type*} [Qa E] [Qk ℝ E]
    [Qp E] [TopologicalSpace.SeparableSpace E]
    (u : ℕ → E) {C : ℝ} (hbound : ∀ n, ‖u n‖ ≤ C) :
    ∃ (u0 : E) (phi : ℕ → ℕ), Qy phi ∧ ‖u0‖ ≤ C ∧
      ∀ v : E, Tendsto (fun n => ⟪u (phi n), v⟫_ℝ) atTop (𝓝 ⟪u0, v⟫_ℝ) := by
  let ell : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (toDual ℝ E (u n))
  have hmem (n : ℕ) :
      ell n ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) C := by
    simpa only [mem_preimage, mem_closedBall, dist_zero_right, ell,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hbound n
  obtain ⟨a0C, ceA, phi, jw, hconv⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ E (0 : StrongDual ℝ E) C hmem
  let u0 : E := (toDual ℝ E).symm (WeakDual.toStrongDual a0C)
  refine ⟨u0, phi, jw, ?_, ?_⟩
  · simpa only [mem_preimage, mem_closedBall, dist_zero_right, u0,
      LinearIsometryEquiv.norm_map] using ceA
  · intro v
    have af3 := ((WeakDual.eval_continuous v).tendsto a0C).comp hconv
    simpa only [Function.comp_def, ell, StrongDual.toWeakDual_apply,
      toDual_apply_apply, u0, toDual_symm_apply, WeakDual.toStrongDual_apply] using af3
end InnerProductSpace
end
section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology ContDiff
namespace ContDiffBump
theorem t1o
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qo E] [BorelSpace E]
    (mu : Measure E) [IsAddHaarMeasure mu] {eps : ℝ} (oQ : 0 < eps) :
    ∃ theta : ContDiffBump (0 : E), theta.rOut < 1 ∧
      ∫ x in closedBall (0 : E) 1, (1 - theta x) ^ 2 ∂mu < eps := by
  let : IsFiniteMeasure (mu.restrict (closedBall (0 : E) 1)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  let rho (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have jD (n : ℕ) : 0 < rho n ∧ rho n < 1 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    dsimp only [rho]
    constructor <;> linarith
  let theta (n : ℕ) : ContDiffBump (0 : E) :=
    { rIn := rho n
      rOut := (rho n + 1) / 2
      rIn_pos := (jD n).1
      rIn_lt_rOut := by linarith [(jD n).2] }
  have hlim : Tendsto rho atTop (𝓝 1) := by
    have h := (tendsto_add_atTop_iff_nat 2).2
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [rho, Nat.cast_add, Nat.cast_ofNat, _root_.sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hball : ∀ᵐ x ∂(mu.restrict (closedBall (0 : E) 1)),
      x ∈ ball (0 : E) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
        (addHaar_sphere_of_ne_zero mu (0 : E) one_ne_zero))] with x hx hxs
    rw [mem_closedBall] at hx
    rw [mem_sphere] at hxs
    exact hx.lt_of_ne hxs
  have hconv : ∀ᵐ x ∂(mu.restrict (closedBall (0 : E) 1)),
      Tendsto (fun n => (1 - theta n x) ^ 2) atTop (𝓝 0) := by
    filter_upwards [hball] with x hx
    have hlt : dist x 0 < 1 := hx
    have hev : ∀ᶠ n in atTop, dist x 0 < rho n :=
      hlim.eventually (lt_mem_nhds hlt)
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    have heq : theta n x = 1 :=
      (theta n).one_of_mem_closedBall hn.le
    simp only [heq, _root_.sub_self, zero_pow (by decide : 2 ≠ 0)]
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => (1 - theta n x) ^ 2) (mu.restrict (closedBall (0 : E) 1)) :=
    ((continuous_const.sub (theta n).continuous).pow 2).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂(mu.restrict (closedBall (0 : E) 1)),
      ‖(1 - theta n x) ^ 2‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    have h0 := (theta n).nonneg (x := x)
    have h1 := (theta n).le_one (x := x)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hint := tendsto_integral_of_dominated_convergence
    (fun _ : E => (1 : ℝ)) hmeas (integrable_const 1) hbound hconv
  simp only [integral_zero] at hint
  obtain ⟨n, hn⟩ := (hint.eventually (gt_mem_nhds oQ)).exists
  exact ⟨theta n, by dsimp only [theta]; linarith [(jD n).2], hn⟩
end ContDiffBump
end
section
open Filter Set
open scoped Topology ENNReal
namespace MeasureTheory.Lp
theorem t1E
    {X E : Type*} [Qo X] {mu : Measure X}
    [Qa E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : Set E} (hK : IsClosed K) {u : ℕ → Lp E p mu} {u0 : Lp E p mu}
    (hconv : Tendsto u atTop (𝓝 u0))
    (hmem : ∀ n, ∀ᵐ x ∂mu, u n x ∈ K) : ∀ᵐ x ∂mu, u0 x ∈ K := by
  obtain ⟨phi, _, jw⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  filter_upwards [countable_iInter_mem.mpr hmem, jw] with x hx jtL
  exact hK.mem_of_tendsto jtL (Eventually.of_forall fun n => mem_iInter.mp hx (phi n))
end MeasureTheory.Lp
end
section
open Filter
open scoped Topology ENNReal
namespace MeasureTheory
variable {X E F : Type*} [Qo X] {mu : Measure X}
  [Qa E] [Qk ℝ E]
  [Qa F] [Qk ℝ F]
theorem MemLp.h5M {p : ℝ≥0∞} {u : X → E}
    (hu : MemLp u p mu) {A : X → E →L[ℝ] F}
    (hA : AEStronglyMeasurable A mu) {C : ℝ}
    (hbound : ∀ᵐ x ∂mu, ‖A x‖ ≤ C) : MemLp (fun x => A x (u x)) p mu := by
  refine hu.of_le_mul (c := C)
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂ hA hu.1) ?_
  filter_upwards [hbound] with x hx
  exact (A x).le_opNorm (u x) |>.trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
noncomputable def Lp.bs1 (A : X → E →L[ℝ] F)
    (hA : AEStronglyMeasurable A mu) (C : ℝ)
    (hbound : ∀ᵐ x ∂mu, ‖A x‖ ≤ C) : Lp E 2 mu →L[ℝ] Lp F 2 mu := by
  let action (u : Lp E 2 mu) : Lp F 2 mu :=
    ((Lp.memLp u).h5M hA hbound).toLp (fun x => A x (u x))
  have hae (u : Lp E 2 mu) : action u =ᵐ[mu] fun x => A x (u x) :=
    MemLp.coeFn_toLp _
  let L : Lp E 2 mu →ₗ[ℝ] Lp F 2 mu :=
    { toFun := action
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hae (u + v), hae u, hae v, Lp.coeFn_add u v,
          Lp.coeFn_add (action u) (action v)] with x huv hu hv hsum hout
        simp only [huv, hsum, hout, Pi.add_apply, hu, hv, map_add]
      map_smul' := by
        intro r u
        apply Lp.ext
        filter_upwards [hae (r • u), hae u, Lp.coeFn_smul r u,
          Lp.coeFn_smul r (action u)] with x hru hu hsmul hout
        simp only [RingHom.id_apply, hru, hsmul, hout, Pi.smul_apply, hu, map_smul] }
  exact L.mkContinuous C fun u => Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [hae u, hbound] with x hx hAx
    change ‖action u x‖ ≤ C * ‖u x‖
    rw [hx]
    exact ((A x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right hAx (norm_nonneg _)))
theorem Lp.c9F (A : X → E →L[ℝ] F)
    (hA : AEStronglyMeasurable A mu) (C : ℝ)
    (hbound : ∀ᵐ x ∂mu, ‖A x‖ ≤ C) (u : Lp E 2 mu) :
    Lp.bs1 A hA C hbound u =ᵐ[mu] fun x => A x (u x) :=
  ((Lp.memLp u).h5M hA hbound).coeFn_toLp
theorem Lp.dzQ (u : Lp E 2 mu) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
theorem Lp.ooT
    {A : ℕ → X → E →L[ℝ] F} {A0 : X → E →L[ℝ] F}
    (hA : ∀ n, AEStronglyMeasurable (A n) mu)
    (hA0 : AEStronglyMeasurable A0 mu) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, ∀ᵐ x ∂mu, ‖A n x‖ ≤ C)
    (aYE : ∀ᵐ x ∂mu, ‖A0 x‖ ≤ C)
    (hconv : ∀ᵐ x ∂mu, Tendsto (fun n => A n x) atTop (𝓝 (A0 x)))
    (u : Lp E 2 mu) :
    Tendsto (fun n => Lp.bs1 (A n) (hA n) C (hbound n) u) atTop
      (𝓝 (Lp.bs1 A0 hA0 C aYE u)) := by
  let error (n : ℕ) (x : X) : ℝ := ‖A n x (u x) - A0 x (u x)‖ ^ 2
  have hmeas (n : ℕ) : AEStronglyMeasurable (error n) mu :=
    (((Lp.memLp u).h5M (hA n) (hbound n)).1.sub
      ((Lp.memLp u).h5M hA0 aYE).1).norm.pow 2
  have fIy : Integrable (fun x => (2 * C) ^ 2 * ‖u x‖ ^ 2) mu :=
    ((Lp.memLp u).norm.integrable_sq).const_mul _
  have t6n (n : ℕ) :
      ∀ᵐ x ∂mu, ‖error n x‖ ≤ (2 * C) ^ 2 * ‖u x‖ ^ 2 := by
    filter_upwards [hbound n, aYE] with x hx hx0
    have hnorm : ‖A n x (u x) - A0 x (u x)‖ ≤ 2 * C * ‖u x‖ := by
      calc
        _ ≤ ‖A n x (u x)‖ + ‖A0 x (u x)‖ := norm_sub_le _ _
        _ ≤ C * ‖u x‖ + C * ‖u x‖ := add_le_add
          (((A n x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
          (((A0 x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hx0 (norm_nonneg _)))
        _ = _ := by ring
    change ‖‖A n x (u x) - A0 x (u x)‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have t6o : ∀ᵐ x ∂mu, Tendsto (fun n => error n x) atTop (𝓝 0) := by
    filter_upwards [hconv] with x hx
    have bdo : Tendsto (fun n => A n x (u x)) atTop (𝓝 (A0 x (u x))) :=
      ((ContinuousLinearMap.apply ℝ F (u x)).continuous.tendsto (A0 x)).comp hx
    simpa only [error, sub_self, _root_.norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (bdo.sub                                                   (tendsto_const_nhds (x := A0 x (u x)))).norm.pow 2
  have hint := tendsto_integral_of_dominated_convergence
    (fun x => (2 * C) ^ 2 * ‖u x‖ ^ 2) hmeas fIy t6n t6o
  simp only [integral_zero] at hint
  let L (n : ℕ) := Lp.bs1 (A n) (hA n) C (hbound n) u
  let L0 := Lp.bs1 A0 hA0 C aYE u
  have heq (n : ℕ) : ‖L n - L0‖ ^ 2 = ∫ x, error n x ∂mu := by
    rw [Lp.dzQ]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (L n) L0,
      Lp.c9F (A n) (hA n) C (hbound n) u,
      Lp.c9F A0 hA0 C aYE u] with x hsub hn h0
    rw [hsub, Pi.sub_apply, hn, h0]
  have hsq : Tendsto (fun n => ‖L n - L0‖ ^ 2) atTop (𝓝 0) := by
    simpa only [heq] using hint
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt
end MeasureTheory
end
section
open MeasureTheory Measure Filter
open scoped SchwartzMap InnerProductSpace NNReal
namespace LipschitzWith
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qo E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ] {C : ℝ≥0} {f : E → ℝ}
theorem tZq (hf : LipschitzWith C f)
    (hsupport : Qq f) (aCX : MemLp f 2 μ) (v : E)
    (dPu : MemLp (fun x => fderiv ℝ f x v) 2 μ) (test : 𝓢(E, ℝ)) :
    ⟪dPu.toLp (fun x => fderiv ℝ f x v), test.toLp 2 μ⟫_ℝ =
      -(∫ x, aCX.toLp f x * fderiv ℝ test x v ∂μ) := by
  let K : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 1 test, apply_nonneg _ _⟩
  have af3 : LipschitzWith K test := by
    apply lipschitzWith_of_nnnorm_fderiv_le test.differentiable
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ test x‖ ≤ SchwartzMap.seminorm ℝ 0 1 test
    simpa only [norm_iteratedFDeriv_one] using test.norm_iteratedFDeriv_le_seminorm ℝ 1 x
  have b96 := af3.integral_lineDeriv_mul_eq (μ := μ) hf hsupport (-v)
  calc
    _ = ∫ x, fderiv ℝ f x v * test x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [dPu.coeFn_toLp, test.coeFn_toLp 2 μ] with x hx ht
      simp only [hx, ht, Real.inner_apply]
    _ = ∫ x, lineDeriv ℝ f x v * test x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.ae_differentiableAt (μ := μ)] with x hx
      rw [hx.lineDeriv_eq_fderiv]
    _ = ∫ x, lineDeriv ℝ test x (-v) * f x ∂μ := by
      simpa only [neg_neg] using b96.symm
    _ = -(∫ x, aCX.toLp f x * fderiv ℝ test x v ∂μ) := by
      simp_rw [test.differentiableAt.lineDeriv_eq_fderiv, map_neg, neg_mul, integral_neg]
      congr 1
      apply integral_congr_ae
      filter_upwards [aCX.coeFn_toLp] with x hx
      rw [hx, mul_comm]
end LipschitzWith
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric Matrix
open scoped Topology ContDiff Convolution BigOperators Matrix.Norms.Elementwise
namespace Matrix
local instance : ContinuousENorm (Matrix (Fin 2) (Fin 2) ℝ) :=
  inferInstanceAs (ContinuousENorm (Fin 2 → Fin 2 → ℝ))
private theorem t6b {α : Type*} [Qo α] {ν : Measure α}
    {F : α → Matrix (Fin 2) (Fin 2) ℝ} (hF : Integrable F ν)
    (hpos : ∀ᵐ z ∂ν, (F z).PosSemidef) : (∫ z, F z ∂ν).PosSemidef := by
  let ev (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
  have he (i j : Fin 2) : (∫ z, F z ∂ν) i j = ∫ z, F z i j ∂ν :=
    ((ev i j).integral_comp_comm hF).symm
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply IsHermitian.ext
    intro i j
    simp only [star_trivial, he]
    apply integral_congr_ae
    filter_upwards [hpos] with z hz
    exact hz.isHermitian.apply i j
  · intro v
    let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      ((dotProductBilin ℝ ℝ (star v)).comp ((mulVecBilin ℝ ℝ).flip v)).toContinuousLinearMap
    change 0 ≤ L (∫ z, F z ∂ν)
    erw [← L.integral_comp_comm hF]
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with z hz
    exact hz.dotProduct_mulVec_nonneg v
private theorem t6c (φ : ContDiffBump (0 : ℂ))
    {H : ℂ → Matrix (Fin 2) (Fin 2) ℝ} (hH : LocallyIntegrable H volume)
    {C : ℝ} (hbound : ∀ᵐ z ∂volume, (H z).PosSemidef ∧ ‖H z‖ ≤ C) (z : ℂ) :
    ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) z).PosSemidef ∧
      ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H) z‖ ≤ C := by
  have hi := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (φ.continuous_normed (μ := volume)) hH z
  have hb := (quasiMeasurePreserving_sub_left_of_right_invariant volume z).ae hbound
  constructor
  · apply t6b hi
    filter_upwards [hb] with t ht
    exact ht.1.smul (φ.nonneg_normed t)
  · calc
      _ ≤ ∫ t, ‖φ.normed volume t • H (z - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, φ.normed volume t * C := by
        apply integral_mono_ae hi.norm (φ.integrable_normed.mul_const C)
        filter_upwards [hb] with t ht
        change ‖φ.normed volume t • H (z - t)‖ ≤ φ.normed volume t * C
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left ht.2 (φ.nonneg_normed t)
      _ = C := by rw [integral_mul_const, φ.integral_normed, one_mul]
theorem t6d
    (H : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (hH : LocallyIntegrable H volume)
    {C : ℝ} (hbound : ∀ᵐ z ∂volume, (H z).PosSemidef ∧ ‖H z‖ ≤ C) :
    ∃ G : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ n, Qj ℝ ∞ (G n) ∧ Qq (G n) ∧
        (∀ z, (G n z).PosSemidef ∧ ‖G n z‖ ≤ C) ∧
        ∃ a b : ℝ, 0 < a ∧ b < 1 ∧
          ∀ z, ‖z‖ ≤ a ∨ b ≤ ‖z‖ → G n z = 0) ∧
      ∀ᵐ z ∂volume, z ≠ 0 → ‖z‖ < 1 →
        Tendsto (fun n => G n z) atTop (𝓝 (H z)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have hε (n : ℕ) : 0 < ε n ∧ ε n < 1 := by
    dsimp only [ε]
    constructor
    · positivity
    · exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have bEN : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  let small (n : ℕ) : ContDiffBump (0 : ℂ) :=
    { rIn := ε n / 2
      rOut := ε n
      rIn_pos := half_pos (hε n).1
      rIn_lt_rOut := half_lt_self (hε n).1 }
  let large (n : ℕ) : ContDiffBump (0 : ℂ) :=
    { rIn := 1 - ε n
      rOut := 1 - ε n / 2
      rIn_pos := sub_pos.mpr (hε n).2
      rIn_lt_rOut := by linarith [(hε n).1] }
  let χ (n : ℕ) (z : ℂ) : ℝ := (1 - small n z) * large n z
  have hχ (n : ℕ) (z : ℂ) : 0 ≤ χ n z ∧ χ n z ≤ 1 := by
    have hs0 := (small n).nonneg (x := z)
    have hs1 := (small n).le_one (x := z)
    have hl0 := (large n).nonneg (x := z)
    have hl1 := (large n).le_one (x := z)
    dsimp only [χ]
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hs1) hl0
    · nlinarith
  let Q (n : ℕ) := (small n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] H
  have hQ (n : ℕ) : Qj ℝ ∞ (Q n) :=
    (small n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (small n).contDiff_normed hH
  have bsX (n : ℕ) (z : ℂ) : (Q n z).PosSemidef ∧ ‖Q n z‖ ≤ C :=
    t6c (small n) hH hbound z
  let G (n : ℕ) (z : ℂ) := χ n z • Q n z
  refine ⟨G, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_, ε n / 2, 1 - ε n / 2, half_pos (hε n).1,
      by linarith [(hε n).1], ?_⟩
    · exact ((contDiff_const.sub (small n).contDiff).mul (large n).contDiff).smul (hQ n)
    · apply (large n).hasCompactSupport.mono
      intro z hz
      contrapose! hz
      simp only [Function.mem_support, ne_eq, not_not] at hz ⊢
      simp only [G, χ, hz, mul_zero, zero_smul]
    · intro z
      refine ⟨(bsX n z).1.smul (hχ n z).1, ?_⟩
      change ‖χ n z • Q n z‖ ≤ C
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ n z).1]
      calc
        _ ≤ 1 * ‖Q n z‖ := mul_le_mul_of_nonneg_right (hχ n z).2 (norm_nonneg _)
        _ ≤ C := by simpa only [one_mul] using (bsX n z).2
    · intro z hz
      rcases hz with hz | hz
      · have hs : small n z = 1 := (small n).one_of_mem_closedBall
          (mem_closedBall_zero_iff.mpr hz)
        simp only [G, χ, hs, sub_self, zero_mul, zero_smul]
      · have hl : large n z = 0 := (large n).zero_of_le_dist
          (by simpa only [dist_zero_right] using hz)
        simp only [G, χ, hl, mul_zero, zero_smul]
  · have hconv : ∀ᵐ z ∂volume, Tendsto (fun n => Q n z) atTop (𝓝 (H z)) :=
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable bEN
        (Eventually.of_forall fun n => (show (small n).rOut ≤ 2 * (small n).rIn by
          dsimp only [small]; linarith)) hH
    filter_upwards [hconv] with z hz hne hin
    have cQ : ∀ᶠ n in atTop, ε n < ‖z‖ :=
      bEN.eventually (gt_mem_nhds (norm_pos_iff.mpr hne))
    have abo : ∀ᶠ n in atTop, ε n < 1 - ‖z‖ :=
      bEN.eventually (gt_mem_nhds (sub_pos.mpr hin))
    apply hz.congr'
    filter_upwards [cQ, abo] with n hsn hln
    have hs : small n z = 0 := (small n).zero_of_le_dist
      (by simpa only [dist_zero_right] using hsn.le)
    have hl : large n z = 1 := (large n).one_of_mem_closedBall
      (mem_closedBall_zero_iff.mpr (by dsimp only [large]; linarith))
    simp only [G, χ, hs, hl, sub_zero, mul_one, one_smul]
end Matrix
end
end
section
open Filter
open scoped Topology
namespace InnerProductSpace
variable {E F ι : Type*} [Qa E] [Qk ℝ E]
  [Qa F] [Qk ℝ F] {l : Filter ι}
theorem tZI
    {u v : ι → E} {u0 v0 : E} {C : ℝ}
    (hbound : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (aaj : ∀ w : E, Tendsto (fun i => ⟪u i, w⟫_ℝ) l (𝓝 ⟪u0, w⟫_ℝ))
    (hv : Tendsto v l (𝓝 v0)) :
    Tendsto (fun i => ⟪u i, v i⟫_ℝ) l (𝓝 ⟪u0, v0⟫_ℝ) := by
  have cQ : Tendsto (fun i => ⟪u i, v i - v0⟫_ℝ) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => C * ‖v i - v0‖)
    · filter_upwards [hbound] with i hi
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    · simpa only [sub_self, norm_zero, mul_zero] using
        (tendsto_const_nhds.mul (hv.sub tendsto_const_nhds).norm :
          Tendsto (fun i => C * ‖v i - v0‖) l (𝓝 (C * ‖v0 - v0‖)))
  have hsum := cQ.add (aaj v0)
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using hsum
end InnerProductSpace
end
section
open Set
open scoped intervalIntegral
namespace Real
theorem onC (s t y : ℝ) :
    Qd (fun r => s + (t - s) * smoothTransition r)
      ((t - s) * deriv smoothTransition y) y :=
  (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt.const_mul
    (t - s)).const_add s
theorem ons {s t : ℝ} (hst : s ≤ t) (y : ℝ) :
    0 ≤ (t - s) * deriv smoothTransition y :=
  mul_nonneg (sub_nonneg.mpr hst) smoothTransition.monotone.deriv_nonneg
theorem tWa {s t : ℝ} (hst : s ≤ t)
    {f : ℝ → ℝ} (hf : Qh f (Icc s t)) :
    (∫ y in (0 : ℝ)..1, ((t - s) * deriv smoothTransition y) *
      f (s + (t - s) * smoothTransition y)) = ∫ r in s..t, f r := by
  have hcont : Qe (fun y => (t - s) * deriv smoothTransition y) :=
    continuous_const.mul ((smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num))
  have h := intervalIntegral.integral_deriv_smul_comp' (a := (0 : ℝ)) (b := 1)
    (fun y _ => onC s t y) hcont.continuousOn
    (hf.mono (by
      rintro _ ⟨y, _, rfl⟩
      have h0 := mul_nonneg (sub_nonneg.mpr hst) (smoothTransition.nonneg y)
      have h1 := mul_le_mul_of_nonneg_left (smoothTransition.le_one y) (sub_nonneg.mpr hst)
      constructor <;> linarith))
  simpa only [Function.comp_apply, smul_eq_mul, smoothTransition.zero, smoothTransition.one,
    mul_zero, add_zero, mul_one, add_sub_cancel] using h
end Real
end
section
open MeasureTheory
open scoped intervalIntegral
namespace MeasureTheory
theorem gsR {X : Type*} [Qo X]
    {mu : Measure X} {f w : X → ℝ} (hw : 0 ≤ᵐ[mu] w)
    (hiw : Integrable w mu) (jtK : Integrable (fun x => f x * w x) mu)
    (k5w : Integrable (fun x => (f x) ^ 2 * w x) mu) :
    (∫ x, f x * w x ∂mu) ^ 2 ≤ (∫ x, w x ∂mu) * (∫ x, (f x) ^ 2 * w x ∂mu) := by
  have afR (r : ℝ) :
      0 ≤ (∫ x, w x ∂mu) * (r * r) +
        (-2 * ∫ x, f x * w x ∂mu) * r + ∫ x, (f x) ^ 2 * w x ∂mu := by
    have hn : 0 ≤ ∫ x, (r - f x) ^ 2 * w x ∂mu :=
      integral_nonneg_of_ae (hw.mono fun x hx => mul_nonneg (sq_nonneg _) hx)
    have heq : (fun x => (r - f x) ^ 2 * w x) =
        fun x => (r * r) * w x + (-2 * r) * (f x * w x) + (f x) ^ 2 * w x := by
      funext x
      ring
    have hsum : Integrable (fun x => (r * r) * w x + (-2 * r) * (f x * w x)) mu :=
      (hiw.const_mul (r * r)).add (jtK.const_mul (-2 * r))
    rw [heq, integral_add hsum k5w,
      integral_add (hiw.const_mul (r * r)) (jtK.const_mul (-2 * r)),
      integral_const_mul, integral_const_mul] at hn
    nlinarith only [hn]
  have hd := discrim_le_zero afR
  unfold discrim at hd
  nlinarith only [hd]
end MeasureTheory
namespace intervalIntegral
theorem gsR {f w : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : ∀ x, 0 ≤ w x)
    (hiw : Qi w volume a b)
    (jtK : Qi (fun x => f x * w x) volume a b)
    (k5w : Qi (fun x => (f x) ^ 2 * w x) volume a b) :
    (∫ x in a..b, f x * w x) ^ 2 ≤
      (∫ x in a..b, w x) * (∫ x in a..b, (f x) ^ 2 * w x) := by
  simp only [integral_of_le hab]
  exact MeasureTheory.gsR (Filter.Eventually.of_forall hw)
    hiw.1 jtK.1 k5w.1
end intervalIntegral
end
section
open Set MeasureTheory Metric
open scoped Topology
namespace PoincareMT.amO
theorem fdJ :
    LocallyIntegrable (fun w : ℂ => w⁻¹) volume := by
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
  · filter_upwards with w
    simp [norm_inv, Real.rpow_neg_one]
  · exact measurable_inv.aestronglyMeasurable
theorem tVp {R : ℝ} (hR : 0 ≤ R) :
    (∫ w in ball (0 : ℂ) R, ‖w‖⁻¹) = 2 * Real.pi * R := by
  have aA8 := integral_fun_norm_addHaar (volume : Measure ℂ)
    ((Iio R).indicator fun r : ℝ => r⁻¹)
  have hleft : (fun w : ℂ => (Iio R).indicator (fun r : ℝ => r⁻¹) ‖w‖) =
      (ball (0 : ℂ) R).indicator (fun w => ‖w‖⁻¹) := by
    funext w
    simp [indicator]
  rw [hleft, integral_indicator measurableSet_ball] at aA8
  have ads : (∫ r in Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ ℂ - 1) • (Iio R).indicator (fun s : ℝ => s⁻¹) r) = R := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), (Iio R).indicator (fun _ : ℝ => 1) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases hrR : r < R
        · simp [hrR, mul_inv_cancel₀ (ne_of_gt (mem_Ioi.mp hr))]
        · simp [hrR]
      _ = ∫ r in Ioo (0 : ℝ) R, (1 : ℝ) := by
        rw [setIntegral_indicator measurableSet_Iio]
        congr 1
      _ = R := by simp [Measure.real, Real.volume_Ioo, hR]
  rw [ads] at aA8
  simpa [Measure.real, Complex.volume_ball, smul_eq_mul, mul_assoc] using aA8
theorem dPi (z : ℂ) :
    LocallyIntegrable (fun w : ℂ => (z - w)⁻¹) volume := by
  have h := locallyIntegrable_map_homeomorph (Homeomorph.subLeft z)
    (μ := volume) (f := fun w : ℂ => w⁻¹)
  change LocallyIntegrable (fun w : ℂ => w⁻¹)
    (Measure.map (fun w => z - w) volume) ↔
      LocallyIntegrable (fun w : ℂ => (z - w)⁻¹) volume at h
  rw [Measure.map_sub_left_eq_self] at h
  exact h.mp fdJ
theorem k2K (z : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ w in ball z R, ‖z - w‖⁻¹) = 2 * Real.pi * R := by
  calc
    _ = ∫ w : ℂ, (ball (0 : ℂ) R).indicator (fun v => ‖v‖⁻¹) (z - w) := by
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with w
      have hm : z - w ∈ ball (0 : ℂ) R ↔ w ∈ ball z R := by
        simp [dist_eq_norm, norm_sub_rev]
      by_cases hw : w ∈ ball z R <;> simp [indicator, hm, hw]
    _ = ∫ w in ball (0 : ℂ) R, ‖w‖⁻¹ := by
      rw [integral_sub_left_eq_self, integral_indicator measurableSet_ball]
    _ = _ := tVp hR
end PoincareMT.amO
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.ak2
theorem tTm {f q : ℝ → ℝ} {m : ℕ}
    (hmono : Monotone f ∨ Antitone f) (hq : Qx q 0) (hq0 : q 0 ≠ 0)
    (xg : ∀ᶠ x in 𝓝 (0 : ℝ), deriv f x = x ^ m * q x) : Even m := by
  by_contra hn
  have hodd : Odd m := Nat.not_even_iff_odd.mp hn
  have hnc : Qx (fun x : ℝ => -x) 0 := continuous_neg.continuousAt
  have hc : Qx (fun x : ℝ => q x * q (-x)) 0 :=
    hq.mul (hq.comp_of_eq hnc (neg_zero : -(0 : ℝ) = 0))
  have hp : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < q x * q (-x) :=
    hc.eventually (lt_mem_nhds (by simpa using mul_self_pos.mpr hq0))
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, neg_zero] using hnc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hp.and (xg.and (hneg.eventually xg)))
  let x := r / 2
  have hx : 0 < x := half_pos hr
  have hxr : dist x 0 < r := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx]
    exact half_lt_self hr
  obtain ⟨hqq, aeB, aec⟩ := hball hxr
  have aap : 0 ≤ deriv f x * deriv f (-x) := by
    rcases hmono with hm | hm
    · exact mul_nonneg (hm.deriv_nonneg) (hm.deriv_nonneg)
    · exact mul_nonneg_of_nonpos_of_nonpos (hm.deriv_nonpos) (hm.deriv_nonpos)
  have hbad : deriv f x * deriv f (-x) < 0 := by
    rw [aeB, aec, hodd.neg_pow]
    calc
      x ^ m * q x * (-(x ^ m) * q (-x)) = -(x ^ m) ^ 2 * (q x * q (-x)) := by ring
      _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (pow_pos hx m) 2)) hqq
  exact (not_lt_of_ge aap) hbad
end PoincareMT.ak2
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff
namespace PoincareMT.atB
def awh (p z : ℂ) : ℂ := p * exp (I * z)
def clk (p w : ℂ) : ℂ := -I * log (w / p)
theorem gsI (p : ℂ) :
    Qj ℂ ∞ (awh p) :=
  contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul contDiff_id))
theorem d5X (p z : ℂ) :
    Qd (awh p) (I * awh p z) z := by
  have h : Qd (fun w : ℂ => p * exp (I * w))
      (p * (exp (I * z) * I)) z := by
    exact (hasDerivAt_const_mul p).comp z
      ((hasDerivAt_exp (I * z)).comp z (hasDerivAt_const_mul I))
  have hder : I * awh p z = p * (exp (I * z) * I) := by
    dsimp only [awh]
    ring
  rw [hder]
  exact h
theorem fIU {p : ℂ} (hp : ‖p‖ = 1) (z : ℂ) :
    ‖awh p z‖ = Real.exp (-z.im) := by
  simp [awh, hp, norm_exp, mul_re]
theorem tQ8 {p : ℂ} (hp : p ≠ 0) (z : ℂ) :
    deriv (awh p) z ≠ 0 := by
  rw [(d5X p z).deriv]
  exact mul_ne_zero I_ne_zero (mul_ne_zero hp (exp_ne_zero _))
theorem tQS {p : ℂ} (hp : ‖p‖ = 1) (z : ℂ) :
    ‖awh p z‖ ≤ 1 ↔ 0 ≤ z.im := by
  rw [fIU hp, Real.exp_le_one_iff]
  exact neg_nonpos
theorem h4x {p : ℂ} (hp : ‖p‖ = 1) (z : ℂ) :
    ‖awh p z‖ < 1 ↔ 0 < z.im := by
  rw [fIU hp, Real.exp_lt_one_iff]
  exact neg_neg_iff_pos
theorem k2A {p : ℂ} (hp : p ≠ 0) :
    Qm ℂ ∞ (clk p) p := by
  have hlog : Qm ℂ ∞ log (p / p) := by
    simpa only [div_self hp] using (contDiffAt_log one_mem_slitPlane : ContDiffAt ℂ ∞ log 1)
  have hdiv : Qm ℂ ∞ (fun w : ℂ => w / p) p := contDiffAt_id.div_const p
  exact contDiffAt_const.mul (hlog.comp (f := fun w : ℂ => w / p) p hdiv)
theorem k2y {p w : ℂ} (hp : p ≠ 0) (hw : w ≠ 0) :
    awh p (clk p w) = w := by
  have hI (z : ℂ) : I * (-I * z) = z := by
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rw [awh, clk, hI, exp_log (div_ne_zero hw hp)]
  exact mul_div_cancel₀ w hp
theorem k2B {p : ℂ} (hp : p ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), clk p (awh p z) = z := by
  have aa9 : ∀ᶠ z in 𝓝 (0 : ℂ), -Real.pi < z.re ∧ z.re < Real.pi :=
    (continuous_re.continuousAt.eventually
      (Ioo_mem_nhds (by simpa using neg_lt_zero.mpr Real.pi_pos) Real.pi_pos))
  filter_upwards [aa9] with z hz
  have heq : p * exp (I * z) / p = exp (I * z) := by field_simp
  rw [clk, awh, heq,
    log_exp (by simpa using hz.1) (by simpa using hz.2.le)]
  simp [← mul_assoc]
theorem tQ9 {p w : ℂ} (hp : ‖p‖ = 1) (hw : ‖w‖ ≤ 1) :
    0 ≤ (clk p w).im := by
  simp only [clk, mul_im, neg_re, I_re, neg_zero, zero_mul,
    neg_im, I_im, neg_one_mul, zero_add, log_re, norm_div, hp, div_one]
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hw)
theorem oly {p : ℂ} (hp : ‖p‖ = 1) :
    Tendsto (clk p) (𝓝[closedBall (0 : ℂ) 1] p)
      (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (k2A hp0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := closedBall (0 : ℂ) 1))
    simpa only [clk, div_self hp0, log_one, mul_zero] using h
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact tQ9 hp (mem_closedBall_zero_iff.mp hw)
end PoincareMT.atB
end
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.aqW
private theorem onQ {f : ℝ → ℝ} {C β s r : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hsr : s ≤ r)
    (hf : ∀ t ∈ Icc s r, Qs ℝ f t)
    (hb : ∀ t ∈ Icc s r, deriv f t ≤ C * t ^ (β - 1)) :
    f r - f s ≤ (C / β) * (r ^ β - s ^ β) := by
  let g : ℝ → ℝ := fun t => (C / β) * t ^ β - f t
  have hd (t : ℝ) (ht : t ∈ Icc s r) :
      Qd g (C * t ^ (β - 1) - deriv f t) t := by
    have ht0 : 0 < t := hs.trans_le ht.1
    have hd := ((Real.hasDerivAt_rpow_const (p := β) (Or.inl ht0.ne')).const_mul
      (C / β)).sub (hf t ht).hasDerivAt
    change Qd g _ t at hd
    apply hd.congr_deriv
    field_simp
  have hm : Jc g (Icc s r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s r)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    exact sub_nonneg.mpr (hb t (interior_subset ht))
  have h := hm (left_mem_Icc.mpr hsr) (right_mem_Icc.mpr hsr) hsr
  dsimp only [g] at h
  linarith only [h]
theorem tWQ {f : ℝ → ℝ} {C β s r : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hsr : s ≤ r)
    (hf : ∀ t ∈ Icc s r, Qs ℝ f t)
    (hb : ∀ t ∈ Icc s r, |deriv f t| ≤ C * t ^ (β - 1)) :
    |f r - f s| ≤ (C / β) * (r ^ β - s ^ β) := by
  have hp := onQ hβ hs hsr hf
    (fun t ht => (le_abs_self _).trans (hb t ht))
  have hn := onQ (f := fun t => -f t) (C := C) hβ hs hsr
    (fun t ht => (hf t ht).neg) (fun t ht => by
      change deriv (-f) t ≤ C * t ^ (β - 1)
      rw [(hf t ht).hasDerivAt.neg.deriv]
      exact (neg_le_abs _).trans (hb t ht))
  rw [abs_le]
  constructor <;> linarith only [hp, hn]
theorem tWR {f : ℝ → ℝ} {C β R : ℝ}
    (hC : 0 ≤ C) (hβ : 0 < β) (hR : 0 < R)
    (hf : ∀ r ∈ Ioc 0 R, Qs ℝ f r)
    (hb : ∀ r ∈ Ioc 0 R, |deriv f r| ≤ C * r ^ (β - 1)) :
    ∃ a : ℝ, Tendsto f (𝓝[>] 0) (𝓝 a) ∧
      ∀ r ∈ Ioc 0 R, |f r - a| ≤ (C / β) * r ^ β := by
  let K := C / β
  have hK : 0 ≤ K := div_nonneg hC hβ.le
  have e9u {s r : ℝ} (hs : s ∈ Ioc 0 R) (hr : r ∈ Ioc 0 R) (hsr : s ≤ r) :
      |f r - f s| ≤ K * (r ^ β - s ^ β) :=
    tWQ hβ hs.1 hsr
      (fun t ht => hf t ⟨hs.1.trans_le ht.1, ht.2.trans hr.2⟩)
      (fun t ht => hb t ⟨hs.1.trans_le ht.1, ht.2.trans hr.2⟩)
  have hpair {s r : ℝ} (hs : s ∈ Ioc 0 R) (hr : r ∈ Ioc 0 R) :
      dist (f r) (f s) ≤ K * r ^ β + K * s ^ β := by
    rw [Real.dist_eq]
    rcases le_total s r with hsr | hrs
    · have h := e9u hs hr hsr
      nlinarith only [h, mul_nonneg hK (Real.rpow_nonneg hs.1.le β)]
    · rw [abs_sub_comm]
      have h := e9u hr hs hrs
      nlinarith only [h, mul_nonneg hK (Real.rpow_nonneg hr.1.le β)]
  have hp : Tendsto (fun r : ℝ => K * r ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hβ.ne', mul_zero] using
      (tendsto_const_nhds.mul
        ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left
          nhdsWithin_le_nhds) :
        Tendsto (fun r : ℝ => K * r ^ β) (𝓝[>] 0) (𝓝 (K * 0 ^ β)))
  have hc : Cauchy (map f (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    let A := {r : ℝ | r ∈ Ioc 0 R ∧ K * r ^ β < ε / 2}
    have hA : A ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hR, hp.eventually (gt_mem_nhds (half_pos hε))] with r hr hb'
      exact ⟨⟨hr.1, hr.2.le⟩, hb'⟩
    refine ⟨f '' A, image_mem_map hA, ?_⟩
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
    exact (hpair hs.1 hr.1).trans_lt (by linarith only [hr.2, hs.2])
  obtain ⟨a, ha⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨a, ha, ?_⟩
  intro r hr
  apply le_of_tendsto (tendsto_const_nhds.sub ha).abs
  filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
  have h := e9u ⟨hs.1, hs.2.le.trans hr.2⟩ hr hs.2.le
  have hn := mul_nonneg hK (Real.rpow_nonneg hs.1.le β)
  change |f r - f s| ≤ K * r ^ β
  nlinarith only [h, hn]
end PoincareMT.aqW
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.aKP
private theorem t9b (A : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (hA : Qh A (Icc s t))
    (j4 : ∀ q ∈ Ico s t, ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (A (q + h) - A q) / h ≤ epsilon) :
    A t ≤ A s := by
  have hfreq : ∀ q ∈ Ico s t, ∀ v : ℝ, 0 < v →
      ∃ᶠ y in 𝓝[>] q, slope A q y < v := by
    intro q hq v hv
    have hshift : Tendsto (fun y : ℝ => y - q) (𝓝[>] q) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hc : ContinuousAt (fun y : ℝ => y - q) q := by fun_prop
        simpa only [sub_self] using hc.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi q))
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact sub_pos.mpr (show q < y from hy)
    apply Filter.Eventually.frequently
    filter_upwards [hshift.eventually (j4 q hq (v / 2) (half_pos hv))] with y hy
    have heq : q + (y - q) = y := by ring
    rw [heq] at hy
    rw [slope_def_field]
    linarith
  have hle : ∀ ⦃q⦄, q ∈ Icc s t → A q ≤ A s :=
    image_le_of_liminf_slope_right_le_deriv_boundary hA le_rfl continuousOn_const
      (fun q _ => hasDerivWithinAt_const q (Ici q) (A s)) hfreq
  exact hle ⟨hst, le_rfl⟩
private theorem t9c (A : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (hA : Qh A (Icc s t))
    (j4 : ∀ q ∈ Ioo s t, ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (A (q + h) - A q) / h ≤ epsilon) :
    A t ≤ A s := by
  rcases hst.eq_or_lt with heq | hst
  · subst t
    exact le_rfl
  have hle (u : ℝ) (hu : u ∈ Ioo s t) : A t ≤ A u :=
    t9b A hu.2.le
      (hA.mono (fun _ hq => ⟨hu.1.le.trans hq.1, hq.2⟩))
      (fun q hq => j4 q ⟨hu.1.trans_le hq.1, hq.2⟩)
  have hclosure : s ∈ closure (Ioo s t) := by
    rw [closure_Ioo hst.ne]
    exact ⟨le_rfl, hst.le⟩
  exact ContinuousWithinAt.closure_le hclosure continuousWithinAt_const
    ((hA s ⟨le_rfl, hst.le⟩).mono Ioo_subset_Icc_self) hle
theorem t9d (A : ℝ → ℝ) (E : Finset ℝ)
    {s t : ℝ} (hst : s ≤ t) (hA : Qh A (Icc s t))
    (j4 : ∀ q ∈ Ioo s t, q ∉ E → ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (A (q + h) - A q) / h ≤ epsilon) :
    A t ≤ A s := by
  classical
  induction E using Finset.induction_on generalizing s t with
  | empty =>
      exact t9c A hst hA
        (fun q hq => j4 q hq (Finset.notMem_empty q))
  | @insert c E _ ih =>
      by_cases hc : c ∈ Ioo s t
      · have hleft : A c ≤ A s := ih hc.1.le
          (hA.mono (fun _ hq => ⟨hq.1, hq.2.trans hc.2.le⟩)) (by
            intro q hq hnot
            apply j4 q ⟨hq.1, hq.2.trans hc.2⟩
            simp only [Finset.mem_insert, not_or]
            exact ⟨hq.2.ne, hnot⟩)
        have hright : A t ≤ A c := ih hc.2.le
          (hA.mono (fun _ hq => ⟨hc.1.le.trans hq.1, hq.2⟩)) (by
            intro q hq hnot
            apply j4 q ⟨hc.1.trans hq.1, hq.2⟩
            simp only [Finset.mem_insert, not_or]
            exact ⟨hq.1.ne', hnot⟩)
        exact hright.trans hleft
      · apply ih hst hA
        intro q hq hnot
        apply j4 q hq
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun heq => hc (heq ▸ hq), hnot⟩
end PoincareMT.aKP
end
section
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff
namespace PoincareMT.aKP
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem or7 (f : E → E) (x : E)
    (hf : Qm ℝ 1 f x) (hdet : (fderiv ℝ f x).det ≠ 0) :
    ∃ e : Jb E E, x ∈ e.source ∧ (e : E → E) = f := by
  have hker : (fderiv ℝ f x).ker = ⊥ := by
    by_contra h
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hrange : (fderiv ℝ f x).range = ⊤ :=
    LinearMap.ker_eq_bot_iff_range_eq_top.mp hker
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x) hker hrange
  have hA : Qn f (A : E →L[ℝ] E) x := by
    rw [show (A : E →L[ℝ] E) = fderiv ℝ f x from
      ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hf.toOpenPartialHomeomorph f hA one_ne_zero,
    hf.mem_toOpenPartialHomeomorph_source hA one_ne_zero, rfl⟩
variable [Qo E] [BorelSpace E]
theorem t8q (mu : Measure E) [IsAddHaarMeasure mu]
    (f : E → E) (U : Set E) (hU : IsOpen U) (hf : Ql ℝ 1 f U) :
    mu (f '' {x ∈ U | (fderiv ℝ f x).det = 0}) = 0 ∧
      ∀ y ∉ f '' {x ∈ U | (fderiv ℝ f x).det = 0},
        IsDiscrete {x ∈ U | f x = y} := by
  constructor
  · apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero mu
      (f' := fun x => fderiv ℝ f x)
    · intro x hx
      have hD := ((hf.contDiffAt (hU.mem_nhds hx.1)).differentiableAt one_ne_zero).hasFDerivAt
      exact hD.hasFDerivWithinAt
    · intro x hx
      exact hx.2
  · intro y hy
    apply IsDiscrete.of_openPartialHomeomorph f (fun _ hx => hx.2)
    intro x hx
    apply or7 f x (hf.contDiffAt (hU.mem_nhds hx.1))
    intro hdet
    exact hy ⟨x, ⟨hx.1, hdet⟩, hx.2⟩
end PoincareMT.aKP
end
end
section
open Filter
open scoped ContDiff Topology
theorem tCG
    {E : Type*} [Qa E] [Qb ℝ E]
    {f : ℝ → E} {V : E → E} {t : ℝ}
    (hV : Qm ℝ ∞ V (f t))
    (hf : ∀ᶠ s in 𝓝 t, Qd f (V (f s)) s) :
    Qm ℝ ∞ f t := by
  apply contDiffAt_infty.mpr
  intro k
  induction k with
  | zero =>
      exact contDiffAt_zero.mpr ⟨{s | Qd f (V (f s)) s}, hf,
        fun _ hs => hs.continuousAt.continuousWithinAt⟩
  | succ k ih =>
      apply contDiffAt_succ_iff_hasFDerivAt.mpr
      refine ⟨fun s => ContinuousLinearMap.toSpanSingleton ℝ (V (f s)),
        ⟨{s | Qd f (V (f s)) s}, hf, fun _ hs => hs.hasFDerivAt⟩, ?_⟩
      have hVk : Qm ℝ k V (f t) :=
        hV.of_le (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
      exact (ContinuousLinearMap.toSpanSingletonLIE ℝ E).contDiff.contDiffAt.comp t
        (hVk.comp t ih)
end
section
open Filter
open scoped ContDiff Topology
universe u v
namespace PoincareMT.u9
variable {E : Type u} [Qa E] [Qb ℝ E]
  {W : Type v} [Qa W] [Qb ℝ W]
theorem oiv (f : E → W) (y : ℝ → E) (s : ℝ)
    (hf : Qm ℝ 2 f (y s)) (hy : Qm ℝ 2 y s) :
    deriv (deriv (fun t => f (y t))) s =
      fderiv ℝ (fderiv ℝ f) (y s) (deriv y s) (deriv y s) +
        fderiv ℝ f (y s) (deriv (deriv y) s) := by
  have hfy : ∀ᶠ x in 𝓝 (y s), Qs ℝ f x :=
    ((hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by simp)).mono
      (fun x hx => hx.differentiableAt (by simp))
  have hyt : ∀ᶠ t in 𝓝 s, Qs ℝ y t :=
    ((hy.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by simp)).mono
      (fun t ht => ht.differentiableAt (by simp))
  have fO : deriv (fun t => f (y t)) =ᶠ[𝓝 s]
      (fun t => fderiv ℝ f (y t) (deriv y t)) := by
    filter_upwards [hy.continuousAt.tendsto.eventually hfy, hyt] with t hft hyt'
    exact (hft.hasFDerivAt.comp_hasDerivAt t hyt'.hasDerivAt).deriv
  have hd := (hy.differentiableAt (by norm_num)).hasDerivAt
  have hdf := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt
  have hdy := ((hy.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by simp)).hasDerivAt
  have kJ := (hdf.comp_hasDerivAt s hd).clm_apply hdy
  rw [fO.deriv_eq]
  exact kJ.deriv
end PoincareMT.u9
end
section
namespace PoincareMT.u9
theorem tIS
    {S E : Type*} [Qa S] [Qb ℝ S]
    [Qa E] [Qb ℝ E]
    (J : S →L[ℝ] S) (hJ : ∀ u, ‖J u‖ ≤ ‖u‖) (M : E →L[ℝ] S →L[ℝ] S)
    (G : S → E) (Q : S → S) (V : S)
    {W r eps KG KQ : ℝ} (_hW : 0 ≤ W) (hr : 0 < r)
    (oQ : 0 ≤ eps) (hKG : 0 ≤ KG) (_hKQ : 0 ≤ KQ)
    (hV : ‖V‖ ≤ W) (hG0 : ‖G V‖ ≤ eps)
    (hG : ∀ u v, ‖u‖ ≤ W + r → ‖v‖ ≤ W + r → ‖G u - G v‖ ≤ KG * ‖u - v‖)
    (hQ : ∀ u v, ‖u‖ ≤ W + r → ‖v‖ ≤ W + r → ‖Q u - Q v‖ ≤ KQ * ‖u - v‖)
    (z z' : S) (hz : ‖z‖ ≤ r) (hz' : ‖z'‖ ≤ r) :
    ‖G (V + z) - G (V + z')‖ ≤ KG * ‖z - z'‖ ∧
      ‖(Q (V + z) - M (G (V + z)) (J (V + z))) -
        (Q (V + z') - M (G (V + z')) (J (V + z')))‖ ≤
        (KQ + ‖M‖ * (KG * (W + r) + eps + KG * r)) * ‖z - z'‖ := by
  have hu : ‖V + z‖ ≤ W + r := (norm_add_le _ _).trans (add_le_add hV hz)
  have hv : ‖V + z'‖ ≤ W + r := (norm_add_le _ _).trans (add_le_add hV hz')
  have hY8 : ‖G (V + z) - G (V + z')‖ ≤ KG * ‖z - z'‖ := by
    simpa only [add_sub_add_left_eq_sub] using hG _ _ hu hv
  have fc8 : ‖Q (V + z) - Q (V + z')‖ ≤ KQ * ‖z - z'‖ := by
    simpa only [add_sub_add_left_eq_sub] using hQ _ _ hu hv
  have hGv : ‖G (V + z')‖ ≤ eps + KG * r := by
    have hdiff := hG (V + z') V hv (hV.trans (le_add_of_nonneg_right hr.le))
    simp only [add_sub_cancel_left] at hdiff
    calc
      _ ≤ ‖G (V + z') - G V‖ + ‖G V‖ := norm_le_norm_sub_add _ _
      _ ≤ KG * ‖z'‖ + eps := add_le_add hdiff hG0
      _ ≤ eps + KG * r := by nlinarith only [mul_le_mul_of_nonneg_left hz' hKG]
  have heq : (Q (V + z) - M (G (V + z)) (J (V + z))) -
      (Q (V + z') - M (G (V + z')) (J (V + z'))) =
      (Q (V + z) - Q (V + z')) -
        (M (G (V + z) - G (V + z')) (J (V + z)) + M (G (V + z')) (J (z - z'))) := by
    simp only [map_sub, map_add, sub_apply]
    abel
  refine ⟨hY8, ?_⟩
  rw [heq]
  calc
    _ ≤ ‖Q (V + z) - Q (V + z')‖ +
        (‖M (G (V + z) - G (V + z')) (J (V + z))‖ +
          ‖M (G (V + z')) (J (z - z'))‖) :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ KQ * ‖z - z'‖ +
        (‖M‖ * ‖G (V + z) - G (V + z')‖ * ‖J (V + z)‖ +
          ‖M‖ * ‖G (V + z')‖ * ‖J (z - z')‖) :=
      add_le_add fc8 (add_le_add (M.le_opNorm₂ _ _) (M.le_opNorm₂ _ _))
    _ ≤ KQ * ‖z - z'‖ +
        (‖M‖ * (KG * ‖z - z'‖) * (W + r) +
          ‖M‖ * (eps + KG * r) * ‖z - z'‖) := by
      gcongr
      · exact hJ (V + z) |>.trans hu
      · exact hJ (z - z')
    _ = _ := by ring
end PoincareMT.u9
end
section
namespace AddCircle
theorem tB8 {p : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf : Qe f) (hmono : Qy f) (hshift : ∀ x, f (x + p) = f x + p) :
    ∃ e : Qc p ≃ₜ Qc p, ∀ x : ℝ, e (x : Qc p) = (f x : Qc p) := by
  have : Fact (0 < p) := ⟨hp⟩
  have p8 : Function.Periodic (fun x => (f x : Qc p)) p := by
    intro x
    change (f (x + p) : Qc p) = (f x : Qc p)
    rw [hshift, coe_add_period]
  let g : Qc p → Qc p := p8.lift
  have hg : Qe g :=
    ((AddCircle.continuous_mk' p).comp hf).quotient_liftOn' _
  have j6 : f p = f 0 + p := by simpa only [zero_add] using hshift 0
  have hmap {x : ℝ} (hx : x ∈ Set.Ico 0 (0 + p)) :
      f x ∈ Set.Ico (f 0) (f 0 + p) := by
    refine ⟨hmono.monotone hx.1, ?_⟩
    rw [← j6]
    exact hmono (by simpa only [zero_add] using hx.2)
  have hinj : Function.Injective g := by
    intro x y hxy
    apply (equivIco p 0).injective
    apply Subtype.ext
    apply hmono.injective
    apply (coe_eq_coe_iff_of_mem_Ico (hmap (equivIco p 0 x).property)
      (hmap (equivIco p 0 y).property)).mp
    change g ((equivIco p 0 x : ℝ) : Qc p) =
      g ((equivIco p 0 y : ℝ) : Qc p)
    simpa only [coe_equivIco] using hxy
  have hsurj : Function.Surjective g := by
    intro y
    let z := equivIco p (f 0) y
    have hz : (z : ℝ) ∈ Set.Icc (f 0) (f p) := by
      rw [j6]
      exact ⟨z.property.1, z.property.2.le⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hp.le hf.continuousOn hz
    refine ⟨(x : Qc p), ?_⟩
    change (f x : Qc p) = y
    rw [hx]
    exact coe_equivIco
  let e : Qc p ≃ Qc p := Equiv.ofBijective g ⟨hinj, hsurj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hg, fun _ => rfl⟩
end AddCircle
end
section
namespace AddCircle
theorem tLd {p : ℝ} {f : ℝ → Qc p} (hf : Qe f) :
    ∃ L : ℝ → ℝ, Qe L ∧ ∀ x, (L x : Qc p) = f x := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨L, hL, _⟩ := (isCoveringMap_coe p).existsUnique_continuousMap_lifts ⟨f, hf⟩ 0 r hr
  exact ⟨L, L.continuous, congrFun hL.2⟩
theorem tLe {p tau : ℝ} {L : ℝ → ℝ} (hL : Qe L)
    (hper : Function.Periodic (fun x => (L x : Qc p)) tau) :
    ∀ x, L (x + tau) = L x + (L tau - L 0) := by
  have hd : ((L tau - L 0 : ℝ) : Qc p) = 0 := by
    rw [coe_sub, show (L tau : AddCircle p) = (L 0 : AddCircle p) by
      simpa only [zero_add] using hper 0, sub_self]
  have heq := (isCoveringMap_coe p).eq_of_comp_eq
    (hL.comp (continuous_id.add continuous_const)) (hL.add continuous_const)
    (show (fun x => (L (x + tau) : AddCircle p)) =
      (fun x => ((L x + (L tau - L 0) : ℝ) : Qc p)) from by
        funext x
        rw [coe_add, hd, add_zero]
        exact hper x) 0 (by simp)
  exact congrFun heq
theorem tLf {p tau : ℝ} (hp : 0 < p) (kB : 0 < tau)
    {L : ℝ → ℝ} (hL : Qe L) (hderiv : ∀ x, 0 < deriv L x)
    (hper : Function.Periodic (fun x => (L x : Qc p)) tau) :
    ∃ N : ℕ, 0 < N ∧ ∀ x, L (x + tau) = L x + (N : ℝ) * p := by
  have akF : 0 < L tau - L 0 := sub_pos.mpr (strictMono_of_deriv_pos hderiv kB)
  have hd : ((L tau - L 0 : ℝ) : Qc p) = 0 := by
    rw [coe_sub, show (L tau : AddCircle p) = (L 0 : AddCircle p) by
      simpa only [zero_add] using hper 0, sub_self]
  obtain ⟨N, hN⟩ := (coe_eq_zero_of_pos_iff p hp akF).mp hd
  have aF8 : 0 < N := by
    by_contra! h
    have hzero : N = 0 := Nat.eq_zero_of_le_zero h
    subst N
    simp only [zero_smul] at hN
    linarith
  refine ⟨N, aF8, fun x => ?_⟩
  rw [tLe hL hper x, ← hN, nsmul_eq_mul]
theorem tLg {p tau d : ℝ}
    (H : C(unitInterval × ℝ, Qc p)) (L0 : C(ℝ, ℝ))
    (hzero : ∀ x, H (0, x) = (L0 x : Qc p))
    (hper : ∀ s, Function.Periodic (fun x => H (s, x)) tau)
    (hshift : ∀ x, L0 (x + tau) = L0 x + d) :
    ∃ L : C(unitInterval × ℝ, ℝ),
      (∀ x, L (0, x) = L0 x) ∧ (∀ z, (L z : Qc p) = H z) ∧
        ∀ s x, L (s, x + tau) = L (s, x) + d := by
  let cov := isCoveringMap_coe p
  let L := cov.liftHomotopy H L0 hzero
  have r8 (z : unitInterval × ℝ) : (L z : Qc p) = H z :=
    congrFun (cov.liftHomotopy_lifts H L0 hzero) z
  have hstart (x : ℝ) : L (0, x) = L0 x := cov.liftHomotopy_zero H L0 hzero x
  have hd : (d : Qc p) = 0 := by
    have h := hper 0 0
    change H (0, 0 + tau) = H (0, 0) at h
    rw [hzero, hzero, hshift, coe_add] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  refine ⟨L, hstart, r8, fun s x => ?_⟩
  have heq := cov.eq_of_comp_eq
    (L.continuous.comp (continuous_id.prodMk continuous_const))
    ((L.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const)
    (show (fun r : unitInterval => (L (r, x + tau) : AddCircle p)) =
      (fun r : unitInterval => ((L (r, x) + d : ℝ) : Qc p)) from by
        funext r
        rw [coe_add, hd, add_zero, r8, r8]
        exact hper r x) 0 (by
          change L (0, x + tau) = L (0, x) + d
          rw [hstart, hstart, hshift])
  exact congrFun heq s
end AddCircle
end
section
open Set Filter MeasureTheory
open scoped Topology
theorem jpq
    {E : Type*} [Qa E] [Qb ℝ E] [Qp E]
    {a b : ℝ} (hab : a ≤ b) {f R Q : ℝ → E}
    (hf : Qi f volume a b) (hR : Qh R (Icc a b))
    (heq : f =ᵐ[volume.restrict (Ioc a b)] R)
    (anz : ∀ s ∈ Icc a b, Q s = Q a + ∫ r in a..s, f r)
    {t : ℝ} (ht : t ∈ Ioo a b) : Qd Q (R t) t := by
  have heq' (s : ℝ) (hs : s ∈ Icc a b) : f =ᵐ[volume.restrict (uIoc a s)] R := by
    rw [uIoc_of_le hs.1]
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hs.2) heq
  have hft : Qi f volume a t := hf.mono_set (by
    simpa only [uIcc_of_le ht.1.le, uIcc_of_le hab] using
      (Icc_subset_Icc le_rfl ht.2.le))
  have hRt : Qi R volume a t := hft.congr_ae (heq' t (Ioo_subset_Icc_self ht))
  have czw : Qh R (Ioo a b) := hR.mono Ioo_subset_Icc_self
  have avp := intervalIntegral.integral_hasDerivAt_right hRt
    (czw.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (czw.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hderiv : Qd (fun s => Q a + ∫ r in a..s, R r) (R t) t := by
    exact avp.const_add (Q a)
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [anz s (Ioo_subset_Icc_self hs),
    intervalIntegral.integral_congr_ae_restrict (heq' s (Ioo_subset_Icc_self hs))]
end
section
open Set MeasureTheory
open scoped intervalIntegral Topology
theorem ContinuousOn.tK5
    {B : Type*} [Qg B] [Preorder B] [OrderClosedTopology B]
    {f : ℝ → B} {a b : ℝ} (hf : Qh f (Icc a b))
    (hanti : Jd f (Ioo a b)) : Jd f (Icc a b) := by
  intro x hx y hy hxy
  obtain rfl | hxy := hxy.eq_or_lt
  · exact le_rfl
  have hyz : ∀ z ∈ Ioo x y, f y ≤ f z := by
    intro z hz
    have lZ : y ∈ closure (Ioo z y) := by
      rw [closure_Ioo hz.2.ne]
      exact ⟨hz.2.le, le_rfl⟩
    exact ContinuousWithinAt.closure_le lZ
      ((hf y hy).mono (fun w hw => ⟨hx.1.trans (hz.1.le.trans hw.1.le), hw.2.le.trans hy.2⟩))
      continuousWithinAt_const
      (fun w hw => hanti ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
        ⟨hx.1.trans_lt (hz.1.trans hw.1), hw.2.trans_le hy.2⟩ hw.1.le)
  have lZ : x ∈ closure (Ioo x y) := by
    rw [closure_Ioo hxy.ne]
    exact ⟨le_rfl, hxy.le⟩
  exact ContinuousWithinAt.closure_le lZ continuousWithinAt_const
    ((hf x hx).mono (fun z hz => ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩)) hyz
namespace intervalIntegral
theorem tK6 {u f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hu : Qh u (Icc a b)) (hf : Qh f (Icc a b))
    (hbound : ∀ s t : ℝ, s ∈ Ioo a b → t ∈ Ioo a b → s ≤ t →
      u t - u s ≤ ∫ r in s..t, f r)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    u t - u s ≤ ∫ r in s..t, f r := by
  have hint (r : ℝ) (hr : r ∈ Icc a b) : Qi f volume a r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1 (hf.mono (Icc_subset_Icc_right hr.2))
  have hH : Qh (fun r => ∫ z in a..r, f z) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      continuousOn_primitive_interval' (hint b ⟨hab.le, le_rfl⟩) left_mem_uIcc
  have hanti : Jd (fun r => u r - ∫ z in a..r, f z) (Ioo a b) := by
    intro x hx y hy hxy
    have h := hbound x y hx hy hxy
    have hi := integral_interval_sub_left
      (hint y (Ioo_subset_Icc_self hy)) (hint x (Ioo_subset_Icc_self hx))
    dsimp only
    linarith
  have h := (hu.sub hH).tK5 hanti hs ht hst
  have hi := integral_interval_sub_left (hint t ht) (hint s hs)
  change u t - (∫ z in a..t, f z) ≤ u s - (∫ z in a..s, f z) at h
  linarith
end intervalIntegral
namespace Poincare.acI
theorem jqI {f f' : ℝ → ℝ} {K a b : ℝ}
    (hf : Qh f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, Qd f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, f' t ≤ K * f t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    f t ≤ f s * Real.exp (K * (t - s)) := by
  let g : ℝ → ℝ := fun r => f r * Real.exp (-K * (r - s))
  have hg : ContinuousOn g (Icc a b) := hf.mul (by fun_prop)
  have hd (r : ℝ) (hr : r ∈ Ioo a b) :
      Qd g ((f' r - K * f r) * Real.exp (-K * (r - s))) r := by
    have he := (((hasDerivAt_id r).sub_const s).const_mul (-K)).exp
    convert! (hderiv r hr).mul he using 1
    dsimp only [g, id_eq]
    ring
  have ha : Jd g (Icc a b) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc a b) hg
    (fun r hr => (hd r (by simpa only [interior_Icc] using hr)).hasDerivWithinAt)
    (fun r hr => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hbound r (by simpa only [interior_Icc] using hr))) (Real.exp_pos _).le)
  have h := ha hs ht hst
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (K * (t - s))).le
  simpa only [g, sub_self, mul_zero, Real.exp_zero, mul_one, mul_assoc,
    ← Real.exp_add, neg_mul, neg_add_cancel, neg_zero, zero_add] using hmul
theorem tK7 {f : ℝ → ℝ} {K a b : ℝ}
    (hK : 0 ≤ K) (hf : Qh f (Icc a b))
    (hbound : ∀ s t : ℝ, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      f t - f s ≤ ∫ r in s..t, K * f r)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    f t ≤ f s * Real.exp (K * (t - s)) := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have boc : Qh (fun r => K * f r) (Icc s t) :=
    continuousOn_const.mul (hf.mono hsub)
  have hint (r : ℝ) (hr : r ∈ Icc s t) :
      Qi (fun r => K * f r) volume s r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1
      (boc.mono (Icc_subset_Icc_right hr.2))
  let V : ℝ → ℝ := fun r => f s + ∫ z in s..r, K * f z
  have hV : Qh V (Icc s t) := by
    apply continuousOn_const.add
    simpa only [uIcc_of_le hst] using
      intervalIntegral.continuousOn_primitive_interval' (hint t ⟨hst, le_rfl⟩) left_mem_uIcc
  have hle (r : ℝ) (hr : r ∈ Icc s t) : f r ≤ V r := by
    have h := hbound s r hs (hsub hr) hr.1
    dsimp only [V]
    linarith
  have hd (r : ℝ) (hr : r ∈ Ioo s t) : Qd V (K * f r) r := by
    exact (intervalIntegral.integral_hasDerivAt_right (hint r (Ioo_subset_Icc_self hr))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (boc.mono Ioo_subset_Icc_self) r hr)
      (boc.continuousAt (Icc_mem_nhds hr.1 hr.2))).const_add (f s)
  have h := jqI hV hd
    (fun r hr => mul_le_mul_of_nonneg_left (hle r (Ioo_subset_Icc_self hr)) hK)
    (show s ∈ Icc s t from ⟨le_rfl, hst⟩) (show t ∈ Icc s t from ⟨hst, le_rfl⟩) hst
  exact (hle t ⟨hst, le_rfl⟩).trans
    (by simpa only [V, intervalIntegral.integral_same, add_zero] using h)
theorem tK8 {f f' E : ℝ → ℝ} {K a b : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hf : Qh f (Icc a b))
    (hE : Qh E (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, Qd f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, f' t + E t ≤ K * f t)
    (eLK : ∀ t ∈ Icc a b, 0 ≤ E t) (hfb : 0 ≤ f b) :
    (∫ t in a..b, E t) ≤ f a * Real.exp (K * (b - a)) := by
  let B : ℝ → ℝ := fun r => f a * Real.exp (K * (r - a))
  have hL (r : ℝ) (hr : r ∈ Icc a b) : f r ≤ B r :=
    jqI hf hderiv
      (fun s hs => by linarith [hbound s hs, eLK s (Ioo_subset_Icc_self hs)])
      ⟨le_rfl, hab⟩ hr hr.1
  have hint (r : ℝ) (hr : r ∈ Icc a b) : Qi E volume a r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1 (hE.mono (Icc_subset_Icc_right hr.2))
  have hprim : Qh (fun r => ∫ z in a..r, E z) (Icc a b) := by
    simpa only [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' (hint b ⟨hab, le_rfl⟩) left_mem_uIcc
  have hB (r : ℝ) : Qd B (K * B r) r := by
    convert! ((((hasDerivAt_id r).sub_const a).const_mul K).exp).const_mul (f a) using 1
    dsimp only [B, id_eq]
    ring
  let G : ℝ → ℝ := fun r => f r + (∫ z in a..r, E z) - B r
  have hG : ContinuousOn G (Icc a b) := (hf.add hprim).sub (by dsimp only [B]; fun_prop)
  have hd (r : ℝ) (hr : r ∈ Ioo a b) :
      Qd G (f' r + E r - K * B r) r := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hint r (Ioo_subset_Icc_self hr))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hE.mono Ioo_subset_Icc_self) r hr)
      (hE.continuousAt (Icc_mem_nhds hr.1 hr.2))
    exact ((hderiv r hr).add hi).sub (hB r)
  have ha : Jd G (Icc a b) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc a b) hG
    (fun r hr => (hd r (by simpa only [interior_Icc] using hr)).hasDerivWithinAt)
    (by
      intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      have h := mul_le_mul_of_nonneg_left (hL r (Ioo_subset_Icc_self hr')) hK
      linarith [hbound r hr'])
  have h := ha (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Icc a b from ⟨hab, le_rfl⟩) hab
  simp only [G, B, intervalIntegral.integral_same, add_zero, sub_self, mul_zero,
    Real.exp_zero, mul_one] at h
  linarith
end Poincare.acI
end
section
open Set Filter
open scoped Topology Manifold ContDiff
universe u v
namespace PoincareMT.u9
variable {E : Type u} {F : Type v} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem tLb {C : Set ℝ} {K U : Set E}
    (hK : Qt K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : ℝ × E → F) (hf : Ql ℝ ∞ f (C ×ˢ U)) :
    ∃ g : ℝ × E → F, Ql ℝ ∞ g (C ×ˢ univ) ∧
      ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ EqOn g f (C ×ˢ O) := by
  obtain ⟨K', hK', hKK', hZy⟩ := exists_compact_between hK hU hKU
  have hd : Disjoint (interior K')ᶜ K :=
    disjoint_left.mpr (fun x hx hxK => hx (hKK' hxK))
  obtain ⟨eta, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E)
    isOpen_interior.isClosed_compl hK.isClosed hd (n := (⊤ : ℕ∞))
  have jh : Qj ℝ ∞ (eta : E → ℝ) := eta.contMDiff.contDiff
  let g : ℝ × E → F := fun z => eta z.2 • f z
  have hlocal : Ql ℝ ∞ g (C ×ˢ U) :=
    (jh.comp contDiff_snd).contDiffOn.smul hf
  have hg : Ql ℝ ∞ g (C ×ˢ univ) := by
    intro z hz
    by_cases hx : z.2 ∈ U
    · apply (hlocal z ⟨hz.1, hx⟩).mono_of_mem_nhdsWithin
      have hN : (univ : Set ℝ) ×ˢ U ∈ 𝓝 z :=
        (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with y hy hyU
      exact ⟨hy.1, hyU.2⟩
    · have hxK' : z.2 ∈ (interior K')ᶜ := fun h => hx (hZy (interior_subset h))
      have hzero' : g =ᶠ[𝓝 z] fun _ => (0 : F) := by
        filter_upwards [continuousAt_snd.tendsto.eventually
          (hzero.filter_mono (nhds_le_nhdsSet hxK'))] with y hy
        change eta y.2 • f y = 0
        rw [hy, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hzero').contDiffWithinAt
  obtain ⟨O, hO, hKO, d5E⟩ := mem_nhdsSet_iff_exists.mp hone
  refine ⟨g, hg, O ∩ U, hO.inter hU, fun x hx => ⟨hKO hx, hKU hx⟩,
    inter_subset_right, ?_⟩
  intro z hz
  change eta z.2 • f z = f z
  rw [d5E hz.2.1, one_smul]
end PoincareMT.u9
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.u9
theorem jp7
    {X K Y : Type*} [MetricSpace X] [Qg K] [CompactSpace K]
    [Qg Y] {f : X × K → Y} (hf : Qe f)
    {O : Set Y} (hO : IsOpen O) {x0 : X} (hx0 : ∀ y : K, f (x0, y) ∈ O) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ x : X, dist x x0 < eps → ∀ y : K, f (x, y) ∈ O := by
  have iJ : ∀ᶠ x in 𝓝 x0, ∀ y ∈ (univ : Set K), f (x, y) ∈ O :=
    isCompact_univ.eventually_forall_of_forall_eventually
      (fun y _ => hf.continuousAt.eventually (hO.mem_nhds (hx0 y)))
  obtain ⟨eps, oQ, hball⟩ := Metric.mem_nhds_iff.mp iJ
  exact ⟨eps, oQ, fun x hx y => hball hx y (mem_univ _)⟩
end PoincareMT.u9
end
section
namespace PoincareMT.u9
theorem kXR
    {E F G : Type*} [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    [Qa G] [Qb ℝ G]
    {f : E × F → G} (hf : Qj ℝ 2 f) (hc : Qq f) :
    let f1 := fun p z => (fderiv ℝ f (p, z)).comp (ContinuousLinearMap.inr ℝ E F)
    Qe (Function.uncurry f1) ∧ ∃ A B : NNReal,
      (∀ p z, Qn (fun y => f (p, y)) (f1 p z) z ∧ ‖f1 p z‖ ≤ A) ∧
      ∀ p, LipschitzWith B (f1 p) := by
  let I := ContinuousLinearMap.inr ℝ E F
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ E F
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hdf.continuous
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) hdf (by norm_num)
  let A : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨hdf.continuous.clm_comp continuous_const, A, B, ?_, ?_⟩
  · intro p z
    refine ⟨?_, ?_⟩
    · have hprod : (0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F) = I := by
        ext y <;> rfl
      simpa only [Function.comp_def, hprod] using
        (hf.differentiable (by norm_num) (p, z)).hasFDerivAt.comp z
          ((hasFDerivAt_const p z).prodMk (hasFDerivAt_id z))
    · calc
        ‖(fderiv ℝ f (p, z)).comp I‖ ≤ ‖fderiv ℝ f (p, z)‖ * ‖I‖ :=
          (fderiv ℝ f (p, z)).opNorm_comp_le I
        _ ≤ ‖fderiv ℝ f (p, z)‖ := by simpa using mul_le_mul_of_nonneg_left hI (norm_nonneg _)
        _ ≤ (A : ℝ) := (hC (p, z)).trans (le_max_left _ _)
  · intro p
    apply LipschitzWith.of_dist_le_mul
    intro z w
    have hdist : dist (p, z) (p, w) = dist z w := by
      change max (dist p p) (dist z w) = dist z w
      simp only [dist_self, max_eq_right dist_nonneg]
    rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
    calc
      _ ≤ ‖fderiv ℝ f (p, z) - fderiv ℝ f (p, w)‖ * ‖I‖ :=
        (fderiv ℝ f (p, z) - fderiv ℝ f (p, w)).opNorm_comp_le I
      _ ≤ ‖fderiv ℝ f (p, z) - fderiv ℝ f (p, w)‖ := by
        simpa using mul_le_mul_of_nonneg_left hI (norm_nonneg _)
      _ ≤ (B : ℝ) * dist z w := by
        simpa only [hdist, dist_eq_norm] using hB.dist_le_mul (p, z) (p, w)
end PoincareMT.u9
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.u9
theorem hZ3
    {E F G : Type*} [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    [Qa G] [Qb ℝ G]
    {J : Set E} (hJ : Convex ℝ J) {U : Set F} (hU : IsOpen U)
    {f : E × F → G} (hf : Ql ℝ 1 f (J ×ˢ U))
    {K : Set (E × F)} (hK : Qt K) (hKU : K ⊆ J ×ˢ U) :
    ∃ L : NNReal, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro p hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p.2 (hKU hp).2
  let D := J ×ˢ ball p.2 ε
  have aBz : D ⊆ J ×ˢ U := fun _ hx => ⟨hx.1, hball hx.2⟩
  have hpD : p ∈ D := ⟨(hKU hp).1, mem_ball_self hε⟩
  obtain ⟨L, N, hN, zO⟩ := (hf.mono aBz p hpD).exists_lipschitzOnWith
    (hJ.prod (convex_ball p.2 ε))
  have hDK : D ∈ 𝓝[K] p := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_snd.tendsto p (ball_mem_nhds p.2 hε))]
      with q hq aV6
    exact ⟨(hKU hq).1, aV6⟩
  exact ⟨L, N, (nhdsWithin_le_of_mem hDK) hN, zO⟩
end PoincareMT.u9
end
section
open scoped ENNReal
namespace PoincareMT.u9
variable {ι : Type*}
theorem oi7 (f : ι → ℂ) :
    Memℓp (fun p : ι × Fin 2 => ![(f p.1).re, (f p.1).im] p.2) 2 ↔ Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal),
    memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
  have hsq (i : ι) : (∑' j : Fin 2, ‖![(f i).re, (f i).im] j‖ ^ 2) = ‖f i‖ ^ 2 := by
    simp only [tsum_fintype, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  simp_rw [hsq]
  exact ⟨And.right, fun h => ⟨fun _ => (hasSum_fintype _).summable, h⟩⟩
noncomputable def aDm :
    lp (fun _ : ι => ℂ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ι × Fin 2 => ℝ) 2 := by
  let R : lp (fun _ : ι => ℂ) 2 → lp (fun _ : ι × Fin 2 => ℝ) 2 := fun z =>
    ⟨fun p => ![(z p.1).re, (z p.1).im] p.2, (oi7 z).mpr z.prop⟩
  let C : lp (fun _ : ι × Fin 2 => ℝ) 2 → lp (fun _ : ι => ℂ) 2 := fun u =>
    ⟨fun i => ⟨u (i, 0), u (i, 1)⟩, by
      apply (oi7 _).mp
      have heq : (fun p : ι × Fin 2 => ![u (p.1, 0), u (p.1, 1)] p.2) = u := by
        funext p
        rcases p with ⟨i, j⟩
        fin_cases j <;> rfl
      change Memℓp (fun p : ι × Fin 2 => ![u (p.1, 0), u (p.1, 1)] p.2) 2
      rw [heq]
      exact u.prop⟩
  refine
    { toFun := R
      invFun := C
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_
      norm_map' := ?_ }
  · intro z w
    apply lp.ext
    funext p
    rcases p with ⟨i, j⟩
    fin_cases j <;> rfl
  · intro r z
    apply lp.ext
    funext p
    rcases p with ⟨i, j⟩
    fin_cases j <;> simp [R]
  · intro z
    apply lp.ext
    funext i
    rfl
  · intro u
    apply lp.ext
    funext p
    rcases p with ⟨i, j⟩
    fin_cases j <;> rfl
  · intro z
    change ‖R z‖ = ‖z‖
    have hr := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (R z)
    have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) z
    have hs := (lp.memℓp (R z)).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr hc hs
    have hsq : ‖R z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [hr, hc, hs.tsum_prod]
      congr 1
      funext i
      simp only [R, tsum_fintype, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg (R z), norm_nonneg z]
theorem k0p (z : lp (fun _ : ι => ℂ) 2) (p : ι × Fin 2) :
    aDm z p = ![(z p.1).re, (z p.1).im] p.2 := rfl
theorem tGT (u : lp (fun _ : ι × Fin 2 => ℝ) 2) (i : ι) :
    aDm.symm u i = (u (i, 0) : ℂ) + Complex.I * (u (i, 1) : ℂ) := by
  change (⟨u (i, 0), u (i, 1)⟩ : ℂ) = _
  apply Complex.ext <;> simp
theorem ogX (m : ι → ℝ)
    (u v : lp (fun _ : ι => ℂ) 2) :
    (∀ i, v i = (m i : ℂ) * u i) ↔
      ∀ p : ι × Fin 2, aDm v p = m p.1 * aDm u p := by
  constructor
  · intro h p
    rcases p with ⟨i, j⟩
    fin_cases j <;> simp [k0p, h i]
  · intro h i
    apply Complex.ext
    · simpa [k0p] using h (i, 0)
    · simpa [k0p] using h (i, 1)
end PoincareMT.u9
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.u9
theorem tK0
    {E : Type*} [Qa E] [Qb ℝ E] [Qp E]
    (phi : E → (ℝ ≃o ℝ)) {z : E} {y d : ℝ} {k : ℕ∞ω} (hk : k ≠ 0)
    (jw : Qm ℝ k (fun p : E × ℝ => phi p.1 p.2) (z, (phi z).symm y))
    (hderiv : Qd (phi z) d ((phi z).symm y)) (hd : d ≠ 0) :
    Qm ℝ k (fun p : E × ℝ => (phi p.1).symm p.2) (z, y) := by
  let x := (phi z).symm y
  let H : (E × ℝ) × ℝ → ℝ := fun p => phi p.1.1 p.2 - p.1.2
  have hmap : Qm ℝ k (fun p : (E × ℝ) × ℝ => (p.1.1, p.2)) ((z, y), x) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have hH : Qm ℝ k H ((z, y), x) :=
    (jw.comp (f := fun p : (E × ℝ) × ℝ => (p.1.1, p.2))
      (g := fun p : E × ℝ => phi p.1 p.2) ((z, y), x) hmap).sub contDiffAt_fst.snd
  have hprod : (0 : ℝ →L[ℝ] E × ℝ).prod (ContinuousLinearMap.id ℝ ℝ) =
      ContinuousLinearMap.inr ℝ (E × ℝ) ℝ := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have sO : Qn (fun u => H ((z, y), u))
      ((fderiv ℝ H ((z, y), x)).comp (ContinuousLinearMap.inr ℝ (E × ℝ) ℝ)) x := by
    simpa only [Function.comp_def, hprod] using
      (hH.differentiableAt hk).hasFDerivAt.comp x
        ((hasFDerivAt_const (z, y) x).prodMk (hasFDerivAt_id x))
  have adD : Qd (fun u => H ((z, y), u)) d x := hderiv.sub_const y
  have hpartial : (fderiv ℝ H ((z, y), x)).comp
      (ContinuousLinearMap.inr ℝ (E × ℝ) ℝ) = d • ContinuousLinearMap.id ℝ ℝ := by
    rw [sO.unique adD.hasFDerivAt]
    apply ContinuousLinearMap.ext
    intro u
    change u * d = d * u
    exact mul_comm _ _
  have hinv : ((fderiv ℝ H ((z, y), x)).comp
      (ContinuousLinearMap.inr ℝ (E × ℝ) ℝ)).IsInvertible := by
    rw [hpartial]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hd, one_smul]
    · apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hd, one_smul]
  let q := hH.implicitFunction hk hinv
  have hzero : H ((z, y), x) = 0 := by
    simp only [H, x, OrderIso.apply_symm_apply, sub_self]
  have heq : (fun p : E × ℝ => (phi p.1).symm p.2) =ᶠ[𝓝 (z, y)] q := by
    have hlocal := hH.eventually_apply_implicitFunction hk hinv
    filter_upwards [hlocal] with p hp
    apply (phi p.1).injective
    rw [OrderIso.apply_symm_apply]
    have hroot : phi p.1 (q p) - p.2 = 0 := hp.trans hzero
    exact (sub_eq_zero.mp hroot).symm
  exact (hH.contDiffAt_implicitFunction hk hinv).congr_of_eventuallyEq heq
end PoincareMT.u9
end
section
open MeasureTheory Filter
namespace PoincareMT.u9
theorem jpw
    {K E F G : Type*} [Qg K] [CompactSpace K]
    [SecondCountableTopology K] [Qo K] [OpensMeasurableSpace K]
    [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    [Qa G] [Qb ℝ G]
    (mu : Measure K) (B : E →L[ℝ] F →L[ℝ] G) :
    ∃ M : C(K, E) →L[ℝ] Lp F 2 mu →L[ℝ] Lp G 2 mu,
      ‖M‖ ≤ ‖B‖ ∧ ∀ a v, ∀ᵐ x ∂mu, M a v x = B (a x) (v x) := by
  have hbound (a : C(K, E)) (v : Lp F 2 mu) (x : K) :
      ‖B (a x) (v x)‖ ≤ ‖B‖ * ‖a‖ * ‖v x‖ := by
    exact (B.le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (a.norm_coe_le_norm x) (norm_nonneg B))
        (norm_nonneg (v x)))
  have hmem (a : C(K, E)) (v : Lp F 2 mu) :
      MemLp (fun x => B (a x) (v x)) 2 mu := by
    apply (Lp.memLp v).of_le_mul
      (B.aestronglyMeasurable_comp₂ a.continuous.aestronglyMeasurable
        (Lp.memLp v).aestronglyMeasurable)
    exact Eventually.of_forall (hbound a v)
  let p (a : C(K, E)) (v : Lp F 2 mu) : Lp G 2 mu :=
    (hmem a v).toLp (fun x => B (a x) (v x))
  have hae (a : C(K, E)) (v : Lp F 2 mu) :
      ∀ᵐ x ∂mu, p a v x = B (a x) (v x) := (hmem a v).coeFn_toLp
  have hnorm (a : C(K, E)) (v : Lp F 2 mu) :
      ‖p a v‖ ≤ ‖B‖ * ‖a‖ * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hae a v] with x hx
    rw [hx]
    exact hbound a v x
  have jj7 (a b : C(K, E)) (v : Lp F 2 mu) : p (a + b) v = p a v + p b v := by
    apply Lp.ext
    filter_upwards [hae (a + b) v, hae a v, hae b v, Lp.coeFn_add (p a v) (p b v)]
      with x hab ha hb hout
    simp only [hab, hout, Pi.add_apply, ha, hb, ContinuousMap.add_apply, map_add, add_apply]
  have jnc (c : ℝ) (a : C(K, E)) (v : Lp F 2 mu) : p (c • a) v = c • p a v := by
    apply Lp.ext
    filter_upwards [hae (c • a) v, hae a v, Lp.coeFn_smul c (p a v)] with x hca ha hout
    simp only [hca, hout, Pi.smul_apply, ha, ContinuousMap.smul_apply, map_smul, smul_apply]
  have jj8 (a : C(K, E)) (v w : Lp F 2 mu) : p a (v + w) = p a v + p a w := by
    apply Lp.ext
    filter_upwards [hae a (v + w), hae a v, hae a w, Lp.coeFn_add v w,
      Lp.coeFn_add (p a v) (p a w)] with x hvw hv hw hin hout
    simp only [hvw, hout, Pi.add_apply, hv, hw, hin, map_add]
  have jnd (c : ℝ) (a : C(K, E)) (v : Lp F 2 mu) : p a (c • v) = c • p a v := by
    apply Lp.ext
    filter_upwards [hae a (c • v), hae a v, Lp.coeFn_smul c v,
      Lp.coeFn_smul c (p a v)] with x hcv hv hin hout
    simp only [hcv, hout, Pi.smul_apply, hv, hin, map_smul]
  let m := LinearMap.mk₂ ℝ p jj7 jnc jj8 jnd
  exact ⟨m.mkContinuous₂ ‖B‖ hnorm,
    m.mkContinuous₂_norm_le (norm_nonneg B) hnorm, hae⟩
end PoincareMT.u9
end
section
open Set
namespace PoincareMT.u9
theorem oiW {Z : Type*} [Qg Z]
    (phi : Z → (ℝ ≃o ℝ)) (jw : ∀ a, Qe (fun z => phi z a)) :
    Qe (fun p : Z × ℝ => (phi p.1).symm p.2) := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  constructor
  · change IsOpen {p : Z × ℝ | a < (phi p.1).symm p.2}
    simpa only [OrderIso.lt_symm_apply, Function.comp_def] using
      isOpen_lt ((jw a).comp continuous_fst) continuous_snd
  · change IsOpen {p : Z × ℝ | (phi p.1).symm p.2 < a}
    simpa only [OrderIso.symm_apply_lt, Function.comp_def] using
      isOpen_lt continuous_snd ((jw a).comp continuous_fst)
end PoincareMT.u9
end
section
open Set Filter
open scoped Topology ContDiff
theorem ofg
    {𝕜 E₁ E₂ F : Type*} [Qu 𝕜] [IsRCLikeNormedField 𝕜]
    [Qa E₁] [Qb 𝕜 E₁]
    [Qa E₂] [Qb 𝕜 E₂]
    [Qa F] [Qb 𝕜 F]
    {S : Set (E₁ × E₂)} (hS : IsOpen S) {f : E₁ → E₂ → F}
    {f₁ : E₁ → E₂ → E₁ →L[𝕜] F} {f₂ : E₁ → E₂ → E₂ →L[𝕜] F}
    (h₁ : Qh (Function.uncurry f₁) S)
    (h₂ : Qh (Function.uncurry f₂) S)
    (hd₁ : ∀ p ∈ S, Qn (fun x => f x p.2) (f₁ p.1 p.2) p.1)
    (hd₂ : ∀ p ∈ S, Qn (f p.1) (f₂ p.1 p.2) p.2) :
    Ql 𝕜 1 (Function.uncurry f) S := by
  let D : (E₁ × E₂) → (E₁ × E₂) →L[𝕜] F :=
    fun p => (f₁ p.1 p.2).coprod (f₂ p.1 p.2)
  have hD : Qh D S := h₁.continuousLinearMapCoprod h₂
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (n := 0) hS.uniqueDiffOn).mpr
  refine ⟨by simp, D, contDiffOn_zero.mpr hD, ?_⟩
  intro p hp
  have hmem : ∀ᶠ q in 𝓝 p, q ∈ S := hS.mem_nhds hp
  have he₁ : ∀ᶠ q in 𝓝 p, Qn (fun x => f x q.2) (f₁ q.1 q.2) q.1 :=
    hmem.mono (fun q hq => hd₁ q hq)
  have he₂ : ∀ᶠ q in 𝓝 p, Qn (f q.1) (f₂ q.1 q.2) q.2 :=
    hmem.mono (fun q hq => hd₂ q hq)
  exact (hasStrictFDerivAt_uncurry_coprod he₁ he₂
    (h₁.continuousAt (hS.mem_nhds hp)) (h₂.continuousAt (hS.mem_nhds hp))).hasFDerivAt
      |>.hasFDerivWithinAt
end
section
open Set TopologicalSpace
namespace PoincareMT.u9
theorem ohI
    {iota 𝕜 E : Type*} [Countable iota] [RCLike 𝕜]
    [Qa E] [Qk 𝕜 E] (b : HilbertBasis iota 𝕜 E) :
    SecondCountableTopology E := by
  have hs := ((countable_range b).isSeparable.span (R := 𝕜)).closure
  rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] at hs
  let : SeparableSpace E := isSeparable_univ_iff.mp hs
  infer_instance
end PoincareMT.u9
end
section
namespace PoincareMT.u9
theorem tLA
    {K E F G : Type*} [Qu K]
    [Qa E] [Qa F] [Qa G]
    [Qb K E] [Qb K F] [Qb K G] [Qp G]
    (S : Submodule K E) (T : Submodule K F)
    (hS : Dense (S : Set E)) (hT : Dense (T : Set F))
    (B : S →L[K] T →L[K] G) :
    ∃ gr9 : E →L[K] F →L[K] G,
      (∀ (u : S) (v : T), gr9 u v = B u v) ∧ ‖gr9‖ ≤ ‖B‖ := by
  have hTd : DenseRange T.subtypeL := hT.denseRange_val
  have hSd : DenseRange S.subtypeL := hS.denseRange_val
  have hTu : IsUniformInducing T.subtypeL :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hSu : IsUniformInducing S.subtypeL :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hTn (x : T) : ‖x‖ ≤ ((1 : NNReal) : ℝ) * ‖T.subtypeL x‖ := by
    simp only [NNReal.coe_one, one_mul]
    exact le_rfl
  have tLB (C : S →L[K] F →L[K] G) : ‖C.extend S.subtypeL‖ ≤ ‖C‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C)
    intro x
    refine hSd.induction_on x ?_ ?_
    · exact isClosed_le (C.extend S.subtypeL).continuous.norm
        (continuous_const.mul continuous_norm)
    · intro u
      rw [C.extend_eq hSd hSu]
      exact C.le_opNorm u
  let A₀ : (T →L[K] G) →ₗ[K] (F →L[K] G) :=
    { toFun := fun f => f.extend T.subtypeL
      map_add' := by
        intro f g
        apply ContinuousLinearMap.extend_unique _ hTd hTu
        ext x
        simp only [ContinuousLinearMap.comp_apply, add_apply,
          ContinuousLinearMap.extend_eq _ hTd hTu]
      map_smul' := by
        intro c f
        apply ContinuousLinearMap.extend_unique _ hTd hTu
        ext x
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.extend_eq _ hTd hTu, RingHom.id_apply] }
  have hA (f : T →L[K] G) : ‖A₀ f‖ ≤ 1 * ‖f‖ := by
    exact f.opNorm_extend_le (N := 1) (e := T.subtypeL) hTd hTn
  let A : (T →L[K] G) →L[K] (F →L[K] G) := A₀.mkContinuous 1 hA
  have bBT : ‖A‖ ≤ 1 := A₀.mkContinuous_norm_le zero_le_one hA
  let gr9 : E →L[K] F →L[K] G := (A.comp B).extend S.subtypeL
  refine ⟨gr9, ?_, ?_⟩
  · intro u v
    change ((A.comp B).extend S.subtypeL (S.subtypeL u)) v = _
    rw [ContinuousLinearMap.extend_eq _ hSd hSu]
    exact (B u).extend_eq hTd hTu v
  · have he : ‖gr9‖ ≤ ‖A.comp B‖ := tLB (A.comp B)
    calc
      ‖gr9‖ ≤ ‖A.comp B‖ := he
      _ ≤ ‖A‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right bBT (norm_nonneg B)
      _ = ‖B‖ := one_mul _
end PoincareMT.u9
end
section
open Filter Set
open scoped Topology
namespace PoincareMT.u9
theorem tLC
    {E F : Type*} [Qa E] [Qa F] [Qp F]
    (s : Set E) (hs : Dense s) (f : s → F)
    (hf : ∀ R : ℝ, 0 < R → ∃ K : NNReal,
      LipschitzOnWith K f {u : s | ‖(u : E)‖ ≤ R}) :
    ∃ gsa : E → F, Qe gsa ∧ ∀ u : s, gsa u = f u := by
  let e : s → E := Subtype.val
  have hd : IsDenseInducing e := hs.isDenseInducing_val
  have hu : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  have hc (x : E) : Cauchy (Filter.map f (Filter.comap e (𝓝 x))) := by
    let : NeBot (Filter.comap e (𝓝 x)) := hd.comap_nhds_neBot x
    have hsource : Cauchy (Filter.comap e (𝓝 x)) :=
      cauchy_nhds.comap hu.comap_uniformity.le
    obtain ⟨K, hK⟩ := hf (‖x‖ + 1) (by positivity)
    have hball : {y : E | ‖y‖ ≤ ‖x‖ + 1} ∈ 𝓝 x :=
      continuous_norm.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by linarith))
    have hle : Filter.comap e (𝓝 x) ≤ 𝓟 {u : s | ‖(u : E)‖ ≤ ‖x‖ + 1} := by
      simpa only [Filter.comap_principal, e, Set.preimage_ofPred_eq] using
        (Filter.comap_mono (m := e) (Filter.le_principal_iff.mpr hball))
    exact hsource.map_of_le hK.uniformContinuousOn hle
  have hlim (x : E) : ∃ y : F, Tendsto f (Filter.comap e (𝓝 x)) (𝓝 y) :=
    CompleteSpace.complete (hc x)
  exact ⟨hd.extend f, hd.continuous_extend_of_cauchy hc, hd.extend_eq' hlim⟩
end PoincareMT.u9
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.u9
theorem tLz
    {P E F : Type*} [Qg P] [Qa E] [Qa F]
    (G : P → E → F) (s : Set E) (hs : Dense s)
    (lP : ∀ u ∈ s, Qe (fun p => G p u))
    (zO : ∀ R : ℝ, 0 < R → ∃ K : NNReal,
      ∀ p, LipschitzOnWith K (G p) {u | ‖u‖ ≤ R}) :
    Qe (fun z : P × E => G z.1 z.2) := by
  have bVS : Equicontinuous G := by
    intro u
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨K, hK⟩ := zO (‖u‖ + 1) (by positivity)
    have hb : ∀ᶠ v : E in 𝓝 u, ‖v‖ ≤ ‖u‖ + 1 :=
      continuous_norm.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by linarith))
    have hz : Tendsto (fun v : E => (K : ℝ) * dist u v) (𝓝 u) (𝓝 0) := by
      simpa only [id_eq, dist_self, mul_zero] using
        (((continuous_const : Qe (fun _ : E => u)).dist continuous_id).const_mul
          (K : ℝ)).tendsto u
    filter_upwards [hb, hz.eventually (gt_mem_nhds hε)] with v hv hdist p
    exact lt_of_le_of_lt ((hK p).dist_le_mul u (by dsimp; linarith) v hv) hdist
  have u7 (u : E) : Qe (fun p => G p u) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hc : IsClosed {v | Tendsto (fun q => G q v) (𝓝 p) (𝓝 (G p v))} :=
      bVS.isClosed_setOfPred_tendsto (bVS.continuous p)
    exact (closure_minimal (fun v hv => (lP v hv).continuousAt) hc) (hs u)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p, u⟩
  obtain ⟨K, hK⟩ := zO (‖u‖ + 1) (by positivity)
  have hb : ∀ᶠ z : P × E in 𝓝 (p, u), ‖z.2‖ ≤ ‖u‖ + 1 :=
    continuous_snd.norm.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by linarith))
  have hbound : ∀ᶠ z : P × E in 𝓝 (p, u),
      dist (G z.1 z.2) (G p u) ≤
        (K : ℝ) * dist z.2 u + dist (G z.1 u) (G p u) := by
    filter_upwards [hb] with z hz
    exact (dist_triangle _ (G z.1 u) _).trans
      (add_le_add ((hK z.1).dist_le_mul z.2 hz u (by dsimp; linarith)) le_rfl)
  have hc : Qe (fun z : P × E =>
      (K : ℝ) * dist z.2 u + dist (G z.1 u) (G p u)) := by
    exact ((continuous_snd.dist continuous_const).const_mul _).add
      ((u7 u).comp continuous_fst |>.dist continuous_const)
  change Tendsto _ (𝓝 (p, u)) (𝓝 _)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) hbound
  simpa only [dist_self, mul_zero, add_zero] using hc.tendsto (p, u)
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped Topology
universe u
namespace intervalIntegral
variable {E : Type u} [Qa E] [Qb ℝ E]
  {μ : Measure ℝ} [NullSingletonClass μ]
  {a b : ℝ} {fn : ℕ → ℝ → E} {f : ℝ → E} {bound : ℝ → ℝ}
theorem ofF
    [Qp E]
    (hab : a ≤ b)
    (hmeas : ∀ j, AEStronglyMeasurable (fn j) (μ.restrict (Icc a b)))
    (hint : IntegrableOn bound (Icc a b) μ)
    (hbound : ∀ j, ∀ᵐ t ∂μ.restrict (Icc a b), ‖fn j t‖ ≤ bound t)
    (hlim : ∀ᵐ t ∂μ.restrict (Icc a b),
      Tendsto (fun j => fn j t) atTop (𝓝 (f t))) :
    (∀ j, Qi (fn j) μ a b) ∧
      Qi f μ a b ∧
      Qh (fun t => ∫ s in a..t, f s ∂μ) (Icc a b) ∧
      TendstoUniformlyOn (fun j t => ∫ s in a..t, fn j s ∂μ)
        (fun t => ∫ s in a..t, f s ∂μ) atTop (Icc a b) := by
  have hfm : AEStronglyMeasurable f (μ.restrict (Icc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  have hfb : ∀ᵐ t ∂μ.restrict (Icc a b), ‖f t‖ ≤ bound t := by
    filter_upwards [hlim, ae_all_iff.mpr hbound] with t ht hb
    exact le_of_tendsto ht.norm (Eventually.of_forall hb)
  have hfi : IntegrableOn f (Icc a b) μ := hint.mono' hfm hfb
  have tLL (j : ℕ) : IntegrableOn (fn j) (Icc a b) μ :=
    hint.mono' (hmeas j) (hbound j)
  have hfint : Qi f μ a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi
  have k0j (j : ℕ) : Qi (fn j) μ a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (tLL j)
  have zL : Tendsto
      (fun j => ∫ t in Icc a b, ‖fn j t - f t‖ ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (μ := μ.restrict (Icc a b))
      (F := fun j t => ‖fn j t - f t‖) (f := (0 : ℝ → ℝ))
      (fun t => 2 * bound t)
      (fun j => ((hmeas j).sub hfm).norm) (hint.const_mul 2) ?_ ?_
    · simpa only [Pi.zero_apply, MeasureTheory.integral_zero] using hdom
    · intro j
      filter_upwards [hbound j, hfb] with t hj ht
      rw [norm_norm]
      calc
        ‖fn j t - f t‖ ≤ ‖fn j t‖ + ‖f t‖ := norm_sub_le _ _
        _ ≤ bound t + bound t := add_le_add hj ht
        _ = 2 * bound t := (two_mul _).symm
    · filter_upwards [hlim] with t ht
      change Tendsto (fun j => ‖fn j t - f t‖) atTop (𝓝 (0 : ℝ))
      simpa only [sub_self, norm_zero] using
        (ht.sub (tendsto_const_nhds (x := f t))).norm
  have eo9 : Tendsto
      (fun j => ∫ t in a..b, ‖fn j t - f t‖ ∂μ) atTop (𝓝 0) := by
    simpa only [integral_of_le hab, integral_Icc_eq_integral_Ioc] using zL
  refine ⟨k0j, hfint, ?_, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · simpa only [uIcc_of_le hab] using
      continuousOn_primitive_interval (a := a) (b := b) (μ := μ) (f := f)
        (by simpa only [uIcc_of_le hab] using hfi)
  · intro ε hε
    filter_upwards [eo9.eventually (gt_mem_nhds hε)] with j hj
    intro t ht
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl ht.2
    calc
      dist (∫ s in a..t, f s ∂μ) (∫ s in a..t, fn j s ∂μ) =
          ‖∫ s in a..t, fn j s - f s ∂μ‖ := by
        rw [dist_comm, dist_eq_norm,
          integral_sub ((k0j j).mono_set hsub) (hfint.mono_set hsub)]
      _ ≤ ∫ s in a..t, ‖fn j s - f s‖ ∂μ :=
        norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in a..b, ‖fn j s - f s‖ ∂μ :=
        integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun s => norm_nonneg (fn j s - f s))
          ((k0j j).sub hfint).norm
      _ < ε := hj
end intervalIntegral
end
section
open scoped ContDiff
namespace expNegInvGlue
theorem iteratedDeriv_zero (i : ℕ) : iteratedDeriv i expNegInvGlue 0 = 0 := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
    expNegInvGlue.contDiff.contDiffAt (show (0 : ℝ) ∈ Set.Iic 0 by simp)]
  have hzero : Set.EqOn expNegInvGlue (fun _ : ℝ => (0 : ℝ)) (Set.Iic 0) :=
    fun _ hx => expNegInvGlue.zero_of_nonpos hx
  rw [iteratedDerivWithin_congr hzero (show (0 : ℝ) ∈ Set.Iic 0 by simp)]
  exact iteratedDerivWithin_fun_const_zero
theorem tCe {f : ℝ → ℝ} {x : ℝ}
    (hf : Qm ℝ ∞ f x) (hx : f x = 0) (i : ℕ) :
    iteratedDeriv i (expNegInvGlue ∘ f) x = 0 := by
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition
    expNegInvGlue.contDiff.contDiffAt hf (by exact_mod_cast le_top (a := (i : ℕ∞)))]
  simp only [hx, iteratedDeriv_zero, zero_mul, Finset.sum_const_zero]
end expNegInvGlue
end
section
open scoped ENNReal
namespace PoincareMT.u9
variable {α ι E : Type*} [Qa E]
theorem oi4 [Finite ι] (f : α × ι → E) :
    Memℓp f 2 ↔ ∀ i, Memℓp (fun a => f (a, i)) 2 := by
  let := Fintype.ofFinite ι
  simp only [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal),
    ENNReal.toReal_ofNat, Real.rpow_two]
  constructor
  · intro h
    exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp h.prod_symm |>.1
  · intro h
    have hs : Summable (fun p : ι × α => ‖f (p.2, p.1)‖ ^ 2) :=
      (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
        ⟨h, (hasSum_fintype _).summable⟩
    exact hs.prod_symm
variable [Fintype ι] (𝕜 : Type*) [Qu 𝕜] [Qb 𝕜 E]
noncomputable def aC4 :
    lp (fun _ : α × ι => E) 2 ≃L[𝕜] (ι → lp (fun _ : α => E) 2) := by
  let S : lp (fun _ : α × ι => E) 2 → (ι → lp (fun _ : α => E) 2) :=
    fun u i => ⟨fun a => u (a, i), (oi4 u).mp u.prop i⟩
  let J : (ι → lp (fun _ : α => E) 2) → lp (fun _ : α × ι => E) 2 :=
    fun v => ⟨fun p => v p.2 p.1, (oi4 _).mpr (fun i => (v i).prop)⟩
  let e : lp (fun _ : α × ι => E) 2 ≃ₗ[𝕜] (ι → lp (fun _ : α => E) 2) :=
    { toFun := S
      invFun := J
      map_add' := by intro u v; rfl
      map_smul' := by intro c u; rfl
      left_inv := by intro u; rfl
      right_inv := by intro v; rfl }
  have zQ (u : lp (fun _ : α × ι => E) 2) :
      ‖u‖ ^ 2 = ∑ i, ‖S u i‖ ^ 2 := by
    have hu := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u
    have hi (i : ι) := lp.norm_rpow_eq_tsum
      (by norm_num : 0 < (2 : ENNReal).toReal) (S u i)
    have hs := (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu hi hs
    rw [hu, ← (Equiv.prodComm ι α).tsum_eq (fun p : α × ι => ‖u p‖ ^ 2)]
    change (∑' p : ι × α, ‖u p.swap‖ ^ 2) = _
    rw [hs.prod_symm.tsum_prod, tsum_fintype]
    exact Finset.sum_congr rfl (fun i _ => (hi i).symm)
  refine e.toContinuousLinearEquivOfBounds 1 (1 + (Fintype.card ι : ℝ)) ?_ ?_
  · intro u
    change ‖S u‖ ≤ 1 * ‖u‖
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro i
    have hi : ‖S u i‖ ^ 2 ≤ ∑ j, ‖S u j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖S u j‖) (Finset.mem_univ i)
    rw [← zQ] at hi
    nlinarith [norm_nonneg (S u i), norm_nonneg u]
  · intro v
    change ‖J v‖ ≤ (1 + (Fintype.card ι : ℝ)) * ‖v‖
    have he : ‖J v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := zQ (J v)
    have hs : (∑ i, ‖v i‖ ^ 2) ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
      calc
        _ ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
        _ = _ := by simp
    have hN : 0 ≤ (Fintype.card ι : ℝ) := by positivity
    have hmul : (Fintype.card ι : ℝ) * ‖v‖ ^ 2 ≤
        ((1 + (Fintype.card ι : ℝ)) * ‖v‖) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) (sq_nonneg ‖v‖),
        mul_nonneg hN (sq_nonneg ‖v‖)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (he.trans_le (hs.trans hmul))
theorem jqa (u : lp (fun _ : α × ι => E) 2) :
    ‖u‖ ^ 2 = ∑ i, ‖aC4 𝕜 u i‖ ^ 2 := by
  have hu := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u
  have hi (i : ι) := lp.norm_rpow_eq_tsum
    (by norm_num : 0 < (2 : ENNReal).toReal) (aC4 𝕜 u i)
  have hs := (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hu hi hs
  rw [hu, ← (Equiv.prodComm ι α).tsum_eq (fun p : α × ι => ‖u p‖ ^ 2)]
  change (∑' p : ι × α, ‖u p.swap‖ ^ 2) = _
  rw [hs.prod_symm.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl (fun i _ => (hi i).symm)
theorem kZk (u : lp (fun _ : α × ι => E) 2) :
    ‖aC4 𝕜 u‖ ≤ ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro i
  have hi : ‖aC4 𝕜 u i‖ ^ 2 ≤ ∑ j, ‖aC4 𝕜 u j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖aC4 𝕜 u j‖) (Finset.mem_univ i)
  rw [← jqa] at hi
  nlinarith [norm_nonneg (aC4 𝕜 u i), norm_nonneg u]
theorem ogV (v : ι → lp (fun _ : α => E) 2) :
    ‖(aC4 𝕜).symm v‖ ≤ (1 + (Fintype.card ι : ℝ)) * ‖v‖ := by
  have he := jqa 𝕜 ((aC4 𝕜).symm v)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at he
  have hs : (∑ i, ‖v i‖ ^ 2) ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
      _ = _ := by simp
  have hN : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  have hmul : (Fintype.card ι : ℝ) * ‖v‖ ^ 2 ≤
      ((1 + (Fintype.card ι : ℝ)) * ‖v‖) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) (sq_nonneg ‖v‖),
      mul_nonneg hN (sq_nonneg ‖v‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (he.trans_le (hs.trans hmul))
end PoincareMT.u9
end
section
open Set Filter
open scoped Topology
universe u v
namespace PoincareMT.u9
variable {E : Type u} {F : Type v}
  [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
theorem tHC {S : Set E} {U : Set F}
    (hS : IsOpen S) (hU : IsOpen U) {f : E → F} {r : F → F}
    (hf : Ql ℝ 2 f S) (hr : Ql ℝ 2 r U)
    (hfU : MapsTo f S U) (hfix : ∀ y ∈ S, r (f y) = f y)
    {y : E} (hy : y ∈ S) :
    (∀ v : E, fderiv ℝ r (f y) (fderiv ℝ f y v) = fderiv ℝ f y v) ∧
    ∀ v w c : E,
      fderiv ℝ (fderiv ℝ r) (f y) (fderiv ℝ f y v) (fderiv ℝ f y w) +
        fderiv ℝ r (f y)
          (fderiv ℝ (fderiv ℝ f) y v w - fderiv ℝ f y c) =
        fderiv ℝ (fderiv ℝ f) y v w - fderiv ℝ f y c := by
  have hfd (z : E) (hz : z ∈ S) : Qn f (fderiv ℝ f z) z :=
    ((hf.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hrd (z : E) (hz : z ∈ S) : Qn r (fderiv ℝ r (f z)) (f z) :=
    ((hr.contDiffAt (hU.mem_nhds (hfU hz))).differentiableAt (by norm_num)).hasFDerivAt
  have fO (z : E) (hz : z ∈ S) :
      (fderiv ℝ r (f z)).comp (fderiv ℝ f z) = fderiv ℝ f z := by
    have heq : f =ᶠ[𝓝 z] r ∘ f := by
      filter_upwards [hS.mem_nhds hz] with x hx
      exact (hfix x hx).symm
    exact (((hrd z hz).comp z (hfd z hz)).congr_of_eventuallyEq heq).unique (hfd z hz)
  have happ (z : E) (hz : z ∈ S) (v : E) :
      fderiv ℝ r (f z) (fderiv ℝ f z v) = fderiv ℝ f z v :=
    congrArg (fun L : E →L[ℝ] F => L v) (fO z hz)
  refine ⟨happ y hy, ?_⟩
  intro v w c
  have kYI : Qn (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    (((hf.contDiffAt (hS.mem_nhds hy)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have kZM : Qn (fderiv ℝ r) (fderiv ℝ (fderiv ℝ r) (f y)) (f y) :=
    (((hr.contDiffAt (hU.mem_nhds (hfU hy))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hw : Qn (fun z => fderiv ℝ f z w)
      ((fderiv ℝ (fderiv ℝ f) y).flip w) y := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      kYI.clm_apply (hasFDerivAt_const w y)
  have heq : (fun z => fderiv ℝ f z w) =ᶠ[𝓝 y]
      (fun z => fderiv ℝ r (f z) (fderiv ℝ f z w)) := by
    filter_upwards [hS.mem_nhds hy] with z hz
    exact (happ z hz w).symm
  have kJ := congrArg (fun L : E →L[ℝ] F => L v)
    ((((kZM.comp y (hfd y hy)).clm_apply hw).congr_of_eventuallyEq heq).unique hw)
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply] at kJ
  rw [add_comm] at kJ
  rw [map_sub, happ y hy c, ← add_sub_assoc, kJ]
end PoincareMT.u9
end
section
open Filter Set
open scoped ContDiff Topology
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem HasDerivAt.piecewise_Iic {f g : ℝ → E} {c : ℝ} {v : E}
    (hf : Qd f v c) (hg : Qd g v c) (hfg : f c = g c) :
    Qd ((Iic c).piecewise f g) v c := by
  have hl : HasDerivWithinAt ((Iic c).piecewise f g) v (Iic c) c :=
    hf.hasDerivWithinAt.congr_of_mem (fun y hy => by simp [hy]) (by simp)
  have hr : HasDerivWithinAt ((Iic c).piecewise f g) v (Ici c) c := by
    apply hg.hasDerivWithinAt.congr_of_mem _ (by simp)
    intro y hy
    by_cases hle : y ≤ c
    · have hyc : y = c := le_antisymm hle hy
      subst y
      simp [hfg]
    · simp [hle]
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
theorem tLn
    {f g : ℝ → E} {c : ℝ} (k : ℕ)
    (hf : Qm ℝ k f c) (hg : Qm ℝ k g c)
    (nQ : ∀ i ≤ k, iteratedDeriv i f c = iteratedDeriv i g c) :
    Qm ℝ k ((Iic c).piecewise f g) c := by
  induction k generalizing f g with
  | zero =>
      obtain ⟨u, hu, hfu⟩ := contDiffAt_zero.mp hf
      obtain ⟨v, hv, hgv⟩ := contDiffAt_zero.mp hg
      have hfg : f c = g c := by simpa only [iteratedDeriv_zero] using nQ 0 le_rfl
      refine contDiffAt_zero.mpr ⟨u ∩ v, inter_mem hu hv, ?_⟩
      apply ContinuousOn.piecewise
      · intro y hy
        have hyc : y = c := by simpa only [frontier_Iic, mem_singleton_iff] using hy.2
        simpa only [hyc] using hfg
      · exact hfu.mono (fun _ hy => hy.1.1)
      · exact hgv.mono (fun _ hy => hy.1.2)
  | succ k ih =>
      have hf' : ContDiffAt ℝ k (deriv f) c := hf.derivWithin (by simp)
      have hg' : ContDiffAt ℝ k (deriv g) c := hg.derivWithin (by simp)
      have hj' (i : ℕ) (hi : i ≤ k) :
          iteratedDeriv i (deriv f) c = iteratedDeriv i (deriv g) c := by
        simpa only [iteratedDeriv_succ'] using nQ (i + 1) (Nat.succ_le_succ hi)
      let d : ℝ → E := (Iic c).piecewise (deriv f) (deriv g)
      have hd : Qm ℝ k d c := ih hf' hg' hj'
      have hvalue : f c = g c := by
        simpa only [iteratedDeriv_zero] using nQ 0 (Nat.zero_le _)
      have fO : deriv f c = deriv g c := by
        simpa only [iteratedDeriv_one] using nQ 1 (Nat.succ_le_succ (Nat.zero_le _))
      have iJ : ∀ᶠ y in 𝓝 c, Qd ((Iic c).piecewise f g) (d y) y := by
        filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
        have hfd := (hfy.differentiableAt (by simp)).hasDerivAt
        have hgd := (hgy.differentiableAt (by simp)).hasDerivAt
        rcases lt_trichotomy y c with hlt | heq | hgt
        · have he : (Iic c).piecewise f g =ᶠ[𝓝 y] f := by
            filter_upwards [Iio_mem_nhds hlt] with z hz
            simp [(show z < c from hz).le]
          simpa only [d, piecewise, mem_Iic, if_pos hlt.le] using
            hfd.congr_of_eventuallyEq he
        · subst y
          have gr5 : HasDerivAt g (deriv f c) c := by rw [fO]; exact hgd
          simpa only [d, piecewise, mem_Iic, if_pos le_rfl] using
            hfd.piecewise_Iic gr5 hvalue
        · have he : (Iic c).piecewise f g =ᶠ[𝓝 y] g := by
            filter_upwards [Ioi_mem_nhds hgt] with z hz
            simp [not_le.mpr (show c < z from hz)]
          simpa only [d, piecewise, mem_Iic, if_neg (not_le.mpr hgt)] using
            hgd.congr_of_eventuallyEq he
      apply contDiffAt_succ_iff_hasFDerivAt.mpr
      refine ⟨fun y => ContinuousLinearMap.toSpanSingleton ℝ (d y),
        ⟨{y | Qd ((Iic c).piecewise f g) (d y) y}, iJ,
          fun _ hy => hy.hasFDerivAt⟩, ?_⟩
      exact (ContinuousLinearMap.toSpanSingletonLIE ℝ E).contDiff.contDiffAt.comp c hd
theorem tK4
    {f g : ℝ → E} {c : ℝ}
    (hf : Qm ℝ ∞ f c) (hg : Qm ℝ ∞ g c)
    (nQ : ∀ i : ℕ, iteratedDeriv i f c = iteratedDeriv i g c) :
    Qm ℝ ∞ ((Iic c).piecewise f g) c := by
  apply contDiffAt_infty.mpr
  intro k
  exact tLn k
    (hf.of_le (by exact_mod_cast le_top (a := (k : ℕ∞))))
    (hg.of_le (by exact_mod_cast le_top (a := (k : ℕ∞)))) (fun i _ => nQ i)
theorem oiM
    {G : ℝ → E} {phi : ℝ → ℝ} {c : ℝ}
    (hG : Qm ℝ ∞ G (phi c)) (jw : Qm ℝ ∞ phi c)
    (hflat : ∀ i : ℕ, 0 < i → iteratedDeriv i phi c = 0)
    {i : ℕ} (hi : 0 < i) : iteratedDeriv i (G ∘ phi) c = 0 := by
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition hG jw
    (by exact_mod_cast le_top (a := (i : ℕ∞)))]
  apply Finset.sum_eq_zero
  intro p _
  have hz : (∏ j, iteratedDeriv (p.partSize j) phi c) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, p.length_pos hi⟩)
      (hflat _ (p.partSize_pos _))
  rw [hz, zero_smul]
end
section
noncomputable section
open MeasureTheory
namespace PoincareMT
def aKa (b x : ℝ) : ℝ :=
  (Real.sqrt (Real.pi / b))⁻¹ * Real.exp (-b * x ^ 2)
theorem eLF {b : ℝ} (hb : 0 < b) (x : ℝ) :
    0 < aKa b x := by
  unfold aKa
  positivity
theorem jqp {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, aKa b x = 1 := by
  have hs : Real.sqrt (Real.pi / b) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (div_pos Real.pi_pos hb))
  unfold aKa
  rw [integral_const_mul, integral_gaussian]
  exact inv_mul_cancel₀ hs
theorem jqr {b x : ℝ} :
  Qd (fun y ↦ aKa b y)
      ((-2 * b * x) * aKa b x) x := by
  let c : ℝ := (Real.sqrt (Real.pi / b))⁻¹
  have hq : Qd (fun y : ℝ ↦ -b * y ^ 2) (-2 * b * x) x := by
    have h := (hasDerivAt_const x (-b)).mul ((hasDerivAt_id x).pow 2)
    have hf : ((fun z : ℝ => -b) * (id ^ 2)) = (fun y : ℝ => -b * y ^ 2) := by
      funext y
      simp [pow_two]
    rw [hf] at h
    apply h.congr_deriv
    simp only [id_eq, Nat.cast_ofNat, zero_mul, zero_add, Nat.add_one_sub_one,
      pow_one, mul_one]
    ring
  have hq' : Qd (fun y : ℝ ↦ -2 * b * y) (-2 * b) x := by
    have h := (hasDerivAt_const x (-2 * b)).mul (hasDerivAt_id x)
    have hf : ((fun z : ℝ => -2 * b) * id) = (fun y : ℝ => -2 * b * y) := by
      funext y
      rfl
    rw [hf] at h
    simpa using h
  have he : Qd (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) * (-2 * b * x)) x := by
    simpa only [Function.comp_def] using hq.exp
  have hc : Qd (fun _ : ℝ ↦ c) 0 x := hasDerivAt_const x c
  have h := hc.mul he
  have hf : ((fun _ : ℝ => c) * (fun y : ℝ => Real.exp (-b * y ^ 2))) =
      (fun y : ℝ => aKa b y) := by
    funext y
    rfl
  rw [hf] at h
  apply h.congr_deriv
  dsimp [aKa, c]
  ring
end PoincareMT
end
end
section
open Filter
open scoped Topology ContDiff
universe u v
namespace PoincareMT.u9
variable {A : Type u} [Qa A] [Qb ℝ A]
  {E : Type v} [Qa E] [Qk ℝ E]
theorem ogm
    {k : WithTop ℕ∞} (hk : k ≠ 0) {phi : A → ℝ} {f : ℝ → E} {x : A}
    (jw : Qx phi x) (hf : Qm ℝ k f (phi x))
    (hder : deriv f (phi x) ≠ 0) (hcomp : Qm ℝ k (f ∘ phi) x) :
    Qm ℝ k phi x := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ (deriv f (phi x))
  let g : ℝ → ℝ := fun y => ell (f y)
  have hg : Qm ℝ k g (phi x) := ell.contDiff.contDiffAt.comp (phi x) hf
  have hd : Qd g (ell (deriv f (phi x))) (phi x) :=
    ell.hasFDerivAt.comp_hasDerivAt (phi x) ((hf.differentiableAt hk).hasDerivAt)
  have hne : ell (deriv f (phi x)) ≠ 0 := inner_self_ne_zero.mpr hder
  have hge := hd.hasFDerivAt_equiv hne
  have hscalar : Qm ℝ k (fun z => g (phi z)) x :=
    ell.contDiff.contDiffAt.comp x hcomp
  have hleft : ∀ᶠ y in 𝓝 (phi x), hg.localInverse hge hk (g y) = y :=
    (hg.hasStrictFDerivAt' hge hk).eventually_left_inverse
  have heq : (fun z => hg.localInverse hge hk (g (phi z))) =ᶠ[𝓝 x] phi :=
    jw.eventually hleft
  exact ((hg.to_localInverse hge hk).comp x hscalar).congr_of_eventuallyEq heq.symm
end PoincareMT.u9
end
section
open scoped ContDiff RealInnerProductSpace
namespace PoincareMT.u9
theorem tKT
    {E : Type*} [Qa E] [Qk ℝ E]
    {u r : ℝ → E} (hu : Qj ℝ 2 u) (hr : Qj ℝ ∞ r)
    (hnormal : ∀ x, ⟪u x, deriv r x⟫ = 0) (x : ℝ) :
    ⟪deriv (deriv u) x, deriv r x⟫ =
      -2 * ⟪deriv u x, deriv (deriv r) x⟫ -
        ⟪u x, deriv (deriv (deriv r)) x⟫ := by
  have hr1 : Qj ℝ ∞ (deriv r) := (contDiff_infty_iff_deriv.mp hr).2
  have hr2 : Qj ℝ ∞ (deriv (deriv r)) := (contDiff_infty_iff_deriv.mp hr1).2
  have hu0 (y : ℝ) := (hu.differentiable (by norm_num) y).hasDerivAt
  have hu1 (y : ℝ) := (hu.differentiable_deriv_two y).hasDerivAt
  have oiT (y : ℝ) := (hr1.differentiable (by simp) y).hasDerivAt
  have jqN (y : ℝ) := (hr2.differentiable (by simp) y).hasDerivAt
  have fO (y : ℝ) :
      ⟪u y, deriv (deriv r) y⟫ + ⟪deriv u y, deriv r y⟫ = 0 := by
    have hd := (hu0 y).inner ℝ (oiT y)
    have heq : (fun z => ⟪u z, deriv r z⟫) = fun _ => (0 : ℝ) := funext hnormal
    rw [heq] at hd
    exact hd.unique (hasDerivAt_const y 0)
  have hd : Qd
      (fun y => ⟪u y, deriv (deriv r) y⟫ + ⟪deriv u y, deriv r y⟫)
      ((⟪u x, deriv (deriv (deriv r)) x⟫ + ⟪deriv u x, deriv (deriv r) x⟫) +
        (⟪deriv u x, deriv (deriv r) x⟫ + ⟪deriv (deriv u) x, deriv r x⟫)) x :=
    ((hu0 x).inner ℝ (jqN x)).fun_add ((hu1 x).inner ℝ (oiT x))
  have heq :
      (fun y => ⟪u y, deriv (deriv r) y⟫ + ⟪deriv u y, deriv r y⟫) =
        fun _ => (0 : ℝ) := funext fO
  rw [heq] at hd
  have hzero := hd.unique (hasDerivAt_const x 0)
  linarith only [hzero]
end PoincareMT.u9
end
section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.u9
variable {E F : Type*} [Qa E] [Qk ℝ E] [Qp E]
  [Qa F] [Qk ℝ F] [Qp F]
theorem tLw {f : E → F} {c : E}
    (hf : Qm ℝ 2 f c) :
    Qn (fun p : F × E => (fderiv ℝ f p.2).adjoint (p.1 - f p.2))
      ((fderiv ℝ f c).adjoint.comp
        (ContinuousLinearMap.fst ℝ F E -
          (fderiv ℝ f c).comp (ContinuousLinearMap.snd ℝ F E))) (f c, c) := by
  let ad : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hdf : Qs ℝ (fun p : F × E => ad (fderiv ℝ f p.2)) (f c, c) :=
    ad.differentiableAt.comp _
      (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).comp _
        differentiableAt_snd)
  have hr : Qn (fun p : F × E => p.1 - f p.2)
      (ContinuousLinearMap.fst ℝ F E -
        (fderiv ℝ f c).comp (ContinuousLinearMap.snd ℝ F E)) (f c, c) :=
    hasFDerivAt_fst.sub
      ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp _ hasFDerivAt_snd)
  convert! hdf.hasFDerivAt.clm_apply hr using 1
  simp only [sub_self, map_zero, add_zero, ad]
  rfl
theorem tLx [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} {c : E} (hs : IsOpen s) (hc : c ∈ s)
    (hf : Ql ℝ ∞ f s) (hinj : Function.Injective (fderiv ℝ f c)) :
    ∃ W : Set F, ∃ V : Set E, ∃ g : F → E,
      IsOpen W ∧ f c ∈ W ∧ IsOpen V ∧ c ∈ V ∧ V ⊆ s ∧
      g (f c) = c ∧ MapsTo g W V ∧ Ql ℝ ∞ g W ∧
      (∀ z ∈ W, (fderiv ℝ f (g z)).adjoint (z - f (g z)) = 0) ∧
      ∀ z ∈ W, ∀ u ∈ V, (fderiv ℝ f u).adjoint (z - f u) = 0 → u = g z := by
  let A := fderiv ℝ f c
  let K := A.adjoint.comp A
  have hKi : Function.Injective K := A.adjoint_comp_self_injective_iff.mpr hinj
  let J : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo K.toLinearMap hKi).toContinuousLinearEquiv
  let fst := ContinuousLinearMap.fst ℝ F E
  let snd := ContinuousLinearMap.snd ℝ F E
  let B0 := fst.prod (A.adjoint.comp (fst - A.comp snd))
  let C0 := fst.prod (J.symm.toContinuousLinearMap.comp (A.adjoint.comp fst - snd))
  have hleft : Function.LeftInverse C0 B0 := by
    intro q
    apply Prod.ext
    · rfl
    · change J.symm (A.adjoint q.1 - A.adjoint (q.1 - A q.2)) = q.2
      rw [map_sub A.adjoint, sub_sub_cancel]
      exact J.symm_apply_apply q.2
  have hright : Function.RightInverse C0 B0 := by
    intro q
    apply Prod.ext
    · rfl
    · change A.adjoint (q.1 - A (J.symm (A.adjoint q.1 - q.2))) = q.2
      rw [map_sub]
      change A.adjoint q.1 - J (J.symm (A.adjoint q.1 - q.2)) = q.2
      rw [J.apply_symm_apply, sub_sub_cancel]
  let B := ContinuousLinearEquiv.equivOfInverse B0 C0 hleft hright
  let P (q : F × E) := (fderiv ℝ f q.2).adjoint (q.1 - f q.2)
  let H (q : F × E) := (q.1, P q)
  let S : Set (F × E) := univ ×ˢ s
  let p : F × E := (f c, c)
  have hS : IsOpen S := isOpen_univ.prod hs
  have hpS : p ∈ S := ⟨mem_univ _, hc⟩
  let ad : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hfs : Ql ℝ ∞ (fun q : F × E => f q.2) S :=
    hf.comp contDiffOn_snd (fun _ hq => hq.2)
  have hdf : Ql ℝ ∞ (fun q : F × E => fderiv ℝ f q.2) S :=
    (hf.fderiv_of_isOpen hs (by simp)).comp contDiffOn_snd (fun _ hq => hq.2)
  have hP : Ql ℝ ∞ P S := by
    convert! (ad.contDiff.comp_contDiffOn hdf).clm_apply (contDiffOn_fst.sub hfs) using 1
  have hH : Ql ℝ ∞ H S := contDiffOn_fst.prodMk hP
  have hHp : Qm ℝ ∞ H p := hH.contDiffAt (hS.mem_nhds hpS)
  have hB : Qn H (B : F × E →L[ℝ] F × E) p := by
    convert! hasFDerivAt_fst.prodMk (tLw
      ((hf.contDiffAt (hs.mem_nhds hc)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))) using 1
  let h := hHp.toOpenPartialHomeomorph H hB (by simp)
  have hcoe : (h : (F × E) → F × E) = H := rfl
  have hp : p ∈ h.source := hHp.mem_toOpenPartialHomeomorph_source hB (by simp)
  have hbase : h p = (f c, 0) := by
    change (f c, (fderiv ℝ f c).adjoint (f c - f c)) = (f c, 0)
    rw [sub_self, map_zero]
  have oiV : h.symm (f c, 0) = p := by rw [← hbase, h.left_inv hp]
  have htarget : (f c, 0) ∈ h.target := hbase ▸ h.map_source hp
  have tLy : Qx (fderiv ℝ H) p :=
    (hH.continuousOn_fderiv_of_isOpen hS (by simp)).continuousAt (hS.mem_nhds hpS)
  have hInv : {q | ∃ e : (F × E) ≃L[ℝ] (F × E), e.toContinuousLinearMap = fderiv ℝ H q}
      ∈ 𝓝 p := by
    change (fderiv ℝ H) ⁻¹' range
      (fun e : (F × E) ≃L[ℝ] (F × E) => e.toContinuousLinearMap) ∈ 𝓝 p
    apply tLy.preimage_mem_nhds
    rw [hB.fderiv]
    exact B.nhds
  obtain ⟨O, b0w, hO, hpO⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hInv (Filter.inter_mem (h.open_source.mem_nhds hp) (hS.mem_nhds hpS)))
  obtain ⟨W0, V, hW0, jqS, hV, hcV, hprod⟩ := mem_nhds_prod_iff'.mp (hO.mem_nhds hpO)
  let T := h.target ∩ h.symm ⁻¹' (O ∩ (univ ×ˢ V))
  have hT : IsOpen T := h.isOpen_inter_preimage_symm (hO.inter (isOpen_univ.prod hV))
  have hpT : (f c, 0) ∈ T := by
    refine ⟨htarget, ?_⟩
    change h.symm (f c, 0) ∈ O ∩ (univ ×ˢ V)
    rw [oiV]
    exact ⟨hpO, mem_univ _, hcV⟩
  let W := W0 ∩ (fun z : F => (z, (0 : E))) ⁻¹' T
  let g (z : F) := (h.symm (z, 0)).2
  have hW : IsOpen W := hW0.inter (hT.preimage (continuous_id.prodMk continuous_const))
  have hcW : f c ∈ W := ⟨jqS, hpT⟩
  have hVs : V ⊆ s := by
    intro u hu
    exact (b0w (hprod (show (f c, u) ∈ W0 ×ˢ V from ⟨jqS, hu⟩))).2.2.2
  have cHc : g (f c) = c := congrArg Prod.snd oiV
  have hgV : MapsTo g W V := fun _ hz => hz.2.2.2.2
  have bR6 : Ql ℝ ∞ g W := by
    intro z hz
    have hqO : h.symm (z, 0) ∈ O := hz.2.2.1
    have hqS : h.symm (z, 0) ∈ S := (b0w hqO).2.2
    have hHq := hH.contDiffAt (hS.mem_nhds hqS)
    obtain ⟨e, he⟩ := (b0w hqO).1
    have hqe : Qn h e.toContinuousLinearMap (h.symm (z, 0)) := by
      rw [hcoe, he]
      exact (hHq.differentiableAt (by simp)).hasFDerivAt
    have hi := h.contDiffAt_symm (f₀' := e) hz.2.1 hqe
      (by simpa only [hcoe] using hHq)
    exact (contDiffAt_snd.comp z
      (hi.comp z (contDiffAt_id.prodMk contDiffAt_const))).contDiffWithinAt
  have aFj (z : F) (hz : z ∈ W) : P (z, g z) = 0 := by
    have bN6 : H (h.symm (z, 0)) = (z, 0) := h.right_inv hz.2.1
    have hfst : (h.symm (z, 0)).1 = z := congrArg Prod.fst bN6
    have hsnd : P (h.symm (z, 0)) = 0 := congrArg Prod.snd bN6
    have hpair : (z, g z) = h.symm (z, 0) := Prod.ext hfst.symm rfl
    rw [hpair]
    exact hsnd
  refine ⟨W, V, g, hW, hcW, hV, hcV, hVs, cHc, hgV, bR6, aFj, ?_⟩
  intro z hz u hu aqb
  have hzu : (z, u) ∈ h.source := (b0w (hprod ⟨hz.1, hu⟩)).2.1
  have hvalue : h (z, u) = (z, 0) := by
    change (z, P (z, u)) = (z, 0)
    rw [show P (z, u) = 0 from aqb]
  have wL := h.left_inv hzu
  rw [hvalue] at wL
  exact (congrArg Prod.snd wL).symm
end PoincareMT.u9
end
section
open scoped Manifold ContDiff
theorem IsLocalDiffeomorphAt.jqR
    {K : Type*} [Qu K]
    {E F G : Type*} [Qa E] [Qb K E]
    [Qa F] [Qb K F] [Qa G] [Qb K G]
    {H H' H'' : Type*} [Qg H] [Qg H'] [Qg H'']
    {I : ModelWithCorners K E H} {J : ModelWithCorners K F H'}
    {J' : ModelWithCorners K G H''}
    {A B C : Type*} [Qg A] [ChartedSpace H A]
    [Qg B] [ChartedSpace H' B] [Qg C] [ChartedSpace H'' C]
    {f : A → B} {p : B → C} {x : A} {m k : WithTop ℕ∞}
    (hp : IsLocalDiffeomorphAt J J' k p (f x)) (hmk : m ≤ k)
    (hf : Qx f x) (hcomp : ContMDiffAt I J' m (p ∘ f) x) :
    ContMDiffAt I J m f x := by
  have h := (hp.localInverse_contMDiffAt.of_le hmk).comp x hcomp
  apply h.congr_of_eventuallyEq
  exact (hp.localInverse_eventuallyEq_left.comp_tendsto hf).symm
end
section
open scoped BigOperators
namespace PoincareMT
structure aMr (k : Nat) where
  order : Nat
  test : Fin (k + order)
  jet : Fin (k + order) -> Nat
namespace aMr
def weight {k : Nat} (A : aMr k) : Nat :=
  A.order + Finset.sum
    ((Finset.univ : Finset (Fin (k + A.order))).erase A.test) A.jet
def h1J {k : Nat} (A : aMr k) :
    aMr k :=
  { order := A.order + 1
    test := A.test.succ
    jet := Fin.cons 0 A.jet }
def cHd {k : Nat} (A : aMr k)
    (i : Fin (k + A.order)) : aMr k :=
  { order := A.order
    test := A.test
    jet := Function.update A.jet i (A.jet i + 1) }
noncomputable def cZz {k : Nat}
    (A : aMr k) : List (aMr k) :=
  A.h1J ::
    (((Finset.univ : Finset (Fin (k + A.order))).erase A.test).toList.map
      A.cHd)
end aMr
noncomputable def b9T {k : Nat}
    (P : List (Int × aMr k)) :
    List (Int × aMr k) :=
  P.flatMap (fun q => q.2.cZz.map (fun A => (q.1, A)))
def aLh {k : Nat}
    (P : List (Int × aMr k)) : Nat :=
  (P.map (fun q => q.1.natAbs)).sum
theorem aMr.jqV
    {k : Nat} (A : aMr k) :
    A.cZz.length = k + A.order ∧
      ∀ B ∈ A.cZz,
        B.weight = A.weight + 1 ∧
        A.order ≤ B.order ∧ B.order ≤ A.order + 1 := by
  classical
  have bb3 : A.h1J.weight = A.weight + 1 := by
    have hold := Finset.sum_erase_add Finset.univ A.jet
      (Finset.mem_univ A.test)
    have hnew := Finset.sum_erase_add Finset.univ (Fin.cons 0 A.jet)
      (Finset.mem_univ A.test.succ)
    rw [Fin.sum_univ_succ] at hnew
    simp only [Fin.cons_zero, Fin.cons_succ, zero_add] at hnew
    have hsum :
        Finset.sum (Finset.univ.erase A.test.succ) (Fin.cons 0 A.jet) =
          Finset.sum (Finset.univ.erase A.test) A.jet :=
      Nat.add_right_cancel (hnew.trans hold.symm)
    change A.order + 1 +
        Finset.sum (Finset.univ.erase A.test.succ) (Fin.cons 0 A.jet) =
      A.order + Finset.sum (Finset.univ.erase A.test) A.jet + 1
    rw [hsum]
    omega
  have aFt (i : Fin (k + A.order)) (hi : i ∈ Finset.univ.erase A.test) :
      (A.cHd i).weight = A.weight + 1 := by
    let s := (Finset.univ : Finset (Fin (k + A.order))).erase A.test
    have hold := Finset.sum_erase_add s A.jet hi
    have hnew := Finset.sum_erase_add s (Function.update A.jet i (A.jet i + 1)) hi
    have aap :
        Finset.sum (s.erase i) (Function.update A.jet i (A.jet i + 1)) =
          Finset.sum (s.erase i) A.jet := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    rw [aap] at hnew
    simp only [Function.update_self] at hnew
    have hsum : Finset.sum s (Function.update A.jet i (A.jet i + 1)) =
        Finset.sum s A.jet + 1 := by
      calc
        _ = Finset.sum (s.erase i) A.jet + (A.jet i + 1) := hnew.symm
        _ = (Finset.sum (s.erase i) A.jet + A.jet i) + 1 :=
          (Nat.add_assoc _ _ _).symm
        _ = Finset.sum s A.jet + 1 := congrArg (fun n => n + 1) hold
    change A.order + Finset.sum s (Function.update A.jet i (A.jet i + 1)) =
      A.order + Finset.sum s A.jet + 1
    rw [hsum]
    omega
  constructor
  · have mo := A.test.isLt
    simp only [cZz, List.length_cons, List.length_map,
      Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ A.test),
      Finset.card_univ, Fintype.card_fin]
    omega
  · intro B hB
    rcases List.mem_cons.mp hB with rfl | hB
    · exact ⟨bb3, Nat.le_succ _, le_rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
      exact ⟨aFt i (Finset.mem_toList.mp hi), le_rfl, Nat.le_succ _⟩
theorem oi5
    {k : Nat} (P : List (Int × aMr k))
    {w d N : Nat}
    (aiL : ∀ q ∈ P, q.2.weight = w)
    (horder : ∀ q ∈ P, q.2.order ≤ d)
    (hrank : ∀ q ∈ P, k + q.2.order ≤ N) :
    (∀ q ∈ b9T P,
      q.2.weight = w + 1 ∧ q.2.order ≤ d + 1) ∧
    aLh (b9T P) =
      (P.map (fun q => q.1.natAbs * (k + q.2.order))).sum ∧
    aLh (b9T P) ≤
      N * aLh P := by
  classical
  have dlZ (z : Int) (L : List (aMr k)) :
      aLh (L.map (fun A => (z, A))) = z.natAbs * L.length := by
    induction L with
    | nil => simp [aLh]
    | cons A L ih =>
      change z.natAbs + aLh (L.map (fun B => (z, B))) =
        z.natAbs * (L.length + 1)
      rw [ih, Nat.mul_add, Nat.mul_one]
      exact Nat.add_comm _ _
  have happend (L Q : List (Int × aMr k)) :
      aLh (L ++ Q) =
        aLh L + aLh Q := by
    simp only [aLh, List.map_append, List.sum_append]
  have al5 (Q : List (Int × aMr k)) :
      aLh (b9T Q) =
        (Q.map (fun q => q.1.natAbs * (k + q.2.order))).sum := by
    induction Q with
    | nil => rfl
    | cons q Q ih =>
      change aLh
        (q.2.cZz.map (fun A => (q.1, A)) ++
          b9T Q) = _
      rw [happend, dlZ, q.2.jqV.1, ih]
      rfl
  have hbound (Q : List (Int × aMr k))
      (oi6 : ∀ q ∈ Q, k + q.2.order ≤ N) :
      (Q.map (fun q => q.1.natAbs * (k + q.2.order))).sum ≤
        N * aLh Q := by
    induction Q with
    | nil => simp [aLh]
    | cons q Q ih =>
      have hq : q.1.natAbs * (k + q.2.order) ≤ N * q.1.natAbs := by
        simpa only [Nat.mul_comm] using
          Nat.mul_le_mul_left q.1.natAbs (oi6 q (List.mem_cons_self))
      have htail := ih (fun r hr => oi6 r (List.mem_cons_of_mem q hr))
      simpa only [aLh, List.map_cons, List.sum_cons,
        Nat.mul_add] using Nat.add_le_add hq htail
  refine ⟨?_, al5 P, (al5 P).trans_le (hbound P hrank)⟩
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hq
  have hspec := r.2.jqV.2 A hA
  exact ⟨hspec.1.trans (congrArg (fun v => v + 1) (aiL r hr)),
    hspec.2.2.trans (Nat.add_le_add_right (horder r hr) 1)⟩
end PoincareMT
end
section
theorem HasDerivAt.tCI {f : ℝ → ℝ} {f' x A B : ℝ}
    (hf : Qd f f' x) (hB : B ≠ 0) :
    Qd (fun s => f s / Real.sqrt (A ^ 2 * f s ^ 2 + B ^ 2))
      (B ^ 2 * f' / Real.sqrt (A ^ 2 * f x ^ 2 + B ^ 2) ^ 3) x := by
  have hD : 0 < A ^ 2 * f x ^ 2 + B ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg A) (sq_nonneg (f x)))
      (sq_pos_of_ne_zero hB)
  have hr := Real.sqrt_pos.mpr hD
  have hs := Real.sq_sqrt hD.le
  have hroot : Qd (fun s => Real.sqrt (A ^ 2 * f s ^ 2 + B ^ 2))
      (A ^ 2 * f x * f' / Real.sqrt (A ^ 2 * f x ^ 2 + B ^ 2)) x := by
    convert HasDerivAt.sqrt (((hf.pow 2).const_mul (A ^ 2)).add_const (B ^ 2))
      hD.ne' using 1
    · ext s
      simp only [Pi.pow_apply]
    · simp only [Pi.pow_apply]
      field_simp
      ring
  apply (hf.div hroot hr.ne').congr_deriv
  field_simp
  rw [hs]
  ring
theorem HasDerivAt.tCJ {f : ℝ → ℝ} {f' x A B : ℝ}
    (hf : Qd f f' x) (hB : B ≠ 0) :
    Qd (fun s => B / Real.sqrt (A ^ 2 * f s ^ 2 + B ^ 2))
      (-(A ^ 2 * B * f x * f') / Real.sqrt (A ^ 2 * f x ^ 2 + B ^ 2) ^ 3) x := by
  have hD : 0 < A ^ 2 * f x ^ 2 + B ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg A) (sq_nonneg (f x)))
      (sq_pos_of_ne_zero hB)
  have hr := Real.sqrt_pos.mpr hD
  have hroot : Qd (fun s => Real.sqrt (A ^ 2 * f s ^ 2 + B ^ 2))
      (A ^ 2 * f x * f' / Real.sqrt (A ^ 2 * f x ^ 2 + B ^ 2)) x := by
    convert HasDerivAt.sqrt (((hf.pow 2).const_mul (A ^ 2)).add_const (B ^ 2))
      hD.ne' using 1
    · ext s
      simp only [Pi.pow_apply]
    · simp only [Pi.pow_apply]
      field_simp
      ring
  apply ((hasDerivAt_const x B).div hroot hr.ne').congr_deriv
  field_simp
  ring
end
section
open Set
open scoped ContDiff
theorem ContDiffOn.tDM
    {𝕜 E V W : Type*} [Qu 𝕜]
    [Qa E] [Qb 𝕜 E]
    [Qa V] [Qb 𝕜 V]
    [Qa W] [Qb 𝕜 W]
    {m n : ℕ∞ω} {f : E × V → W} {S : Set E} {U : Set V}
    (hf : Ql 𝕜 n f (S ×ˢ U)) (hU : IsOpen U) (hmn : m + 1 ≤ n) :
    Ql 𝕜 m (fun p => fderiv 𝕜 (fun y => f (p.1, y)) p.2) (S ×ˢ U) := by
  have hF : Ql 𝕜 n (fun p : (E × V) × V => f (p.1.1, p.2))
      ((S ×ˢ U) ×ˢ U) :=
    hf.comp (contDiffOn_fst.fst.prodMk contDiffOn_snd)
      (fun _ hp => ⟨hp.1.1, hp.2⟩)
  intro p hp
  have hD := (hF (p, p.2) ⟨hp, hp.2⟩).fderivWithin
    (f := fun q y => f (q.1, y)) contDiffWithinAt_snd hU.uniqueDiffOn hmn hp
    (fun _ hq => hq.2)
  exact hD.congr_of_mem
    (fun _ hq => (fderivWithin_of_isOpen hU hq.2).symm) hp
end
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.u9
theorem kZd {p : ℝ} (hp : 0 < p)
    {v : ℝ → ℝ} (hv : Qj ℝ 1 v) (p8 : Function.Periodic v p)
    (hpos : ∀ x, 0 < v x) :
    let ell := ∫ x in (0 : ℝ)..p, v x
    0 < ell ∧ ∃ phi : ℝ ≃ₜ ℝ,
      (∀ x, phi x = (p / ell) * ∫ y in (0 : ℝ)..x, v y) ∧
      Qj ℝ 2 (phi : ℝ → ℝ) ∧ Qj ℝ 2 (phi.symm : ℝ → ℝ) ∧
      phi 0 = 0 ∧ (∀ x, phi (x + p) = phi x + p) ∧
      (∀ y, phi.symm (y + p) = phi.symm y + p) ∧
      (∀ x, Qd phi ((p / ell) * v x) x ∧ 0 < deriv phi x) ∧
      ∀ y, Qd phi.symm (ell / (p * v (phi.symm y))) y ∧
        0 < deriv phi.symm y := by
  let ell := ∫ x in (0 : ℝ)..p, v x
  have hell : 0 < ell :=
    intervalIntegral.intervalIntegral_pos_of_pos (hv.continuous.intervalIntegrable 0 p) hpos hp
  have jg : 0 < p / ell := div_pos hp hell
  let f : ℝ → ℝ := fun x => (p / ell) * ∫ y in (0 : ℝ)..x, v y
  have hd (x : ℝ) : Qd f ((p / ell) * v x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hv.continuous.intervalIntegrable 0 x)
      hv.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hv.continuous.continuousAt).const_mul (p / ell)
  have hderiv : deriv f = fun x => (p / ell) * v x := funext fun x => (hd x).deriv
  have hf : Qj ℝ 2 f := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [hderiv]
    exact contDiff_const.mul hv
  have hmono : Qy f := strictMono_of_hasDerivAt_pos hd (fun x => mul_pos jg (hpos x))
  have hsurj : Function.Surjective f := hf.continuous.surjective
    ((p8.tendsto_atTop_intervalIntegral_of_pos hell hp).const_mul_atTop jg)
    ((p8.tendsto_atBot_intervalIntegral_of_pos hell hp).const_mul_atBot jg)
  let phi : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective f hmono hsurj).toHomeomorph
  have jw (x : ℝ) : Qd phi ((p / ell) * v x) x := hd x
  have hshift (x : ℝ) : phi (x + p) = phi x + p := by
    change (p / ell) * (∫ y in (0 : ℝ)..x + p, v y) =
      (p / ell) * (∫ y in (0 : ℝ)..x, v y) + p
    rw [p8.intervalIntegral_add_eq_add 0 x
      (fun s t => hv.continuous.intervalIntegrable s t), zero_add]
    change (p / ell) * ((∫ y in (0 : ℝ)..x, v y) + ell) = _
    field_simp
  have hinv (y : ℝ) : Qd phi.symm (ell / (p * v (phi.symm y))) y := by
    have h := (jw (phi.symm y)).of_local_left_inverse phi.symm.continuous.continuousAt
      (mul_pos jg (hpos _)).ne' (Eventually.of_forall phi.apply_symm_apply)
    convert h using 1 <;> first | rfl | field_simp
  refine ⟨hell, phi, fun _ => rfl, hf,
    phi.contDiff_symm_deriv (fun x => (mul_pos jg (hpos x)).ne') jw hf,
    ?_, hshift, ?_, ?_, ?_⟩
  · change (p / ell) * (∫ y in (0 : ℝ)..0, v y) = 0
    simp
  · intro y
    apply phi.injective
    rw [phi.apply_symm_apply, hshift, phi.apply_symm_apply]
  · intro x
    exact ⟨jw x, (jw x).deriv.symm ▸ mul_pos jg (hpos x)⟩
  · intro y
    exact ⟨hinv y, (hinv y).deriv.symm ▸ div_pos hell (mul_pos hp (hpos _))⟩
end PoincareMT.u9
end
section
open scoped intervalIntegral
namespace Function.Periodic
theorem ojl {E : Type*} [Qa E] [Qb ℝ E]
    {f : ℝ → E} {p : ℝ} (hper : Function.Periodic f p) (hf : Qe f)
    {phi : ℝ → ℝ} (jw : Qj ℝ 1 phi)
    (hshift : ∀ x, phi (x + p) = phi x + p) (q : ℝ) :
    (∫ x in q..q + p, deriv phi x • f (phi x)) = ∫ x in (0 : ℝ)..p, f x := by
  calc
    _ = ∫ x in phi q..phi (q + p), f x :=
      intervalIntegral.integral_deriv_smul_comp
        (fun x _ => (jw.differentiable (by norm_num) x).hasDerivAt)
        jw.continuous_deriv_one.continuousOn hf
    _ = _ := by
      rw [hshift q]
      simpa only [zero_add] using hper.intervalIntegral_add_eq (phi q) 0
end Function.Periodic
end
section
open Set
open scoped Topology
theorem kWQ {X : Type*} [Qg X]
    {N : ℕ} (hN : 0 < N) {ell : ℝ} (hell : 0 < ell)
    (alpha : Fin N → ℝ → X) (hcont : ∀ j, Qh (alpha j) (Icc 0 ell))
    (hmatch : ∀ j, alpha j ell = alpha (finRotate N j) 0) :
    ∃ f : ℝ → X, Qe f ∧ Function.Periodic f ((N : ℝ) * ell) ∧
      ∀ j : Fin N, ∀ s ∈ Icc 0 ell, f ((j.val : ℝ) * ell + s) = alpha j s := by
  classical
  cases N with
  | zero => omega
  | succ n =>
    let p : ℝ := (n + 1 : ℕ) * ell
    have hp : 0 < p := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hell
    let A : Fin (n + 1) → Set ℝ := fun j => Icc ((j.val : ℝ) * ell)
      ((j.val : ℝ) * ell + ell)
    have hcover : Icc 0 p ⊆ ⋃ j, A j := by
      intro x hx
      rcases lt_or_eq_of_le hx.2 with bLi | rfl
      · have dy4 : 0 ≤ x / ell := div_nonneg hx.1 hell.le
        have hj : Nat.floor (x / ell) < n + 1 :=
          (Nat.floor_lt dy4).mpr ((div_lt_iff₀ hell).mpr bLi)
        refine mem_iUnion.mpr ⟨⟨Nat.floor (x / ell), hj⟩, ?_⟩
        change (Nat.floor (x / ell) : ℝ) * ell ≤ x ∧
          x ≤ (Nat.floor (x / ell) : ℝ) * ell + ell
        refine ⟨(le_div_iff₀ hell).mp (Nat.floor_le dy4), ?_⟩
        have h := (div_lt_iff₀ hell).mp (Nat.lt_floor_add_one (x / ell))
        nlinarith
      · refine mem_iUnion.mpr ⟨Fin.last n, ?_⟩
        change (n : ℝ) * ell ≤ p ∧ p ≤ (n : ℝ) * ell + ell
        dsimp [p]
        push_cast
        constructor <;> nlinarith
    have aj4 (i j : Fin (n + 1)) (hij : i.val < j.val) (x : ℝ)
        (hi : x ∈ A i) (hj : x ∈ A j) :
        alpha i (x - (i.val : ℝ) * ell) = alpha j (x - (j.val : ℝ) * ell) := by
      have hcast : (j.val : ℝ) ≤ (i.val : ℝ) + 1 := by
        have hi' := hi.2
        have hj' := hj.1
        nlinarith
      have hnat : j.val ≤ i.val + 1 := by exact_mod_cast hcast
      have hnext : j.val = i.val + 1 := by omega
      have ae0u : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hnext
      have hx : x = (j.val : ℝ) * ell := by
        have hi' := hi.2
        have hj' := hj.1
        nlinarith
      have hlast : i ≠ Fin.last n := by
        intro heq
        have hiN : i.val = n := congrArg Fin.val heq
        omega
      have cHf : finRotate (n + 1) i = j :=
        Fin.ext ((coe_finRotate_of_ne_last hlast).trans hnext.symm)
      rw [show x - (i.val : ℝ) * ell = ell by nlinarith,
        show x - (j.val : ℝ) * ell = 0 by rw [hx]; ring,
        hmatch i, cHf]
    have lV (i j : Fin (n + 1)) (x : ℝ) (hi : x ∈ A i) (hj : x ∈ A j) :
        alpha i (x - (i.val : ℝ) * ell) = alpha j (x - (j.val : ℝ) * ell) := by
      rcases lt_trichotomy i.val j.val with hij | hij | hij
      · exact aj4 i j hij x hi hj
      · obtain rfl := Fin.ext hij
        rfl
      · exact (aj4 j i hij x hj hi).symm
    let piece : (j : Fin (n + 1)) → A j → X :=
      fun j x => alpha j (x - (j.val : ℝ) * ell)
    let f : ℝ → X := fun x => if hx : x ∈ ⋃ j, A j then
      iUnionLift A piece lV (⋃ j, A j) Subset.rfl ⟨x, hx⟩ else alpha 0 0
    have hagree (j : Fin (n + 1)) (x : ℝ) (hx : x ∈ A j) :
        f x = alpha j (x - (j.val : ℝ) * ell) := by
      have hxU : x ∈ ⋃ j, A j := mem_iUnion.mpr ⟨j, hx⟩
      dsimp only [f]
      rw [dif_pos hxU]
      exact iUnionLift_of_mem ⟨x, hxU⟩ hx
    have hfc (j : Fin (n + 1)) : Qh f (A j) := by
      have hshift : MapsTo (fun x : ℝ => x - (j.val : ℝ) * ell) (A j) (Icc 0 ell) := by
        intro x hx
        have hx' : (j.val : ℝ) * ell ≤ x ∧ x ≤ (j.val : ℝ) * ell + ell := hx
        constructor <;> linarith [hx'.1, hx'.2]
      exact ((hcont j).comp (continuous_id.sub continuous_const).continuousOn hshift).congr
        (hagree j)
    have hf : Qh f (Icc 0 p) :=
      ((locallyFinite_of_finite A).continuousOn_iUnion (fun _ => isClosed_Icc) hfc).mono hcover
    have hzero : f 0 = alpha 0 0 := by
      simpa using hagree 0 0 (show (0 : ℝ) ∈ A 0 by simpa [A] using hell.le)
    have hlast : f p = alpha (Fin.last n) ell := by
      have hmem : p ∈ A (Fin.last n) := by
        change (n : ℝ) * ell ≤ p ∧ p ≤ (n : ℝ) * ell + ell
        dsimp [p]
        push_cast
        constructor <;> nlinarith
      have heq : p - (n : ℝ) * ell = ell := by dsimp [p]; push_cast; ring
      simpa only [Fin.val_last, heq] using hagree (Fin.last n) p hmem
    have rP : f 0 = f p := by
      rw [hzero, hlast, hmatch (Fin.last n), finRotate_last]
    let : Fact (0 < p) := ⟨hp⟩
    let F : ℝ → X := fun x => AddCircle.liftIco p 0 f (x : Qc p)
    have hF : Qe F := (AddCircle.liftIco_zero_continuous rP hf).comp
      (AddCircle.continuous_mk' p)
    have aDY : Function.Periodic F p := fun x =>
      congrArg (AddCircle.liftIco p 0 f) (AddCircle.coe_add_period p x)
    have epU (x : ℝ) (hx : x ∈ Icc 0 p) : F x = f x := by
      rcases lt_or_eq_of_le hx.2 with hxp | rfl
      · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1, hxp⟩
      · calc
          F p = F 0 := by simpa using aDY 0
          _ = f 0 := AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hp⟩
          _ = f p := rP
    refine ⟨F, hF, aDY, fun j s hs => ?_⟩
    have hmem : (j.val : ℝ) * ell + s ∈ A j := by
      constructor <;> linarith [hs.1, hs.2]
    have hj : (j.val : ℝ) + 1 ≤ (n + 1 : ℕ) := by exact_mod_cast j.is_lt
    have hx : (j.val : ℝ) * ell + s ∈ Icc 0 p := by
      refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hell.le) hs.1, ?_⟩
      dsimp [p]
      nlinarith [hs.2]
    rw [epU _ hx, hagree j _ hmem]
    congr 1
    ring
end
section
open Set Filter
open scoped Topology NNReal
universe u
namespace PoincareMT.u9
theorem jpl
    {E : Type u} [Qa E] [Qb ℝ E] [Qp E]
    {P : ℝ} [Fact (0 < P)]
    (f df : ℕ → C(Qc P, E)) (f0 : C(Qc P, E))
    (hder : ∀ (j : ℕ) (x : ℝ), Qd
      (fun y : ℝ => f j (y : Qc P)) (df j (x : Qc P)) x)
    {L : ℝ≥0} (hlip : ∀ j, LipschitzWith L (fun x : ℝ => df j (x : Qc P)))
    (hlim : Tendsto f atTop (𝓝 f0)) :
    ∃ g : C(Qc P, E), Tendsto df atTop (𝓝 g) ∧
      ∀ x : ℝ, Qd (fun y : ℝ => f0 (y : Qc P))
        (g (x : Qc P)) x := by
  have hinc (j : ℕ) (x r : ℝ) (hr : 0 < r) :
      ‖f j ((x + r : ℝ) : Qc P) - f j (x : Qc P) -
        r • df j (x : Qc P)‖ ≤ (L : ℝ) * r ^ 2 := by
    let G : ℝ → E := fun y => f j (y : Qc P) - y • df j (x : Qc P)
    have hG (y : ℝ) : Qd G
        (df j (y : Qc P) - df j (x : Qc P)) y := by
      simpa only [G, id_eq, one_smul] using
        (hder j y).fun_sub ((hasDerivAt_id y).smul_const (df j (x : Qc P)))
    have hbound (y : ℝ) (hy : y ∈ Ico x (x + r)) :
        ‖df j (y : Qc P) - df j (x : Qc P)‖ ≤ (L : ℝ) * r := by
      have h := (hlip j).dist_le_mul y x
      rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hy.2]) L.coe_nonneg)
    have acW := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y (_hy : y ∈ Icc x (x + r)) => (hG y).hasDerivWithinAt) hbound
      (x + r) ⟨by linarith, le_rfl⟩
    have heq : G (x + r) - G x =
        f j ((x + r : ℝ) : Qc P) - f j (x : Qc P) -
          r • df j (x : Qc P) := by
      dsimp only [G]
      rw [add_smul]
      abel
    rw [heq] at acW
    convert acW using 1
    ring
  have hdiff (j k : ℕ) (r : ℝ) (hr : 0 < r) :
      ‖df j - df k‖ ≤ (2 * ‖f j - f k‖ + 2 * (L : ℝ) * r ^ 2) / r := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    let A : ℕ → E := fun i =>
      f i ((x + r : ℝ) : Qc P) - f i (x : Qc P) -
        r • df i (x : Qc P)
    have heq : r • (df j (x : Qc P) - df k (x : Qc P)) =
        (f j ((x + r : ℝ) : Qc P) - f k ((x + r : ℝ) : Qc P)) -
          (f j (x : Qc P) - f k (x : Qc P)) - A j + A k := by
      dsimp only [A]
      rw [smul_sub]
      abel
    have hj := hinc j x r hr
    have hk := hinc k x r hr
    have aeB := ContinuousMap.norm_coe_le_norm (f j - f k) ((x + r : ℝ) : AddCircle P)
    have hzero := ContinuousMap.norm_coe_le_norm (f j - f k) (x : AddCircle P)
    have htri : ‖r • (df j (x : Qc P) - df k (x : Qc P))‖ ≤
        2 * ‖f j - f k‖ + 2 * (L : ℝ) * r ^ 2 := by
      rw [heq]
      calc
        _ ≤ ‖(f j ((x + r : ℝ) : Qc P) - f k ((x + r : ℝ) : Qc P)) -
            (f j (x : Qc P) - f k (x : Qc P)) - A j‖ + ‖A k‖ :=
          norm_add_le _ _
        _ ≤ (‖f j ((x + r : ℝ) : Qc P) - f k ((x + r : ℝ) : Qc P)‖ +
            ‖f j (x : Qc P) - f k (x : Qc P)‖ + ‖A j‖) + ‖A k‖ :=
          add_le_add (norm_sub_le _ _ |>.trans
            (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl
        _ ≤ _ := by
          change ‖A j‖ ≤ (L : ℝ) * r ^ 2 at hj
          change ‖A k‖ ≤ (L : ℝ) * r ^ 2 at hk
          change ‖f j ((x + r : ℝ) : Qc P) -
            f k ((x + r : ℝ) : Qc P)‖ ≤ ‖f j - f k‖ at aeB
          change ‖f j (x : Qc P) - f k (x : Qc P)‖ ≤ ‖f j - f k‖ at hzero
          linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at htri
    exact (le_div_iff₀ hr).mpr (by simpa only [ContinuousMap.sub_apply, mul_comm] using htri)
  have hdc : CauchySeq df := by
    apply Metric.cauchySeq_iff.mpr
    intro eps oQ
    let r : ℝ := eps / (8 * ((L : ℝ) + 1))
    have hr : 0 < r := by dsimp only [r]; positivity
    have hre : 8 * ((L : ℝ) + 1) * r = eps := by dsimp only [r]; field_simp
    have cQ : 2 * (L : ℝ) * r < eps / 4 := by nlinarith [L.coe_nonneg]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (eps * r / 4) (by positivity)
    refine ⟨N, fun j hj k hk => ?_⟩
    have hval := hN j hj k hk
    rw [dist_eq_norm] at hval ⊢
    apply (hdiff j k r hr).trans_lt
    apply (div_lt_iff₀ hr).mpr
    have hprod := mul_lt_mul_of_pos_right cQ hr
    nlinarith
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hdc
  refine ⟨g, hg, ?_⟩
  have hdu : TendstoUniformly
      (fun j (x : ℝ) => df j (x : Qc P))
      (fun x : ℝ => g (x : Qc P)) atTop :=
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hg).comp
      (fun x : ℝ => (x : Qc P))
  have hpoint (x : ℝ) : Tendsto (fun j => f j (x : Qc P)) atTop
      (𝓝 (f0 (x : Qc P))) :=
    ((continuous_eval_const (x : Qc P)).tendsto f0).comp hlim
  exact hasDerivAt_of_tendstoUniformly hdu (Eventually.of_forall hder) hpoint
end PoincareMT.u9
end
section
open Set MeasureTheory AddCircle
open scoped ENNReal
namespace PoincareMT.u9
theorem ojf {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) : Memℓp (fourierCoeffOn hab f) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simpa using (hasSum_sq_fourierCoeffOn hab hf).summable
theorem k0v {a b : ℝ} (hab : a < b) {f f1 : ℝ → ℂ}
    (hderiv : ∀ x, Qd f (f1 x) x) (hcont : Qe f1)
    (fq : f b = f a) (n : ℤ) :
    fourierCoeffOn hab f1 n =
      Complex.I * ((2 * Real.pi * (n : ℝ) / (b - a) : ℝ) : ℂ) * fourierCoeffOn hab f n := by
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, Int.cast_zero, mul_zero,
      zero_div, Complex.ofReal_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable a b), fq, sub_self, smul_zero]
  · have h := fourierCoeffOn_of_hasDerivAt hab hn (fun x _ => hderiv x)
      (hcont.intervalIntegrable a b)
    simp only [fq, sub_self, mul_zero, zero_sub] at h
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have tMn : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hLC : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hab.ne')
    apply (mul_left_cancel₀ hLC)
    push_cast
    field_simp [hLC, sub_ne_zero.mpr (by exact_mod_cast hab.ne' : (b : ℂ) ≠ a)]
    field_simp [hnC, tMn, Complex.I_ne_zero] at h
    linear_combination -h
theorem tMo {a b : ℝ} (hab : a < b) {f f1 f2 : ℝ → ℂ}
    (hderiv : ∀ x, Qd f (f1 x) x) (kZl : ∀ x, Qd f1 (f2 x) x)
    (fbx : Qe f1) (gpj : Qe f2)
    (fq : f b = f a) (gsd : f1 b = f1 a) :
    (∀ n : ℤ, ((1 + (2 * Real.pi * (n : ℝ) / (b - a)) ^ 2 : ℝ) : ℂ) *
      fourierCoeffOn hab f n = fourierCoeffOn hab f n - fourierCoeffOn hab f2 n) ∧
    Memℓp (fun n : ℤ => ((1 + (2 * Real.pi * (n : ℝ) / (b - a)) ^ 2 : ℝ) : ℂ) *
      fourierCoeffOn hab f n) 2 := by
  have hcoeff (n : ℤ) : ((1 + (2 * Real.pi * (n : ℝ) / (b - a)) ^ 2 : ℝ) : ℂ) *
      fourierCoeffOn hab f n = fourierCoeffOn hab f n - fourierCoeffOn hab f2 n := by
    rw [k0v hab kZl gpj gsd,
      k0v hab hderiv fbx fq]
    push_cast
    linear_combination (fourierCoeffOn hab f n *
      (2 * (Real.pi : ℂ) * n / ((b : ℂ) - a)) ^ 2) * Complex.I_sq
  refine ⟨hcoeff, ?_⟩
  have hm (g : ℝ → ℂ) (hg : Qe g) :
      MemLp g 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
      ((hg.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hfcont : Qe f :=
    (show Differentiable ℝ f from fun x => (hderiv x).differentiableAt).continuous
  have hsub := (ojf hab (hm f hfcont)).sub
    (ojf hab (hm f2 gpj))
  change Memℓp (fun n => fourierCoeffOn hab f n - fourierCoeffOn hab f2 n) 2 at hsub
  simpa only [← hcoeff] using hsub
theorem tL8 {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : Qj ℝ 2 f) (p8 : Function.Periodic f L) :
    Memℓp (fun n : ℤ => ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
      fourierCoeffOn hL f n) 2 := by
  have hf1 : Qj ℝ 1 (deriv f) := hf.deriv' (n := 1)
  have hd (x : ℝ) : Qd f (deriv f x) x :=
    (hf.differentiable (by norm_num) x).hasDerivAt
  have hd1 (x : ℝ) : Qd (deriv f) (deriv (deriv f) x) x :=
    (hf1.differentiable (by norm_num) x).hasDerivAt
  have fq : f L = f 0 := by simpa using p8 0
  have aXZ : (fun x => f (x + L)) = f := funext p8
  have hshift := (hd (0 + L)).scomp 0 ((hasDerivAt_id (0 : ℝ)).add_const L)
  simp only [zero_add, one_smul, Function.comp_def, id_eq] at hshift
  rw [aXZ] at hshift
  have gsd : deriv f L = deriv f 0 := hshift.unique (hd 0)
  simpa only [sub_zero] using
    (tMo hL hd hd1 hf1.continuous
      (hf1.continuous_deriv (by norm_num)) fq gsd).2
end PoincareMT.u9
end
section
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
variable {E : Type*} [Qa E] [Qb ℝ E]
noncomputable def aAv (a : ℝ) :
    C(Qc L, E) ≃ₗᵢ[ℝ] C(Qc L, E) where
  toFun f := ⟨fun x => f (x - (a : Qc L)),
    f.continuous.comp (continuous_id.sub continuous_const)⟩
  invFun f := ⟨fun x => f (x + (a : Qc L)),
    f.continuous.comp (continuous_id.add continuous_const)⟩
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl
  norm_map' f := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
        (fun x => ContinuousMap.norm_coe_le_norm f _)
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      simpa using ContinuousMap.norm_coe_le_norm
        (⟨fun y => f (y - (a : Qc L)),
          f.continuous.comp (continuous_id.sub continuous_const)⟩ : C(Qc L, E))
        (x + (a : Qc L))
theorem epR :
    Qe (fun p : ℝ × C(Qc L, E) => aAv p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.snd.prodMk
    (continuous_snd.sub ((AddCircle.continuous_mk' L).comp continuous_fst.fst)))
end PoincareMT.u9
end
section
open Filter
open scoped Topology
universe u v w z
namespace PoincareMT.u9
theorem tGC
    {K : Type u} [Qg K] [SequentialSpace K]
    {J : Type v} [Ja J]
    {Y : Type w} [Ja Y] {I : Type z}
    (Q : K → J) (hQ : Qe Q) (p : I → J) (f : I → Y) (G : K → Y)
    (akM : ∀ k, ∃ j : ℕ → I,
      Tendsto (fun n => p (j n)) atTop (𝓝 (Q k)) ∧
      Tendsto (fun n => f (j n)) atTop (𝓝 (G k)))
    (hX9 : ∀ k, ∀ j : ℕ → I,
      Tendsto (fun n => p (j n)) atTop (𝓝 (Q k)) →
        ∃ sigma : ℕ → ℕ, Qy sigma ∧
          Tendsto (fun n => f (j (sigma n))) atTop (𝓝 (G k))) :
    Qe G := by
  classical
  have happ : ∀ k (eps : ℝ), 0 < eps →
      ∃ i, dist (p i) (Q k) < eps ∧ dist (f i) (G k) < eps := by
    intro k eps oQ
    obtain ⟨j, hp, hf⟩ := akM k
    obtain ⟨n, hpn, hfn⟩ :=
      ((Metric.tendsto_nhds.mp hp eps oQ).and
        (Metric.tendsto_nhds.mp hf eps oQ)).exists
    exact ⟨j n, hpn, hfn⟩
  apply continuous_iff_seqContinuous.mpr
  intro seq k hseq
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have oQ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := by
    intro n
    positivity
  choose alpha hap haf using fun n => happ (seq (ns n)) _ (oQ n)
  have hpd : Tendsto (fun n => dist (p (alpha n)) (Q (seq (ns n))))
      atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hap n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hfd : Tendsto (fun n => dist (f (alpha n)) (G (seq (ns n))))
      atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (haf n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have tLM : Tendsto (fun n => Q (seq (ns n))) atTop (𝓝 (Q k)) :=
    (hQ.tendsto k).comp (hseq.comp hns)
  have cfy : Tendsto (fun n => p (alpha n)) atTop (𝓝 (Q k)) :=
    tLM.congr_dist (by simpa only [dist_comm] using hpd)
  obtain ⟨sigma, oO, abE⟩ := hX9 k alpha cfy
  exact ⟨sigma, abE.congr_dist (hfd.comp oO.tendsto_atTop)⟩
end PoincareMT.u9
end
section
open Set MeasureTheory
open scoped ContDiff intervalIntegral
namespace intervalIntegral
theorem tLU {h : ℝ → ℝ} {a b : ℝ}
    (hh : Qj ℝ 1 h) (hab : a < b) (hmono : Jc h (Icc a b)) :
    (∫ x in a..b, |deriv h x|) = h b - h a := by
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hsign (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ deriv h x := by
    rw [← (hdiff x).derivWithin (uniqueDiffOn_Icc hab x hx)]
    exact hmono.derivWithin_nonneg
  calc
    (∫ x in a..b, |deriv h x|) = ∫ x in a..b, deriv h x := by
      apply integral_congr
      intro x hx
      rw [uIcc_of_le hab.le] at hx
      exact abs_of_nonneg (hsign x hx)
    _ = h b - h a := integral_deriv_eq_sub (fun x _ => hdiff x)
      (hh.continuous_deriv_one.intervalIntegrable a b)
theorem tLV {h : ℝ → ℝ} {a b : ℝ}
    (hh : Qj ℝ 1 h) (hab : a < b) (hanti : Jd h (Icc a b)) :
    (∫ x in a..b, |deriv h x|) = h a - h b := by
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hsign (x : ℝ) (hx : x ∈ Icc a b) : deriv h x ≤ 0 := by
    rw [← (hdiff x).derivWithin (uniqueDiffOn_Icc hab x hx)]
    exact hanti.derivWithin_nonpos
  calc
    (∫ x in a..b, |deriv h x|) = ∫ x in a..b, -(deriv h x) := by
      apply integral_congr
      intro x hx
      rw [uIcc_of_le hab.le] at hx
      exact abs_of_nonpos (hsign x hx)
    _ = -(h b - h a) := by
      rw [integral_neg, integral_deriv_eq_sub (fun x _ => hdiff x)
        (hh.continuous_deriv_one.intervalIntegrable a b)]
    _ = h a - h b := by ring
end intervalIntegral
theorem HasDerivAt.tLW {f : ℝ → ℝ} {f' x A B : ℝ}
    (hf : Qd f f' x) (hB : B ≠ 0) :
    Qd (fun u => Real.arctan (A * f u / B))
      (A * B * f' / (A ^ 2 * f x ^ 2 + B ^ 2)) x := by
  convert ((hf.const_mul A).div_const B).arctan using 1
  have hden : A ^ 2 * f x ^ 2 + B ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg A) (sq_nonneg (f x)))
      (sq_pos_of_ne_zero hB))
  field_simp
  ring
namespace intervalIntegral
theorem tCa {f : ℝ → ℝ} {ell A B : ℝ}
    (hf : Qj ℝ 1 f) (hell : 0 < ell) (hA : 0 ≤ A) (hB : 0 < B)
    (hzero : f 0 = 0) (hsymm : ∀ x ∈ Icc 0 ell, f (ell - x) = f x)
    (hmono : Jc f (Icc 0 (ell / 2))) :
    (∫ x in (0 : ℝ)..ell, A * B * |deriv f x| / (A ^ 2 * f x ^ 2 + B ^ 2)) ≤
      Real.pi := by
  let theta : ℝ → ℝ := fun x => Real.arctan (A * f x / B)
  have lX : Qj ℝ 1 theta := ((contDiff_const.mul hf).div_const B).arctan
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hden (x : ℝ) : 0 < A ^ 2 * f x ^ 2 + B ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg A) (sq_nonneg (f x)))
      (sq_pos_of_pos hB)
  have hderiv (x : ℝ) :
      |deriv theta x| = A * B * |deriv f x| / (A ^ 2 * f x ^ 2 + B ^ 2) := by
    rw [((hdiff x).hasDerivAt.tLW (A := A) hB.ne').deriv]
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos hB,
      abs_of_pos (hden x)]
  have tLX : Jc theta (Icc 0 (ell / 2)) := by
    intro x hx y hy hxy
    exact Real.arctan_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmono hx hy hxy) hA) hB.le)
  have hanti : Jd f (Icc (ell / 2) ell) := by
    intro x hx y hy hxy
    have hx' : ell - x ∈ Icc 0 (ell / 2) := by
      constructor <;> linarith [hx.1, hx.2]
    have hy' : ell - y ∈ Icc 0 (ell / 2) := by
      constructor <;> linarith [hy.1, hy.2]
    have fbK : x ∈ Icc 0 ell := ⟨by linarith [hx.1], hx.2⟩
    have tLY : y ∈ Icc 0 ell := ⟨by linarith [hy.1], hy.2⟩
    have h := hmono hy' hx' (by linarith)
    simpa only [hsymm x fbK, hsymm y tLY] using h
  have tLZ : Jd theta (Icc (ell / 2) ell) := by
    intro x hx y hy hxy
    exact Real.arctan_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hanti hx hy hxy) hA) hB.le)
  have aBR : theta 0 = 0 := by simp [theta, hzero]
  have tL0 : theta ell = 0 := by
    have he : f ell = 0 := by
      simpa only [sub_zero, hzero] using hsymm 0 ⟨le_rfl, hell.le⟩
    simp [theta, he]
  have hint (a b : ℝ) : Qi (fun x => |deriv theta x|) volume a b :=
    lX.continuous_deriv_one.abs.intervalIntegrable a b
  have fO := tLU lX
    (half_pos hell) tLX
  have kJ := tLV lX
    (show ell / 2 < ell by linarith) tLZ
  calc
    (∫ x in (0 : ℝ)..ell, A * B * |deriv f x| / (A ^ 2 * f x ^ 2 + B ^ 2)) =
        ∫ x in (0 : ℝ)..ell, |deriv theta x| := by
      apply integral_congr
      exact fun x _ => (hderiv x).symm
    _ = (∫ x in (0 : ℝ)..(ell / 2), |deriv theta x|) +
        ∫ x in (ell / 2)..ell, |deriv theta x| :=
      (integral_add_adjacent_intervals (hint 0 (ell / 2)) (hint (ell / 2) ell)).symm
    _ = 2 * theta (ell / 2) := by rw [fO, kJ, aBR, tL0]; ring
    _ ≤ Real.pi := by
      have h := Real.arctan_lt_pi_div_two (A * f (ell / 2) / B)
      change 2 * Real.arctan (A * f (ell / 2) / B) ≤ Real.pi
      linarith
end intervalIntegral
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u v w
namespace PoincareMT.u9
variable {E : Type u} [Qa E] [Qb ℝ E]
  {V : Type v} [Qa V] [Qb ℝ V]
  {M : Type w} [Qg M] [ChartedSpace E M]
theorem boq [IsManifold 𝓘(ℝ, E) ∞ M] {e : M → V}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) {U : Set V} (hU : IsOpen U)
    (heU : range e ⊆ U) {ρ : V → M}
    (hρ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p) :
    Ql ℝ ∞ (e ∘ ρ) U ∧
    (∀ z ∈ U, ∀ v : V, fderiv ℝ (e ∘ ρ) z v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (ρ z) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ z v)) ∧
    ∀ p : M, ∀ v : TangentSpace 𝓘(ℝ, E) p,
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e p v) = v := by
  refine ⟨(he.comp_contMDiffOn hρ).contDiffOn, ?_, ?_⟩
  · intro z hz v
    have hchain : fderiv ℝ (e ∘ ρ) z =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e (ρ z)).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ z) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp z (he.mdifferentiable (by simp)).mdifferentiableAt
        ((hρ.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
    exact congrArg (fun L : V →L[ℝ] V => L v) hchain
  · intro p v
    have hchain := mfderiv_comp p
      ((hρ.contMDiffAt (hU.mem_nhds (heU (mem_range_self p)))).mdifferentiableAt (by simp))
      (he.mdifferentiable (by simp)).mdifferentiableAt
    have heq : ρ ∘ e = id := funext hρe
    rw [heq, mfderiv_id] at hchain
    exact (congrArg (fun L : E →L[ℝ] E => L v) hchain).symm
end PoincareMT.u9
end
section
open Set
open scoped ContDiff
theorem oiN
    {Z E F : Type*}
    [Qa Z] [Qb ℝ Z]
    [Qa E] [Qb ℝ E]
    [Qa F] [Qb ℝ F]
    {S : Set Z} {U : Set E} (hU : IsOpen U) {Φ : E → F}
    {n m : ℕ∞} {k : ℕ} (horder : n + k ≤ m)
    (hΦ : Ql ℝ m Φ U) {f : Z → ℝ → E} {x : Z → ℝ}
    (hf : ∀ z ∈ S, Qm ℝ ∞ (f z) (x z))
    (hmem : ∀ z ∈ S, f z (x z) ∈ U)
    (qO : ∀ j : ℕ, Ql ℝ n
      (fun z => iteratedDeriv j (f z) (x z)) S) :
    Ql ℝ n (fun z => iteratedDeriv k (Φ ∘ f z) (x z)) S := by
  classical
  have horder' : (n : ℕ∞ω) + (k : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast horder
  have hkm : (k : ℕ∞ω) ≤ (m : ℕ∞ω) :=
    (le_add_of_nonneg_left (show (0 : ℕ∞ω) ≤ n from bot_le)).trans horder'
  have hzero : Ql ℝ n (fun z => f z (x z)) S := by
    simpa only [iteratedDeriv_zero] using qO 0
  have hterm (c : OrderedFinpartition k) : Ql ℝ n
      (fun z => iteratedFDeriv ℝ c.length Φ (f z (x z))
        (fun j => iteratedDeriv (c.partSize j) (f z) (x z))) S := by
    have uj : (c.length : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast c.length_le
    have o9 : Ql ℝ n (iteratedFDeriv ℝ c.length Φ) U := by
      intro y hy
      exact ((hΦ.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right
        ((add_le_add le_rfl uj).trans horder')).contDiffWithinAt
    let B : (E [×c.length]→L[ℝ] F) →L[ℝ] (E [×c.length]→L[ℝ] F) :=
      ContinuousLinearMap.id ℝ _
    have aWX : Ql ℝ n (fun z => fun _ : Option (Fin c.length) =>
        (iteratedFDeriv ℝ c.length Φ (f z (x z)),
          fun j => iteratedDeriv (c.partSize j) (f z) (x z))) S :=
      contDiffOn_pi.mpr fun _ => (o9.comp hzero hmem).prodMk
        (contDiffOn_pi.mpr fun j => qO (c.partSize j))
    exact B.continuousMultilinearMapOption.contDiff.comp_contDiffOn aWX
  have hsum := ContDiffOn.sum (s := Finset.univ) (fun c _ => hterm c)
  apply hsum.congr
  intro z hz
  exact iteratedDeriv_vcomp_eq_sum_orderedFinpartition
    (hΦ.contDiffAt (hU.mem_nhds (hmem z hz))) ((hf z hz).of_le (by simp)) hkm
end
section
open Set Filter
open scoped ContDiff Topology
universe u v
theorem eLc
    {P : Type u} [Qa P] [Qb ℝ P]
    {E : Type v} [Qa E] [Qb ℝ E]
    {S : Set P} (hS : UniqueDiffOn ℝ S) {q : P → ℝ → E}
    {m n : ℕ∞ω} (hmn : m + 1 ≤ n)
    (hq : Ql ℝ n (Function.uncurry q) (S ×ˢ univ)) :
    Ql ℝ m (fun z : P × ℝ => deriv (q z.1) z.2) (S ×ˢ univ) := by
  have hone : (1 : ℕ∞ω) ≤ n :=
    (le_add_of_nonneg_left (show (0 : ℕ∞ω) ≤ m from bot_le)).trans hmn
  have hn : n ≠ 0 := ne_of_gt ((show (0 : ℕ∞ω) < 1 by decide).trans_le hone)
  have hd := (hq.fderivWithin (hS.prod uniqueDiffOn_univ) hmn).clm_apply
    (contDiffOn_const (c := (0, (1 : ℝ))))
  apply hd.congr
  intro z hz
  have w8 : Qd (fun y : ℝ => (z.1, y)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have hmaps : ∀ᶠ y in 𝓝 z.2, (z.1, y) ∈ S ×ˢ (univ : Set ℝ) :=
    Eventually.of_forall fun _ => ⟨hz.1, mem_univ _⟩
  exact (((hq.differentiableOn hn) z hz).hasFDerivWithinAt.comp_hasDerivAt
    z.2 w8 hmaps).deriv
end
section
open MeasureTheory Filter
open scoped Topology
namespace PoincareMT.u9
theorem tIg
    {P E X : Type*} [Qg P] [FirstCountableTopology P]
    [Qa E] [Qk ℝ E] [Qo X]
    (A : P → E →L[ℝ] E) (μ : Measure X) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ p, ‖A p‖ ≤ K)
    (awx : Qe (fun z : P × E => A z.1 z.2)) :
    Qe (fun z : P × Lp E 2 μ => (A z.1).compLpL 2 μ z.2) := by
  have hnorm (G : Lp E 2 μ) : ‖G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂μ := by
    calc
      _ = inner ℝ G G := (real_inner_self_eq_norm_sq G).symm
      _ = ∫ x, inner ℝ (G x) (G x) ∂μ := L2.inner_def G G
      _ = _ := by simp only [real_inner_self_eq_norm_sq]
  apply continuous_prod_of_continuous_lipschitzWith' _ (⟨K, hK⟩ : NNReal)
  · intro p
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le (K := (⟨K, hK⟩ : NNReal))
      ((ContinuousLinearMap.norm_compLpL_le (A p)).trans (hbound p))
  · intro F
    apply continuous_iff_continuousAt.mpr
    intro p0
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let f (p : P) (x : X) : ℝ := ‖A p (F x) - A p0 (F x)‖ ^ 2
    let b (x : X) : ℝ := (K + K) ^ 2 * ‖F x‖ ^ 2
    have hmeas (p : P) : AEStronglyMeasurable (f p) μ :=
      (((A p).continuous.comp_aestronglyMeasurable (Lp.memLp F).aestronglyMeasurable).sub
        ((A p0).continuous.comp_aestronglyMeasurable (Lp.memLp F).aestronglyMeasurable)).norm.pow 2
    have hb : Integrable b μ :=
      ((Lp.memLp F).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul _
    have hdom (p : P) (x : X) : ‖f p x‖ ≤ b x := by
      have hn : ‖A p (F x) - A p0 (F x)‖ ≤ (K + K) * ‖F x‖ := by
        calc
          _ ≤ ‖A p (F x)‖ + ‖A p0 (F x)‖ := norm_sub_le _ _
          _ ≤ K * ‖F x‖ + K * ‖F x‖ := add_le_add
            (((A p).le_opNorm (F x)).trans
              (mul_le_mul_of_nonneg_right (hbound p) (norm_nonneg _)))
            (((A p0).le_opNorm (F x)).trans
              (mul_le_mul_of_nonneg_right (hbound p0) (norm_nonneg _)))
          _ = _ := (add_mul _ _ _).symm
      change ‖‖A p (F x) - A p0 (F x)‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [b, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hlim (x : X) : Tendsto (fun p => f p x) (𝓝 p0) (𝓝 (0 : ℝ)) := by
      have hc := awx.comp (continuous_id.prodMk (continuous_const (y := F x)))
      simpa only [Function.comp_def, id_eq, f, sub_self, norm_zero,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
        ((hc.tendsto  p0).sub_const (A p0 (F x))).norm.pow 2
    have hint : Tendsto (fun p => ∫ x, f p x ∂μ) (𝓝 p0) (𝓝 (0 : ℝ)) := by
      simpa only [integral_zero] using
        tendsto_integral_filter_of_dominated_convergence (μ := μ) b
          (Eventually.of_forall hmeas)
          (Eventually.of_forall (fun p => Eventually.of_forall (hdom p))) hb
          (Eventually.of_forall hlim)
    have hid (p : P) : ‖(A p).compLpL 2 μ F - (A p0).compLpL 2 μ F‖ ^ 2 =
        ∫ x, f p x ∂μ := by
      rw [hnorm]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub ((A p).compLpL 2 μ F) ((A p0).compLpL 2 μ F),
        (A p).coeFn_compLpL F, (A p0).coeFn_compLpL F] with x hx hp hp0
      simp only [hx, Pi.sub_apply, hp, hp0, f]
    have hsq : Tendsto (fun p => ‖(A p).compLpL 2 μ F - (A p0).compLpL 2 μ F‖ ^ 2)
        (𝓝 p0) (𝓝 (0 : ℝ)) := by simpa only [hid] using hint
    have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn
end PoincareMT.u9
end
section
namespace PoincareMT
theorem gJw {X Y : Type*} [Qg X] [Qg Y]
    {f : X → Y} (hf : Qe f) {x y : X}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    ConnectedComponents.mk (f x) = ConnectedComponents.mk (f y) :=
  congrArg hf.connectedComponentsMap h
end PoincareMT
end
