/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.LocalInvariantProperties
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Projection
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.Notation
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Data.ENNReal.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Max
import Mathlib.Order.WellFoundedSet
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.Constructions
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.CompactOpen
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Choose
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Set.Finite.Basic
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => ModelWithCorners
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => IsManifold
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => HasDerivWithinAt
local notation:max "Ql" => TangentSpace
local notation:max "Qm" => OpenPartialHomeomorph
local notation:max "Qn" => NontriviallyNormedField
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => MDifferentiableAt
local notation:max "Qq" => IsCompact
local notation:max "Qr" => ContMDiffAt
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => AddCircle
local notation:max "Qu" => HasFDerivAt
local notation:max "Qv" => IsLocalDiffeomorph
local notation:max "Qw" => IsLocalDiffeomorphAt
local notation:max "Qx" => CompleteSpace
local notation:max "Qy" => IntervalIntegrable
local notation:max "Qz" => ContDiffAt
local notation:max "Ja" => PartialDiffeomorph
local notation:max "Jb" => TendstoUniformlyOn
local notation:max "Jc" => DifferentiableOn
local notation:max "Jd" => Continuous
local notation:max "Je" => ContMDiffWithinAt
local notation:max "Jf" => PreconnectedSpace
local notation:max "Jg" => HasFDerivWithinAt
local notation:max "Jh" => LocallyPathConnectedSpace
local notation:max "Ji" => MetricSpace
local notation:max "Jj" => HasMFDerivAt
local notation:max "Jk" => TendstoUniformly
local notation:max "Jl" => TangentBundle
local notation:max "Jm" => AbsolutelyContinuousOnInterval
local notation:max "Jn" => MeasurableSpace
local notation:max "Jo" => ContDiff
local notation:max "Jp" => ProperSpace
local notation:max "Jq" => HasCompactSupport
local notation:max "Jr" => LipschitzOnWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
open Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace PoincareMT.u9
variable {E : Type*} [Qb E] [InnerProductSpace ℝ E]
noncomputable def cfx (r : ℝ → E) (z : E × ℝ) : ℝ :=
  ⟪z.1 - r z.2, deriv r z.2⟫
theorem oiw {r : ℝ → E} (hr : Jo ℝ ∞ r) :
    Jo ℝ ∞ (cfx r) := by
  exact (contDiff_fst.sub (hr.comp contDiff_snd)).inner ℝ
    ((contDiff_infty_iff_deriv.mp hr).2.comp contDiff_snd)
end PoincareMT.u9
end
section
noncomputable section
open Set InnerProductGeometry
universe u v
namespace Poincare.Euclidean
theorem szK
    (V : Type u) [Qb V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {α : ℝ} (hα : 0 < α) :
    ∃ N : ℕ, ∀ {ι : Type v} [Fintype ι] (v : ι → V),
      (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → α ≤ angle (v i) (v j)) → Fintype.card ι ≤ N := by
  classical
  let β := min α Real.pi
  have hβ : 0 < β := lt_min hα Real.pi_pos
  have hβπ : β ≤ Real.pi := min_le_right _ _
  have hcos : Real.cos β < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 0 by rfl) hβπ hβ
  let δ := Real.sqrt (2 - 2 * Real.cos β)
  have hδ : 0 < δ := Real.sqrt_pos.2 (by linarith)
  have g7h : δ ^ 2 = 2 - 2 * Real.cos β := Real.sq_sqrt (by linarith)
  have hsep {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
      (hxy : α ≤ angle x y) : δ ≤ dist x y := by
    have hc : Real.cos (angle x y) ≤ Real.cos β :=
      Real.cos_le_cos_of_nonneg_of_le_pi hβ.le (angle_le_pi _ _)
        ((min_le_left _ _).trans hxy)
    have hd := norm_sub_pow_two_real x y
    rw [hx, hy, inner_eq_cos_angle_of_norm_eq_one hx hy] at hd
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x - y)]
  obtain ⟨s, hs, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_sphere (0 : V) 1).totallyBounded (δ / 2) (by positivity)
  let := hs.fintype
  refine ⟨Fintype.card s, ?_⟩
  intro ι _ v hv hangle
  have atG (i : ι) : ∃ z : s, dist (v i) z < δ / 2 := by
    have hi : v i ∈ Metric.sphere (0 : V) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hv i
    obtain ⟨z, hz, hiz⟩ := Set.mem_iUnion₂.mp (hcover hi)
    exact ⟨⟨z, hz⟩, hiz⟩
  choose z hz using atG
  apply Fintype.card_le_of_injective z
  intro i j hij
  by_contra hne
  have jG := hsep (hv i) (hv j) (hangle i j hne)
  have j4 := dist_triangle (v i) (z i : V) (v j)
  have hj := hz j
  rw [← hij, dist_comm] at hj
  linarith [hz i]
end Poincare.Euclidean
end
end
section
noncomputable section
open scoped Manifold ContDiff
namespace Poincare.Geometry.Euclidean
variable {E : Type*} [Qb E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] {v : E}
def aDg (hv : ‖v‖ = 1) : (Real × (Real ∙ v)ᗮ) ≃L[Real] E :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => z.1 • v + (z.2 : E)
    invFun := fun x => (inner Real v x, (Real ∙ v)ᗮ.orthogonalProjectionOnto x)
    left_inv := by
      intro z
      apply Prod.ext
      · simp [inner_add_right, inner_smul_right, hv,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2.property]
      · simp
    right_inv := by
      intro x
      nth_rw 2 [← (Real ∙ v).starProjection_add_starProjection_orthogonal x]
      rw [Submodule.starProjection_unit_singleton Real hv]
      rfl
    map_add' := by
      intro z w
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
      abel
    map_smul' := by
      intro a z
      simp [smul_add, smul_smul] }
@[simp] theorem glm (hv : ‖v‖ = 1) (t : Real) (x : (Real ∙ v)ᗮ) :
    aDg hv (t, x) = t • v + (x : E) := rfl
@[simp] theorem aeWT (hv : ‖v‖ = 1) (x : E) :
    (aDg hv).symm x =
      (inner Real v x, (Real ∙ v)ᗮ.orthogonalProjectionOnto x) := rfl
@[simp] theorem cF8 (hv : ‖v‖ = 1) (z : Real × (Real ∙ v)ᗮ) :
    inner Real v (aDg hv z) = z.1 :=
  congrArg Prod.fst ((aDg hv).symm_apply_apply z)
end Poincare.Geometry.Euclidean
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
noncomputable section
theorem ContinuousLinearEquiv.nL9
    {K E F : Type*} [Qn K]
    [Qb E] [Qc K E]
    [Qb F] [Qc K F]
    (e : E ≃L[K] F) (M : Type*) [Qa M]
    [Qd E M] {r : ℕ∞ω} [Qi 𝓘(K, E) r M] :
    ∃ C : Qd F M, letI := C
      Qi 𝓘(K, F) r M ∧
      Qo 𝓘(K, E) 𝓘(K, F) r (id : M → M) ∧
      Qo 𝓘(K, F) 𝓘(K, E) r (id : M → M) := by
  let f : Qm E F := e.toHomeomorph.toOpenPartialHomeomorph
  have hf : f.source = (Set.univ : Set E) := by simp [f]
  let : Qd F E := f.singletonChartedSpace hf
  let C : Qd F M := ChartedSpace.comp F E M
  let : Qd F M := C
  let G₁ : StructureGroupoid F := contDiffGroupoid r (𝓘(K, F))
  let G₂ : StructureGroupoid E := contDiffGroupoid r (𝓘(K, E))
  have bHA : @HasGroupoid F _ E _ (f.singletonChartedSpace hf) G₁ :=
    f.singleton_hasGroupoid hf G₁
  let : @HasGroupoid F _ E _ (f.singletonChartedSpace hf) G₁ := bHA
  have hconj : ∀ g ∈ G₂, ChartedSpace.LiftPropOn
      (StructureGroupoid.IsLocalStructomorphWithinAt G₁) (g : E → E) g.source := by
    intro g hg x hx
    rw [ChartedSpace.liftPropWithinAt_iff']
    refine ⟨g.continuousOn.continuousWithinAt hx, ?_⟩
    intro hy
    let q : Qm F F := f.symm.trans (g.trans f)
    have hqmem : q ∈ G₁ := by
      change q ∈ contDiffGroupoid r (𝓘(K, F))
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      have hg' := (show g ∈ contDiffGroupoid r (𝓘(K, E)) from hg)
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hg'
      have aEK : Qj K r (g : E → E) g.source := by
        simpa [contDiffPregroupoid] using hg'.1
      have hginv : Qj K r (g.symm : E → E) g.symm.source := by
        simpa [contDiffPregroupoid] using hg'.2
      have aVd : Qj K r (q : F → F) q.source := by
        simpa [q, f, Function.comp_def] using e.contDiff.comp_contDiffOn
          (aEK.comp_continuousLinearMap (e.symm : F →L[K] E))
      have sp1 : Qj K r (q.symm : F → F) q.symm.source := by
        simpa [q, f, Function.comp_def] using e.contDiff.comp_contDiffOn
          (hginv.comp_continuousLinearMap (e.symm : F →L[K] E))
      exact ⟨by simpa [contDiffPregroupoid] using aVd,
        by simpa [contDiffPregroupoid] using sp1⟩
    refine ⟨q, hqmem, ?_, ?_⟩
    · intro y hy'
      simp [q, f]
    · simpa [q, f, hf] using hx
  have hcomp : @HasGroupoid F _ M _ C G₁ := by
    let : @HasGroupoid F _ E _ (f.singletonChartedSpace hf) G₁ := bHA
    exact StructureGroupoid.HasGroupoid.comp G₂ hconj
  let : @HasGroupoid F _ M _ C G₁ := hcomp
  have hM : Qi 𝓘(K, F) r M := IsManifold.mk' (𝓘(K, F)) r M
  let : Qi 𝓘(K, F) r M := hM
  refine ⟨C, hM, ?_, ?_⟩
  · rw [contMDiff_iff]
    refine ⟨continuous_id, ?_⟩
    intro x y
    have hxy := (contDiffGroupoid r (𝓘(K, E))).compatible
      (chart_mem_atlas E x) (chart_mem_atlas E y)
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hxy
    have adx : Qj K r
        ((chartAt E x).symm.trans (chartAt E y) : E → E)
        ((chartAt E x).symm.trans (chartAt E y)).source := by
      simpa [contDiffPregroupoid] using hxy.1
    rw [extChartAt_comp]
    simpa [extChartAt, f, Function.comp_def] using e.contDiff.comp_contDiffOn adx
  · rw [contMDiff_iff]
    refine ⟨continuous_id, ?_⟩
    intro x y
    have hxy := (contDiffGroupoid r (𝓘(K, E))).compatible
      (chart_mem_atlas E x) (chart_mem_atlas E y)
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hxy
    have adx : Qj K r
        ((chartAt E x).symm.trans (chartAt E y) : E → E)
        ((chartAt E x).symm.trans (chartAt E y)).source := by
      simpa [contDiffPregroupoid] using hxy.1
    rw [extChartAt_comp]
    simpa [extChartAt, f, Function.comp_def, Set.preimage, Set.inter_def] using
      adx.comp_continuousLinearMap (e.symm : F →L[K] E)
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric IsManifold
open scoped Manifold ContDiff
namespace Poincare.Geometry.Manifold.Circle
private abbrev E1 := Qf Real (Fin 1)
private abbrev S1 := sphere (0 : Qf Real (Fin 2)) 1
private instance : Fact (Module.finrank Real (Qf Real (Fin 2)) = 1 + 1) :=
  ⟨by simp⟩
theorem soX (p : S1) :
    ∃ e : Qm Real S1,
      e.source = univ ∧ e.target = {p}ᶜ ∧
      Qo 𝓘(Real, Real) (𝓡 1) ∞ e ∧
      Qg (𝓡 1) 𝓘(Real, Real) ∞ e.symm e.target ∧
      Function.Injective e := by
  let A : Real ≃L[Real] E1 :=
    ((EuclideanSpace.equiv (Fin 1) Real).trans
      (LinearEquiv.funUnique (Fin 1) Real Real).toContinuousLinearEquiv).symm
  let c := stereographic' 1 p
  have hc : c ∈ maximalAtlas (𝓡 1) ∞ S1 :=
    IsManifold.subset_maximalAtlas ⟨p, rfl⟩
  have hcs : Qo (𝓡 1) (𝓡 1) ∞ c.symm := by
    rw [← contMDiffOn_univ]
    simpa only [c, stereographic'_target] using contMDiffOn_symm_of_mem_maximalAtlas hc
  let e := A.toHomeomorph.toOpenPartialHomeomorph.trans c.symm
  have hes : e.source = univ := by simp [e, c]
  have het : e.target = {p}ᶜ := by simp [e, c]
  refine ⟨e, hes, het, hcs.comp A.contDiff.contMDiff, ?_, ?_⟩
  · simpa [e, c] using
      A.symm.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)
  · intro x y hxy
    exact e.injOn (hes ▸ mem_univ x) (hes ▸ mem_univ y) hxy
theorem soY
    {K : Set S1} (hK : Qq K) (hconn : IsConnected K)
    (p : S1) (hp : p ∉ K) :
    ∃ (e : Qm Real S1) (a b : Real),
      e.source = univ ∧ e.target = {p}ᶜ ∧
      Qo 𝓘(Real, Real) (𝓡 1) ∞ e ∧
      Qg (𝓡 1) 𝓘(Real, Real) ∞ e.symm e.target ∧
      Function.Injective e ∧ a ≤ b ∧ e '' Icc a b = K ∧
      (K.Nontrivial → a < b) := by
  obtain ⟨e, hes, het, he, hei, cqH⟩ := soX p
  have hKt : K ⊆ e.target := by
    intro x hx
    rw [het]
    simpa only [mem_compl_iff, mem_singleton_iff] using ne_of_mem_of_not_mem hx hp
  have hcont : Qh e.symm K := e.continuousOn_symm.mono hKt
  have hcompact : Qq (e.symm '' K) := hK.image_of_continuousOn hcont
  have hconnected : IsConnected (e.symm '' K) := hconn.image _ hcont
  have ahM := eq_Icc_of_connected_compact hconnected hcompact
  have hle : sInf (e.symm '' K) ≤ sSup (e.symm '' K) :=
    csInf_le_csSup hconnected.nonempty hcompact.bddBelow hcompact.bddAbove
  have himage : e '' Icc (sInf (e.symm '' K)) (sSup (e.symm '' K)) = K := by
    rw [← ahM]
    ext x
    constructor
    · rintro ⟨t, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [e.right_inv (hKt hy)] using hy
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, e.right_inv (hKt hx)⟩
  refine ⟨e, _, _, hes, het, he, hei, cqH, hle, himage, ?_⟩
  intro hn
  refine lt_of_le_of_ne hle ?_
  intro hab
  rw [hab, Icc_self, image_singleton] at himage
  exact hn.not_subsingleton (himage ▸ subsingleton_singleton)
end Poincare.Geometry.Manifold.Circle
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology AddCommGroup
open scoped Manifold ContDiff
set_option maxHeartbeats 800000 in
theorem AddCircle.nLN
    {E : Type*} [Qb E] [Qc ℝ E]
    (e : ℝ ≃L[ℝ] E) {p : ℝ} (hp : 0 < p) :
    ∃ C : Qd E (Qt p), letI := C
      Qi 𝓘(ℝ, E) ∞ (Qt p) ∧
      Qv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun s : ℝ => (s : Qt p)) ∧
      ∀ s : ℝ, Jj 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun r : ℝ => (r : Qt p)) s e.toContinuousLinearMap := by
  classical
  let : Fact (0 < p) := ⟨hp⟩
  let O := AddCircle.openPartialHomeomorphCoe p
  let f (a : ℝ) : Qm (Qt p) E :=
    (O a).symm.trans e.toHomeomorph.toOpenPartialHomeomorph
  let cut (q : Qt p) : ℝ := (AddCircle.equivIco p 0 q : ℝ) - p / 2
  have hsource (q : Qt p) : q ∈ (f (cut q)).source := by
    have hr : (AddCircle.equivIco p 0 q : ℝ) ∈ Ioo (cut q) (cut q + p) := by
      dsimp only [cut]
      constructor <;> linarith
    have hq := (O (cut q)).map_source hr
    simpa [f, O] using hq
  let C : Qd E (Qt p) :=
    { atlas := Set.range f
      chartAt := fun q => f (cut q)
      mem_chart_source := hsource
      chart_mem_atlas := fun q => ⟨cut q, rfl⟩ }
  let : Qd E (Qt p) := C
  have lC (q : Qt p) : chartAt E q = f (cut q) := rfl
  have hmod (a x : ℝ) (hx : (x : Qt p) ≠ (a : Qt p)) :
      Qz ℝ ∞ (fun r : ℝ => e (AddCircle.equivIco p a (r : Qt p))) x ∧
      Qu (fun r : ℝ => e (AddCircle.equivIco p a (r : Qt p)))
        e.toContinuousLinearMap x := by
    have hk := eventuallyEq_toIcoDiv_nhds hp a
      (not_modEq_iff_ne_mod_zmultiples.mpr hx)
    have heq : (fun r : ℝ => e (AddCircle.equivIco p a (r : Qt p))) =ᶠ[𝓝 x]
        (fun r => e (r - toIcoDiv hp a x • p)) := by
      filter_upwards [hk] with r hr
      change e (toIcoMod hp a r) = _
      dsimp only [toIcoMod]
      rw [hr]
    refine ⟨(e.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq heq,
      ?_⟩
    have hd := e.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const (toIcoDiv hp a x • p))
    simpa only [ContinuousLinearMap.comp_id] using hd.congr_of_eventuallyEq heq
  have hM : Qi 𝓘(ℝ, E) ∞ (Qt p) := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ z hz
    have hz' : ((e.symm z : ℝ) : Qt p) ≠ (b : Qt p) := by
      simpa [f, O] using hz.1.2
    apply ContDiffAt.contDiffWithinAt
    simpa [f, O, Function.comp_def] using
      (hmod b (e.symm z) hz').1.comp z e.symm.contDiff.contDiffAt
  let : Qi 𝓘(ℝ, E) ∞ (Qt p) := hM
  have b8K : Qo 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s : ℝ => (s : Qt p)) := by
    intro s
    apply contMDiffAt_iff.mpr
    refine ⟨(AddCircle.continuous_mk' p).continuousAt, ?_⟩
    have hs : (s : Qt p) ≠ (cut (s : Qt p) : Qt p) := by
      simpa [f, O] using hsource (s : AddCircle p)
    simpa [extChartAt, lC, f, O, Function.comp_def] using
      (hmod (cut (s : Qt p)) s hs).1.contDiffWithinAt (s := Set.univ)
  refine ⟨C, hM, ?_, ?_⟩
  · intro s
    let a := s - p / 2
    have hs : s ∈ (O a).source := by
      change s ∈ Ioo (s - p / 2) (s - p / 2 + p)
      constructor <;> linarith
    have hf : f a ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (Qt p) :=
      IsManifold.subset_maximalAtlas ⟨a, rfl⟩
    have hinv : Qg 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (O a).symm (O a).target := by
      have hi := e.symm.contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hf)
      change Qg 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun q : Qt p => (AddCircle.equivIco p a q : ℝ)) {(a : Qt p)}ᶜ
      simpa [f, O, Function.comp_def] using hi
    let Φ : Ja 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ℝ (Qt p) ∞ :=
      { toPartialEquiv := (O a).toPartialEquiv
        open_source := (O a).open_source
        open_target := (O a).open_target
        contMDiffOn_toFun := b8K.contMDiffOn
        contMDiffOn_invFun := hinv }
    exact ⟨Φ, hs, fun _ _ => rfl⟩
  · intro s
    refine ⟨(AddCircle.continuous_mk' p).continuousAt, ?_⟩
    have hs : (s : Qt p) ≠ (cut (s : Qt p) : Qt p) := by
      simpa [f, O] using hsource (s : AddCircle p)
    simpa [writtenInExtChartAt, extChartAt, lC, f, O, Function.comp_def] using
      (hmod (cut (s : Qt p)) s hs).2.hasFDerivWithinAt (s := Set.univ)
end
section
namespace Poincare
variable (H : Type*) [Qa H] [LocallyConnectedSpace H]
  {M : Type*} [Qa M] [Qd H M]
def atD (p : M) : TopologicalSpace.Opens M := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  exact ⟨connectedComponent p, isOpen_connectedComponent⟩
@[simp] theorem aeV7 (p : M) :
    (atD H p : Set M) = connectedComponent p := rfl
instance aeV8 (p : M) :
    ConnectedSpace (atD H p) :=
  Subtype.connectedSpace isConnected_connectedComponent
end Poincare
end
section
set_option autoImplicit true
open Set Function Filter
open scoped Manifold Topology ContDiff
namespace Poincare.Manifold
variable {E : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [Qa H]
  (I : Qe ℝ E H) {M : Type*} [Qa M]
  [Qd H M] [Qi I ∞ M] [T2Space M] [SecondCountableTopology M]
theorem fCm {C U : Set M} (hC : Qq C)
    (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ f : M → ℝ, Qo I 𝓘(ℝ, ℝ) ∞ f ∧ Jq f ∧
      tsupport f ⊆ U ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝ˢ C, f x = 1) ∧
      ∀ c ∈ Ioo (0 : ℝ) 1,
        Qq {x | c ≤ f x} ∧ C ⊆ interior {x | c ≤ f x} ∧
          {x | c ≤ f x} ⊆ U ∧ frontier {x | c ≤ f x} ⊆ {x | f x = c} := by
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hCL, hLU⟩ := exists_compact_between hC hU hCU
  obtain ⟨f, hf1, hf0, hf01⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hC.isClosed hCL
  have hsupp : tsupport (f : M → ℝ) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra h
    exact hx (hf0 x h)
  have dwX : Jq (f : M → ℝ) :=
    hL.of_isClosed_subset (isClosed_tsupport _) hsupp
  refine ⟨f, f.contMDiff, dwX, hsupp.trans hLU, hf01, hf1, ?_⟩
  intro c hc
  have nMb : {x | c ≤ f x} ⊆ tsupport (f : M → ℝ) := by
    intro x hx
    apply subset_tsupport
    exact ne_of_gt (hc.1.trans_le hx)
  refine ⟨dwX.of_isClosed_subset (isClosed_le continuous_const f.contMDiff.continuous) nMb,
    ?_, nMb.trans (hsupp.trans hLU), ?_⟩
  · intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [((isOpen_lt continuous_const f.contMDiff.continuous).mem_nhds
      (show c < f x by rw [hf1.self_of_nhdsSet x hx]; exact hc.2))] with y hy
    exact hy.le
  · intro x hx
    exact (frontier_le_subset_eq continuous_const f.contMDiff.continuous hx).symm
end Poincare.Manifold
end
section
open Set ChartedSpace
open scoped Manifold Topology
namespace Poincare.Manifold
variable {E : Type*} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {I : Qe ℝ E H} [I.Boundaryless]
  {M : Type*} [Qa M] [Qd H M] [Qi I 1 M]
theorem nMc {f : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hdf : ∀ x v, mvfderiv I f x v = 0) : IsLocallyConstant f := by
  intro s
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  let e := extChartAt I x
  have he : IsOpen e.target := isOpen_extChartAt_target x
  have he' : ∀ y ∈ e.target, Qp 𝓘(ℝ, E) I e.symm y :=
    fun y hy => (mdifferentiableOn_extChartAt_symm y hy).mdifferentiableAt (he.mem_nhds hy)
  have hf' : Jc ℝ (f ∘ e.symm) e.target := by
    intro y hy
    exact ((hf (e.symm y)).comp y (he' y hy)).differentiableAt.differentiableWithinAt
  have hdf' : e.target.EqOn (fderiv ℝ (f ∘ e.symm)) 0 := by
    intro y hy
    ext v
    rw [← mfderiv_eq_fderiv]
    change mvfderiv 𝓘(ℝ, E) (f ∘ e.symm) y v = 0
    exact (mvfderiv_comp_apply y (hf (e.symm y)) (he' y hy) v).trans (hdf _ _)
  have hu := he.isOpen_inter_preimage_of_fderiv_eq_zero hf' hdf' s
  refine ⟨e.source ∩ e ⁻¹' (e.target ∩ (f ∘ e.symm) ⁻¹' s), ?_,
    isOpen_extChartAt_preimage' x hu, ?_⟩
  · intro y hy
    simpa only [mem_preimage, Function.comp_apply, e.left_inv hy.1] using hy.2.2
  · have hx' : x ∈ e.source := mem_extChartAt_source x
    refine ⟨hx', e.map_source hx', ?_⟩
    simpa only [mem_preimage, Function.comp_apply, e.left_inv hx'] using hx
theorem nMd [Jf M] {f : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hdf : ∀ x v, mvfderiv I f x v = 0) (x y : M) : f x = f y :=
  (nMc hf hdf).apply_eq_of_preconnectedSpace x y
theorem gky [Jf M] {f : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (hdf : ∀ x v, mvfderiv I f x v = 0) : ∃ c : ℝ, ∀ x, f x = c := by
  obtain ⟨c, hc⟩ := (nMc hf hdf).exists_eq_const
  exact ⟨c, fun x => congrFun hc x⟩
end Poincare.Manifold
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold
theorem cXY
    {n : ℕ} {M : Type*} [Qa M] [T2Space M]
    [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) :
    ∃ F : M → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ F ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨χ, _, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp
    (hU.mem_nhds hx)
  refine ⟨fun y => χ y * f y, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ U
    · exact χ.contMDiffAt.smul (hf.contMDiffAt (hU.mem_nhds hy))
    · apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hχU h))
      filter_upwards [hz] with z hz
      simp [hz]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]
end Poincare.Manifold
end
section
open scoped Manifold ContDiff
namespace PoincareMT
theorem e8z
    {EB H B : Type*} [Qb EB] [Qc ℝ EB]
    [Qa H] [Qa B] [Qd H B]
    {IB : Qe ℝ EB H}
    {E E' : Type*} [Qb E] [Qc ℝ E]
    [Qb E'] [Qc ℝ E'] [FiniteDimensional ℝ E]
    {f : B → E →L[ℝ] E'} {x : B}
    (hf : ∀ v, Qr IB 𝓘(ℝ, E') ∞ (fun y => f y v) x) :
    Qr IB 𝓘(ℝ, E →L[ℝ] E') ∞ f x := by
  let d := Module.finrank ℝ E
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e₂ := (e₁.arrowCongr (1 : E' ≃L[ℝ] E')).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.contDiff.contMDiff.contMDiffAt.comp x
    (contMDiffAt_pi_space.mpr fun i => hf _)
end PoincareMT
end
section
open scoped Manifold ContDiff
namespace Poincare.Manifold
variable {E H M : Type*} [Qb E] [Qc ℝ E]
  [Qa H] {I : Qe ℝ E H}
  [Qa M] [Qd H M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma dwW (G : M → Matrix ι ι ℝ) (x : M)
    (hG : ∀ i j, Qr I 𝓘(ℝ, ℝ) ∞ (fun y => G y i j) x) :
    Qr I 𝓘(ℝ, ℝ) ∞ (fun y => (G y).det) x := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul
    (ContMDiffAt.prod fun i _ => hG (σ i) i)
lemma d2r (G : M → Matrix ι ι ℝ) (x : M)
    (hG : ∀ i j, Qr I 𝓘(ℝ, ℝ) ∞ (fun y => G y i j) x)
    (hx : (G x).det ≠ 0) (i j : ι) :
    Qr I 𝓘(ℝ, ℝ) ∞ (fun y => (G y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((dwW G x hG).inv₀ hx).mul
  apply dwW
  intro a b
  by_cases ha : a = j
  · subst a
    simpa using (contMDiffAt_const (I := I) (x := x) (n := ∞)
      (c := (Pi.single i (1 : ℝ) : ι → ℝ) b))
  · simpa [Matrix.updateRow_apply, ha] using hG a b
end Poincare.Manifold
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Filter Bundle
namespace Poincare.Manifold
variable {E : Type*} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {I : Qe ℝ E H}
  {M : Type*} [Qa M] [Qd H M] [Qi I ∞ M]
private lemma sp7
    {f : M → ℝ} {X : (x : M) → Ql I x} {x : M}
    (hf : Qr I 𝓘(ℝ, ℝ) ∞ f x)
    (hX : Qr I (I.prod 𝓘(ℝ, E)) ∞ (T% X) x) :
    Qr I 𝓘(ℝ, ℝ) ∞ (fun y => mvfderiv I f y (X y)) x := by
  have hd := hf.mfderiv_const (m := ∞) (by simp)
  have h := hd.clm_apply_of_inCoordinates hX hf
  rw [contMDiffAt_totalSpace] at h
  convert h.2 using 1
  funext y
  simp only [mvfderiv, ContinuousLinearMap.comp_apply]
  simp
  rfl
lemma emB
    {f : ℝ × M → ℝ} {t : ℝ} {x : M}
    {X : (y : M) → Ql I y}
    (hf : Qr (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ f (t, x))
    (hX : Qr I (I.prod 𝓘(ℝ, E)) ∞ (T% X) x) :
    Qr (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => mvfderiv I (fun y => f (p.1, y)) p.2 (X p.2)) (t, x) := by
  let V : (p : ℝ × M) → Ql (𝓘(ℝ, ℝ).prod I) p := fun p => (0, X p.2)
  have hzero : Qr (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => (⟨p.1, (0 : ℝ)⟩ : Jl 𝓘(ℝ, ℝ) ℝ)) (t, x) := by
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_fst, ?_⟩
    simpa only [TangentBundle.trivializationAt_apply, mfld_simps, map_zero] using
      (contMDiffAt_const (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ))
        (n := ∞) (c := (0 : ℝ)) (x := (t, x)))
  have hV := (contMDiff_equivTangentBundleProd_symm
    (I := 𝓘(ℝ, ℝ)) (I' := I) (M := ℝ) (M' := M) (n := ∞)).contMDiffAt.comp
    (t, x) (hzero.prodMk (hX.comp (t, x) contMDiffAt_snd))
  have h := sp7 hf hV
  apply h.congr_of_eventuallyEq
  have iJ := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
    (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp))
  filter_upwards [iJ] with p hp
  have he := mfderiv_prod_eq_add_apply (hp.mdifferentiableAt (by simp))
    (v := V p)
  simp only [V, map_zero, zero_add] at he
  change mfderiv I 𝓘(ℝ, ℝ) (fun y => f (p.1, y)) p.2 (X p.2) =
    mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) f p (0, X p.2)
  exact he.symm
end Poincare.Manifold
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
noncomputable section
namespace Poincare.Manifold.cj1
variable {H X M : Type*} [Qa H] [Qa X]
  [Qa M] [Qd H M]
  {f : X → M} (hf : IsLocalHomeomorph f)
def a8y (x : X) : Qm X H :=
  (hf.localInverseAt x).symm.trans (chartAt H (f x))
@[reducible] def chartedSpace : ChartedSpace H X where
  atlas := range (a8y (H := H) hf)
  chartAt := a8y hf
  mem_chart_source x := by simp [a8y]
  chart_mem_atlas x := ⟨x, rfl⟩
theorem jdW (x y : X) : a8y (H := H) hf x y = chartAt H (f x) (f y) := by
  simp [a8y]
theorem kFO (x : X) {z : H}
    (hz : z ∈ (a8y (H := H) hf x).target) :
    f ((a8y (H := H) hf x).symm z) = (chartAt H (f x)).symm z := by
  apply hf.apply_localInverseAt_of_mem
  exact hz.2
variable {𝕜 E : Type*} [Qn 𝕜] [Qb E]
  [Qc 𝕜 E] (I : Qe 𝕜 E H) (r : ℕ∞ω)
private theorem soW (a : H) {g : H → H} {s : Set H}
    (hg : Qg I I r g s) :
    Qj 𝕜 r (I ∘ g ∘ I.symm) (I.symm ⁻¹' s ∩ range I) := by
  have hs : s ⊆ (extChartAt I a).source := by simp
  have ht : MapsTo g s (extChartAt I a).source := by simp
  have h := (contMDiffOn_iff_of_subset_source' hs ht).mp hg
  have hset : extChartAt I a '' s = I.symm ⁻¹' s ∩ range I := by
    rw [← I.image_eq]
    apply Set.image_congr'
    intro z
    simp only [extChartAt_coe, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      Function.comp_apply, id_eq]
  rw [hset] at h
  refine h.congr (fun z _ => ?_)
  simp only [Function.comp_apply, extChartAt_coe, extChartAt_coe_symm, chartAt_self_eq,
    OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq]
theorem isManifold [Qi I r M] :
    letI := chartedSpace (H := H) hf
    Qi I r X := by
  let := chartedSpace (H := H) hf
  apply isManifold_of_contDiffOn I r X
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  apply soW I r (chartAt H (f x) (f x))
  have hbase : Qg I I r
      ((chartAt H (f x)).symm.trans (chartAt H (f y)))
      ((chartAt H (f x)).symm.trans (chartAt H (f y))).source :=
    (contMDiffOn_chart (I := I) (x := f y)).comp'
      (contMDiffOn_chart_symm (I := I) (x := f x))
  have hsub : ((a8y (H := H) hf x).symm.trans (a8y (H := H) hf y)).source ⊆
      ((chartAt H (f x)).symm.trans (chartAt H (f y))).source := by
    intro z hz
    refine ⟨hz.1.1, ?_⟩
    have h := hz.2.2
    change (hf.localInverseAt y).symm ((a8y hf x).symm z) ∈
      (chartAt H (f y)).source at h
    simp only [hf.localInverseAt_symm, kFO hf x hz.1] at h
    exact h
  apply (hbase.mono hsub).congr
  intro z hz
  change (a8y hf y) ((a8y hf x).symm z) =
    chartAt H (f y) ((chartAt H (f x)).symm z)
  rw [jdW, kFO hf x hz.1]
theorem isLocalDiffeomorph [Qi I r M] :
    letI := chartedSpace (H := H) hf
    Qv I I r f := by
  let := chartedSpace (H := H) hf
  let := isManifold hf I r
  intro x
  have hx : a8y (H := H) hf x ∈ IsManifold.maximalAtlas I r X :=
    IsManifold.subset_maximalAtlas ⟨x, rfl⟩
  have hy : chartAt H (f x) ∈ IsManifold.maximalAtlas I r M :=
    IsManifold.chart_mem_maximalAtlas (f x)
  let dx : Ja I I X H r :=
    { toPartialEquiv := (a8y hf x).toPartialEquiv
      open_source := (a8y hf x).open_source
      open_target := (a8y hf x).open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hx
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hx }
  let dy : Ja I I M H r :=
    { toPartialEquiv := (chartAt H (f x)).toPartialEquiv
      open_source := (chartAt H (f x)).open_source
      open_target := (chartAt H (f x)).open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hy
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hy }
  refine ⟨dx.trans dy.symm, ?_, ?_⟩
  · change x ∈ (a8y hf x).source ∧
      a8y hf x x ∈ (chartAt H (f x)).target
    constructor
    · exact mem_chart_source H x
    · rw [jdW]
      exact (chartAt H (f x)).map_source (mem_chart_source H (f x))
  · intro y hy
    change f y = (chartAt H (f x)).symm (a8y hf x y)
    rw [jdW]
    apply ((chartAt H (f x)).left_inv _).symm
    have h := hy.1.2
    change (hf.localInverseAt x).symm y ∈ (chartAt H (f x)).source at h
    simpa only [hf.localInverseAt_symm] using h
theorem nLK [Qi I r M] {g : X → X}
    (hg : Jd g) :
    letI := chartedSpace (H := H) hf
    Qo I I r (f ∘ g) → Qo I I r g := by
  let := chartedSpace (H := H) hf
  let := isManifold hf I r
  intro hfg x
  let hx := isLocalDiffeomorph hf I r (g x)
  have hs := hx.localInverse_contMDiffAt.comp x (hfg x)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    (hx.localInverse.open_target.mem_nhds hx.localInverse_mem_target)] with y hy
  exact (hx.localInverse_left_inv hy).symm
end Poincare.Manifold.cj1
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle ChartedSpace IsManifold
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold
variable {E H M : Type*} [Qb E] [Qc Real E]
  [Qa H] {I : Qe Real E H}
  [Qa M] [Qd H M] [Qi I 1 M]
theorem jec {h : M → Real}
    (hh : Qo I 𝓘(Real, Real) 1 h) :
    IsClosed {p : M | mfderiv I 𝓘(Real, Real) h p = 0} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let A := inTangentCoordinates I 𝓘(Real, Real) id h
    (mfderiv I 𝓘(Real, Real) h) p
  have hA : ContinuousAt A p :=
    ((hh p).mfderiv_const (m := 0) (by simp)).continuousAt
  have hself : A p = mfderiv I 𝓘(Real, Real) h p := by
    dsimp [A]
    rw [inTangentCoordinates_eq id h _ (mem_chart_source _ p) (mem_chart_source _ (h p))]
    ext u
    change tangentCoordChange 𝓘(Real, Real) (h p) (h p) (h p)
      (mfderiv I 𝓘(Real, Real) h p (tangentCoordChange I p p p u)) = _
    rw [tangentCoordChange_self (mem_extChartAt_source p),
      tangentCoordChange_self (mem_extChartAt_source (h p))]
    rfl
  have ha : A p ≠ 0 := by rwa [hself]
  filter_upwards [hA.eventually_ne ha] with q hq
  intro hzero
  change mfderiv I 𝓘(Real, Real) h q = 0 at hzero
  apply hq
  simp [A, inTangentCoordinates, ContinuousLinearMap.inCoordinates, hzero]
theorem sp2 [CompactSpace M] {h : M → Real}
    (hh : Qo I 𝓘(Real, Real) 1 h) :
    Qq (h '' {p : M | mfderiv I 𝓘(Real, Real) h p = 0}) :=
  (jec hh).isCompact.image hh.continuous
theorem nMa [CompactSpace M] {h : M → Real}
    (hh : Qo I 𝓘(Real, Real) 1 h) :
    IsClosed (h '' {p : M | mfderiv I 𝓘(Real, Real) h p = 0}) :=
  (sp2 hh).isClosed
end Poincare.Geometry.Manifold
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff
universe u
namespace Poincare.Manifold
variable {n : ℕ} {M : Type u} [Qa M]
  [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem nLO {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I) :
    Qg 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun u => (⟨γ u, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u (1 : ℝ)⟩ :
        TotalSpace (Qf ℝ (Fin n)) (Ql (𝓡 n)))) I := by
  have hunit : Qo 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun u : ℝ => (⟨u, (1 : ℝ)⟩ : Jl 𝓘(ℝ, ℝ) ℝ)) := by
    intro u
    apply contMDiffAt_totalSpace.mpr
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))
        (n := ∞) (x := u) (c := (1 : ℝ)))
  have h := (hγ.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    hI.uniqueMDiffOn).comp hunit.contMDiffOn (fun u hu => hu)
  apply h.congr
  intro u hu
  simp only [Function.comp_def, tangentMapWithin]
  rw [mfderivWithin_of_mem_nhds (hI.mem_nhds hu)]
end Poincare.Manifold
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
private theorem son
    {n : ℕ} {M : Type*} [Qa M]
    [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {F : ℝ × M → ℝ} {σ : M → ℝ} {I : Set ℝ} {V : Set M}
    (hI : IsOpen I) (hV : IsOpen V)
    (hF : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (I ×ˢ V))
    (hroot : ∀ y ∈ V, σ y ∈ I ∧ F (σ y, y) = 0)
    (hinj : ∀ y ∈ V, InjOn (fun s => F (s, y)) I)
    {y : M} (hy : y ∈ V) {v : ℝ} (hv : v ≠ 0)
    (hder : Qs (fun s => F (s, y)) v (σ y)) :
    Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ y := by
  let e := extChartAt (𝓡 n) y
  have he := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) y
    (mem_extChartAt_target y)).contMDiffAt
      (extChartAt_target_mem_nhds' (I := 𝓡 n) (mem_extChartAt_target y))
  let G : Qf ℝ (Fin n) × ℝ → ℝ := fun q => F (q.2, e.symm q.1)
  let q₀ : Qf ℝ (Fin n) × ℝ := (e y, σ y)
  have hG : Qz ℝ ∞ G q₀ := by
    have he' : Qr 𝓘(ℝ, Qf ℝ (Fin n) × ℝ) (𝓡 n) ∞
        (fun q => e.symm q.1) q₀ := he.comp q₀ contDiffAt_fst.contMDiffAt
    have hpair : Qr 𝓘(ℝ, Qf ℝ (Fin n) × ℝ)
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ (fun q => (q.2, e.symm q.1)) q₀ :=
      contDiffAt_snd.contMDiffAt.prodMk he'
    have hF' := hF.contMDiffAt ((hI.prod hV).mem_nhds
      (show (σ y, y) ∈ I ×ˢ V from ⟨(hroot y hy).1, hy⟩))
    have aap : (q₀.2, e.symm q₀.1) = (σ y, y) := by
      simp only [q₀, e.left_inv (mem_extChartAt_source y)]
    rw [← aap] at hF'
    exact (hF'.comp q₀ hpair).contDiffAt
  have djs : Qs (fun s => G (q₀.1, s)) v (σ y) := by
    simpa only [G, q₀, e.left_inv (mem_extChartAt_source y)] using hder
  have hpart : (fderiv ℝ G q₀).comp
      (ContinuousLinearMap.inr ℝ (Qf ℝ (Fin n)) ℝ) =
      v • (ContinuousLinearMap.id ℝ ℝ) := by
    have hd := (hG.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd.comp (σ y)
      ((hasFDerivAt_const q₀.1 (σ y)).prodMk (hasFDerivAt_id (σ y)))
    have heq := hcomp.unique djs.hasFDerivAt
    apply ContinuousLinearMap.ext
    intro z
    have hz := congrArg (fun L : ℝ →L[ℝ] ℝ => L z) heq
    change fderiv ℝ G q₀ (0, z) = z * v at hz
    change fderiv ℝ G q₀ (0, z) = v * z
    simpa only [mul_comm] using hz
  have hinv : ((fderiv ℝ G q₀).comp
      (ContinuousLinearMap.inr ℝ (Qf ℝ (Fin n)) ℝ)).IsInvertible := by
    rw [hpart]
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ v hv).toContinuousLinearEquiv, ?_⟩
    apply ContinuousLinearMap.ext
    intro z
    rfl
  let ψ := hG.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ (e y) := hG.contDiffAt_implicitFunction (by simp) hinv
  have aV4 : ψ (e y) = σ y := hG.implicitFunction_apply_self (by simp) hinv
  have hψeq : ∀ᶠ z in 𝓝 (e y), G (z, ψ z) = G q₀ :=
    hG.eventually_apply_implicitFunction (by simp) hinv
  have hψI : ∀ᶠ z in 𝓝 (e y), ψ z ∈ I := by
    apply hψ.continuousAt.preimage_mem_nhds
    rw [aV4]
    exact hI.mem_nhds (hroot y hy).1
  have fCe : Qr (𝓡 n) (𝓡 n) ∞ e y := contMDiffAt_extChartAt
  have hcomp : Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => ψ (e z)) y :=
    hψ.contMDiffAt.comp y fCe
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [fCe.continuousAt hψeq, fCe.continuousAt hψI,
    hV.mem_nhds hy, extChartAt_source_mem_nhds' (I := 𝓡 n) (mem_extChartAt_source y)] with z heq hIz hz kFx
  apply (hinj z hz) (hroot z hz).1 hIz
  change F (σ z, z) = F (ψ (e z), z)
  rw [(hroot z hz).2]
  have wL : e.symm (e z) = z := e.left_inv kFx
  change 0 = F (ψ (e z), z)
  conv_rhs => arg 1; arg 2; rw [← wL]
  change 0 = G (e z, ψ (e z))
  rw [heq]
  simpa only [G, q₀, e.left_inv (mem_extChartAt_source y)] using (hroot y hy).2.symm
end Poincare.Manifold
namespace Poincare.Manifold
private theorem soq
    {F : ℝ → ℝ} {F' : ℝ → ℝ} {a b c s : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : 0 < c) (hs : s ∈ Ioo a b)
    (hF : ∀ t ∈ Ioo a b, Qs F (F' t) t)
    (hd : ∀ t ∈ Ioo a b, F' t ≤ -c) :
    |s| ≤ |F 0 - F s| / c ∧ (0 ≤ s ↔ F s ≤ F 0) := by
  have hz : (0 : ℝ) ∈ Ioo a b := ⟨ha, hb⟩
  have hcont : Qh F (Ioo a b) := fun t ht =>
    (hF t ht).continuousAt.continuousWithinAt
  have hdiff : Jc ℝ F (interior (Ioo a b)) := by
    simpa only [interior_Ioo] using
      (show DifferentiableOn ℝ F (Ioo a b) from fun t ht =>
        (hF t ht).differentiableAt.differentiableWithinAt)
  have hder : ∀ t ∈ interior (Ioo a b), deriv F t ≤ -c := by
    simpa only [interior_Ioo] using
      (show ∀ t ∈ Ioo a b, deriv F t ≤ -c from fun t ht => by
        rw [(hF t ht).deriv]; exact hd t ht)
  by_cases hpos : 0 ≤ s
  · have hle := (convex_Ioo a b).image_sub_le_mul_sub_of_deriv_le
      hcont hdiff hder 0 hz s hs hpos
    have hval : F s ≤ F 0 := by nlinarith
    refine ⟨?_, iff_of_true hpos hval⟩
    rw [abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr hval)]
    exact (le_div_iff₀ hc).mpr (by nlinarith)
  · have hneg : s < 0 := lt_of_not_ge hpos
    have hle := (convex_Ioo a b).image_sub_le_mul_sub_of_deriv_le
      hcont hdiff hder s hs 0 hz hneg.le
    have hval : F 0 < F s := by nlinarith
    refine ⟨?_, iff_of_false hpos (not_le.mpr hval)⟩
    rw [abs_of_neg hneg, abs_of_neg (sub_neg.mpr hval)]
    exact (le_div_iff₀ hc).mpr (by nlinarith)
end Poincare.Manifold
namespace Poincare.Manifold
private theorem kFy
    {F F' : ℝ → ℝ} {a b c u v : ℝ}
    (hF : ∀ s ∈ Ioo a b, Qs F (F' s) s)
    (hd : ∀ s ∈ Ioo a b, F' s ≤ -c)
    (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (huv : u ≤ v) :
    F v - F u ≤ -c * (v - u) :=
  (convex_Ioo a b).image_sub_le_mul_sub_of_deriv_le
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hF s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hF s (interior_subset hs)).deriv]; exact hd s (interior_subset hs))
    u hu v hv huv
private theorem sor
    {F F' : ℝ → ℝ} {a b c : ℝ} (hc : 0 < c)
    (hF : ∀ s ∈ Ioo a b, Qs F (F' s) s)
    (hd : ∀ s ∈ Ioo a b, F' s ≤ -c) : StrictAntiOn F (Ioo a b) := by
  intro u hu v hv huv
  have hle := kFy hF hd hu hv huv.le
  have hneg : -c * (v - u) < 0 := mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr huv)
  linarith
end Poincare.Manifold
namespace Poincare.Manifold
theorem nLy
    {n : ℕ} {M : Type*} [Qa M]
    [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {F : ℝ × M → ℝ} {F' : ℝ × M → ℝ} {W : Set M} (hW : IsOpen W)
    {T δ c : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (hc : 0 < c)
    (hF : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F
      (Ioo (-δ) (T + δ) ×ˢ W))
    (hder : ∀ y ∈ W, ∀ s ∈ Ioo (-δ) (T + δ), Qs (fun u => F (u, y)) (F' (s, y)) s)
    (hbound : ∀ y ∈ W, ∀ s ∈ Ioo (-δ) (T + δ), F' (s, y) ≤ -c)
    (t : ℝ) :
    ∃ (V : Set M) (σ : M → ℝ), IsOpen V ∧ V ⊆ W ∧
      {y | y ∈ W ∧ t ≤ F (0, y) ∧ F (0, y) ≤ t + c * T} ⊆ V ∧
      Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ V ∧
      (∀ y ∈ V, σ y ∈ Ioo (-δ) (T + δ) ∧ F (σ y, y) = t ∧
        |σ y| ≤ |F (0, y) - t| / c ∧ (0 ≤ σ y ↔ t ≤ F (0, y)) ∧
        (F (0, y) = t → σ y = 0)) ∧
      ∀ y ∈ V, t ≤ F (0, y) → F (0, y) ≤ t + c * T → σ y ∈ Icc 0 T := by
  classical
  let a := -δ / 2
  let b := T + δ / 2
  have ha : a ∈ Ioo (-δ) (T + δ) := by constructor <;> dsimp [a] <;> linarith
  have hb : b ∈ Ioo (-δ) (T + δ) := by constructor <;> dsimp [b] <;> linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hzero : (0 : ℝ) ∈ Ioo (-δ) (T + δ) := by constructor <;> linarith
  have hIcc : Icc a b ⊆ Ioo (-δ) (T + δ) := fun _ hu =>
    ⟨ha.1.trans_le hu.1, hu.2.trans_lt hb.2⟩
  have jdR (s : ℝ) (hs : s ∈ Ioo (-δ) (T + δ)) :
      Qh (fun y => F (s, y)) W := by
    intro y hy
    exact ((hF.contMDiffAt ((isOpen_Ioo.prod hW).mem_nhds ⟨hs, hy⟩)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt.continuousWithinAt
  let V := W ∩ {y | t < F (a, y)} ∩ {y | F (b, y) < t}
  have hVo : IsOpen V := by
    have kFz := (jdR a ha).isOpen_inter_preimage hW (isOpen_Ioi (a := t))
    have kFA := (jdR b hb).isOpen_inter_preimage hW (isOpen_Iio (a := t))
    convert kFz.inter kFA using 1
    ext y
    simp only [V, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, mem_Iio]
    tauto
  have hVW : V ⊆ W := fun _ hy => hy.1.1
  have hK : {y | y ∈ W ∧ t ≤ F (0, y) ∧ F (0, y) ≤ t + c * T} ⊆ V := by
    intro y hy
    have hleft := Poincare.Manifold.kFy
      (hder y hy.1) (hbound y hy.1) ha hzero (by dsimp [a]; linarith)
    have hright := Poincare.Manifold.kFy
      (hder y hy.1) (hbound y hy.1) hzero hb (by dsimp [b]; linarith)
    refine ⟨⟨hy.1, ?_⟩, ?_⟩
    · change t < F (a,y)
      have hpos : 0 < c * (0-a) := mul_pos hc (by dsimp[a]; linarith)
      nlinarith [hy.2.1]
    · change F (b,y) < t
      have hpos : 0 < c * (b-T) := mul_pos hc (by dsimp[b]; linarith)
      nlinarith [hy.2.2]
  have hex (y : M) : ∃ s : ℝ, y ∈ V → s ∈ Ioo (-δ) (T + δ) ∧ F (s, y) = t := by
    by_cases hy : y ∈ V
    · obtain ⟨s, hs, heq⟩ := intermediate_value_Icc' hab
        (show ContinuousOn (fun s => F (s,y)) (Icc a b) from fun s hs =>
          (hder y (hVW hy) s (hIcc hs)).continuousAt.continuousWithinAt)
        ⟨hy.2.le, hy.1.2.le⟩
      exact ⟨s, fun _ => ⟨hIcc hs, heq⟩⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose σ e8x using hex
  have hanti (y : M) (hy : y ∈ W) : StrictAntiOn (fun s => F (s,y)) (Ioo (-δ) (T + δ)) :=
    Poincare.Manifold.sor hc (hder y hy) (hbound y hy)
  have g5W : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ V := by
    intro y hy
    apply (son isOpen_Ioo hVo
      ((hF.mono (prod_mono_right hVW)).sub contMDiffOn_const)
      (F := fun q => F q - t) (v := F' (σ y,y)) ?_ ?_ hy ?_ ?_).contMDiffWithinAt
    · intro z hz
      exact ⟨(e8x z hz).1, sub_eq_zero.mpr (e8x z hz).2⟩
    · intro z hz s hs u hu heq
      apply (hanti z (hVW hz)).injOn hs hu
      exact sub_left_injective heq
    · exact (lt_of_le_of_lt (hbound y (hVW hy) _ (e8x y hy).1) (by linarith : -c < 0)).ne
    · exact (hder y (hVW hy) _ (e8x y hy).1).sub_const t
  have adh (y : M) (hy : y ∈ V) :
      |σ y| ≤ |F (0,y)-t| / c ∧ (0 ≤ σ y ↔ t ≤ F (0,y)) := by
    have hd := Poincare.Manifold.soq
      (by linarith : -δ < 0) (by linarith : 0 < T+δ) hc (e8x y hy).1
      (hder y (hVW hy)) (hbound y (hVW hy))
    simpa only [(e8x y hy).2] using hd
  refine ⟨V, σ, hVo, hVW, hK, g5W, ?_, ?_⟩
  · intro y hy
    refine ⟨(e8x y hy).1, (e8x y hy).2, (adh y hy).1, (adh y hy).2, ?_⟩
    intro heq
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    simpa only [heq, sub_self, abs_zero, zero_div] using (adh y hy).1
  · intro y hy nW apz
    have hs0 := (adh y hy).2.mpr nW
    refine ⟨hs0, ?_⟩
    have hle : σ y ≤ (F (0,y)-t)/c := by
      simpa only [abs_of_nonneg hs0, abs_of_nonneg (sub_nonneg.mpr nW)] using (adh y hy).1
    exact hle.trans ((div_le_iff₀ hc).mpr (by linarith))
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {E : Type*} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {I : Qe ℝ E H}
  {M : Type*} [Qa M] [T2Space M] [Qd H M]
  [Qi I ∞ M] [BoundarylessManifold I M]
theorem sow
    {Y : (x : M) → Ql I x}
    (hY : Qo I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    {Φ : ℝ → M → M} (hzero : ∀ x, Φ 0 x = x)
    (amZ : ∀ x, IsMIntegralCurve (I := I) (fun t => Φ t x) Y)
    {e : E → M} {r : ℝ}
    (he : Qg 𝓘(ℝ, E) I ∞ e (ball (0 : E) r))
    (ads : ∀ v ∈ ball (0 : E) r, Y (e v) = mfderiv 𝓘(ℝ, E) I e v v) :
    ∀ t ≤ 0, ∀ v ∈ ball (0 : E) r, Φ t (e v) = e (Real.exp t • v) := by
  intro t ht v hv
  have iJ : ∀ᶠ s : ℝ in 𝓝 0, Real.exp s • v ∈ ball (0 : E) r := by
    apply (Real.continuous_exp.smul continuous_const).continuousAt.preimage_mem_nhds
    exact isOpen_ball.mem_nhds (by
      change Real.exp 0 • v ∈ ball (0 : E) r
      simpa only [Real.exp_zero, one_smul] using hv)
  obtain ⟨δ, hδ, sox⟩ := Metric.eventually_nhds_iff.mp iJ
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have kFC : Real.exp ε • v ∈ ball (0 : E) r :=
    sox (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hε] using
      (half_lt_self hδ : δ / 2 < δ))
  have hball (s : ℝ) (hs : s < ε) : Real.exp s • v ∈ ball (0 : E) r := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
    have soy : Real.exp ε * ‖v‖ < r := by
      simpa only [mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos ε).le] using kFC
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.le)
      (norm_nonneg v)).trans_lt soy
  have aak : IsMIntegralCurveOn (I := I) (fun s => e (Real.exp s • v)) Y
      (Ioo (t - 1) ε) := by
    intro s hs
    have hev := he.contMDiffAt (isOpen_ball.mem_nhds (hball s hs.2))
    have hds : Jj 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u : ℝ => Real.exp u • v) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Real.exp s • v)) :=
      ((Real.hasDerivAt_exp s).smul_const v).hasFDerivAt.hasMFDerivAt
    have hd := (hev.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hds
    have hmap :
        (mfderiv 𝓘(ℝ, E) I e (Real.exp s • v)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Real.exp s • v)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (Y (e (Real.exp s • v))) := by
      ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        map_smul, ads _ (hball s hs.2)]
    rw [hmap] at hd
    exact hd.hasMFDerivWithinAt
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (show (0 : ℝ) ∈ Ioo (t - 1) ε from ⟨by linarith, hε⟩)
    (hY.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    ((amZ (e v)).isMIntegralCurveOn (Ioo (t - 1) ε)) aak
    (by simp only [hzero, Real.exp_zero, one_smul])
  exact heq (show t ∈ Ioo (t - 1) ε from ⟨by linarith, ht.trans_lt hε⟩)
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace Poincare.Manifold
variable {E : Type*} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {I : Qe ℝ E H}
  {M : Type*} [Qa M] [Qd H M]
theorem soj
    (Φ : ℝ → M → M)
    (hΦ : Qo ((𝓘(ℝ, ℝ)).prod I) I ∞ (Function.uncurry Φ))
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (e : Qm E M)
    (he : Qg 𝓘(ℝ, E) I ∞ e e.source)
    (bdi : Qg I 𝓘(ℝ, E) ∞ e.symm e.target)
    {r : ℝ} (hr : 0 < r) (hsource : ball (0 : E) r ⊆ e.source)
    (hlocal : ∀ t ≤ 0, ∀ v ∈ ball (0 : E) r,
      Φ t (e v) = e (Real.exp t • v))
    (bbG : ∀ x : M, ∃ t : ℝ, Φ t x ∈ e '' ball (0 : E) r) :
    ∃ d : Diffeomorph 𝓘(ℝ, E) I E M ∞,
      ∀ v ∈ ball (0 : E) r, d v = e v := by
  classical
  have sO (t : ℝ) : Qo I I ∞ (Φ t) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hcancel (t : ℝ) (x : M) : Φ (-t) (Φ t x) = x := by
    rw [← hadd, neg_add_cancel, hzero]
  have g5V (t : ℝ) (x : M) : Φ t (Φ (-t) x) = x := by
    rw [← hadd, add_neg_cancel, hzero]
  have nLx (t : ℝ) (v : E) :
      Real.exp (-t) • (Real.exp t • v) = v := by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have jdP (t : ℝ) (v : E) :
      Real.exp t • (Real.exp (-t) • v) = v := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have kL (t : ℝ) (v : E) (hv : v ∈ ball (0 : E) r)
      (htv : Real.exp t • v ∈ ball (0 : E) r) :
      Φ t (e v) = e (Real.exp t • v) := by
    by_cases ht : t ≤ 0
    · exact hlocal t ht v hv
    · have hh := hlocal (-t) (by linarith) (Real.exp t • v) htv
      rw [nLx] at hh
      rw [← hh, g5V]
  have kFv (v : E) :
      ∀ᶠ t : ℝ in atBot, Real.exp t • v ∈ ball (0 : E) r := by
    have htend : Tendsto (fun t : ℝ => Real.exp t • v) atBot (𝓝 (0 : E)) := by
      simpa only [zero_smul] using Real.tendsto_exp_atBot.smul_const v
    exact htend.eventually (ball_mem_nhds _ hr)
  have cQ (v : E) : ∃ t : ℝ, Real.exp t • v ∈ ball (0 : E) r :=
    (kFv v).exists
  have lV (v : E) (s t : ℝ)
      (hs : Real.exp s • v ∈ ball (0 : E) r)
      (ht : Real.exp t • v ∈ ball (0 : E) r) :
      Φ (-s) (e (Real.exp s • v)) = Φ (-t) (e (Real.exp t • v)) := by
    have hst : Real.exp (t - s) • (Real.exp s • v) = Real.exp t • v := by
      rw [smul_smul, ← Real.exp_add, sub_add_cancel]
    have hh := kL (t - s) (Real.exp s • v) hs (hst.symm ▸ ht)
    rw [hst] at hh
    rw [← hh, ← hadd]
    congr 1
    ring
  let F : E → M := fun v =>
    Φ (-(cQ v).choose) (e (Real.exp (cQ v).choose • v))
  have hFeq (v : E) (t : ℝ) (ht : Real.exp t • v ∈ ball (0 : E) r) :
      F v = Φ (-t) (e (Real.exp t • v)) :=
    lV v _ t (cQ v).choose_spec ht
  have bpQ (v : E) (hv : v ∈ ball (0 : E) r) : F v = e v := by
    simpa only [neg_zero, Real.exp_zero, one_smul, hzero] using
      hFeq v 0 (by simpa only [Real.exp_zero, one_smul] using hv)
  have awv : Function.Injective F := by
    intro v w hvw
    obtain ⟨t, htv, htw⟩ := ((kFv v).and (kFv w)).exists
    rw [hFeq v t htv, hFeq w t htw] at hvw
    have hh := congrArg (Φ t) hvw
    rw [g5V, g5V] at hh
    have hs := e.injOn (hsource htv) (hsource htw) hh
    have hh' := congrArg (fun z : E => Real.exp (-t) • z) hs
    simpa only [nLx] using hh'
  have jdQ : Function.Surjective F := by
    intro x
    obtain ⟨t, v, hv, heq⟩ := bbG x
    refine ⟨Real.exp (-t) • v, ?_⟩
    rw [hFeq _ t (by simpa only [jdP] using hv), jdP, heq,
      hcancel]
  let d : E ≃ M := Equiv.ofBijective F ⟨awv, jdQ⟩
  have hd (v : E) : d v = F v := rfl
  have kFw : Qo 𝓘(ℝ, E) I ∞ F := by
    intro v
    obtain ⟨t, ht⟩ := cQ v
    have hs : Qo 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun w : E => Real.exp t • w) :=
      (contDiff_id.const_smul (Real.exp t)).contMDiff
    have he' := he.contMDiffAt (e.open_source.mem_nhds (hsource ht))
    have hsm := (sO (-t)).contMDiffAt.comp v (he'.comp v hs.contMDiffAt)
    apply hsm.congr_of_eventuallyEq
    have iJ := hs.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ht)
    filter_upwards [iJ] with w hw
    exact hFeq w t hw
  have himage : IsOpen (e '' ball (0 : E) r) :=
    e.isOpen_image_of_subset_source isOpen_ball hsource
  have sok (x : M) (t : ℝ) (hx : Φ t x ∈ e '' ball (0 : E) r) :
      d.symm x = Real.exp (-t) • e.symm (Φ t x) := by
    obtain ⟨v, hv, heq⟩ := hx
    apply d.injective
    rw [d.apply_symm_apply, hd, ← heq, e.left_inv (hsource hv)]
    rw [hFeq _ t (by simpa only [jdP] using hv), jdP, heq,
      hcancel]
  have som : Qo I 𝓘(ℝ, E) ∞ d.symm := by
    intro x
    obtain ⟨t, ht⟩ := bbG x
    have htarget : Φ t x ∈ e.target := by
      obtain ⟨v, hv, heq⟩ := ht
      exact heq ▸ e.map_source (hsource hv)
    have he' := bdi.contMDiffAt (e.open_target.mem_nhds htarget)
    have hsm : Qr I 𝓘(ℝ, E) ∞
        (fun y : M => Real.exp (-t) • e.symm (Φ t y)) x :=
      (contDiff_id.const_smul (Real.exp (-t))).contMDiff.contMDiffAt.comp x
        (he'.comp x (sO t).contMDiffAt)
    apply hsm.congr_of_eventuallyEq
    have iJ := (sO t).continuous.continuousAt.preimage_mem_nhds
      (himage.mem_nhds ht)
    filter_upwards [iJ] with y hy
    exact sok y t hy
  exact ⟨⟨d, kFw, som⟩, bpQ⟩
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
private theorem kFM
    {E : Type*} [Qb E] [Qc ℝ E] [Qx E]
    {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : Qj ℝ ∞ f U) {p : E} (hp : p ∈ U)
    (hbij : Function.Bijective (fderiv ℝ f p)) :
    ∃ Q : Qm E E,
      p ∈ Q.source ∧ Q.source ⊆ U ∧ (Q : E → E) = f ∧
      Qj ℝ ∞ Q Q.source ∧ Qj ℝ ∞ Q.symm Q.target := by
  have hfp := hf.contDiffAt (hU.mem_nhds hp)
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ f p)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hd : Qu f A.toContinuousLinearMap p :=
    (hfp.differentiableAt (by simp)).hasFDerivAt
  have hu : ∀ᶠ z in 𝓝 p, IsUnit (fderiv ℝ f z) :=
    (hfp.continuousAt_fderiv (by simp)).eventually
      (Units.isOpen.mem_nhds (ContinuousLinearMap.isUnit_iff_bijective.mpr hbij))
  obtain ⟨W, hWU, hW, hpW⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hp) hu)
  let Q := (hfp.toOpenPartialHomeomorph f hd (by simp)).restr W
  have hQf : (Q : E → E) = f := rfl
  have hQW : Q.source ⊆ W := fun _ hz => interior_subset hz.2
  refine ⟨Q, ?_, fun z hz => (hWU (hQW hz)).1, hQf, ?_, ?_⟩
  · exact ⟨hfp.mem_toOpenPartialHomeomorph_source hd (by simp),
      by simpa only [hW.interior_eq] using hpW⟩
  · exact hf.mono (fun z hz => (hWU (hQW hz)).1)
  · intro y hy
    have hz := hQW (Q.symm.map_source hy)
    have hF := hf.contDiffAt (hU.mem_nhds (hWU hz).1)
    have hb := ContinuousLinearMap.isUnit_iff_bijective.mp (hWU hz).2
    let B := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (Q.symm y))
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
    have hDF : Qu Q B.toContinuousLinearMap (Q.symm y) :=
      (hF.differentiableAt (by simp)).hasFDerivAt
    exact (Q.contDiffAt_symm hy hDF hF).contDiffWithinAt
private theorem kFN
    {E : Type*} [Qb E] [Qc ℝ E] [Qx E]
    {U : Set (ℝ × E)} (hU : IsOpen U) {f : ℝ × E → E}
    (hf : Qj ℝ ∞ f U) {s : ℝ} {p : E} (hp : (s, p) ∈ U)
    (hi : ∀ᶠ y in 𝓝 p, f (s, y) = y) :
    ∃ (W : Set (ℝ × E)) (ψ : ℝ × E → E), IsOpen W ∧ (s, p) ∈ W ∧
      Qj ℝ ∞ ψ W ∧
      ∀ z ∈ W, (z.1, ψ z) ∈ U ∧ f (z.1, ψ z) = z.2 := by
  let F : ℝ × E → ℝ × E := fun z => (z.1, f z)
  have hF : Qj ℝ ∞ F U := contDiff_fst.contDiffOn.prodMk hf
  have hFd := (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  let A := fderiv ℝ F (s, p)
  have hfst (z : ℝ × E) : (A z).1 = z.1 := by
    have h := hFd.hasFDerivAt.fst.unique (hasFDerivAt_fst (p := (s, p)))
    exact congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L z) h
  have aJ1 (v : E) : A (0, v) = (0, v) := by
    have hin : Qu (fun y : E => (s, y))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) p :=
      (hasFDerivAt_const s p).prodMk (hasFDerivAt_id p)
    have heq : (fun y => F (s, y)) =ᶠ[𝓝 p] (fun y => (s, y)) :=
      hi.mono (fun y hy => Prod.ext rfl hy)
    have h := (hFd.hasFDerivAt.comp p hin).unique
      (hin.congr_of_eventuallyEq heq)
    exact congrArg (fun L : E →L[ℝ] (ℝ × E) => L v) h
  have hshape (r : ℝ) (v : E) : A (r, v) = (r, (A (r, 0)).2 + v) := by
    have hz : (r, v) = (r, 0) + (0, v) := by simp
    rw [hz, map_add, aJ1]
    exact Prod.ext (by simpa using hfst (r, 0)) rfl
  have hbij : Function.Bijective A := by
    constructor
    · rintro ⟨r, v⟩ ⟨t, w⟩ he
      have hrt : r = t := by simpa only [hfst] using congrArg Prod.fst he
      subst t
      rw [hshape r v, hshape r w] at he
      exact Prod.ext rfl (add_left_cancel (congrArg Prod.snd he))
    · rintro ⟨r, v⟩
      exact ⟨(r, v - (A (r, 0)).2), by rw [hshape]; simp⟩
  obtain ⟨Q, hpQ, hQU, hQF, _, hQi⟩ :=
    kFM hU hF hp hbij
  have hfix : F (s, p) = (s, p) := Prod.ext rfl (hi.self_of_nhds)
  refine ⟨Q.target, fun z => (Q.symm z).2, Q.open_target, ?_, hQi.snd, ?_⟩
  · simpa only [hQF, hfix] using Q.map_source hpQ
  · intro z hz
    have hq := Q.right_inv hz
    rw [hQF] at hq
    have ht : (Q.symm z).1 = z.1 := by simpa only [F] using congrArg Prod.fst hq
    have hpU := hQU (Q.symm.map_source hz)
    have hv : f (Q.symm z) = z.2 := congrArg Prod.snd hq
    simpa only [← ht, Prod.mk.eta] using And.intro hpU hv
variable {n : ℕ} {M : Type*} [Qa M]
  [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem nLD
    {J : Set ℝ} {V : Set M} (hJ : IsOpen J) (hV : IsOpen V)
    {Φ : ℝ × M → M}
    (hΦ : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (J ×ˢ V))
    {s : ℝ} (hs : s ∈ J) (oC : ∀ y ∈ V, Φ (s, y) = y)
    {p : M} (hp : p ∈ V) :
    ∃ (W : Set (ℝ × M)) (ψ : ℝ × M → M),
      IsOpen W ∧ (s, p) ∈ W ∧
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ ψ W ∧
      ∀ z ∈ W, z.1 ∈ J ∧ ψ z ∈ V ∧ Φ (z.1, ψ z) = z.2 := by
  let E := Qf ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  have hc : Qg (𝓡 n) 𝓘(ℝ, E) ∞ c c.source := by
    simpa only [c, extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := p) (n := ∞))
  let κ : ℝ × E → ℝ × M := fun z => (z.1, c.symm z.2)
  let D : Set (ℝ × E) := univ ×ˢ c.target
  have hD : IsOpen D := isOpen_univ.prod (isOpen_extChartAt_target p)
  have hκ : Qg 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ κ D := by
    apply contDiff_fst.contMDiff.contMDiffOn.prodMk
    exact (contMDiffOn_extChartAt_symm p).comp contDiff_snd.contMDiff.contMDiffOn
      (fun z hz => hz.2)
  let D₁ := D ∩ κ ⁻¹' (J ×ˢ V)
  have hD₁ : IsOpen D₁ := hκ.continuousOn.isOpen_inter_preimage hD (hJ.prod hV)
  have hP : Qg 𝓘(ℝ, ℝ × E) (𝓡 n) ∞ (Φ ∘ κ) D₁ :=
    hΦ.comp (hκ.mono inter_subset_left) (fun z hz => hz.2)
  let U := D₁ ∩ (Φ ∘ κ) ⁻¹' c.source
  have hU : IsOpen U := hP.continuousOn.isOpen_inter_preimage hD₁
    (isOpen_extChartAt_source p)
  let f : ℝ × E → E := fun z => c (Φ (κ z))
  have hf : Qj ℝ ∞ f U :=
    (hc.comp (hP.mono inter_subset_left)
      (fun z hz => hz.2)).contDiffOn
  have hcp : c.symm (c p) = p := c.left_inv (mem_extChartAt_source p)
  have hpU : (s, c p) ∈ U := by
    refine ⟨⟨⟨mem_univ _, mem_extChartAt_target p⟩, ?_⟩, ?_⟩
    · change (s, c.symm (c p)) ∈ J ×ˢ V
      rw [hcp]
      exact ⟨hs, hp⟩
    · change Φ (s, c.symm (c p)) ∈ c.source
      rw [hcp, oC p hp]
      exact mem_extChartAt_source p
  have hi : ∀ᶠ y in 𝓝 (c p), f (s, y) = y := by
    have hcs : ContinuousAt c.symm (c p) :=
      continuousAt_extChartAt_symm p
    have hVn : ∀ᶠ y in 𝓝 (c p), c.symm y ∈ V :=
      hcs.preimage_mem_nhds (by rw [hcp]; exact hV.mem_nhds hp)
    filter_upwards [hVn, (isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds
      (mem_extChartAt_target p)] with y hy hyt
    change c (Φ (s, c.symm y)) = y
    rw [oC _ hy, c.right_inv hyt]
  obtain ⟨W₀, ψ₀, hW₀, soV, hψ₀, hright⟩ :=
    kFN hU hf hpU hi
  let C : Set (ℝ × M) := univ ×ˢ c.source
  let χ : ℝ × M → ℝ × E := fun z => (z.1, c z.2)
  have hC : IsOpen C := isOpen_univ.prod (isOpen_extChartAt_source p)
  have hχ : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ × E) ∞ χ C := by
    exact contMDiff_fst.contMDiffOn.prodMk_space
      (hc.comp contMDiff_snd.contMDiffOn (fun z hz => hz.2))
  let W := C ∩ χ ⁻¹' W₀
  let ψ : ℝ × M → M := fun z => c.symm (ψ₀ (χ z))
  have hW : IsOpen W := hχ.continuousOn.isOpen_inter_preimage hC hW₀
  have bN6 (z : ℝ × M) (hz : z ∈ W) :
      (z.1, ψ₀ (χ z)) ∈ U ∧ f (z.1, ψ₀ (χ z)) = c z.2 :=
    hright (χ z) hz.2
  refine ⟨W, ψ, hW, ⟨⟨mem_univ _, mem_extChartAt_source p⟩, soV⟩, ?_, ?_⟩
  · apply (contMDiffOn_extChartAt_symm p).comp
      (hψ₀.contMDiffOn.comp (hχ.mono inter_subset_left) (fun z hz => hz.2))
    intro z hz
    exact (bN6 z hz).1.1.1.2
  · intro z hz
    have hr := bN6 z hz
    refine ⟨hr.1.1.2.1, hr.1.1.2.2, ?_⟩
    have hv := congrArg c.symm hr.2
    change c.symm (c (Φ (z.1, ψ z))) = c.symm (c z.2) at hv
    have hsource : Φ (z.1, ψ z) ∈ c.source := hr.1.2
    rw [c.left_inv hsource, c.left_inv hz.1.2] at hv
    exact hv
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [Qa M]
  [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem soT
    {X : ℝ → (x : M) → Ql (𝓡 n) x}
    {γ η : ℝ → M} {s : ℝ}
    (hX : Qr (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) 1
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : Jl (𝓡 n) M))
      (s, γ s))
    (hγ : ∀ᶠ t in 𝓝 s, Jj 𝓘(ℝ, ℝ) (𝓡 n) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))))
    (hη : ∀ᶠ t in 𝓝 s, Jj 𝓘(ℝ, ℝ) (𝓡 n) η t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (η t))))
    (he : γ s = η s) : γ =ᶠ[𝓝 s] η := by
  let Y : (z : ℝ × M) → Ql (𝓘(ℝ, ℝ).prod (𝓡 n)) z :=
    fun z => (1, X z.1 z.2)
  have hY : Qr (𝓘(ℝ, ℝ).prod (𝓡 n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)).tangent 1
      (fun z => (⟨z, Y z⟩ : Jl (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × M)))
      (s, γ s) := by
    have htime : Qr (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).tangent) 1
        (fun z : ℝ × M => (⟨z.1, (1 : ℝ)⟩ : Jl 𝓘(ℝ, ℝ) ℝ))
        (s, γ s) := by
      exact ((contMDiffAt_vectorSpace_iff_contDiffAt).mpr
        (contDiffAt_const (c := (1 : ℝ)))).comp (s, γ s) contMDiffAt_fst
    exact (contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 n) (M' := M)).contMDiffAt.comp (s, γ s)
      (htime.prodMk hX)
  have aak {f : ℝ → M}
      (hf : ∀ᶠ t in 𝓝 s, Jj 𝓘(ℝ, ℝ) (𝓡 n) f t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (f t)))) :
      IsMIntegralCurveAt (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) (fun t => (t, f t)) Y s := by
    filter_upwards [hf] with t ht
    have h := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk ht
    convert! h using 1
    apply ContinuousLinearMap.ext
    intro r
    change (r * 1, r • X t (f t)) = (r, r • X t (f t))
    rw [mul_one]
  have h := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    hY (aak hγ) (aak hη) (Prod.ext rfl he)
  exact h.mono (fun t ht => congrArg Prod.snd ht)
theorem fCi [T2Space M]
    {I : Set ℝ} (hI : IsOpen I) (hcI : IsPreconnected I)
    {X : ℝ → (x : M) → Ql (𝓡 n) x}
    (hX : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) 1
      (fun tx : ℝ × M => (⟨tx.2, X tx.1 tx.2⟩ : Jl (𝓡 n) M))
      (I ×ˢ univ))
    {γ η : ℝ → M}
    (hγ : ∀ t ∈ I, Jj 𝓘(ℝ, ℝ) (𝓡 n) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t))))
    (hη : ∀ t ∈ I, Jj 𝓘(ℝ, ℝ) (𝓡 n) η t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (η t))))
    {s : ℝ} (hs : s ∈ I) (he : γ s = η s) : EqOn γ η I := by
  let S := {t | γ t = η t} ∩ I
  suffices hsub : I ⊆ S from fun t ht => (hsub ht).1
  apply hcI.subset_of_closure_inter_subset (s := I) (u := S) _
    ⟨s, ⟨hs, he, hs⟩⟩
  · dsimp only [S]
    rw [inter_comm, ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      exact (hγ t ht).continuousAt.comp continuousAt_subtype_val
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      exact (hη t ht).continuousAt.comp continuousAt_subtype_val
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have heq : γ =ᶠ[𝓝 t] η := soT
      (hX.contMDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht.2, mem_univ _⟩))
      (Filter.Eventually.mono (hI.mem_nhds ht.2) (fun r hr => hγ r hr))
      (Filter.Eventually.mono (hI.mem_nhds ht.2) (fun r hr => hη r hr)) ht.1
    exact heq.and (hI.mem_nhds ht.2)
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace Poincare.Manifold
variable {n : ℕ} {M : Type u} [Qa M] [T2Space M]
  [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
private theorem jdS
    {X : (x : M) → Ql (𝓡 n) x} {U : Set M} (hU : IsOpen U)
    (hX : Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X) U)
    {α β : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hαU : ∀ t ∈ Ioo a b, α t ∈ U)
    (hα : IsMIntegralCurveOn (I := 𝓡 n) α X (Ioo a b))
    (hβ : IsMIntegralCurveOn (I := 𝓡 n) β X (Ioo a b))
    (oC : α t₀ = β t₀) : EqOn α β (Ioo a b) := by
  let S := {t | α t = β t} ∩ Ioo a b
  suffices hsub : Ioo a b ⊆ S from fun t ht => (hsub ht).1
  apply isPreconnected_Ioo.subset_of_closure_inter_subset (s := Ioo a b) (u := S) _
    ⟨t₀, ⟨ht₀, ⟨oC, ht₀⟩⟩⟩
  · dsimp only [S]
    rw [inter_comm, ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      exact (hα.continuousWithinAt ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      apply ContinuousAt.comp _ continuousAt_subtype_val
      exact (hβ.continuousWithinAt ht).continuousAt (Ioo_mem_nhds ht.1 ht.2)
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have hmem := Ioo_mem_nhds ht.2.1 ht.2.2
    have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hX.contMDiffAt (hU.mem_nhds (hαU t ht.2)))
      (hα.isMIntegralCurveAt hmem) (hβ.isMIntegralCurveAt hmem) ht.1
    exact (heq.and hmem).mono (fun _ hs => hs)
private theorem sos
    {X : (x : M) → Ql (𝓡 n) x}
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hX : Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X) U)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {Φ : ℝ × M → M}
    (oC : ∀ y ∈ V, Φ (0, y) = y)
    (g5X : ∀ y ∈ V, ∀ t ∈ Ioo a b, Φ (t, y) ∈ U)
    (amZ : ∀ y ∈ V, IsMIntegralCurveOn (I := 𝓡 n)
      (fun t => Φ (t, y)) X (Ioo a b))
    {y : M} (hy : y ∈ V) {t : ℝ} (ht : t ∈ Ioo a b) :
    (fun s => Φ (t, Φ (s, y))) =ᶠ[𝓝 0] (fun s => Φ (s + t, y)) := by
  obtain ⟨a', haa', nLz⟩ := exists_between (lt_min ha ht.1)
  obtain ⟨b', nLA, hb'b⟩ := exists_between (max_lt hb ht.2)
  have sot : a' < 0 := nLz.trans_le (min_le_left _ _)
  have g5Y : a' < t := nLz.trans_le (min_le_right _ _)
  have sou : 0 < b' := (le_max_left _ _).trans_lt nLA
  have htb' : t < b' := (le_max_right _ _).trans_lt nLA
  have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo haa'.le hb'b.le
  have hcont := (amZ y hy).isMIntegralCurveAt (Ioo_mem_nhds ha hb) |>.continuousAt
  have iJ : ∀ᶠ s in 𝓝 0, Φ (s, y) ∈ V := by
    apply hcont.preimage_mem_nhds
    rw [oC y hy]
    exact hV.mem_nhds hy
  have sov : Ioo (a - a') (b - b') ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (sub_neg.mpr haa') (sub_pos.mpr hb'b)
  filter_upwards [iJ, sov] with s hs g5Z
  have hshift : ∀ r ∈ Ioo a' b', r + s ∈ Ioo a b := by
    intro r hr
    constructor <;> linarith [hr.1, hr.2, g5Z.1, g5Z.2]
  have hα := (amZ (Φ (s, y)) hs).mono hsub
  have hβ : IsMIntegralCurveOn (I := 𝓡 n) (fun r => Φ (r + s, y)) X (Ioo a' b') :=
    ((amZ y hy).comp_add s).mono hshift
  have heq := jdS hU hX ⟨sot, sou⟩
    (fun r hr => g5X (Φ (s, y)) hs r (hsub hr)) hα hβ
    (by simpa using oC (Φ (s, y)) hs)
  simpa only [add_comm] using heq ⟨g5Y, htb'⟩
theorem kFB
    {n : ℕ} {M : Type u} [Qa M] [T2Space M]
    [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {X : (x : M) → Ql (𝓡 n) x}
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (hX : Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X) U)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {Φ : ℝ × M → M}
    (hΦ : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) 1 Φ (Ioo a b ×ˢ V))
    (oC : ∀ y ∈ V, Φ (0, y) = y)
    (g5X : ∀ y ∈ V, ∀ t ∈ Ioo a b, Φ (t, y) ∈ U)
    (amZ : ∀ y ∈ V, IsMIntegralCurveOn (I := 𝓡 n)
      (fun t => Φ (t, y)) X (Ioo a b))
    {y : M} (hy : y ∈ V) {t : ℝ} (ht : t ∈ Ioo a b) :
    mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y (X y) =
      X (Φ (t, y)) := by
  have hcomp := sos hU hV hX ha hb oC g5X amZ hy ht
  have hzero := (amZ y hy).isMIntegralCurveAt (Ioo_mem_nhds ha hb)
  have htime := (amZ y hy).isMIntegralCurveAt (Ioo_mem_nhds ht.1 ht.2)
  have ag1 : Qp (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) y :=
    ((hΦ.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨ht, hy⟩)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have fCf : Qp (𝓡 n) (𝓡 n)
      (fun z => Φ (t, z)) (Φ (0, y)) := by
    simpa only [oC y hy] using ag1
  have hleft := fCf.hasMFDerivAt.comp 0 hzero.hasMFDerivAt
  have hright : IsMIntegralCurveAt (I := 𝓡 n) (fun s => Φ (s + t, y)) X 0 := by
    simpa only [sub_self, Function.comp_def] using htime.comp_add t
  have heq := (hleft.congr_of_eventuallyEq hcomp.symm).mfderiv.symm.trans
    hright.hasMFDerivAt.mfderiv
  have heval := congrArg (fun A => A (1 : ℝ)) heq
  change (mfderiv (𝓡 n) (𝓡 n) (fun z => Φ (t, z)) (Φ (0, y)))
      ((1 : ℝ) • X (Φ (0, y))) = (1 : ℝ) • X (Φ (0 + t, y)) at heval
  simp only [one_smul] at heval
  rw [zero_add, oC y hy] at heval
  exact heval
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M]
  [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem kFu
    {X : (x : M) → Ql (𝓡 n) x} {U : Set M} (hU : IsOpen U)
    (hX : Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X) U)
    {J : Set ℝ} (hJ : IsOpen J) (hc : IsPreconnected J)
    {α β : ℝ → M} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hαU : ∀ t ∈ J, α t ∈ U)
    (hα : IsMIntegralCurveOn (I := 𝓡 n) α X J)
    (hβ : IsMIntegralCurveOn (I := 𝓡 n) β X J)
    (oC : α t₀ = β t₀) : EqOn α β J := by
  let S := {t | α t = β t} ∩ J
  suffices hsub : J ⊆ S from fun t ht => (hsub ht).1
  apply hc.subset_of_closure_inter_subset (s := J) (u := S) _
    ⟨t₀, ⟨ht₀, ⟨oC, ht₀⟩⟩⟩
  · dsimp only [S]
    rw [inter_comm, ← Subtype.image_preimage_val, inter_comm, ← Subtype.image_preimage_val,
      image_subset_image_iff Subtype.val_injective, preimage_ofPred_eq]
    intro t ht
    rw [mem_preimage, ← closure_subtype] at ht
    revert ht t
    apply IsClosed.closure_subset (isClosed_eq _ _)
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      exact ((hα.continuousWithinAt ht).continuousAt (hJ.mem_nhds ht)).comp
        continuousAt_subtype_val
    · rw [continuous_iff_continuousAt]
      rintro ⟨t, ht⟩
      exact ((hβ.continuousWithinAt ht).continuousAt (hJ.mem_nhds ht)).comp
        continuousAt_subtype_val
  · rw [isOpen_iff_mem_nhds]
    intro t ht
    have hmem := hJ.mem_nhds ht.2
    have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hX.contMDiffAt (hU.mem_nhds (hαU t ht.2)))
      (hα.isMIntegralCurveAt hmem) (hβ.isMIntegralCurveAt hmem) ht.1
    exact (heq.and hmem).mono (fun _ hs => hs)
end Poincare.Manifold
end
end
section
open Filter Set
open scoped Topology
namespace Poincare.Manifold
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem spP {f : E → E} {x : E}
    (hf : DifferentiableAt ℝ f (-x))
    (heven : ∀ᶠ y in 𝓝 x, f (-y) = f y) :
    fderiv ℝ f (-x) = -fderiv ℝ f x := by
  have hd := (hf.hasFDerivAt.comp x (hasFDerivAt_id x).neg).congr_of_eventuallyEq
    (heven.mono fun y hy => hy.symm)
  have heq : fderiv ℝ f x = -fderiv ℝ f (-x) := by
    simpa only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] using hd.fderiv
  simpa only [neg_neg] using congrArg Neg.neg heq.symm
theorem spQ [FiniteDimensional ℝ E]
    (hdim : Odd (Module.finrank ℝ E)) {s : Set E} (hs : IsConnected s)
    (hneg : ∀ x ∈ s, -x ∈ s) {f : E → E}
    (hf : ∀ x ∈ s, Qz ℝ 1 f x)
    (heven : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f (-y) = f y) :
    ∃ x ∈ s, (fderiv ℝ f x).det = 0 := by
  let d : E → ℝ := fun x => (fderiv ℝ f x).det
  have hd : Qh d s := fun x hx =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hf x hx).continuousAt_fderiv (by norm_num))).continuousWithinAt
  have hodd : ∀ x ∈ s, d (-x) = -d x := by
    intro x hx
    dsimp only [d]
    rw [spP
      ((hf (-x) (hneg x hx)).differentiableAt (by norm_num)) (heven x hx)]
    change LinearMap.det (-((fderiv ℝ f x) : E →ₗ[ℝ] E)) = _
    rw [← neg_one_smul ℝ, LinearMap.det_smul, hdim.neg_one_pow]
    simp only [neg_one_mul, ContinuousLinearMap.det]
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain h | h := le_total (d x) 0
  · obtain ⟨y, hy, hyzero⟩ := hs.isPreconnected.intermediate_value hx (hneg x hx) hd
      (show 0 ∈ Icc (d x) (d (-x)) by rw [hodd x hx]; exact ⟨h, neg_nonneg.mpr h⟩)
    exact ⟨y, hy, hyzero⟩
  · obtain ⟨y, hy, hyzero⟩ := hs.isPreconnected.intermediate_value (hneg x hx) hx hd
      (show 0 ∈ Icc (d (-x)) (d x) by rw [hodd x hx]; exact ⟨neg_nonpos.mpr h, h⟩)
    exact ⟨y, hy, hyzero⟩
theorem spR [FiniteDimensional ℝ E]
    (hdim : Odd (Module.finrank ℝ E)) {s : Set E} (hs : IsConnected s)
    (hneg : ∀ x ∈ s, -x ∈ s) {f : E → E}
    (hf : ∀ x ∈ s, Qz ℝ 1 f x)
    (heven : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f (-y) = f y) :
    ¬ ∀ x ∈ s, (fderiv ℝ f x).IsInvertible := by
  intro hinv
  obtain ⟨x, hx, hzero⟩ := spQ hdim hs hneg hf heven
  obtain ⟨e, he⟩ := hinv x hx
  have hne := e.toLinearEquiv.isUnit_det'.ne_zero
  apply hne
  rw [← he] at hzero
  convert hzero using 1
  congr 1
end Poincare.Manifold
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold
variable {E F : Type*} [Qb E] [Qc Real E]
  [Qb F] [Qc Real F]
  [FiniteDimensional Real E] [FiniteDimensional Real F]
theorem spM
    (L : E →L[Real] F) (hL : Function.Injective L) :
    ∃ A : (E × Qf Real
        (Fin (Module.finrank Real F - Module.finrank Real E))) ≃L[Real] F,
      ∀ x, A (x, 0) = L x := by
  let P := LinearMap.range L.toLinearMap
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  let B : E ≃ₗ[Real] P := LinearEquiv.ofInjective L.toLinearMap hL
  have hdim : Module.finrank Real Q = Module.finrank Real F - Module.finrank Real E := by
    have hd := Submodule.finrank_add_eq_of_isCompl hQ
    rw [← B.finrank_eq] at hd
    omega
  let C : Qf Real
      (Fin (Module.finrank Real F - Module.finrank Real E)) ≃L[Real] Q :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim.symm)
  let A := ((B.prodCongr C.toLinearEquiv).trans (P.prodEquivOfIsCompl Q hQ)).toContinuousLinearEquiv
  refine ⟨A, fun x => ?_⟩
  simp [A, B, Submodule.coe_prodEquivOfIsCompl']
  rfl
private theorem kF6
    {G H : Type*} [Qb G] [Qc Real G]
    [Qb H] [Qc Real H] [Qx G] [Qx H]
    {g : G -> H} {s : Set G} (hs : IsOpen s) (hg : Qj Real ∞ g s)
    {a : G} (ha : a ∈ s) (hb : Function.Bijective (fderiv Real g a)) :
    ∃ d : Ja 𝓘(Real, G) 𝓘(Real, H) G H ∞,
      a ∈ d.source ∧ d.source ⊆ s ∧ (d : G -> H) = g := by
  let A := ContinuousLinearEquiv.ofBijective (fderiv Real g a)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hga : Qz Real ∞ g a := hg.contDiffAt (hs.mem_nhds ha)
  have hd : Qu g A.toContinuousLinearMap a :=
    (hga.differentiableAt (by simp)).hasFDerivAt
  let U := s ∩ (fderiv Real g) ⁻¹'
    range (fun B : G ≃L[Real] H => B.toContinuousLinearMap)
  have hU : IsOpen U :=
    (hg.continuousOn_fderiv_of_isOpen hs (by simp)).isOpen_inter_preimage hs
      ContinuousLinearEquiv.isOpen
  let Q := hga.toOpenPartialHomeomorph g hd (by simp)
  let D := Q.restr U
  have hDs : D.source ⊆ U := fun _ hz => interior_subset hz.2
  have hDa : a ∈ D.source := by
    rw [Q.restr_source' U hU]
    exact ⟨hga.mem_toOpenPartialHomeomorph_source hd (by simp), ha, A, rfl⟩
  have hDi : Qg 𝓘(Real, H) 𝓘(Real, G) ∞ D.symm D.target := by
    intro y hy
    have hz := hDs (D.map_target hy)
    obtain ⟨B, hB⟩ := hz.2
    dsimp only at hB
    have hgz : Qz Real ∞ g (D.symm y) := hg.contDiffAt (hs.mem_nhds hz.1)
    have hdB : Qu D B.toContinuousLinearMap (D.symm y) := by
      change Qu g B.toContinuousLinearMap (D.symm y)
      rw [hB]
      exact (hgz.differentiableAt (by simp)).hasFDerivAt
    exact (D.contDiffAt_symm hy hdB hgz).contMDiffWithinAt.mono (subset_univ _)
  let d : Ja 𝓘(Real, G) 𝓘(Real, H) G H ∞ := {
    toPartialEquiv := D.toPartialEquiv
    open_source := D.open_source
    open_target := D.open_target
    contMDiffOn_toFun := (hg.mono (fun _ hz => (hDs hz).1)).contMDiffOn
    contMDiffOn_invFun := hDi }
  exact ⟨d, hDa, fun _ hz => (hDs hz).1, rfl⟩
variable {M : Type*} [Qa M] [Qd E M]
  [Qi 𝓘(Real, E) ∞ M]
theorem spN
    {f : M -> F} (hf : Qo 𝓘(Real, E) 𝓘(Real, F) ∞ f) (x : M)
    (hinj : Function.Injective (mfderiv 𝓘(Real, E) 𝓘(Real, F) f x)) :
    _root_.Manifold.IsImmersionAtOfComplement
      (Qf Real (Fin (Module.finrank Real F - Module.finrank Real E)))
      𝓘(Real, E) 𝓘(Real, F) ∞ f x := by
  let C := Qf Real (Fin (Module.finrank Real F - Module.finrank Real E))
  let c := chartAt E x
  let g : E -> F := f ∘ c.symm
  have hg : Qj Real ∞ g c.target :=
    (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(Real, E)))).contDiffOn
  have hder : mfderiv 𝓘(Real, E) 𝓘(Real, F) f x = fderiv Real g (c x) := by
    rw [mfderiv, if_pos ((hf x).mdifferentiableAt (by simp))]
    simp [g, c, writtenInExtChartAt]
  obtain ⟨A, hA⟩ := spM
    (fderiv Real g (c x)) (hder ▸ hinj)
  let G : E × C -> F := fun z => g z.1 + A (0, z.2)
  have hG : Qj Real ∞ G (c.target ×ˢ univ) :=
    (hg.comp contDiffOn_fst (fun _ hz => hz.1)).add
      (A.contDiff.comp (contDiff_const.prodMk contDiff_snd)).contDiffOn
  have hcx : c x ∈ c.target := c.map_source (mem_chart_source E x)
  have hdG : Qu G A.toContinuousLinearMap (c x, 0) := by
    have hdg := (hg.contDiffAt (c.open_target.mem_nhds hcx)).differentiableAt (by simp)
    have hd := (hdg.hasFDerivAt.comp (c x, (0 : C)) hasFDerivAt_fst).add
      (A.hasFDerivAt.comp (c x, (0 : C))
        ((hasFDerivAt_const (0 : E) (c x, (0 : C))).prodMk hasFDerivAt_snd))
    have heq : A.toContinuousLinearMap =
        (fderiv Real g (c x)).comp (ContinuousLinearMap.fst Real E C) +
          A.toContinuousLinearMap.comp
            ((0 : E × C →L[Real] E).prod (ContinuousLinearMap.snd Real E C)) := by
      apply ContinuousLinearMap.ext
      intro z
      change A z = fderiv Real g (c x) z.1 + A (0, z.2)
      rw [← hA z.1, ← map_add]
      congr 1
      simp
    rw [heq]
    exact hd
  obtain ⟨d, hd0, hds, nL6⟩ := kF6
    (c.open_target.prod isOpen_univ) hG (show (c x, (0 : C)) ∈ c.target ×ˢ univ from ⟨hcx, trivial⟩)
      (by rw [hdG.fderiv]; exact A.bijective)
  let V : Set E := {u | (u, (0 : C)) ∈ d.source}
  have hV : IsOpen V := d.open_source.preimage (continuous_id.prodMk continuous_const)
  let a := (c.symm.restrOpen V hV).symm
  let b := d.symm.toOpenPartialHomeomorph.trans A.toHomeomorph.toOpenPartialHomeomorph
  have ham : a ∈ IsManifold.maximalAtlas 𝓘(Real, E) ∞ M := by
    apply a.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_chart (I := 𝓘(Real, E)) (x := x)).mono inter_subset_left
    · exact (contMDiffOn_chart_symm (I := 𝓘(Real, E)) (x := x)).mono inter_subset_left
  have hbm : b ∈ IsManifold.maximalAtlas 𝓘(Real, F) ∞ F := by
    apply b.mem_maximalAtlas_of_contMDiffOn
    · exact A.contDiff.contMDiff.comp_contMDiffOn
        (d.contMDiffOn_invFun.mono inter_subset_left)
    · exact d.contMDiffOn_toFun.comp A.symm.contDiff.contMDiff.contMDiffOn
        (fun _ hy => hy.2)
  have hax : x ∈ a.source := ⟨mem_chart_source E x, hd0⟩
  have aoQ (y : M) (hy : y ∈ c.source) : d (c y, 0) = f y := by
    rw [nL6]
    simp [G, g, c.left_inv hy]
  have hsource (y : M) (hy : y ∈ a.source) : f y ∈ b.source := by
    have hyD : (c y, (0 : C)) ∈ d.source := hy.2
    refine ⟨?_, mem_univ _⟩
    rw [← aoQ y hy.1]
    exact d.map_source hyD
  apply _root_.Manifold.IsImmersionAtOfComplement.mk_of_charts A a b hax
    (hsource x hax) ham hbm hsource
  intro u hu
  have hu' : u ∈ a.target := by simpa using hu
  have huD : (u, (0 : C)) ∈ d.source := hu'.2
  change A (d.symm (f (c.symm u))) = A (u, 0)
  have heq : f (c.symm u) = d (u, 0) := by
    rw [nL6]
    simp [G, g]
  rw [heq]
  exact congrArg A (d.left_inv huD)
theorem spO
    {f : M -> F} (hf : Qo 𝓘(Real, E) 𝓘(Real, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(Real, E) 𝓘(Real, F) f x)) :
    _root_.Manifold.IsImmersion 𝓘(Real, E) 𝓘(Real, F) ∞ f :=
  _root_.Manifold.IsImmersionOfComplement.isImmersion
    (fun x => spN hf x (hinj x))
theorem bj0 [CompactSpace M]
    {f : M -> F} (hf : Qo 𝓘(Real, E) 𝓘(Real, F) ∞ f)
    (hfi : Function.Injective f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(Real, E) 𝓘(Real, F) f x)) :
    _root_.Manifold.IsSmoothEmbedding 𝓘(Real, E) 𝓘(Real, F) ∞ f :=
  ⟨spO hf hinj,
    (hf.continuous.isClosedEmbedding hfi).isEmbedding⟩
end Poincare.Geometry.Manifold
end
end
section
set_option autoImplicit true
noncomputable section
open Set
open scoped ContDiff Manifold Topology
namespace Poincare.Manifold
variable {E H M : Type*}
  [Qb E] [Qc ℝ E]
  [Qa H] {I : Qe ℝ E H}
  [Qa M] [Qd H M] [Qi I ∞ M]
theorem kFP : Dense (I.interior M) := by
  intro x
  have hx := extChartAt_target_subset_closure_interior (mem_extChartAt_target (I := I) x)
  have himage := mem_closure_image (continuousAt_extChartAt_symm (I := I) x) hx
  rw [extChartAt_to_inv] at himage
  apply closure_mono (s := (extChartAt I x).symm '' interior (extChartAt I x).target) ?_ himage
  rintro y ⟨z, hz, rfl⟩
  have hzt := interior_subset hz
  have hys := (extChartAt I x).map_target hzt
  apply (I.isInteriorPoint_iff_of_mem_atlas (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    (chart_mem_atlas H x) (by simpa only [extChartAt_source] using hys)).2
  change extChartAt I x ((extChartAt I x).symm z) ∈ interior (extChartAt I x).target
  simpa only [(extChartAt I x).right_inv hzt] using hz
end Poincare.Manifold
end
end
section
set_option autoImplicit true
noncomputable section
open Set
namespace Poincare.Manifold
variable {E H M : Type*} [Qb E] [Qc ℝ E]
  [Qa H] {I : Qe ℝ E H}
  [Qa M] [Qd H M]
include I in
theorem jdX : Jh M := by
  let : Jh (range I) := I.convex_range.locallyPathConnectedSpace
  let : Jh H :=
    I.isClosedEmbedding.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H M
end Poincare.Manifold
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
variable {n : ℕ} {M N : Type*} [Qa M] [Qa N]
  [Qd (Qf ℝ (Fin n)) M]
  [Qd (Qf ℝ (Fin n)) N]
  [Qi (𝓡 n) ∞ M] [Qi (𝓡 n) ∞ N]
set_option backward.isDefEq.respectTransparency false in
theorem bVy {f : M → N} {x : M}
    (hf : Qr (𝓡 n) (𝓡 n) ∞ f x)
    (hbij : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    map f (𝓝 x) = 𝓝 (f x) := by
  let c := extChartAt (𝓡 n) x
  let d := extChartAt (𝓡 n) (f x)
  let F := writtenInExtChartAt (𝓡 n) (𝓡 n) x f
  have hF : Qz ℝ 1 F (c x) := by
    simpa [F, c, writtenInExtChartAt, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).2
  have hderiv : mfderiv (𝓡 n) (𝓡 n) f x = fderiv ℝ F (c x) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [F, c]
  have bnS : Function.Bijective (fderiv ℝ F (c x)) := by
    rwa [hderiv] at hbij
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hstrict : HasStrictFDerivAt F (e : Qf ℝ (Fin n) →L[ℝ]
      Qf ℝ (Fin n)) (c x) :=
    hF.hasStrictFDerivAt' (hF.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  have cxT : map c.symm (𝓝 (c x)) = 𝓝 x := by
    simpa [c] using map_extChartAt_symm_nhdsWithin_range (I := 𝓡 n) x
  have cFU : map d.symm (𝓝 (d (f x))) = 𝓝 (f x) := by
    simpa [d] using map_extChartAt_symm_nhdsWithin_range (I := 𝓡 n) (f x)
  have hfc : Tendsto (f ∘ c.symm) (𝓝 (c x)) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.comp cxT.le
  have heq : d.symm ∘ F =ᶠ[𝓝 (c x)] f ∘ c.symm := by
    filter_upwards [hfc.eventually
      ((isOpen_extChartAt_source (I := 𝓡 n) (f x)).mem_nhds
        (mem_extChartAt_source (I := 𝓡 n) (f x)))] with y hy
    exact d.left_inv hy
  have hFx : F (c x) = d (f x) := by simp [F, c, d, writtenInExtChartAt]
  calc
    map f (𝓝 x) = map (f ∘ c.symm) (𝓝 (c x)) := by rw [← map_map, cxT]
    _ = map (d.symm ∘ F) (𝓝 (c x)) := map_congr heq.symm
    _ = map d.symm (map F (𝓝 (c x))) := (map_map ..).symm
    _ = map d.symm (𝓝 (F (c x))) := by rw [hstrict.map_nhds_eq_of_equiv]
    _ = 𝓝 (f x) := by rw [hFx, cFU]
end Poincare
end
section
open Set Filter Topology
open scoped Manifold ContDiff
section
variable {𝕜 : Type*} [Qn 𝕜]
  {E : Type*} [Qb E] [Qc 𝕜 E]
  {F : Type*} [Qb F] [Qc 𝕜 F]
  {G : Type*} [Qb G] [Qc 𝕜 G]
  {H : Type*} [Qa H]
  {H' : Type*} [Qa H']
  {H'' : Type*} [Qa H'']
  {I : Qe 𝕜 E H} {J : Qe 𝕜 F H'}
  {K : Qe 𝕜 G H''}
  {M : Type*} [Qa M] [Qd H M]
  {N : Type*} [Qa N] [Qd H' N]
  {P : Type*} [Qa P] [Qd H'' P]
  {r : ℕ∞ω}
theorem IsLocalDiffeomorphAt.congr_of_eventuallyEq
    {f g : M → N} {x : M} (hf : Qw I J r f x)
    (hgf : g =ᶠ[𝓝 x] f) : Qw I J r g x := by
  obtain ⟨e, hx, he⟩ := hf
  obtain ⟨U, hUeq, hU, hxU⟩ := mem_nhds_iff.mp hgf
  let e' := e.toOpenPartialHomeomorph.restrOpen U hU
  let d : Ja I J M N r :=
    { toPartialEquiv := e'.toPartialEquiv
      open_source := e'.open_source
      open_target := e'.open_target
      contMDiffOn_toFun := e.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := e.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨d, ⟨hx, hxU⟩, ?_⟩
  intro y hy
  exact (hUeq hy.2).trans (he hy.1)
theorem IsLocalDiffeomorphAt.of_comp
    {q : M → N} {f : N → P} {x : M}
    (hq : Qw I J r q x)
    (hf : Qw I K r (f ∘ q) x) :
    Qw J K r f (q x) := by
  have hf' : Qw I K r (f ∘ q) (hq.localInverse (q x)) := by
    rw [hq.localInverse_left_inv hq.localInverse_mem_target]
    exact hf
  apply (hq.localInverse_isLocalDiffeomorphAt.comp K P hf').congr_of_eventuallyEq
  filter_upwards [hq.localInverse_eventuallyEq_right] with y hy
  exact congrArg f hy.symm
end
namespace Poincare
theorem bHw
    {𝕜 : Type*} [Qn 𝕜]
    {E : Type*} [Qb E] [Qc 𝕜 E]
    {H : Type*} [Qa H]
    (I : Qe 𝕜 E H) (U : Set H) (hU : IsOpen U)
    [Nonempty U] (r : ℕ∞ω) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    Qv I I r (Subtype.val : U → H) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let e := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let d : Ja I I U H r :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (contMDiff_isOpenEmbedding
        (I := I) (n := r) hU.isOpenEmbedding_subtypeVal).contMDiffOn
      contMDiffOn_invFun := by
        simpa [e] using contMDiffOn_isOpenEmbedding_symm
          (I := I) (n := r) hU.isOpenEmbedding_subtypeVal }
  intro x
  exact ⟨d, mem_univ x, fun _ _ => rfl⟩
end Poincare
end
section
open Set
open scoped Manifold ContDiff
variable {𝕜 : Type*} [Qn 𝕜]
  {E₁ : Type*} [Qb E₁] [Qc 𝕜 E₁]
  {E₂ : Type*} [Qb E₂] [Qc 𝕜 E₂]
  {E₃ : Type*} [Qb E₃] [Qc 𝕜 E₃]
  {E₄ : Type*} [Qb E₄] [Qc 𝕜 E₄]
  {H₁ : Type*} [Qa H₁] {H₂ : Type*} [Qa H₂]
  {H₃ : Type*} [Qa H₃] {H₄ : Type*} [Qa H₄]
  {I₁ : Qe 𝕜 E₁ H₁} {I₂ : Qe 𝕜 E₂ H₂}
  {I₃ : Qe 𝕜 E₃ H₃} {I₄ : Qe 𝕜 E₄ H₄}
  {M₁ : Type*} [Qa M₁] [Qd H₁ M₁]
  {M₂ : Type*} [Qa M₂] [Qd H₂ M₂]
  {M₃ : Type*} [Qa M₃] [Qd H₃ M₃]
  {M₄ : Type*} [Qa M₄] [Qd H₄ M₄]
  {n : ℕ∞ω}
theorem IsLocalDiffeomorphAt.prodMap {f : M₁ → M₂} {g : M₃ → M₄}
    {x : M₁} {y : M₃} (hf : Qw I₁ I₂ n f x)
    (hg : Qw I₃ I₄ n g y) :
    Qw (I₁.prod I₃) (I₂.prod I₄) n (Prod.map f g) (x, y) := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨Ψ, hy, hΨ⟩ := hg
  let e : Ja (I₁.prod I₃) (I₂.prod I₄)
      (M₁ × M₃) (M₂ × M₄) n := {
    toPartialEquiv := Φ.toPartialEquiv.prod Ψ.toPartialEquiv
    open_source := Φ.open_source.prod Ψ.open_source
    open_target := Φ.open_target.prod Ψ.open_target
    contMDiffOn_toFun := Φ.contMDiffOn_toFun.prodMap Ψ.contMDiffOn_toFun
    contMDiffOn_invFun := Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun }
  refine ⟨e, ⟨hx, hy⟩, ?_⟩
  intro z hz
  exact Prod.ext (hΦ hz.1) (hΨ hz.2)
theorem IsLocalDiffeomorph.prodMap {f : M₁ → M₂} {g : M₃ → M₄}
    (hf : Qv I₁ I₂ n f) (hg : Qv I₃ I₄ n g) :
    Qv (I₁.prod I₃) (I₂.prod I₄) n (Prod.map f g) :=
  fun z => (hf z.1).prodMap (hg z.2)
end
section
open scoped Manifold Topology
namespace PoincareMT
variable {E F H M : Type*}
  [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F]
  [Qa H] [Qa M]
  {I : Qe ℝ E H} [I.Boundaryless]
  [Qd H M] [Qi I 1 M]
theorem nMt {f : M → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f)
    (hzero : ∀ x, mfderiv I 𝓘(ℝ, F) f x = 0) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let e := extChartAt I x
  have hI : Set.range I = Set.univ := ModelWithCorners.Boundaryless.range_eq_univ
  have hinv : ∀ z ∈ e.target, Qp 𝓘(ℝ, E) I e.symm z := by
    intro z hz
    simpa only [hI, mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extChartAt_symm hz
  have hd : ∀ z ∈ e.target, DifferentiableAt ℝ (f ∘ e.symm) z := by
    intro z hz
    exact ((hf _).comp z (hinv z hz)).differentiableAt
  have hz : ∀ z ∈ e.target, fderiv ℝ (f ∘ e.symm) z = 0 := by
    intro z hz
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (hf _) (hinv z hz), hzero]
    rfl
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := I) x)
  have he : Filter.map e.symm (nhds (e x)) = nhds x := by
    simpa only [hI, nhdsWithin_univ] using map_extChartAt_symm_nhdsWithin_range (I := I) x
  rw [← he, Filter.eventually_map]
  filter_upwards [Metric.ball_mem_nhds (e x) hr] with z aYy
  have hc := (convex_ball (e x) r).is_const_of_fderivWithin_eq_zero
    (fun y hy => (hd y (aQe hy)).differentiableWithinAt)
    (fun y hy => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]; exact hz y (aQe hy))
    aYy (Metric.mem_ball_self hr)
  simpa only [Function.comp_apply, e, extChartAt_to_inv] using hc
theorem jei [Jf M] {f : M → F}
    (hf : MDifferentiable I 𝓘(ℝ, F) f)
    (hzero : ∀ x, mfderiv I 𝓘(ℝ, F) f x = 0) (x y : M) : f x = f y :=
  (nMt hf hzero).apply_eq_of_preconnectedSpace x y
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Poincare.Manifold
variable {E E' : Type*} [Qb E] [Qc ℝ E]
 [Qb E'] [Qc ℝ E']
 {M : Type*} [Qa M] [Qd E M] [Qi 𝓘(ℝ,E) ∞ M]
@[instance_reducible]
def eG0 (A : E ≃L[ℝ] E') : Qd E' M where
  atlas := (fun e : Qm M E =>
    e.trans A.toHomeomorph.toOpenPartialHomeomorph) '' atlas E M
  chartAt x := (chartAt E x).trans A.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := by simp only [OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, mem_chart_source]
  chart_mem_atlas x := ⟨chartAt E x, chart_mem_atlas E x, rfl⟩
theorem spu (A : E ≃L[ℝ] E') :
    let := eG0 (M := M) A
    Qi 𝓘(ℝ,E') ∞ M := by
  let := eG0 (M := M) A
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have h := (𝓘(ℝ,E)).contDiffOn_extendCoordChange
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) he) (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) he')
  have h' := A.contDiff.comp_contDiffOn
    (h.comp A.symm.contDiff.contDiffOn (by intro x hx; exact hx))
  convert h' using 1 <;> simp [mfld_simps, Function.comp_def]
  rfl
omit [Qi 𝓘(ℝ,E) ∞ M] in
theorem jd1 (A : E ≃L[ℝ] E') :
    let := eG0 (M := M) A
    Qo 𝓘(ℝ,E) 𝓘(ℝ,E') ∞ (id : M → M) := by
  let := eG0 (M := M) A
  dsimp only
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id, ?_⟩
  apply ContDiffAt.contDiffWithinAt
  apply A.contDiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
  simp only [extChartAt, mfld_simps]
  change A (chartAt E x ((chartAt E x).symm z)) = A z
  rw [(chartAt E x).right_inv hz]
omit [Qi 𝓘(ℝ,E) ∞ M] in
theorem jd2 (A : E ≃L[ℝ] E') :
    let := eG0 (M := M) A
    Qo 𝓘(ℝ,E') 𝓘(ℝ,E) ∞ (id : M → M) := by
  let := eG0 (M := M) A
  dsimp only
  intro x
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id, ?_⟩
  apply ContDiffAt.contDiffWithinAt
  apply A.symm.contDiff.contDiffAt.congr_of_eventuallyEq
  have hnh : ∀ᶠ z in nhds (A (chartAt E x x)),
      A.symm z ∈ (chartAt E x).target :=
    A.symm.continuous.tendsto _ |>.eventually
      ((chartAt E x).open_target.mem_nhds (by simp))
  filter_upwards [hnh] with z hz
  simp only [extChartAt, mfld_simps]
  change chartAt E x ((chartAt E x).symm (A.symm z)) = A.symm z
  rw [(chartAt E x).right_inv hz]
def spv (A : E ≃L[ℝ] E') :
    let := eG0 (M := M) A
    M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E')⟯ M := by
  let := eG0 (M := M) A
  exact { toEquiv := Equiv.refl M
          contMDiff_toFun := jd1 A
          contMDiff_invFun := jd2 A }
end Poincare.Manifold
end
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare
theorem auM
    {E : Type*} [Qb E] [Qc ℝ E]
    {H : Type*} [Qa H] (I : Qe ℝ E H)
    {M : Type*} [Qa M] [Qd H M]
    (U : Opens M) : Qv I I ∞ (Subtype.val : U → M) := by
  intro x
  let : Nonempty U := ⟨x⟩
  let e := U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let d : Ja I I U M ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := by
        intro y hy
        apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target y).mp
        apply contMDiffWithinAt_id.congr
        · intro z hz
          exact e.right_inv hz
        · exact e.right_inv hy }
  exact ⟨d, mem_univ x, fun _ _ => rfl⟩
end Poincare
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT
universe u v
variable {n : ℕ} {M : Type u} [Qa M] [T3Space M]
  [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem nLZ {K : Set M} (hK : Qq K)
    {α : Type v} (U : α → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : K ⊆ ⋃ i, U i) :
    ∃ (s : Finset K) (c : s → α) (V : Set M), IsOpen V ∧ K ⊆ V ∧
      ∃ ρ : SmoothPartitionOfUnity s (𝓡 n) M V,
        (∀ i, Jq (ρ i : M → ℝ)) ∧
        (∀ i, tsupport (ρ i : M → ℝ) ⊆ U (c i)) := by
  classical
  have hex (x : K) : ∃ i, (x : M) ∈ U i := mem_iUnion.mp (hcover x.property)
  choose c hc using hex
  have hb (x : K) : ∃ b : SmoothBumpFunction (𝓡 n) (x : M),
      tsupport b ⊆ U (c x) := by
    obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n)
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
  have hsub (i : s) : tsupport (ρ i : M → ℝ) ⊆ tsupport (b i.val) := by
    exact closure_mono (B.support_toPartitionOfUnity_subset i)
  refine ⟨s, fun i => c i.val, V, isOpen_iUnion (fun _ => isOpen_interior), hKV,
    ρ, fun i => ?_, fun i => (hsub i).trans (hb i.val)⟩
  exact (b i.val).hasCompactSupport.mono' ((subset_tsupport (ρ i)).trans (hsub i))
theorem fCo {K U : Set M} (hK : Qq K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : M → ℝ, Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ Jq χ ∧
      tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] 1 := by
  classical
  obtain ⟨s, c, V, hVo, hKV, ρ, hρc, hρU⟩ :=
    nLZ (n := n) hK (fun _ : Unit => U)
      (fun _ => hU) (fun x hx => mem_iUnion.mpr ⟨(), hKU hx⟩)
  refine ⟨fun x => ∑ i, ρ i x, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [finsum_eq_sum_of_fintype] using ρ.contMDiff_sum
  · convert HasCompactSupport.finset_sum (s := Finset.univ) (fun i _ => hρc i) using 1
    · rfl
    · ext x
      simp
  · have hsub : tsupport (fun x => ∑ i, ρ i x) ⊆ ⋃ i, tsupport (ρ i : M → ℝ) := by
      apply closure_minimal
      · intro x hx
        by_contra h
        have hzero (i : s) : ρ i x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hi => h (mem_iUnion.mpr ⟨i, hi⟩))
        exact hx (by simp [hzero])
      · exact isClosed_iUnion_of_finite fun i => isClosed_tsupport _
    exact hsub.trans (iUnion_subset fun i => hρU i)
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using
      And.intro (ρ.sum_nonneg x) (ρ.sum_le_one x)
  · intro x hx
    filter_upwards [hVo.mem_nhds (hKV hx)] with y hy
    simpa only [finsum_eq_sum_of_fintype, Pi.one_apply] using ρ.sum_eq_one hy
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace Poincare
variable {n : ℕ} {M : Type*} [Qa M]
  [Qd (Qf ℝ (Fin n)) M]
  {ι : Type*}
theorem fCn (s : Finset ι) (f : ι → M → ℝ) (x : M)
    (v : Ql (𝓡 n) x)
    (hf : ∀ i ∈ s, Qp (𝓡 n) (𝓘(ℝ, ℝ)) (f i) x) :
    mvfderiv (𝓡 n) (fun y ↦ ∑ i ∈ s, f i y) x v =
      ∑ i ∈ s, mvfderiv (𝓡 n) (f i) x v := by
  classical
  suffices Qp (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ ∑ i ∈ s, f i y) x ∧
      mvfderiv (𝓡 n) (fun y ↦ ∑ i ∈ s, f i y) x v =
        ∑ i ∈ s, mvfderiv (𝓡 n) (f i) x v from this.2
  induction s using Finset.induction_on with
  | empty => simpa [mvfderiv_const] using mdifferentiableAt_const (c := (0 : ℝ))
  | @insert i s hi ih =>
    obtain ⟨hs, hsum⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    have hfi := hf i (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hi]
    refine ⟨hfi.add hs, ?_⟩
    rw [mvfderiv_fun_add hfi hs]
    simp only [add_apply, hsum]
theorem aMc {f h : M → ℝ} {x : M}
    (heq : f =ᶠ[𝓝 x] h) : mvfderiv (𝓡 n) f x = mvfderiv (𝓡 n) h x := by
  unfold mvfderiv
  rw [heq.mfderiv_eq]
  rw [heq.eq_of_nhds]
theorem spw (ρ : SmoothPartitionOfUnity ι (𝓡 n) M)
    (x : M) (v : Ql (𝓡 n) x) :
    ∑ i ∈ ρ.fintsupport x, mvfderiv (𝓡 n) (ρ i) x v = 0 := by
  rw [← fCn _ _ x v (fun i _ ↦ (ρ i).contMDiff.mdifferentiable (by simp) x)]
  have heq : (fun y ↦ ∑ i ∈ ρ.fintsupport x, ρ i y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    exact ρ.sum_finsupport' y (Set.mem_univ y) hy
  rw [aMc heq, mvfderiv_const]
  rfl
theorem spx (ρ : SmoothPartitionOfUnity ι (𝓡 n) M)
    (f : ι → M → ℝ) (x : M) (v : Ql (𝓡 n) x) (a : ℝ)
    (hf : ∀ i, x ∈ tsupport (ρ i) → Qp (𝓡 n) (𝓘(ℝ, ℝ)) (f i) x) :
    mvfderiv (𝓡 n) (fun y ↦ ∑ᶠ i, ρ i y * f i y) x v =
      ∑ i ∈ ρ.fintsupport x,
        (ρ i x * mvfderiv (𝓡 n) (f i) x v +
          (f i x - a) * mvfderiv (𝓡 n) (ρ i) x v) := by
  classical
  have heq : (fun y ↦ ∑ᶠ i, ρ i y * f i y) =ᶠ[𝓝 x]
      (fun y ↦ ∑ i ∈ ρ.fintsupport x, ρ i y * f i y) := by
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    apply finsum_eq_sum_of_support_subset
    intro i hi
    apply hy
    rw [ρ.mem_finsupport]
    exact (mul_ne_zero_iff.mp hi).1
  rw [aMc heq]
  rw [fCn _ (fun i y ↦ ρ i y * f i y) x v (fun i hi ↦
    ((ρ i).contMDiff.mdifferentiable (by simp) x).mul
      (hf i ((ρ.mem_fintsupport_iff x i).mp hi)))]
  have hterm : ∀ i ∈ ρ.fintsupport x,
      mvfderiv (𝓡 n) (fun y ↦ ρ i y * f i y) x v =
        ρ i x * mvfderiv (𝓡 n) (f i) x v + f i x * mvfderiv (𝓡 n) (ρ i) x v := by
    intro i hi
    rw [mvfderiv_fun_mul ((ρ i).contMDiff.mdifferentiable (by simp) x)
      (hf i ((ρ.mem_fintsupport_iff x i).mp hi))]
    simp
  simp_rw [Finset.sum_congr rfl hterm]
  have hzero := spw ρ x v
  simp only [sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hzero, mul_zero, sub_zero]
theorem nLX (ρ : SmoothPartitionOfUnity ι (𝓡 n) M)
    (f : ι → M → ℝ) (x : M) (a ε : ℝ)
    (hf : ∀ i, x ∈ tsupport (ρ i) → |f i x - a| ≤ ε) :
    |(∑ᶠ i, ρ i x * f i x) - a| ≤ ε := by
  have hmem : (∑ᶠ i, ρ i x • f i x) ∈ Metric.closedBall a ε :=
    ρ.finsum_smul_mem_convex (Set.mem_univ x)
      (fun i hi ↦ by
        simpa only [Metric.mem_closedBall, Real.dist_eq] using
          hf i (subset_closure hi)) (convex_closedBall a ε)
  simpa only [smul_eq_mul, Metric.mem_closedBall, Real.dist_eq] using hmem
theorem nLY (ρ : SmoothPartitionOfUnity ι (𝓡 n) M)
    (f : ι → M → ℝ) (x : M) (v : Ql (𝓡 n) x) (a L N : ℝ)
    (hf : ∀ i, x ∈ tsupport (ρ i) → Qp (𝓡 n) (𝓘(ℝ, ℝ)) (f i) x)
    (hd : ∀ i, x ∈ tsupport (ρ i) → |mvfderiv (𝓡 n) (f i) x v| ≤ L * N) :
    |mvfderiv (𝓡 n) (fun y ↦ ∑ᶠ i, ρ i y * f i y) x v| ≤
      L * N + ∑ i ∈ ρ.fintsupport x,
        |f i x - a| * |mvfderiv (𝓡 n) (ρ i) x v| := by
  rw [spx ρ f x v a hf]
  calc
    |∑ i ∈ ρ.fintsupport x,
        (ρ i x * mvfderiv (𝓡 n) (f i) x v +
          (f i x - a) * mvfderiv (𝓡 n) (ρ i) x v)|
      ≤ ∑ i ∈ ρ.fintsupport x,
        |ρ i x * mvfderiv (𝓡 n) (f i) x v +
          (f i x - a) * mvfderiv (𝓡 n) (ρ i) x v| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ ρ.fintsupport x,
        (ρ i x * (L * N) + |f i x - a| * |mvfderiv (𝓡 n) (ρ i) x v|) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (ρ.nonneg i x)]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hd i ((ρ.mem_fintsupport_iff x i).mp hi))
          (ρ.nonneg i x)) le_rfl
    _ = L * N + ∑ i ∈ ρ.fintsupport x,
        |f i x - a| * |mvfderiv (𝓡 n) (ρ i) x v| := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul,
        ρ.sum_finsupport' x (Set.mem_univ x) (ρ.finsupport_subset_fintsupport x), one_mul]
end Poincare
end
section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Metric TopologicalSpace
open scoped Manifold Topology ContDiff
namespace Poincare.Geometry.Manifold.ahV
noncomputable section
section General
variable {E : Type*} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {I : Qe ℝ E H}
  {M : Type*} [Qa M] [Qd H M]
theorem soe (U : Opens M) (x : U) :
    writtenInExtChartAt I I x (fun y : U => (y : M))
      =ᶠ[𝓝[range I] (extChartAt I x x)] id := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
  exact (extChartAt I x).right_inv hz
theorem gks (U : Opens M) (x : U) :
    Jj I I (fun y : U => (y : M)) x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
    (soe U x) ?_
  exact (extChartAt I x).right_inv (mem_extChartAt_target x)
theorem a6g (U : Opens M) (x : U) :
    mfderiv I I (fun y : U => (y : M)) x = ContinuousLinearMap.id ℝ E :=
  (gks U x).mfderiv
@[simp] theorem bVA (U : Opens M) (x : U) (v : TangentSpace I x) :
    (mfderiv I I (fun y : U => (y : M)) x) v = (show E from v) := by
  rw [a6g]; rfl
variable {E' : Type*} [Qb E'] [Qc ℝ E']
  {H' : Type*} [Qa H'] {I' : Qe ℝ E' H'}
  {M' : Type*} [Qa M'] [Qd H' M']
theorem djr (U : Opens M) (F : M → M') {x : U}
    (hF : Qp I I' F ↑x) :
    mfderiv I I' (fun y : U => F ↑y) x = mfderiv I I' F ↑x := by
  have hcomp : mfderiv I I' ((fun z : M => F z) ∘ (fun y : U => (y : M))) x
      = (mfderiv I I' F ↑x).comp (mfderiv I I (fun y : U => (y : M)) x) :=
    mfderiv_comp x hF (gks U x).mdifferentiableAt
  rw [Function.comp_def] at hcomp
  rw [hcomp, a6g]
  ext v
  rfl
end General
end
end Poincare.Geometry.Manifold.ahV
end
section
set_option autoImplicit true
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Poincare.Geometry.Manifold.ahV
variable {E : Type*} [Qb E] [Qc ℝ E]
private def cFV (f : E → ℝ) (u₀ : E) (ℓ : E →L[ℝ] ℝ) (e : E) :
    E → E :=
  fun u => u + (f u - f u₀ - ℓ (u - u₀)) • e
private theorem snE (f : E → ℝ) (u₀ : E)
    (ℓ : E →L[ℝ] ℝ) (e : E) : cFV f u₀ ℓ e u₀ = u₀ := by
  simp [cFV]
private theorem snF {f : E → ℝ} {u₀ : E}
    {ℓ : E →L[ℝ] ℝ} (hf' : Qu f ℓ u₀) :
    Qu (fun u => f u - f u₀ - ℓ (u - u₀)) (0 : E →L[ℝ] ℝ) u₀ := by
  have h1 : Qu (fun u : E => ℓ (u - u₀)) ℓ u₀ := by
    simpa [map_sub] using ℓ.hasFDerivAt.sub_const (ℓ u₀)
  have h := (hf'.sub_const (f u₀)).sub h1
  have hfun : ((fun u => f u - f u₀) - fun u => ℓ (u - u₀)) =
      fun u => f u - f u₀ - ℓ (u - u₀) := by
    ext u
    rfl
  rw [hfun] at h
  exact h.congr_fderiv (sub_self ℓ)
private theorem snG {f : E → ℝ} {u₀ : E}
    {ℓ : E →L[ℝ] ℝ} (hf' : Qu f ℓ u₀) (e : E) :
    Qu (cFV f u₀ ℓ e)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) u₀ := by
  have h := (hasFDerivAt_id u₀).add
    ((snF hf').smul_const e)
  have h0 : ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight e
      = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) := by
    ext v; simp
  rw [← h0]
  exact h
private theorem snH {f : E → ℝ} {s : Set E}
    (hf : Qj ℝ ∞ f s) (u₀ : E) (ℓ : E →L[ℝ] ℝ) (e : E) :
    Qj ℝ ∞ (cFV f u₀ ℓ e) s := by
  unfold cFV
  exact contDiffOn_id.add (((hf.sub contDiffOn_const).sub
    ((ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)).smul
      contDiffOn_const)
theorem snI [Qx E]
    {f : E → ℝ} {s : Set E} (hs : IsOpen s) (hf : Qj ℝ ∞ f s)
    {u₀ : E} (hu₀ : u₀ ∈ s) {ℓ : E →L[ℝ] ℝ} (hf' : Qu f ℓ u₀)
    (hl : ℓ ≠ 0) :
    ∃ G : Qm E E, G.source ⊆ s ∧ u₀ ∈ G.source ∧
      G u₀ = u₀ ∧ Qj ℝ ∞ G G.source ∧
      Qj ℝ ∞ G.symm G.target ∧
      ∀ v ∈ G.target, f (G.symm v) = f u₀ + ℓ (v - u₀) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hl (ContinuousLinearMap.ext fun v => by simpa using h v)
  set e : E := (ℓ w)⁻¹ • w with snJ
  have he : ℓ e = 1 := by
    rw [snJ, map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  have buL : Qj ℝ ∞ (cFV f u₀ ℓ e) s :=
    snH hf u₀ ℓ e
  have g5P : Qz ℝ ∞ (cFV f u₀ ℓ e) u₀ :=
    buL.contDiffAt (hs.mem_nhds hu₀)
  have hg' := snG hf' e
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set G₀ : Qm E E :=
    g5P.toOpenPartialHomeomorph (cFV f u₀ ℓ e) hg' hn with aeWb
  have aeWc : (G₀ : E → E) = cFV f u₀ ℓ e := rfl
  have nLe : u₀ ∈ G₀.source :=
    g5P.mem_toOpenPartialHomeomorph_source hg' hn
  set t : Set E := (s ∩ G₀.source) ∩
    (fderiv ℝ (cFV f u₀ ℓ e)) ⁻¹' {L : E →L[ℝ] E | IsUnit L}
    with aeWd
  have ht_open : IsOpen t := by
    apply ContinuousOn.isOpen_inter_preimage
    · exact (buL.continuousOn_fderiv_of_isOpen hs
        (by exact_mod_cast le_top)).mono inter_subset_left
    · exact hs.inter G₀.open_source
    · exact Units.isOpen
  have kFg : t ⊆ s := fun u hu => hu.1.1
  have aeWe : t ⊆ G₀.source := fun u hu => hu.1.2
  have snK : u₀ ∈ t := by
    refine ⟨⟨hu₀, nLe⟩, ?_⟩
    show IsUnit (fderiv ℝ (cFV f u₀ ℓ e) u₀)
    rw [hg'.fderiv, show ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) :
      E →L[ℝ] E) = 1 from ContinuousLinearMap.ext fun x => by
        simp [ContinuousLinearMap.one_def]]
    exact isUnit_one
  refine ⟨G₀.restrOpen t ht_open, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun u hu => kFg hu.2
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨nLe, snK⟩
  · exact snE f u₀ ℓ e
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact buL.mono fun u hu => kFg hu.2
  ·
    intro v hv
    set G := G₀.restrOpen t ht_open
    have snL : G.symm v ∈ G.source := G.map_target hv
    have jdI : G.symm v ∈ t := by
      have := snL
      rw [OpenPartialHomeomorph.restrOpen_source] at this
      exact this.2
    have nLf : G.symm v ∈ s := kFg jdI
    have nLg : IsUnit (fderiv ℝ (cFV f u₀ ℓ e) (G.symm v)) :=
      jdI.2
    have hDg : Qu (cFV f u₀ ℓ e)
        (fderiv ℝ (cFV f u₀ ℓ e) (G.symm v)) (G.symm v) :=
      ((buL.contDiffAt (hs.mem_nhds nLf)).differentiableAt
        hn).hasFDerivAt
    have snM : Qu (cFV f u₀ ℓ e)
        ((ContinuousLinearEquiv.ofUnit nLg.unit : E ≃L[ℝ] E) :
          E →L[ℝ] E) (G.symm v) := by
      rwa [show ((ContinuousLinearEquiv.ofUnit nLg.unit : E ≃L[ℝ] E) :
          E →L[ℝ] E) = fderiv ℝ (cFV f u₀ ℓ e) (G.symm v) from
        ContinuousLinearMap.ext fun x => by
          simp [ContinuousLinearEquiv.ofUnit, IsUnit.unit_spec]]
    exact (G.contDiffAt_symm hv snM
      (buL.contDiffAt (hs.mem_nhds nLf))).contDiffWithinAt
  ·
    intro v hv
    set G := G₀.restrOpen t ht_open
    have hgv : cFV f u₀ ℓ e (G.symm v) = v := G.right_inv hv
    have h := congrArg ℓ hgv
    simp only [cFV, map_add, map_smul, smul_eq_mul, map_sub,
      he, mul_one] at h
    rw [map_sub]
    linarith
end Poincare.Geometry.Manifold.ahV
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [Qa M]
  [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem kGh
    {f : Qf ℝ (Fin n) → M}
    (hf : Qo (𝓡 n) (𝓡 n) ∞ f)
    {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∀ x, f x = q → Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x) := by
  obtain ⟨a, ha⟩ := hne
  let e := chartAt (Qf ℝ (Fin n)) a
  let V := e '' (e.source ∩ U)
  have hV : IsOpen V := e.isOpen_image_of_subset_source
    (e.open_source.inter hU) inter_subset_left
  have hVne : V.Nonempty := ⟨e a, a, ⟨mem_chart_source _ a, ha⟩, rfl⟩
  let g : Qf ℝ (Fin n) → Qf ℝ (Fin n) := e ∘ f
  let C := {x | f x ∈ e.source ∧ ¬ Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)}
  have he : Qg (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hg (x) (hx : f x ∈ e.source) : Qz ℝ ∞ g x := by
    exact ((he (f x) hx).contMDiffAt (e.open_source.mem_nhds hx)).comp x
      (hf x) |>.contDiffAt
  have aag : volume (g '' C) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => ((hg x hx.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    intro x hx
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hk
    have hinj : Function.Injective (fderiv ℝ g x) := LinearMap.ker_eq_bot.mp hk
    have hchain := mfderiv_comp x
      (((he (f x) hx.1).contMDiffAt (e.open_source.mem_nhds hx.1)).mdifferentiableAt
        (by simp)) ((hf x).mdifferentiableAt (by simp))
    change mfderiv (𝓡 n) (𝓡 n) g x = _ at hchain
    rw [mfderiv_eq_fderiv] at hchain
    have hfi : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x) := by
      intro v w hvw
      apply hinj
      rw [hchain]
      exact congrArg (mfderiv (𝓡 n) (𝓡 n) e (f x)) hvw
    exact hx.2 ⟨hfi, (LinearMap.injective_iff_surjective
      (V := Qf ℝ (Fin n))).mp hfi⟩
  have hnot : ¬ V ⊆ g '' C := by
    intro hsub
    have hz := measure_mono_null hsub aag
    exact (hV.measure_pos volume hVne).ne' hz
  obtain ⟨y, hyV, hyC⟩ := not_subset.mp hnot
  obtain ⟨q, ⟨hqe, hqU⟩, hqy⟩ := hyV
  refine ⟨q, hqU, ?_⟩
  intro x hx
  by_contra hbad
  apply hyC
  refine ⟨x, ⟨hx ▸ hqe, hbad⟩, ?_⟩
  simpa only [g, Function.comp_apply, hx] using hqy
end Poincare.Manifold
end
section
open Set
open scoped Manifold ContDiff
theorem ModelWithCorners.nLb
    {𝕜 : Type*} [Qn 𝕜]
    {E : Type*} [Qb E] [Qc 𝕜 E]
    {H : Type*} [Qa H] {I : Qe 𝕜 E H}
    {M : Type*} [Qa M] [Qd H M] {k : WithTop ℕ∞}
    {e : Qm M H} {x : M}
    (hk : k ≠ 0) (he : e ∈ IsManifold.maximalAtlas I k M) (hx : x ∈ e.source) :
    I.IsInteriorPoint x ↔ e.extend I x ∈ interior (e.extend I).target := by
  have hd : Qw I I k e x := by
    refine ⟨{ toPartialEquiv := e.toPartialEquiv
              open_source := e.open_source
              open_target := e.open_target
              contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
              contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he },
      hx, fun _ _ => rfl⟩
  have hi := hd.isInteriorPoint_iff hk
  change I.IsInteriorPoint x ↔ I (e x) ∈ interior (range I) at hi
  refine hi.trans ⟨fun h => e.mem_interior_extend_target (e.mapsTo hx) h, fun h => ?_⟩
  exact e.interior_extend_target_subset_interior_range h
namespace Poincare.Manifold
structure auB (n : ℕ) [NeZero n] {M : Type*} [Qa M]
    [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (Ω : Set M) where
  isOpen : IsOpen Ω
  isConnected : IsConnected Ω
  isCompact_closure : Qq (closure Ω)
  chartedSpace : Qd (EuclideanHalfSpace n) (closure Ω)
  isManifold : letI := chartedSpace; Qi (𝓡∂ n) ∞ (closure Ω)
  isSmoothEmbedding : letI := chartedSpace;
    _root_.Manifold.IsSmoothEmbedding (𝓡∂ n) (𝓡 n) ∞
      (Subtype.val : closure Ω → M)
  image_interior : letI := chartedSpace;
    Subtype.val '' (𝓡∂ n).interior (closure Ω) = Ω
  aeV5 : letI := chartedSpace;
    ((𝓡∂ n).boundary (closure Ω)).Nonempty
namespace auB
variable {n : ℕ} [NeZero n] {M : Type*} [Qa M]
  [Qd (Qf ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {Ω : Set M} (D : auB n Ω)
include D
def intrinsicInterior : Set (closure Ω) :=
  letI := D.chartedSpace
  (𝓡∂ n).interior (closure Ω)
def kFd : Set (closure Ω) :=
  letI := D.chartedSpace
  (𝓡∂ n).boundary (closure Ω)
theorem snv : D.kFd = D.intrinsicInteriorᶜ := by
  let := D.chartedSpace
  exact (ModelWithCorners.compl_interior (I := 𝓡∂ n) (M := closure Ω)).symm
@[simp] theorem image_intrinsicInterior : Subtype.val '' D.intrinsicInterior = Ω :=
  D.image_interior
@[simp] theorem image_boundary :
    Subtype.val '' D.kFd = frontier Ω := by
  rw [D.snv, compl_eq_univ_sdiff,
    Set.image_sdiff Subtype.val_injective, image_univ, Subtype.range_val,
    D.image_intrinsicInterior, D.isOpen.frontier_eq]
@[simp] theorem snw (x : closure Ω) :
    x ∈ D.intrinsicInterior ↔ (x : M) ∈ Ω := by
  have hm := Set.ext_iff.mp D.image_intrinsicInterior (x : M)
  constructor
  · exact fun hx => hm.mp ⟨x, hx, rfl⟩
  · intro hx
    obtain ⟨y, hy, hyx⟩ := hm.mpr hx
    exact Subtype.val_injective hyx ▸ hy
@[simp] theorem aeV6 (x : closure Ω) :
    x ∈ D.kFd ↔ (x : M) ∈ frontier Ω := by
  rw [← D.image_boundary, Set.mem_image]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    exact Subtype.val_injective hyx ▸ hy
theorem snx (x : closure Ω) :
    letI := D.chartedSpace
    ∃ (φ : Qm (closure Ω) (EuclideanHalfSpace n))
      (ψ : Qm M (Qf ℝ (Fin n)))
      (A : Qf ℝ (Fin n) ≃L[ℝ] Qf ℝ (Fin n)),
      x ∈ φ.source ∧ (x : M) ∈ ψ.source ∧
      φ ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ (closure Ω) ∧
      ψ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧
      φ.source ⊆ Subtype.val ⁻¹' ψ.source ∧
      EqOn (ψ ∘ Subtype.val) (A ∘ (𝓡∂ n) ∘ φ) φ.source := by
  let := D.chartedSpace
  have h := D.isSmoothEmbedding.isImmersion.isImmersionAt x
  let L : Qf ℝ (Fin n) →ₗ[ℝ] Qf ℝ (Fin n) :=
    h.equiv.toLinearMap.comp (LinearMap.inl ℝ _ _)
  have hL : Function.Injective L := by
    intro u v huv
    exact congrArg Prod.fst (h.equiv.injective huv)
  let A := (LinearEquiv.ofBijective L
    ⟨hL, LinearMap.injective_iff_surjective.mp hL⟩).toContinuousLinearEquiv
  refine ⟨h.domChart, h.codChart, A, h.mem_domChart_source,
    h.mem_codChart_source, h.domChart_mem_maximalAtlas,
    h.codChart_mem_maximalAtlas, h.source_subset_preimage_source, ?_⟩
  intro y hy
  have hz := h.writtenInCharts
    ((h.domChart.extend (𝓡∂ n)).map_source (by simpa only
      [OpenPartialHomeomorph.extend_source] using hy))
  dsimp only [Function.comp_apply] at hz
  rw [h.domChart.extend_left_inv hy] at hz
  exact hz
theorem sny (x : closure Ω) :
    ∃ (ψ : Qm M (Qf ℝ (Fin n)))
      (A : Qf ℝ (Fin n) ≃L[ℝ] Qf ℝ (Fin n)),
      (x : M) ∈ ψ.source ∧ ψ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧
      ∀ y ∈ ψ.source,
        (y ∈ closure Ω ↔ 0 ≤ (A.symm (ψ y)) 0) ∧
        (y ∈ Ω ↔ 0 < (A.symm (ψ y)) 0) ∧
        (y ∈ frontier Ω ↔ (A.symm (ψ y)) 0 = 0) := by
  let := D.chartedSpace
  let := D.isManifold
  obtain ⟨φ, ψ, A, hxφ, hxψ, hφ, hψ, hsource, jU⟩ := D.snx x
  obtain ⟨U, hU, hUφ⟩ :=
    D.isSmoothEmbedding.isEmbedding.isInducing.isOpen_iff.mp φ.open_source
  obtain ⟨W, hW, hWφ⟩ :=
    (𝓡∂ n).isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp φ.open_target
  let V := U ∩ (ψ.source ∩ ψ ⁻¹' (A.symm ⁻¹' W))
  have hV : IsOpen V := hU.inter (ψ.isOpen_inter_preimage (hW.preimage A.symm.continuous))
  have bVx (z : closure Ω) (hz : z ∈ φ.source) :
      A.symm (ψ z) = (𝓡∂ n) (φ z) := by
    rw [show ψ z = A ((𝓡∂ n) (φ z)) from jU hz]
    exact A.symm_apply_apply _
  have hxU : (x : M) ∈ U := by
    change x ∈ Subtype.val ⁻¹' U
    rwa [hUφ]
  have hxW : A.symm (ψ x) ∈ W := by
    rw [bVx x hxφ]
    change φ x ∈ (𝓡∂ n) ⁻¹' W
    rw [hWφ]
    exact φ.map_source hxφ
  have hxV : (x : M) ∈ V := ⟨hxU, hxψ, hxW⟩
  refine ⟨ψ.restr V, A, ?_, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 n)) hψ hV, ?_⟩
  · rw [ψ.restr_source' V hV]
    exact ⟨hxψ, hxV⟩
  intro y hy
  rw [ψ.restr_source' V hV] at hy
  change (y ∈ closure Ω ↔ 0 ≤ (A.symm (ψ y)) 0) ∧
    (y ∈ Ω ↔ 0 < (A.symm (ψ y)) 0) ∧
    (y ∈ frontier Ω ↔ (A.symm (ψ y)) 0 = 0)
  have hyφ (hyΩ : y ∈ closure Ω) : (⟨y, hyΩ⟩ : closure Ω) ∈ φ.source := by
    rw [← hUφ]
    exact hy.2.1
  have hclosure : y ∈ closure Ω ↔ 0 ≤ (A.symm (ψ y)) 0 := by
    constructor
    · intro hyΩ
      rw [bVx ⟨y, hyΩ⟩ (hyφ hyΩ)]
      exact (φ ⟨y, hyΩ⟩).property
    · intro hz
      let z : EuclideanHalfSpace n := ⟨A.symm (ψ y), hz⟩
      have hzφ : z ∈ φ.target := by
        rw [← hWφ]
        exact hy.2.2.2
      have cd4 := φ.map_target hzφ
      have heq : ψ (φ.symm z) = ψ y := by
        rw [show ψ (φ.symm z) = A ((𝓡∂ n) (φ (φ.symm z))) from jU cd4,
          φ.right_inv hzφ]
        exact A.apply_symm_apply _
      have hval : (φ.symm z : M) = y := ψ.injOn (hsource cd4) hy.1 heq
      exact hval ▸ (φ.symm z).property
  have hinterior : y ∈ Ω ↔ 0 < (A.symm (ψ y)) 0 := by
    by_cases hyΩ : y ∈ closure Ω
    · rw [← D.snw ⟨y, hyΩ⟩]
      change (𝓡∂ n).IsInteriorPoint (⟨y, hyΩ⟩ : closure Ω) ↔ _
      rw [bVx ⟨y, hyΩ⟩ (hyφ hyΩ)]
      have hi := ModelWithCorners.nLb
        (I := 𝓡∂ n) (by simp : (∞ : WithTop ℕ∞) ≠ 0) hφ (hyφ hyΩ)
      refine hi.trans ⟨fun h => ?_, fun h => ?_⟩
      · have h' := φ.interior_extend_target_subset_interior_range h
        simpa only [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
          interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] using h'
      · apply φ.mem_interior_extend_target (φ.mapsTo (hyφ hyΩ))
        rwa [interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
    · exact ⟨fun h => (hyΩ (subset_closure h)).elim,
        fun h => (hyΩ (hclosure.mpr h.le)).elim⟩
  refine ⟨hclosure, hinterior, ?_⟩
  rw [D.isOpen.frontier_eq, mem_sdiff, hclosure, hinterior]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.2) h.1, fun h => by simp [h]⟩
theorem snz (x : closure Ω) :
    ∃ e : Qm (Qf ℝ (Fin n)) M,
      (x : M) ∈ e.target ∧
      Qg (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      ∀ z ∈ e.source,
        (e z ∈ closure Ω ↔ 0 ≤ z 0) ∧
        (e z ∈ Ω ↔ 0 < z 0) ∧
        (e z ∈ frontier Ω ↔ z 0 = 0) := by
  obtain ⟨ψ, A, hx, hψ, hflat⟩ := D.sny x
  let e := A.toHomeomorph.toOpenPartialHomeomorph.trans ψ.symm
  have hs : e.source = A ⁻¹' ψ.target := by
    simp [e]
  have ht : e.target = ψ.source := by
    simp [e]
  have he : Qg (𝓡 n) (𝓡 n) ∞ e e.source := by
    apply (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
      (A.contDiff.contMDiff.contMDiffOn) ?_
    intro z hz
    exact hs ▸ hz
  have hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    apply A.symm.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hψ).mono ?_)
    exact ht ▸ Subset.rfl
  refine ⟨e, ht ▸ hx, he, hei, ?_⟩
  intro z hz
  have hzA : A z ∈ ψ.target := by simpa only [hs, mem_preimage] using hz
  have h := hflat (ψ.symm (A z)) (ψ.map_target hzA)
  simpa only [ψ.right_inv hzA, A.symm_apply_apply, e,
    OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
    ContinuousLinearEquiv.coe_toHomeomorph] using h
end auB
end Poincare.Manifold
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace Poincare.Geometry.Manifold
variable {E F H M : Type*}
  [Qb E] [InnerProductSpace Real E] [FiniteDimensional Real E]
  [Qb F] [Qc Real F]
  [Qa H] [Qa M] [Qd H M]
  {I : Qe Real F H}
theorem fCq
    {v : E} (hv : ‖v‖ = 1) {c : Real} {f : M -> E}
    (ju : ∀ p, inner Real v (f p) = c) (p : M) :
    f p = c • v + (((Real ∙ v)ᗮ.orthogonalProjectionOnto (f p) : (Real ∙ v)ᗮ) : E) := by
  nth_rw 1 [← ((Real ∙ v).starProjection_add_starProjection_orthogonal (f p))]
  rw [Submodule.starProjection_unit_singleton Real hv, ju]
  rfl
theorem g6c
    {v : E} (hv : ‖v‖ = 1) {c : Real} {f : M -> E}
    (ju : ∀ p, inner Real v (f p) = c) (hinj : Injective f) :
    Injective (fun p => (Real ∙ v)ᗮ.orthogonalProjectionOnto (f p)) := by
  intro p q hpq
  change (Real ∙ v)ᗮ.orthogonalProjectionOnto (f p) =
    (Real ∙ v)ᗮ.orthogonalProjectionOnto (f q) at hpq
  apply hinj
  rw [fCq hv ju p,
    fCq hv ju q, hpq]
theorem jeb
    {v : E} (hv : ‖v‖ = 1) {c : Real} {f : M -> E}
    (hf : Qo I 𝓘(Real, E) ∞ f)
    (ju : ∀ p, inner Real v (f p) = c)
    (hinj : ∀ p, Injective (mfderiv I 𝓘(Real, E) f p)) (p : M) :
    Injective (mfderiv I 𝓘(Real, (Real ∙ v)ᗮ)
      (fun p => (Real ∙ v)ᗮ.orthogonalProjectionOnto (f p)) p) := by
  let q : M -> (Real ∙ v)ᗮ := fun p => (Real ∙ v)ᗮ.orthogonalProjectionOnto (f p)
  let L : (Real ∙ v)ᗮ -> E := fun x => c • v + (x : E)
  have hq : Qo I 𝓘(Real, (Real ∙ v)ᗮ) ∞ q :=
    (Real ∙ v)ᗮ.orthogonalProjectionOnto.contMDiff.comp hf
  have hL : Qo 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, E) ∞ L :=
    (contDiff_const.add (Real ∙ v)ᗮ.subtypeL.contDiff).contMDiff
  have heq : f = L ∘ q := funext (fCq hv ju)
  have hcomp := hinj p
  rw [heq, mfderiv_comp p ((hL (q p)).mdifferentiableAt (by simp))
    ((hq p).mdifferentiableAt (by simp))] at hcomp
  intro u w huw
  apply hcomp
  exact congrArg (mfderiv 𝓘(Real, (Real ∙ v)ᗮ) 𝓘(Real, E) L (q p)) huw
end Poincare.Geometry.Manifold
end
end
section
open Set
open scoped Manifold ContDiff
namespace Manifold
variable {𝕜 : Type*} [Qn 𝕜]
  {E G F : Type*}
  [Qb E] [Qc 𝕜 E]
  [Qb G] [Qc 𝕜 G]
  [Qb F] [Qc 𝕜 F]
  {M N P : Type*} [Qa M] [Qd E M]
  [Qa N] [Qd G N]
  [Qa P] [Qd G P]
  {n : ℕ∞ω} [Qi 𝓘(𝕜, G) n P]
  {f : M → N} {p : N → P}
theorem IsImmersionOfComplement.emA
    (hf : IsImmersionOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, G) n f)
    (hp : Qv 𝓘(𝕜, G) 𝓘(𝕜, G) n p) :
    IsImmersionOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, G) n (p ∘ f) := by
  intro x
  let h := hf x
  obtain ⟨φ, hx, heq⟩ := hp (f x)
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
  apply IsImmersionAtOfComplement.mk_of_charts h.equiv d b hdx (hsource x hdx)
    (restr_mem_maximalAtlas _ h.domChart_mem_maximalAtlas hs) hb hsource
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
theorem IsImmersion.emA
    (hf : IsImmersion 𝓘(𝕜, E) 𝓘(𝕜, G) n f)
    (hp : Qv 𝓘(𝕜, G) 𝓘(𝕜, G) n p) :
    IsImmersion 𝓘(𝕜, E) 𝓘(𝕜, G) n (p ∘ f) :=
  (hf.isImmersionOfComplement_complement.emA hp).isImmersion
theorem IsSmoothEmbedding.emA [CompactSpace M] [T2Space P]
    (hf : IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n f)
    (hp : Qv 𝓘(𝕜, G) 𝓘(𝕜, G) n p)
    (hinj : Function.Injective (p ∘ f)) :
    IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n (p ∘ f) := by
  have hi := hf.isImmersion.emA hp
  exact ⟨hi, (hi.contMDiff.continuous.isClosedEmbedding hinj).isEmbedding⟩
end Manifold
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace Manifold
variable {𝕜 : Type*} [Qn 𝕜]
  {E F G : Type*}
  [Qb E] [Qc 𝕜 E]
  [Qb F] [Qc 𝕜 F]
  [Qb G] [Qc 𝕜 G]
  {M N : Type*} [Qa M] [Qd E M]
  [Qa N] [Qd G N] {n : ℕ∞ω}
  [Qi 𝓘(𝕜, E) n M] {f g : M → N}
theorem IsImmersionOfComplement.kGa
    (hf : IsImmersionOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, G) n f)
    (e : Diffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) M M n) :
    IsImmersionOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, G) n (f ∘ e) := by
  intro x
  let h := hf (e x)
  let d := e.toHomeomorph.toOpenPartialHomeomorph.trans h.domChart
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M := by
    apply d.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
        e.contMDiff.contMDiffOn (fun y hy => hy.2)
    · exact e.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono
          inter_subset_left)
  have hx : x ∈ d.source := ⟨mem_univ _, h.mem_domChart_source⟩
  have hsource (y : M) (hy : y ∈ d.source) : f (e y) ∈ h.codChart.source :=
    h.source_subset_preimage_source hy.2
  apply IsImmersionAtOfComplement.mk_of_charts h.equiv d h.codChart hx (hsource x hx)
    hd h.codChart_mem_maximalAtlas hsource
  intro v hv
  have hv' : v ∈ h.domChart.target := by
    have hvt : v ∈ d.target := by simpa using hv
    exact hvt.1
  change h.codChart (f (e (e.symm (h.domChart.symm v)))) = h.equiv (v, 0)
  rw [e.apply_symm_apply]
  exact h.writtenInCharts (by simpa using hv')
theorem IsSmoothEmbedding.kGa
    (hf : IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n f)
    (e : Diffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) M M n) :
    IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n (f ∘ e) :=
  ⟨(hf.isImmersion.isImmersionOfComplement_complement.kGa e).isImmersion,
    hf.isEmbedding.comp e.toHomeomorph.isEmbedding⟩
omit [Qi 𝓘(𝕜, E) n M] in
theorem IsSmoothEmbedding.nL8
    (hf : IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n f)
    (hg : IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n g)
    (hrange : range f = range g) :
    ∃ e : Diffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) M M n, ∀ x, g (e x) = f x := by
  let e : M ≃ₜ M := hf.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans hg.isEmbedding.toHomeomorph.symm)
  have heq (x : M) : g (e x) = f x := by
    have h := congrArg Subtype.val (hg.isEmbedding.toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr hrange) (hf.isEmbedding.toHomeomorph x)))
    exact h
  have hinv (x : M) : f (e.symm x) = g x := by
    rw [← heq (e.symm x), e.apply_symm_apply]
  have hsmooth : Qo 𝓘(𝕜, E) 𝓘(𝕜, E) n e := by
    apply (ContMDiff.iff_comp_isImmersion hg.isImmersion).mpr
    refine ⟨e.continuous, ?_⟩
    have he : g ∘ e = f := funext heq
    rw [he]
    exact hf.contMDiff
  have yQ : Qo 𝓘(𝕜, E) 𝓘(𝕜, E) n e.symm := by
    apply (ContMDiff.iff_comp_isImmersion hf.isImmersion).mpr
    refine ⟨e.symm.continuous, ?_⟩
    have he : f ∘ e.symm = g := funext hinv
    rw [he]
    exact hg.contMDiff
  exact ⟨{ e.toEquiv with contMDiff_toFun := hsmooth, contMDiff_invFun := yQ }, heq⟩
end Manifold
end
end
section
open Set
open scoped Manifold ContDiff
namespace OpenPartialHomeomorph
variable {𝕜 : Type*} [Qn 𝕜]
  {E F G : Type*}
  [Qb E] [Qc 𝕜 E]
  [Qb F] [Qc 𝕜 F]
  [Qb G] [Qc 𝕜 G]
  {M N : Type*} [Qa M] [Qd E M]
  [Qa N] [Qd G N] {n : ℕ∞ω}
  [Qi 𝓘(𝕜, E) n M] [Qi 𝓘(𝕜, G) n N]
theorem jea (e : Qm (M × F) N)
    (he : Qg (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, G) n e e.source)
    (hi : Qg 𝓘(𝕜, G) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n e.symm e.target)
    (L : (E × F) ≃L[𝕜] G) (c : F) (hc : ∀ x : M, (x, c) ∈ e.source) :
    Manifold.IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, G) n (fun x => e (x, c)) := by
  refine ⟨?_, e.isEmbedding_restrict.comp
    ((isEmbedding_prodMkLeft c).codRestrict e.source hc)⟩
  apply Manifold.IsImmersionOfComplement.isImmersion (F := F)
  intro x
  let d := chartAt E x
  let p := d.prod (Homeomorph.addRight (-c)).toOpenPartialHomeomorph
  let b := (e.symm.trans p).trans L.toHomeomorph.toOpenPartialHomeomorph
  have hp : Qg (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, E × F) n p p.source := by
    have hshift : Qo 𝓘(𝕜, F) 𝓘(𝕜, F) n (fun y : F => y + -c) :=
      (contDiff_id.add contDiff_const).contMDiff
    exact ((contMDiffOn_chart (I := 𝓘(𝕜, E)) (x := x)).comp
      contMDiffOn_fst (fun y hy => hy.1)).prodMk_space
        (hshift.comp_contMDiffOn contMDiffOn_snd)
  have hp' : Qg 𝓘(𝕜, E × F) (𝓘(𝕜, E).prod 𝓘(𝕜, F)) n
      p.symm p.target := by
    have hshift : Qo 𝓘(𝕜, E × F) 𝓘(𝕜, F) n
        (fun y : E × F => y.2 + -(-c)) :=
      (contDiff_snd.add contDiff_const).contMDiff
    exact ((contMDiffOn_chart_symm (I := 𝓘(𝕜, E)) (x := x)).comp
      contDiff_fst.contMDiff.contMDiffOn (fun y hy => hy.1)).prodMk hshift.contMDiffOn
  have hb : b ∈ IsManifold.maximalAtlas 𝓘(𝕜, G) n N := by
    apply b.mem_maximalAtlas_of_contMDiffOn
    · change Qg 𝓘(𝕜, G) 𝓘(𝕜, G) n (L ∘ p ∘ e.symm) b.source
      apply L.contDiff.contMDiff.comp_contMDiffOn
      exact hp.comp (hi.mono (fun y hy => hy.1.1)) (fun y hy => hy.1.2)
    · change Qg 𝓘(𝕜, G) 𝓘(𝕜, G) n (e ∘ p.symm ∘ L.symm) b.target
      exact he.comp
        (hp'.comp L.symm.contDiff.contMDiff.contMDiffOn (fun y hy => hy.2.1))
        (fun y hy => hy.2.2)
  have hsource (y : M) (hy : y ∈ d.source) : e (y, c) ∈ b.source := by
    refine ⟨⟨e.map_source (hc y), ?_⟩, Set.mem_univ _⟩
    change e.symm (e (y, c)) ∈ p.source
    rw [e.left_inv (hc y)]
    exact ⟨hy, Set.mem_univ _⟩
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts L d b
    (mem_chart_source E x) (hsource x (mem_chart_source E x))
    (IsManifold.chart_mem_maximalAtlas x) hb hsource
  intro v hv
  have hv' : v ∈ d.target := by simpa using hv
  change L (p (e.symm (e (d.symm v, c)))) = L (v, 0)
  rw [e.left_inv (hc _)]
  congr 1
  change (d (d.symm v), c + -c) = (v, 0)
  rw [d.right_inv hv', add_neg_cancel]
end OpenPartialHomeomorph
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold
theorem dwU
    {E : Type*} [Qb E] [Qc ℝ E]
    {M : Type*} [Qa M] [Qd E M]
    {ι : Type*} [Fintype ι]
    (f : ι → M → ℝ) (hf : ∀ i, Qo 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i))
    (x : M) (v : Ql 𝓘(ℝ, E) x) (i : ι) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) (fun y i => f i y) x v i =
      mvfderiv 𝓘(ℝ, E) (f i) x v := by
  let c := extChartAt 𝓘(ℝ, E) x
  have aox : Qo 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ (fun y i => f i y) :=
    contMDiff_pi_space.mpr hf
  have hi (j : ι) : Qu (f j ∘ c.symm)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f j) x) (c x) := by
    simpa [c, writtenInExtChartAt, hasFDerivWithinAt_univ] using
      ((hf j x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hJ : Qu (fun z j => f j (c.symm z))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) (fun y i => f i y) x) (c x) := by
    simpa [c, writtenInExtChartAt, hasFDerivWithinAt_univ] using
      ((aox x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  exact congrArg (fun L => L v i) (hJ.unique (hasFDerivAt_pi.mpr hi))
private theorem so1
    {E : Type*} [Qb E] [Qc ℝ E] [Qx E]
    {f : E → E} {s : Set E} (hs : IsOpen s) (hf : Qj ℝ ∞ f s)
    {x : E} (hx : x ∈ s)
    (hd : Qu f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x) :
    ∃ G : Qm E E, G.source ⊆ s ∧ x ∈ G.source ∧
      (G : E → E) = f ∧ Qj ℝ ∞ G G.source ∧
      Qj ℝ ∞ G.symm G.target := by
  have hfx := hf.contDiffAt (hs.mem_nhds hx)
  let G₀ := hfx.toOpenPartialHomeomorph f hd (by simp)
  have hxG : x ∈ G₀.source := hfx.mem_toOpenPartialHomeomorph_source hd (by simp)
  let t : Set E := (s ∩ G₀.source) ∩ (fderiv ℝ f) ⁻¹' {L : E →L[ℝ] E | IsUnit L}
  have ht : IsOpen t := by
    apply ContinuousOn.isOpen_inter_preimage
    · exact (hf.continuousOn_fderiv_of_isOpen hs (by exact_mod_cast le_top)).mono
        inter_subset_left
    · exact hs.inter G₀.open_source
    · exact Units.isOpen
  have hxt : x ∈ t := by
    refine ⟨⟨hx, hxG⟩, ?_⟩
    change IsUnit (fderiv ℝ f x)
    rw [hd.fderiv, show (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) = 1 from
      ContinuousLinearMap.ext fun y => by simp [ContinuousLinearMap.one_def]]
    exact isUnit_one
  let G := G₀.restrOpen t ht
  refine ⟨G, fun y hy => hy.2.1.1, ⟨hxG, hxt⟩, rfl, ?_, ?_⟩
  · exact hf.mono fun y hy => hy.2.1.1
  · intro y hy
    have hys := G.map_target hy
    have hyf : G.symm y ∈ s := hys.2.1.1
    have hyu : IsUnit (fderiv ℝ f (G.symm y)) := hys.2.2
    have hd' : Qu f
        (ContinuousLinearEquiv.ofUnit hyu.unit : E →L[ℝ] E) (G.symm y) := by
      convert ((hf.contDiffAt (hs.mem_nhds hyf)).differentiableAt (by simp)).hasFDerivAt
        using 1
      exact ContinuousLinearMap.ext fun z => by
        simp [ContinuousLinearEquiv.ofUnit, IsUnit.unit_spec]
    exact (G.contDiffAt_symm hy hd' (hf.contDiffAt (hs.mem_nhds hyf))).contDiffWithinAt
theorem so2
    {E F : Type*} [Qb E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {M : Type*} [Qa M] [Qd E M] [Qi 𝓘(ℝ, E) ∞ M]
    {f : M → F} (hf : Qo 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x : M)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    ∃ e : E ≃L[ℝ] (F × (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x : E →L[ℝ] F).ker),
      ∃ d : Qm M E, x ∈ d.source ∧
        Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ d d.source ∧
        Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ d.symm d.target ∧
        ∀ y ∈ d.target, f (d.symm y) = (e y).1 := by
  let c := chartAt E x
  let u := c x
  let fc : E → F := f ∘ c.symm
  let L : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x
  have hfc : Qj ℝ ∞ fc c.target := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x))
  have hd : Qu fc L u := by
    have h := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simpa [fc, L, u, c, writtenInExtChartAt, hasFDerivWithinAt_univ] using h
  obtain ⟨p, hp⟩ := L.ker_closedComplemented_of_finiteDimensional_range
  let e : E ≃L[ℝ] (F × L.ker) := L.equivProdOfSurjectiveOfIsCompl p
    (LinearMap.range_eq_top.mpr hsurj) (LinearMap.range_eq_of_proj hp)
    (LinearMap.isCompl_of_proj hp)
  let H : E → E := fun v => e.symm (fc v, p v)
  have hH : Qj ℝ ∞ H c.target :=
    e.symm.contDiff.comp_contDiffOn (hfc.prodMk p.contDiff.contDiffOn)
  have hHd : Qu H (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) u := by
    convert e.symm.hasFDerivAt.comp u (hd.prodMk p.hasFDerivAt) using 1
    · rfl
    · ext v
      exact (e.symm_apply_apply v).symm
  obtain ⟨G, hGc, huG, hG, hGs, so3⟩ :=
    so1 c.open_target hH (mem_chart_target E x) hHd
  let d := c.trans G
  have a8z : x ∈ d.source := ⟨mem_chart_source E x, huG⟩
  have hds : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ d d.source := by
    exact hGs.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x)).mono inter_subset_left)
      (fun y hy => hy.2)
  have hdis : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ d.symm d.target := by
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := x)).comp
      (so3.contMDiffOn.mono inter_subset_left) (fun y hy => hy.2)
  refine ⟨e, d, a8z, hds, hdis, ?_⟩
  intro y hy
  have hyG : y ∈ G.target := hy.1
  have e8y : H (G.symm y) = y := by rw [← hG]; exact G.right_inv hyG
  have heq := congrArg (fun z => (e z).1) e8y
  change f (d.symm y) = (e y).1
  simpa [d, H, fc, Function.comp_def] using heq
end Poincare.Geometry.Manifold
end
end
section
set_option autoImplicit true
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold.emv
variable {H M N : Type*} [Qa H] [Qa M]
  [Qa N] [Qd H M] (e : M ≃ₜ N)
@[reducible] def chartedSpace : ChartedSpace H N where
  atlas := (fun c => e.symm.toOpenPartialHomeomorph.trans c) '' atlas H M
  chartAt y := e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y))
  mem_chart_source y := by simp
  chart_mem_atlas y := ⟨chartAt H (e.symm y), chart_mem_atlas H _, rfl⟩
theorem chartAt_eq (y : N) :
    letI := chartedSpace (H := H) e
    chartAt H y = e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm y)) := rfl
omit [Qd H M] in
theorem snA (c c' : Qm M H) :
    (e.symm.toOpenPartialHomeomorph.trans c).symm.trans
      (e.symm.toOpenPartialHomeomorph.trans c') = c.symm.trans c' := by
  ext z <;> simp [Function.comp_def]
variable {𝕜 E : Type*} [Qn 𝕜] [Qb E]
  [Qc 𝕜 E] (I : Qe 𝕜 E H) (r : ℕ∞ω)
theorem isManifold [Qi I r M] :
    letI := chartedSpace (H := H) e
    Qi I r N := by
  let := chartedSpace (H := H) e
  refine { compatible := ?_ }
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  rw [snA]
  exact StructureGroupoid.compatible (contDiffGroupoid r I) hc hc'
theorem contMDiff [Qi I r M] :
    letI := chartedSpace (H := H) e
    Qo I I r e := by
  let := chartedSpace (H := H) e
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨e.continuous.continuousAt, ?_⟩
  have hid := (contMDiffAt_iff.mp
    ((contMDiff_id (I := I) (n := r)).contMDiffAt (x := x))).2
  simpa [extChartAt_coe, extChartAt_coe_symm, chartAt_eq e, Function.comp_def] using hid
theorem snB [Qi I r M] :
    letI := chartedSpace (H := H) e
    Qo I I r e.symm := by
  let := chartedSpace (H := H) e
  intro y
  apply contMDiffAt_iff.mpr
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  have hid := (contMDiffAt_iff.mp
    ((contMDiff_id (I := I) (n := r)).contMDiffAt (x := e.symm y))).2
  simpa [extChartAt_coe, extChartAt_coe_symm, chartAt_eq e, Function.comp_def] using hid
def diffeomorph [Qi I r M] :
    letI := chartedSpace (H := H) e
    Diffeomorph I I M N r := by
  letI := chartedSpace (H := H) e
  exact { e.toEquiv with
    contMDiff_toFun := contMDiff e I r
    contMDiff_invFun := snB e I r }
end Poincare.Manifold.emv
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
noncomputable section
namespace Poincare.Manifold.VectorField
universe u v
variable {E : Type u} [Qb E] [Qc ℝ E]
  {H : Type*} [Qa H] {I : Qe ℝ E H}
  {M : Type*} [Qa M] [Qd H M]
  [Qi I ∞ M] [I.Boundaryless]
theorem g6e {f : M → ℝ} {p : M} {z : E}
    (hf : Qp I 𝓘(ℝ, ℝ) f ((extChartAt I p).symm z))
    (hz : z ∈ (extChartAt I p).target) (w : E) :
    fderiv ℝ (f ∘ (extChartAt I p).symm) z w =
      mfderiv I 𝓘(ℝ, ℝ) f ((extChartAt I p).symm z)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z w) := by
  have hsymm : Qp 𝓘(ℝ, E) I (extChartAt I p).symm z := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := p) hz
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hcomp := mfderiv_comp z hf hsymm
  rw [mfderiv_eq_fderiv] at hcomp
  rw [hcomp]
  rfl
theorem b4g {p : M} {z : E}
    (hz : z ∈ (extChartAt I p).target) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z).IsInvertible := by
  have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p) hz
  rwa [I.range_eq_univ, mfderivWithin_univ] at h
theorem kGd {h : M → ℝ} {p : M} {z : E}
    (hz : z ∈ (extChartAt I p).target)
    (hh : Qp I 𝓘(ℝ, ℝ) h ((extChartAt I p).symm z))
    (Z : Π y : M, Ql I y) :
    fderiv ℝ (h ∘ (extChartAt I p).symm) z
        (VectorField.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm Z z) =
      mfderiv I 𝓘(ℝ, ℝ) h ((extChartAt I p).symm z)
        (Z ((extChartAt I p).symm z)) := by
  rw [g6e hh hz, VectorField.mpullback_apply,
    (b4g hz).self_apply_inverse]
end Poincare.Manifold.VectorField
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold.VectorField
variable {E H M E' H' N : Type*}
  [Qb E] [Qc ℝ E] [Qa H]
  {I : Qe ℝ E H} [Qa M] [Qd H M]
  [Qi I ∞ M]
  [Qb E'] [Qc ℝ E'] [Qa H']
  {J : Qe ℝ E' H'} [Qa N] [Qd H' N]
  [Qi J ∞ N]
theorem sqd
    (Z : (q : M × N) → Ql (I.prod J) q) (p : M × N) :
    (fun q => (mfderiv (I.prod J) 𝓘(ℝ, E × E')
      (extChartAt (I.prod J) p) q (Z q)).2) =ᶠ[𝓝 p]
      (fun q => mfderiv J 𝓘(ℝ, E') (extChartAt J p.2) q.2 (Z q).2) := by
  have hfst : ∀ᶠ q : M × N in 𝓝 p, q.1 ∈ (extChartAt I p.1).source :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) p.1).mem_nhds (mem_extChartAt_source p.1))
  have hsnd : ∀ᶠ q : M × N in 𝓝 p, q.2 ∈ (extChartAt J p.2).source :=
    continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := J) p.2).mem_nhds (mem_extChartAt_source p.2))
  filter_upwards [hfst, hsnd] with q hq₁ hq₂
  have hf : Qp I 𝓘(ℝ, E) (extChartAt I p.1) q.1 :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hq₁)
  have hg : Qp J 𝓘(ℝ, E') (extChartAt J p.2) q.2 :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hq₂)
  have hd : (show E × E' →L[ℝ] E × E' from
      mfderiv (I.prod J) 𝓘(ℝ, E × E') (extChartAt (I.prod J) p) q) =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p.1) q.1).prodMap
        (mfderiv J 𝓘(ℝ, E') (extChartAt J p.2) q.2) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      extChartAt_prod, PartialEquiv.prod_coe]
    exact mfderiv_prodMap hf hg
  exact congrArg (fun L : E × E' →L[ℝ] E × E' => (L (Z q)).2) hd
end Poincare.Manifold.VectorField
end
section
set_option autoImplicit true
namespace Poincare
theorem snC
    (H M : Type*) [Qa H] [DiscreteTopology H]
    [Qa M] [Qd H M] [Jf M] :
    Subsingleton M := by
  let : DiscreteTopology M := ChartedSpace.discreteTopology H M
  exact subsingleton_of_preconnected_totallyDisconnected
theorem g5N
    (M : Type*) [Qa M]
    [Qd (Qf ℝ (Fin 0)) M] [Jf M] :
    Subsingleton M :=
  snC (Qf ℝ (Fin 0)) M
end Poincare
end
section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.mc5
noncomputable def ccj (A τ s : ℝ) : ℝ :=
  Real.sqrt (A * Real.sqrt τ) / (Real.sqrt s * Real.sqrt (Real.sqrt s))
theorem mc7 {A τ s : ℝ} (hA : 0 < A) (hτ : 0 < τ) (hs : 0 < s) :
    0 < ccj A τ s := by
  dsimp [ccj]
  positivity
theorem mc6 {A τ s : ℝ} (hA : 0 ≤ A) (_hτ : 0 ≤ τ) (hs : 0 < s) :
    ccj A τ s ^ 2 = A * Real.sqrt τ / (s * Real.sqrt s) := by
  simp only [ccj, div_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg s),
    Real.sq_sqrt hs.le, Real.sq_sqrt (mul_nonneg hA (Real.sqrt_nonneg τ))]
theorem yC5 {A τ s : ℝ}
    (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hs : 0 < s) :
    s * ccj A τ s ^ 2 = A * Real.sqrt τ / Real.sqrt s := by
  rw [mc6 hA hτ hs]
  field_simp
theorem yC6 {A τ s : ℝ}
    (hA : 1 ≤ A) (hs : 0 < s) (hsτ : s ≤ τ) :
    1 ≤ s ^ 2 * ccj A τ s ^ 4 := by
  have hτ : 0 < τ := hs.trans_le hsτ
  have heq : s ^ 3 * ccj A τ s ^ 4 = A ^ 2 * τ := by
    rw [show ccj A τ s ^ 4 = (ccj A τ s ^ 2) ^ 2 by ring,
      mc6 (by linarith) hτ.le hs, div_pow]
    simp only [mul_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hs.le]
    field_simp
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  have hright : s ≤ A ^ 2 * τ := hsτ.trans (by nlinarith)
  apply (mul_le_mul_iff_of_pos_left hs).mp
  nlinarith [heq]
theorem yCZ {A τ s : ℝ} {n : ℕ}
    (hA : 1 ≤ A) (hs : 0 < s) (hsτ : s ≤ τ) :
    2 * (n : ℝ) * ccj A τ s +
      24 * (A * Real.sqrt τ / Real.sqrt s) / (s * ccj A τ s) +
      576 / (s ^ 2 * ccj A τ s ^ 3) ≤
        (2 * (n : ℝ) + 600) * ccj A τ s := by
  have hc := mc7 (by linarith : 0 < A) (hs.trans_le hsτ) hs
  have hsq := yC5 (by linarith : 0 ≤ A) (hs.trans_le hsτ).le hs
  have yC7 := yC6 hA hs hsτ
  have hmid : 24 * (A * Real.sqrt τ / Real.sqrt s) /
      (s * ccj A τ s) = 24 * ccj A τ s := by
    rw [← hsq]
    field_simp
  have hlast : 576 / (s ^ 2 * ccj A τ s ^ 3) ≤
      576 * ccj A τ s := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [yC7]
  rw [hmid]
  nlinarith
theorem yC4 {A τ s : ℝ} (hs : 0 < s) :
    Qs (fun t => 4 * Real.sqrt (A * Real.sqrt τ) * Real.sqrt (Real.sqrt t))
      (ccj A τ s) s := by
  have hd := (Real.hasDerivAt_sqrt (Real.sqrt_pos.mpr hs).ne').comp s
    (Real.hasDerivAt_sqrt hs.ne')
  convert! hd.const_mul (4 * Real.sqrt (A * Real.sqrt τ)) using 1
  dsimp [ccj]
  ring
end PoincareMT.mc5
end
section
open Set Filter MeasureTheory
open scoped intervalIntegral
namespace PoincareMT
theorem yAk {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hf : Jm f a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ioo a b), -2 * f t / t ≤ deriv f t) :
    f a * a ^ 2 ≤ f b * b ^ 2 := by
  have hid : Jm (fun t : ℝ => t) a b :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have aek : Jm (fun t : ℝ => t ^ 2) a b := by
    simpa only [pow_two] using hid.fun_mul hid
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc a b)]
      (fun t => deriv f t * t ^ 2 + f t * deriv (fun s : ℝ => s ^ 2) t) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioo] with t ht htab
    have htpos : 0 < t := ha.trans htab.1
    have hmul := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
    have hcancel : (-2 * f t / t) * t ^ 2 = -2 * f t * t := by
      field_simp [htpos.ne']
    rw [hcancel] at hmul
    rw [show deriv (fun s : ℝ => s ^ 2) t = 2 * t by
      simp]
    simp only [Pi.zero_apply]
    nlinarith
  have hi := intervalIntegral.integral_nonneg_of_ae_restrict hab hnonneg
  rw [hf.integral_deriv_mul_eq_sub aek] at hi
  linarith
end PoincareMT
end
section
namespace PoincareMT
def a9r (j : ℕ) : Set ℝ :=
  Set.Icc (-((j : ℝ) + 1)) (-((j : ℝ) + 1)⁻¹)
theorem f0D (j : ℕ) : a9r j ⊆ Set.Iio 0 := by
  intro t ht
  exact lt_of_le_of_lt ht.2 (neg_neg_of_pos (inv_pos.mpr (by positivity)))
theorem yz7 (j : ℕ) : (-1 : ℝ) ∈ a9r j := by
  constructor
  · have := Nat.cast_nonneg (α := ℝ) j
    linarith
  · exact neg_le_neg ((inv_le_one₀ (by positivity : 0 < (j : ℝ) + 1)).2
      (le_add_of_nonneg_left (Nat.cast_nonneg j)))
theorem eWE : Monotone a9r := by
  intro i j hij t ht
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  refine ⟨?_, ?_⟩
  · exact le_trans (by linarith) ht.1
  · apply le_trans ht.2
    apply neg_le_neg
    exact (inv_le_inv₀ (by positivity : 0 < (j : ℝ) + 1)
      (by positivity : 0 < (i : ℝ) + 1)).2 (by linarith)
theorem mcA (j : ℕ) :
    a9r j ⊆ a9r (j + 1) :=
  eWE (Nat.le_succ j)
theorem mcB : ⋃ j, a9r j = Set.Iio 0 := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset f0D
  · intro t ht
    have ht' : 0 < -t := neg_pos.mpr ht
    obtain ⟨j, hj⟩ := exists_nat_gt (max (-t) (-t)⁻¹)
    have hleft : -t ≤ (j : ℝ) + 1 := by
      have := le_max_left (-t) (-t)⁻¹
      linarith
    have hright : (-t)⁻¹ ≤ (j : ℝ) + 1 := by
      have := le_max_right (-t) (-t)⁻¹
      linarith
    have hinv : ((j : ℝ) + 1)⁻¹ ≤ -t := by
      have h := (inv_le_inv₀ (by positivity : 0 < (j : ℝ) + 1)
        (inv_pos.mpr ht')).2 hright
      simpa only [inv_inv] using h
    exact Set.mem_iUnion.mpr ⟨j, ⟨by linarith, by linarith⟩⟩
theorem yz8 (j : ℕ) : Qq (a9r j) :=
  isCompact_Icc
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
namespace Poincare.Analysis
private theorem p6G
    {F : ℝ → ℝ} {W m c : ℝ} (hW : 0 < W) (hm : 0 < m)
    (hF : ∀ t ∈ Icc (-W) W, Qz ℝ ∞ F t)
    (hderiv : ∀ t ∈ Icc (-W) W, m ≤ deriv F t)
    (hcenter : |F 0 - c| < m * W) :
    ∃! t : ℝ, t ∈ Ioo (-W) W ∧ F t = c := by
  have hcont : Qh F (Icc (-W) W) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hdiff : Jc ℝ F (interior (Icc (-W) W)) :=
    fun t ht => ((hF t (interior_subset ht)).differentiableAt (by simp)).differentiableWithinAt
  have hzero : (0 : ℝ) ∈ Icc (-W) W := ⟨by linarith, hW.le⟩
  have hleft : -W ∈ Icc (-W) W := ⟨le_rfl, by linarith⟩
  have hright : W ∈ Icc (-W) W := ⟨by linarith, le_rfl⟩
  have hl := (convex_Icc (-W) W).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun t ht => hderiv t (interior_subset ht)) (-W) hleft 0 hzero (by linarith)
  have hr := (convex_Icc (-W) W).mul_sub_le_image_sub_of_le_deriv hcont hdiff
    (fun t ht => hderiv t (interior_subset ht)) 0 hzero W hright hW.le
  have ae5 : F (-W) < c ∧ c < F W := by
    have hc := abs_lt.mp hcenter
    constructor <;> nlinarith [hc.1, hc.2]
  obtain ⟨t, ht, htc⟩ := intermediate_value_Ioo (show -W ≤ W by linarith) hcont ae5
  have hmono : StrictMonoOn F (Icc (-W) W) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-W) W) hcont
      (fun t ht => hm.trans_le (hderiv t (interior_subset ht)))
  refine ⟨t, ⟨ht, htc⟩, ?_⟩
  intro s hs
  exact hmono.injOn ⟨hs.1.1.le, hs.1.2.le⟩ ⟨ht.1.le, ht.2.le⟩ (hs.2.trans htc.symm)
theorem p6D
    {F : ℝ → ℝ} {W m c : ℝ} (hW : 0 < W) (hm : 0 < m)
    (hF : ∀ t ∈ Icc (-W) W, Qz ℝ ∞ F t)
    (hderiv : ∀ t ∈ Icc (-W) W, m ≤ |deriv F t|)
    (hcenter : |F 0 - c| < m * W) :
    ∃! t : ℝ, t ∈ Ioo (-W) W ∧ F t = c := by
  have hcont : Qh (deriv F) (Icc (-W) W) := by
    intro t ht
    exact ((hF t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hne (t : ℝ) (ht : t ∈ Icc (-W) W) : deriv F t ≠ 0 := by
    intro heq
    have hb := hderiv t ht
    rw [heq, abs_zero] at hb
    linarith
  rcases isPreconnected_Icc.mapsTo_Ioi_or_Iio hcont hne with hpos | hneg
  · exact p6G hW hm hF
      (fun t ht => by
        have hp : 0 < deriv F t := hpos ht
        simpa only [abs_of_pos hp] using hderiv t ht) hcenter
  · have j0s : ∀ t ∈ Icc (-W) W, Qz ℝ ∞ (fun s => -F s) t :=
      fun t ht => (hF t ht).neg
    have hE9 (t : ℝ) (ht : t ∈ Icc (-W) W) :
        m ≤ deriv (fun s => -F s) t := by
      rw [deriv.fun_neg]
      have hn : deriv F t < 0 := hneg ht
      simpa only [abs_of_neg hn] using hderiv t ht
    have hc : |(-F 0) - (-c)| < m * W := by
      simpa only [neg_sub_neg, abs_sub_comm] using hcenter
    obtain ⟨t, ht, huniq⟩ := p6G hW hm j0s hE9 hc
    refine ⟨t, ⟨ht.1, neg_injective ht.2⟩, ?_⟩
    intro s hs
    exact huniq s ⟨hs.1, congrArg Neg.neg hs.2⟩
end Poincare.Analysis
end
section
noncomputable section
open Set Topology
namespace PoincareMT.bcx
variable {M N : Type*} [Qa M] [Qa N] [T2Space N]
def p6o {A : Set M} {B : Set N} {Q : M → N}
    (hA : Qq A) (hQ : Qh Q A) (hbij : BijOn Q A B) : A ≃ₜ B := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let e := hbij.equiv Q
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (hQ.domRestrict.subtype_mk _)
@[simp] theorem afoF {A : Set M} {B : Set N} {Q : M → N}
    (hA : Qq A) (hQ : Qh Q A) (hbij : BijOn Q A B) (x : A) :
    (p6o hA hQ hbij x : N) = Q x := rfl
theorem yHS
    {A : Set M} {B : Set N} {Q : M → N}
    (hA : Qq A) (hQ : Qh Q A) (hbij : BijOn Q A B)
    {x : M} (hx : x ∈ A) :
    Q '' connectedComponentIn A x = connectedComponentIn B (Q x) := by
  let e := p6o hA hQ hbij
  let p : A := ⟨x, hx⟩
  have he : e '' connectedComponent p = connectedComponent (e p) := by
    simpa only [connectedComponentIn_univ, image_univ, e.surjective.range_eq] using
      e.image_connectedComponentIn (mem_univ p)
  rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image (hbij.mapsTo hx)]
  apply Subset.antisymm
  · rintro y ⟨z, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨e q, ?_, rfl⟩
    change e q ∈ connectedComponent (e p)
    rw [← he]
    exact mem_image_of_mem e hq
  · rintro y ⟨q, hq, hqy⟩
    change q ∈ connectedComponent (e p) at hq
    rw [← he] at hq
    rcases hq with ⟨z, hz, rfl⟩
    exact ⟨z, ⟨z, hz, rfl⟩, hqy⟩
end PoincareMT.bcx
end
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.bcx
variable {X Y : Type*} [Qa X] [PseudoMetricSpace Y]
theorem yEJ
    {f : ℕ → ℝ → Y} {g : ℝ → Y} {a b L : ℝ} (hab : a < b)
    (hg : Qh g (Icc a b))
    (hconv : ∀ t ∈ Ioo a b, Tendsto (fun k => f k t) atTop (𝓝 (g t)))
    (hL : ∀ᶠ k in atTop, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (f k s) (f k t) ≤ L * |s - t|) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (g s) (g t) ≤ L * |s - t| := by
  have hdist : Qh (fun p : ℝ × ℝ => dist (g p.1) (g p.2))
      (Icc a b ×ˢ Icc a b) := by
    have hfst : Qh (fun p : ℝ × ℝ => g p.1) (Icc a b ×ˢ Icc a b) :=
      hg.comp continuousOn_fst (fun _ hp => hp.1)
    have hsnd : Qh (fun p : ℝ × ℝ => g p.2) (Icc a b ×ˢ Icc a b) :=
      hg.comp continuousOn_snd (fun _ hp => hp.2)
    exact fun p hp => Filter.Tendsto.dist (hfst p hp) (hsnd p hp)
  intro s hs t ht
  have hclosure : (s, t) ∈ closure (Ioo a b ×ˢ Ioo a b) := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
    exact ⟨hs, ht⟩
  apply ContinuousWithinAt.closure_le hclosure
    ((hdist (s, t) ⟨hs, ht⟩).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    (show ContinuousWithinAt (fun p : ℝ × ℝ => L * |p.1 - p.2|)
      (Ioo a b ×ˢ Ioo a b) (s, t) by fun_prop)
  intro p hp
  apply le_of_tendsto ((hconv p.1 hp.1).dist (hconv p.2 hp.2))
  exact hL.mono (fun k hk => hk p.1 ⟨hp.1.1.le, hp.1.2.le⟩
    p.2 ⟨hp.2.1.le, hp.2.2.le⟩)
theorem yEK
    {f : ℕ → ℝ × X → Y} {g : ℝ × X → Y} {U : Set X}
    (hconv : ∀ K : Set (ℝ × X), Qq K → K ⊆ Iio 0 ×ˢ U →
      Jb f g atTop K)
    (hg : ∀ x ∈ U, Qh (fun t : ℝ => g (t, x)) (Icc (-1) 0))
    (htime : ∀ V : Set X, Qq V → V ⊆ U →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k in atTop,
        ∀ x ∈ V, ∀ s ∈ Icc (-1) 0, ∀ t ∈ Icc (-1) 0,
          dist (f k (s, x)) (f k (t, x)) ≤ L * |s - t|)
    {K : Set (ℝ × X)} (hK : Qq K) (hKU : K ⊆ Iic 0 ×ˢ U) :
    Jb f g atTop K := by
  let V : Set X := Prod.snd '' K
  have hV : Qq V := hK.image continuous_snd
  have hVU : V ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hKU hz).2
  obtain ⟨L, hL, zO⟩ := htime V hV hVU
  have mbG (x : X) (hx : x ∈ V) :
      ∀ s ∈ Icc (-1) 0, ∀ t ∈ Icc (-1) 0,
        dist (g (s, x)) (g (t, x)) ≤ L * |s - t| := by
    apply yEJ (f := fun k t => f k (t, x))
      (by norm_num) (hg x (hVU hx))
    · intro t ht
      exact (hconv {(t, x)} isCompact_singleton
        (singleton_subset_iff.mpr ⟨ht.2, hVU hx⟩)).tendsto_at (mem_singleton _)
    · exact zO.mono (fun k hk => hk x hx)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / (4 * (L + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have aBe : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have aqC : 2 * L * δ < ε / 2 := by
    have hd := (le_div_iff₀ (by positivity : 0 < 4 * (L + 1))).mp
      (show δ ≤ ε / (4 * (L + 1)) from min_le_right _ _)
    nlinarith
  let shift : ℝ × X → ℝ × X := fun z => (min z.1 (-δ), z.2)
  have hshift : Jd shift := (continuous_fst.min continuous_const).prodMk continuous_snd
  have mdg : shift '' K ⊆ Iio 0 ×ˢ U := by
    rintro _ ⟨z, hz, rfl⟩
    change min z.1 (-δ) < 0 ∧ z.2 ∈ U
    exact ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith), (hKU hz).2⟩
  have yEL := (Metric.tendstoUniformlyOn_iff.mp
    (hconv (shift '' K) (hK.image hshift) mdg)) (ε / 2) (by positivity)
  filter_upwards [zO, yEL] with k hk hkc z hz
  have hxV : z.2 ∈ V := mem_image_of_mem Prod.snd hz
  have afnT : dist (f k z) (f k (shift z)) ≤ L * δ := by
    by_cases acH : z.1 ≤ -δ
    · simp only [shift, min_eq_left acH, Prod.mk.eta, dist_self]
      positivity
    · have ht : z.1 ∈ Icc (-1) 0 := ⟨by linarith, (hKU hz).1⟩
      have hs : -δ ∈ Icc (-1) 0 := ⟨by linarith, by linarith⟩
      have hdiff : |z.1 - -δ| ≤ δ := by
        rw [abs_of_nonneg (by linarith)]
        linarith [ht.2]
      simpa only [shift, min_eq_right (le_of_not_ge acH), Prod.mk.eta] using
        (hk z.2 hxV z.1 ht (-δ) hs).trans (mul_le_mul_of_nonneg_left hdiff hL)
  have afnU : dist (g (shift z)) (g z) ≤ L * δ := by
    by_cases acH : z.1 ≤ -δ
    · simp only [shift, min_eq_left acH, Prod.mk.eta, dist_self]
      positivity
    · have ht : z.1 ∈ Icc (-1) 0 := ⟨by linarith, (hKU hz).1⟩
      have hs : -δ ∈ Icc (-1) 0 := ⟨by linarith, by linarith⟩
      have hdiff : |z.1 - -δ| ≤ δ := by
        rw [abs_of_nonneg (by linarith)]
        linarith [ht.2]
      simpa only [shift, min_eq_right (le_of_not_ge acH), Prod.mk.eta, dist_comm] using
        (mbG z.2 hxV z.1 ht (-δ) hs).trans (mul_le_mul_of_nonneg_left hdiff hL)
  have hinterior := hkc (shift z) (mem_image_of_mem shift hz)
  have adp := dist_triangle (f k z) (f k (shift z)) (g z)
  have jMH := dist_triangle (f k (shift z)) (g (shift z)) (g z)
  rw [dist_comm] at hinterior ⊢
  linarith
end PoincareMT.bcx
end
section
open Set
open scoped Topology
namespace PoincareMT.M30
theorem iqD {f f' : ℝ → ℝ} {a b C M q : ℝ}
    (hC : 0 < C) (hM : 0 < M) (hq : q ≤ M)
    (hcont : Qh f (Icc a b))
    (hderiv : ∀ s ∈ Ico a b, Qk f (f' s) (Ici s) s)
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
  have hBd (s : ℝ) : Qs B (8 * C * M ^ 2) s := by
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
theorem p8i
    {f f' : ℝ → ℝ} {a b C M q : ℝ}
    (hC : 0 < C) (hM : 0 < M) (hq : q ≤ M)
    (hderiv : ∀ s ∈ Icc a b, Qk f (f' s) (Icc a b) s)
    (yP : f b ≤ M)
    (apU : ∀ s ∈ Icc a b, q ≤ f s → |f' s| ≤ C * f s ^ 2)
    (htime : 8 * C * M * (b - a) ≤ 1) :
    ∀ s ∈ Icc a b, f s ≤ 2 * M := by
  have hmap : MapsTo (fun s : ℝ => -s) (Icc (-b) (-a)) (Icc a b) := by
    intro s hs
    exact ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
  have hd (s : ℝ) (hs : s ∈ Icc (-b) (-a)) :
      Qk (fun t => f (-t)) (-f' (-s)) (Icc (-b) (-a)) s := by
    convert! (hderiv (-s) (hmap hs)).comp s
      (hasDerivWithinAt_id s (Icc (-b) (-a))).neg hmap using 1
    simp
  have hcont : Qh (fun s => f (-s)) (Icc (-b) (-a)) :=
    fun s hs => (hd s hs).continuousWithinAt
  have hbound := iqD hC hM hq hcont
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (by simpa using yP)
    (fun s hs hq' => (neg_le_abs (f' (-s))).trans
      (apU (-s) (hmap (Ico_subset_Icc_self hs)) hq'))
    (by simpa only [neg_sub_neg] using htime)
  intro s hs
  simpa using hbound (-s) ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩
end PoincareMT.M30
end
section
open Set Filter
open scoped Topology ContDiff
namespace Poincare.Analysis.Calculus
theorem yNu
    {X E ι : Type*} [Qb X] [Qc ℝ X]
    [Qb E] [Qc ℝ E]
    {l : Filter ι} {I : Set ℝ} (hI : IsOpen I)
    {U : Set X} (hU : IsOpen U) {τ : ℝ} (hτ : 0 < τ)
    {f : ι → ℝ × X → E} {g j0T p8j : ℝ × X → E}
    (yNv : EqOn g j0T ((I ∩ Iio 0) ×ˢ U))
    (yNw : EqOn g p8j (Icc (-τ) 0 ×ˢ U))
    (m : ℕ)
    (hinterior : ∀ K : Set (ℝ × X), Qq K →
      K ⊆ (I ∩ Iio 0) ×ˢ U → Jb
        (fun k => iteratedFDeriv ℝ m (f k))
        (iteratedFDeriv ℝ m j0T) l K)
    (yP : ∀ K : Set (ℝ × X), Qq K →
      K ⊆ Icc (-τ) 0 ×ˢ U → Jb
        (fun k => iteratedFDerivWithin ℝ m (f k) (Icc (-τ) 0 ×ˢ U))
        (iteratedFDerivWithin ℝ m p8j (Icc (-τ) 0 ×ˢ U)) l K)
    {K : Set (ℝ × X)} (hK : Qq K)
    (hKJ : K ⊆ (I ∩ Iic 0) ×ˢ U) :
    Jb
      (fun k => iteratedFDerivWithin ℝ m (f k) ((I ∩ Iic 0) ×ˢ U))
      (iteratedFDerivWithin ℝ m g ((I ∩ Iic 0) ×ˢ U)) l K := by
  let V := (I ∩ Iio 0) ×ˢ U
  let C := Icc (-τ) 0 ×ˢ U
  let Q := (I ∩ Iic 0) ×ˢ U
  let a : ℝ := -τ / 2
  let dru := K ∩ {z : ℝ × X | z.1 ≤ a}
  let bkl := K ∩ {z : ℝ × X | a ≤ z.1}
  have ha0 : a < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hτ) zero_lt_two
  have hτa : -τ < a := by
    dsimp only [a]
    rw [neg_div]
    exact neg_lt_neg (half_lt_self hτ)
  have hKm : Qq dru := hK.inter_right (isClosed_le continuous_fst continuous_const)
  have hKp : Qq bkl := hK.inter_right (isClosed_le continuous_const continuous_fst)
  have mf4 : dru ⊆ V := fun z hz =>
    ⟨⟨(hKJ hz.1).1.1, hz.2.trans_lt ha0⟩, (hKJ hz.1).2⟩
  have p8k : bkl ⊆ C := fun z hz =>
    ⟨⟨(hτa.trans_le hz.2).le, (hKJ hz.1).1.2⟩, (hKJ hz.1).2⟩
  have hV : IsOpen V := (hI.inter isOpen_Iio).prod hU
  have hVQ : V ⊆ Q := fun z hz =>
    ⟨⟨hz.1.1, (show z.1 < (0 : ℝ) from hz.1.2).le⟩, hz.2⟩
  have p8l (h : ℝ × X → E) (z : ℝ × X) (hz : z ∈ dru) :
      iteratedFDerivWithin ℝ m h Q z = iteratedFDeriv ℝ m h z := by
    rw [← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_congr_set
      (Filter.eventuallyEq_univ.mpr (mem_of_superset (hV.mem_nhds (mf4 hz)) hVQ)) m
  have yNx (z : ℝ × X) (hz : z ∈ dru) :
      iteratedFDerivWithin ℝ m g Q z = iteratedFDeriv ℝ m j0T z := by
    rw [p8l g z hz]
    have iJ : g =ᶠ[𝓝 z] j0T := by
      filter_upwards [hV.mem_nhds (mf4 hz)] with y hy
      exact yNv hy
    exact (iJ.iteratedFDeriv ℝ m).self_of_nhds
  have aec : Jb
      (fun k => iteratedFDerivWithin ℝ m (f k) Q)
      (iteratedFDerivWithin ℝ m g Q) l dru := by
    apply ((hinterior dru hKm mf4).congr ?_).congr_right ?_
    · exact Eventually.of_forall fun k z hz => (p8l (f k) z hz).symm
    · exact fun z hz => (yNx z hz).symm
  have jT8 (h : ℝ × X → E) (z : ℝ × X) (hz : z ∈ bkl) :
      iteratedFDerivWithin ℝ m h C z = iteratedFDerivWithin ℝ m h Q z := by
    apply iteratedFDerivWithin_congr_set _ m
    have iJ : (I ∩ Ioi (-τ)) ×ˢ (univ : Set X) ∈ 𝓝 z :=
      ((hI.inter isOpen_Ioi).prod isOpen_univ).mem_nhds
        ⟨⟨(hKJ hz.1).1.1, hτa.trans_le hz.2⟩, mem_univ _⟩
    filter_upwards [iJ] with w hw
    apply propext
    change ((-τ ≤ w.1 ∧ w.1 ≤ 0) ∧ w.2 ∈ U) ↔
      ((w.1 ∈ I ∧ w.1 ≤ 0) ∧ w.2 ∈ U)
    exact ⟨fun h => ⟨⟨hw.1.1, h.1.2⟩, h.2⟩,
      fun h => ⟨⟨hw.1.2.le, h.1.2⟩, h.2⟩⟩
  have aeB : Jb
      (fun k => iteratedFDerivWithin ℝ m (f k) Q)
      (iteratedFDerivWithin ℝ m g Q) l bkl := by
    apply ((yP bkl hKp p8k).congr ?_).congr_right ?_
    · exact Eventually.of_forall fun k z hz => jT8 (f k) z hz
    · intro z hz
      exact (iteratedFDerivWithin_congr yNw (p8k hz) m).symm.trans
        (jT8 g z hz)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp aec) ε hε,
    (Metric.tendstoUniformlyOn_iff.mp aeB) ε hε] with k hkm hkp z hz
  by_cases hza : z.1 ≤ a
  · exact hkm z ⟨hz, hza⟩
  · exact hkp z ⟨hz, (lt_of_not_ge hza).le⟩
end Poincare.Analysis.Calculus
end
section
namespace PoincareMT.M30
theorem yMV {R X Q B eta : ℝ}
    (hQ : 0 < Q) (hB : 0 ≤ B) (jh : 0 < eta)
    (jg : Real.exp (B / eta + 4) ≤ eta * Q)
    (hR : R ≤ B * Q)
    (ab5 : 0 < X → 2 * X * (Real.log X - 3) ≤ R) :
    X ≤ eta * Q := by
  by_contra h
  have hX : eta * Q < X := lt_of_not_ge h
  have cBf : 0 < X := (mul_pos jh hQ).trans hX
  have hlog : B / eta + 4 ≤ Real.log X := by
    apply (Real.le_log_iff_exp_le cBf).mpr
    exact jg.trans hX.le
  have hdiv : B / eta * eta = B := div_mul_cancel₀ B jh.ne'
  have afoT : 0 ≤ B / eta := div_nonneg hB jh.le
  have hc : 0 < Real.log X - 3 := by linarith
  have yNq : B < eta * (Real.log X - 3) := by
    have hmul := mul_le_mul_of_nonneg_left hlog jh.le
    nlinarith
  have hprod := mul_lt_mul_of_pos_right hX hc
  have afoU := mul_lt_mul_of_pos_right yNq hQ
  have mo : 0 < X * (Real.log X - 3) := mul_pos cBf hc
  have hp := ab5 cBf
  nlinarith
end PoincareMT.M30
end
section
open Set Manifold
open scoped Topology ContDiff
namespace PoincareMT.M30
variable {k : Type*} [Qn k]
  {E : Type*} [Qb E] [Qc k E]
  {F : Type*} [Qb F] [Qc k F]
  {G : Type*} [Qb G] [Qc k G]
  {H : Type*} [Qa H]
  {H' : Type*} [Qa H']
  {H'' : Type*} [Qa H'']
  {I : Qe k E H} {J : Qe k F H'}
  {K : Qe k G H''}
  {A : Type*} [Qa A] [Qd H A]
  {X : Type*} [Qa X] [Qd H' X]
  {Y : Type*} [Qa Y] [Qd H'' Y]
  {r : WithTop ℕ∞}
theorem yNs {p : X → Y} {f : A → X}
    (hp : Qv J K r p) (hf : Jd f)
    (hpf : Qo I K r (p ∘ f)) : Qo I J r f := by
  intro a
  let h := hp (f a)
  have hs := h.localInverse_contMDiffAt.comp a (hpf a)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)] with b hb
  exact (h.localInverse_left_inv hb).symm
theorem yNt
    [SimplyConnectedSpace A] [Jh A]
    {p : X → Y} (hp : IsCoveringMap p)
    (hps : Qv J K r p) {f : A → Y}
    (hf : Qo I K r f) (a : A) (x : X) (hx : p x = f a) :
    ∃ F : A → X, Qo I J r F ∧ F a = x ∧ p ∘ F = f := by
  obtain ⟨F, ⟨hbase, hcomp⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ a x hx
  refine ⟨F, yNs hps F.continuous ?_, hbase, hcomp⟩
  rw [hcomp]
  exact hf
end PoincareMT.M30
end
section
open Set Filter
open scoped ContDiff Topology
universe mfy mfz mfA mfB mfC
namespace PoincareMT.M30
def c3z : Prop :=
  ∀ {𝕜 : Type mfy} {T : Type mfz} {E : Type mfA} {F : Type mfB}
    [Qn 𝕜]
    [Qb T] [Qc 𝕜 T]
    [Qb E] [Qc 𝕜 E]
    [Qb F] [Qc 𝕜 F]
    {α : Type mfC} {l : Filter α}
    {J : Set T} {U : Set E} {K : Set (T × E)}
    {f : α → T × E → F} {g : T × E → F} {n : ℕ∞ω} {r : ℕ},
    Jb
      (fun k => iteratedFDerivWithin 𝕜 r (f k) (J ×ˢ U))
      (iteratedFDerivWithin 𝕜 r g (J ×ˢ U)) l K →
    UniqueDiffOn 𝕜 J → IsOpen U → K ⊆ J ×ˢ U →
    (∀ᶠ k in l, Qj 𝕜 n (f k) (J ×ˢ U)) →
    Qj 𝕜 n g (J ×ˢ U) → r ≤ n →
    Jb
      (fun k p => iteratedFDeriv 𝕜 r (fun y => f k (p.1, y)) p.2)
      (fun p => iteratedFDeriv 𝕜 r (fun y => g (p.1, y)) p.2) l K
end PoincareMT.M30
end
section
open Set
open scoped ENNReal
namespace PoincareMT.M30
theorem yOa
    (P : ℝ≥0∞ → Prop) {T0 : ℝ≥0∞}
    (aqD : ∃ T, 0 < T ∧ T ≤ T0 ∧ P T)
    (hclosed : ∀ T, 0 < T → T ≤ T0 →
      (∀ t < T, ∃ U, t < U ∧ U ≤ T ∧ P U) → P T)
    (bLA : ∀ T, 0 < T → T < T0 → P T →
      ∃ U, T < U ∧ U ≤ T0 ∧ P U) : P T0 := by
  let A : Set ℝ≥0∞ := {T | 0 < T ∧ T ≤ T0 ∧ P T}
  let aJH := sSup A
  obtain ⟨yOb, p8v, yOc, yOd⟩ := aqD
  have yOe : yOb ∈ A := ⟨p8v, yOc, yOd⟩
  have mgm : 0 < aJH := p8v.trans_le (le_sSup yOe)
  have p8w : aJH ≤ T0 := sSup_le fun _ h => h.2.1
  have dej : P aJH := by
    apply hclosed aJH mgm p8w
    intro t ht
    obtain ⟨U, hUA, htU⟩ := lt_sSup_iff.mp ht
    exact ⟨U, htU, le_sSup hUA, hUA.2.2⟩
  have j0W : aJH = T0 := by
    by_contra hne
    obtain ⟨U, p8x, gLD, hPU⟩ :=
      bLA aJH mgm (lt_of_le_of_ne p8w hne) dej
    have hUA : U ∈ A := ⟨mgm.trans p8x, gLD, hPU⟩
    exact (not_lt_of_ge (le_sSup hUA)) p8x
  exact j0W ▸ dej
end PoincareMT.M30
end
section
noncomputable section
open Set
namespace PoincareMT.gC4
variable {C M : Type*}
private theorem wbD (d : Equiv.Perm (C × ℝ)) (l : ℝ)
    (hd : ∀ z, (d z).2 = z.2 + l) (k : ℤ) (z : C × ℝ) :
    ((d ^ k) z).2 = z.2 + k * l := by
  have hi (z : C × ℝ) : (d⁻¹ z).2 = z.2 - l := by
    have h := hd (d⁻¹ z)
    simpa using (eq_sub_iff_add_eq.mpr h.symm)
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ n hn =>
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hn, hd]
      push_cast
      ring
  | pred n hn =>
      rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hn, hi]
      push_cast
      ring
private theorem wbE (d : Equiv.Perm (C × ℝ)) (p : C × ℝ → M)
    (hp : ∀ z, p (d z) = p z) (k : ℤ) (z : C × ℝ) :
    p ((d ^ k) z) = p z := by
  have hi (z : C × ℝ) : p (d⁻¹ z) = p z := by
    simpa using (hp (d⁻¹ z)).symm
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ n hn => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hn, hp]
  | pred n hn => rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hn, hi]
theorem pcR
    (p : C × ℝ → M) (hsurj : Function.Surjective p)
    (d : Equiv.Perm (C × ℝ)) (l : ℝ) (hl : 0 < l)
    (hd : ∀ z, (d z).2 = z.2 + l) (hp : ∀ z, p (d z) = p z) :
    p '' (univ ×ˢ Icc 0 l) = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨z, rfl⟩ := hsurj y
  let k : ℤ := -⌊z.2 / l⌋
  refine ⟨(d ^ k) z, ⟨mem_univ _, ?_⟩, wbE d p hp k z⟩
  rw [wbD d l hd k z]
  have hfloor := Int.floor_le (z.2 / l)
  have cOq := Int.lt_floor_add_one (z.2 / l)
  have h1 := (le_div_iff₀ hl).mp hfloor
  have h2 := (div_lt_iff₀ hl).mp cOq
  dsimp only [k]
  push_cast
  constructor <;> nlinarith
theorem wbz
    (p : C × ℝ → M) (hsurj : Function.Surjective p)
    (d : Equiv.Perm (C × ℝ)) (l : ℝ) (hl : l ≠ 0)
    (hd : ∀ z, (d z).2 = z.2 + l) (hp : ∀ z, p (d z) = p z) :
    p '' (univ ×ˢ Icc 0 |l|) = univ := by
  rcases lt_or_gt_of_ne hl with hneg | hpos
  · rw [abs_of_neg hneg]
    apply pcR p hsurj d⁻¹ (-l) (neg_pos.mpr hneg)
    · intro z
      have h := hd (d⁻¹ z)
      simpa using (eq_add_neg_iff_add_eq.mpr h.symm)
    · intro z
      simpa using (hp (d⁻¹ z)).symm
  · rw [abs_of_pos hpos]
    exact pcR p hsurj d l hpos hd hp
end PoincareMT.gC4
end
end
section
open Set Metric
namespace PoincareMT.dph
variable {X : Type*} [PseudoMetricSpace X] [Jp X]
theorem weW
    {Y U : Set X} (hY : Qq Y) (hU : IsOpen U)
    {rho : X → ℝ} (jD : Qh rho Y)
    (hball : ∀ y ∈ Y, closedBall y (rho y) ⊆ U) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ y ∈ Y, closedBall y (rho y + delta) ⊆ U := by
  rcases (Uᶜ).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hy x hx
    by_contra hxU
    have : x ∈ Uᶜ := hxU
    simp only [hempty, mem_empty_iff_false] at this
  have o8 : ∀ y ∈ Y, 0 < infDist y Uᶜ - rho y := by
    intro y hy
    obtain ⟨x, hx, hdist⟩ := hU.isClosed_compl.exists_infDist_eq_dist hne y
    have hlt : rho y < dist y x := by
      by_contra hle
      exact hx (hball y hy (by simpa only [mem_closedBall, dist_comm] using le_of_not_gt hle))
    rw [hdist]
    exact sub_pos.mpr hlt
  obtain ⟨delta, hdelta, hbound⟩ := hY.exists_forall_le'
    ((continuous_infDist_pt Uᶜ).continuousOn.sub jD) o8
  refine ⟨delta / 2, by positivity, ?_⟩
  intro y hy x hx
  by_contra hxU
  have hdist : dist y x ≤ rho y + delta / 2 := by
    simpa only [mem_closedBall, dist_comm] using hx
  have iJ : infDist y Uᶜ ≤ dist y x := infDist_le_dist_of_mem hxU
  have aby : delta ≤ infDist y Uᶜ - rho y := hbound y hy
  linarith
theorem weE
    {Y U : Set X} (hY : Qq Y) (hU : IsOpen U)
    {rho : X → ℝ} (jD : Qh rho Y)
    (hball : ∀ y ∈ Y, closedBall y (rho y) ⊆ U) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ y ∈ Y, closedBall y ((1 + delta) * rho y) ⊆ U := by
  obtain ⟨eta, jh, adr⟩ := weW hY hU jD hball
  obtain ⟨R, hR⟩ := hY.bddAbove_image jD
  let B := max R 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨eta / B, div_pos jh hB, ?_⟩
  intro y hy
  apply Set.Subset.trans (closedBall_subset_closedBall ?_) (adr y hy)
  have hrB : rho y ≤ B := (hR (mem_image_of_mem rho hy)).trans (le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_left hrB (div_pos jh hB).le
  have heq : (eta / B) * B = eta := div_mul_cancel₀ eta hB.ne'
  rw [heq] at hmul
  nlinarith
end PoincareMT.dph
end
section
noncomputable section
open Set Function
open scoped ContDiff
namespace PoincareMT
theorem jBP :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ σ : ℝ, |σ| = 1 →
      ∃ φ : ℝ → ℝ, Jo ℝ ∞ φ ∧
        support φ ⊆ Icc (-(3 / 4) * ε⁻¹) ((3 / 4) * ε⁻¹) ∧
        φ 0 = 0 ∧ φ (σ / (2 * ε)) = 1 ∧
        ∀ s, |deriv φ s| ≤ C * ε := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have bMa : Jo ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have hf : Jd (fun s : ℝ => ‖deriv (f : ℝ → ℝ) s‖) :=
    (bMa.continuous_deriv (by simp)).norm
  obtain ⟨B, hB⟩ := hf.bddAbove_range_of_hasCompactSupport f.hasCompactSupport.deriv.norm
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro ε hε σ hσ
  let φ : ℝ → ℝ := fun s => f (ε * s - σ / 2)
  have d2R : |σ / 2| = 1 / 2 := by rw [abs_div, hσ]; norm_num
  have wi7 : support φ ⊆ Icc (-(3 / 4) * ε⁻¹) ((3 / 4) * ε⁻¹) := by
    intro s hs
    have hsf : ε * s - σ / 2 ∈ support (f : ℝ → ℝ) := hs
    rw [f.support_eq] at hsf
    have cQ : |ε * s - σ / 2| < 1 / 4 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hsf
    have habs : |ε * s| ≤ 3 / 4 := by
      have h := abs_add_le (ε * s - σ / 2) (σ / 2)
      rw [sub_add_cancel, d2R] at h
      linarith
    rw [abs_mul, abs_of_pos hε] at habs
    have hsa : |s| ≤ (3 / 4) * ε⁻¹ := by
      apply (le_div_iff₀ hε).mpr
      simpa only [mul_comm] using habs
    exact ⟨by linarith [neg_abs_le s], (le_abs_self s).trans hsa⟩
  refine ⟨φ, f.contDiff.comp (by fun_prop), wi7, ?_, ?_, ?_⟩
  · apply f.zero_of_le_dist
    change (1 / 4 : ℝ) ≤ dist (ε * 0 - σ / 2) 0
    rw [Real.dist_eq, mul_zero, zero_sub, sub_zero, abs_neg, d2R]
    norm_num
  · have heq : ε * (σ / (2 * ε)) - σ / 2 = 0 := by
      field_simp
      ring
    change f (ε * (σ / (2 * ε)) - σ / 2) = 1
    rw [heq]
    exact f.one_of_mem_closedBall (by norm_num [f])
  · intro s
    have hd : deriv φ s = deriv (f : ℝ → ℝ) (ε * s - σ / 2) * ε := by
      simpa only [φ, Function.comp_def, mul_one, id_eq] using
        ((bMa.differentiable (by simp) _).hasDerivAt.comp s
          (((hasDerivAt_id s).const_mul ε).sub_const (σ / 2))).deriv
    rw [hd, abs_mul, abs_of_pos hε]
    apply mul_le_mul_of_nonneg_right _ hε.le
    exact (show |deriv (f : ℝ → ℝ) (ε * s - σ / 2)| ≤ B from
      hB (mem_range_self _)).trans (le_max_left _ _)
def a7X : ℝ := jBP.choose
theorem dnA : 0 < a7X :=
  jBP.choose_spec.1
def buV : ℝ := min (1 / 4) (1 / (8 * Real.pi * a7X))
theorem jJ8 : 0 < buV := by
  have h := dnA
  unfold buV
  positivity
theorem whQ : buV < 1 / 2 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)
end PoincareMT
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace PoincareMT
def bd1 (L s : ℝ) : ℝ :=
  Real.smoothTransition ((s + L) / (2 * L))
theorem c19 (L : ℝ) :
    Jo ℝ ∞ (bd1 L) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)
theorem jLs {L s : ℝ} (hL : 0 < L) (hs : s ≤ -L) :
    bd1 L s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
theorem jLt {L s : ℝ} (hL : 0 < L) (hs : L ≤ s) :
    bd1 L s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (one_le_div (by positivity)).mpr (by linarith)
theorem jLr (L s : ℝ) :
    bd1 L s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem wje {L : ℝ} (hL : 0 < L) :
    Monotone (bd1 L) := by
  intro s t hst
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
theorem ioq {L : ℝ} (hL : 0 < L) (s : ℝ) :
    0 ≤ deriv (bd1 L) s :=
  (wje hL).deriv_nonneg
theorem wjf {L : ℝ} (hL : 0 < L) :
    (∫ s in -L..L, deriv (bd1 L) s) = 1 := by
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun s _ => (c19 L).differentiable (by simp) s)
    (((c19 L).continuous_deriv (by simp)).intervalIntegrable _ _),
    jLt hL le_rfl, jLs hL le_rfl]
  norm_num
theorem wi9
    {L κ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ) :
    ∫⁻ s in Ioo (-L) L,
      ENNReal.ofReal (κ * deriv (bd1 L) s) =
      ENNReal.ofReal κ := by
  let f : ℝ → ℝ := fun s => κ * deriv (bd1 L) s
  have hf_cont : Jd f := by
    exact continuous_const.mul
      ((c19 L).continuous_deriv (by simp))
  have wjg : IntegrableOn f (Icc (-L) L) := hf_cont.integrableOn_Icc
  have wjh : IntegrableOn f (Ioo (-L) L) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mp wjg
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Ioo (-L) L)] f := by
    filter_upwards [] with s
    exact mul_nonneg hκ (ioq hL s)
  have hreal : (∫ s in Ioo (-L) L, f s) = κ := by
    calc
      (∫ s in Ioo (-L) L, f s) = ∫ s in Icc (-L) L, f s :=
        integral_Icc_eq_integral_Ioo.symm
      _ = ∫ s in Ioc (-L) L, f s := integral_Icc_eq_integral_Ioc
      _ = ∫ s in -L..L, f s :=
        (intervalIntegral.integral_of_le (by linarith)).symm
      _ = κ := by
        change (∫ s in -L..L, κ * deriv (bd1 L) s) = κ
        rw [intervalIntegral.integral_const_mul,
          wjf hL]
        simp
  have eaw := ofReal_integral_eq_lintegral_ofReal wjh hf_nonneg
  calc
    (∫⁻ s in Ioo (-L) L, ENNReal.ofReal (κ * deriv (bd1 L) s)) =
        ∫⁻ s in Ioo (-L) L, ENNReal.ofReal (f s) := by rfl
    _ = ENNReal.ofReal (∫ s in Ioo (-L) L, f s) := eaw.symm
    _ = ENNReal.ofReal κ := by rw [hreal]
end PoincareMT
end
end
section
open Set
namespace PoincareMT.d9
theorem wj5 {L h t : ℝ}
    (hh : 0 ≤ h) (hL : 2 * h ≤ L) (ht : t ∈ Icc 0 L) :
    ∃ a b : ℝ, 0 ≤ a ∧ b ≤ L ∧ b - a = h ∧ t ∈ Icc a b := by
  by_cases hf : t + h ≤ L
  · exact ⟨t, t + h, ht.1, hf, by ring, le_rfl, by linarith⟩
  · exact ⟨t - h, t, by linarith, ht.2, by ring, by linarith, le_rfl⟩
theorem wj6
    {f v : ℝ → ℝ} {a b t A C δ : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (hA : 0 < A) (hδ : 0 ≤ δ)
    (hf : ∀ u ∈ Icc a b, Qs f (v u) u)
    (hv : ∀ u ∈ Icc a b, |v u - v t| ≤ δ * |u - t|)
    (hmin : b - a ≤ A * (|f b - f a| + C)) :
    A⁻¹ - C / (b - a) - δ * (b - a) ≤ |v t| := by
  have abx (u : ℝ) (hu : u ∈ Icc a b) :
      ‖v u‖ ≤ |v t| + δ * (b - a) := by
    have hdist : |u - t| ≤ b - a := by
      apply abs_le.mpr
      constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
    calc
      ‖v u‖ = |v u| := Real.norm_eq_abs _
      _ ≤ |v u - v t| + |v t| := by
        simpa only [sub_add_cancel] using abs_add_le (v u - v t) (v t)
      _ ≤ δ * |u - t| + |v t| := add_le_add (hv u hu) le_rfl
      _ ≤ |v t| + δ * (b - a) := by
        linarith [mul_le_mul_of_nonneg_left hdist hδ]
  have aWY := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hf u hu).hasDerivWithinAt) abx
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  simp only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at aWY
  have hcomp : b - a ≤ A * ((|v t| + δ * (b - a)) * (b - a) + C) :=
    hmin.trans (mul_le_mul_of_nonneg_left (add_le_add aWY le_rfl) hA.le)
  have hquot : (b - a) / A ≤ (|v t| + δ * (b - a)) * (b - a) + C :=
    (div_le_iff₀ hA).mpr (by simpa only [mul_comm A] using hcomp)
  have hh : 0 < b - a := sub_pos.mpr hab
  have hc : C / (b - a) * (b - a) = C := div_mul_cancel₀ C hh.ne'
  have ha : A⁻¹ * (b - a) = (b - a) / A := by ring
  apply (mul_le_mul_iff_left₀ hh).mp
  nlinarith
theorem wj7
    {f v : ℝ → ℝ} {L h A C δ : ℝ}
    (hh : 0 < h) (hL : 2 * h ≤ L) (hA : 0 < A) (hδ : 0 ≤ δ)
    (hf : ∀ u ∈ Icc 0 L, Qs f (v u) u)
    (hv : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, |v s - v t| ≤ δ * |s - t|)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
      a ≤ b → b - a ≤ A * (|f b - f a| + C))
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    A⁻¹ - C / h - δ * h ≤ |v t| := by
  obtain ⟨a, b, ha, hb, hba, ht'⟩ := wj5 hh.le hL ht
  have hab : a < b := by linarith
  have hsub : Icc a b ⊆ Icc 0 L := Icc_subset_Icc ha hb
  have ham : a ∈ Icc 0 L := hsub (left_mem_Icc.mpr hab.le)
  have hbm : b ∈ Icc 0 L := hsub (right_mem_Icc.mpr hab.le)
  simpa only [hba] using wj6 hab ht' hA hδ
    (fun u hu => hf u (hsub hu)) (fun u hu => hv u (hsub hu) t ht)
    (hmin a ham b hbm hab.le)
theorem wj8
    {f v : ℝ → ℝ} {L k : ℝ} (hL : 0 < L) (hk : 0 < k)
    (hf : ∀ u ∈ Icc 0 L, Qs f (v u) u)
    (hv : Qh v (Icc 0 L))
    (habs : ∀ u ∈ Icc 0 L, k ≤ |v u|)
    (aAg : f 0 < f L) : ∀ t ∈ Icc 0 L, 0 < v t := by
  have hcont : Qh f (Icc 0 L) :=
    fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have hdiff : Jc ℝ f (Ioo 0 L) :=
    fun u hu => (hf u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, heq⟩ := exists_deriv_eq_slope f hL hcont hdiff
  have hc' := Ioo_subset_Icc_self hc
  rw [(hf c hc').deriv] at heq
  have hvc : 0 < v c := by
    rw [heq]
    exact div_pos (sub_pos.mpr aAg) (sub_pos.mpr hL)
  intro t ht
  by_contra h
  have hvt : v t ≤ 0 := le_of_not_gt h
  obtain ⟨u, hu, hzero⟩ := isPreconnected_Icc.intermediate_value ht hc' hv
    (show (0 : ℝ) ∈ Icc (v t) (v c) from ⟨hvt, hvc.le⟩)
  have hh := habs u hu
  rw [hzero, abs_zero] at hh
  linarith
theorem wj9
    {f v acc : ℝ → ℝ} {L h A C δ : ℝ}
    (hh : 0 < h) (hL : 2 * h ≤ L) (hA : 0 < A) (hδ : 0 ≤ δ)
    (hf : ∀ u ∈ Icc 0 L, Qs f (v u) u)
    (hv : ∀ u ∈ Icc 0 L, Qs v (acc u) u)
    (hacc : ∀ u ∈ Icc 0 L, |acc u| ≤ δ)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
      a ≤ b → b - a ≤ A * (|f b - f a| + C))
    (aAg : f 0 < f L) (hpos : 0 < A⁻¹ - C / h - δ * h) :
    ∀ t ∈ Icc 0 L, A⁻¹ - C / h - δ * h ≤ v t := by
  have zO (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 L) :
      |v s - v t| ≤ δ * |s - t| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (0 : ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hv u hu).hasDerivWithinAt)
        (fun u hu => by simpa only [Real.norm_eq_abs] using hacc u hu) ht hs
  have habs (t : ℝ) (ht : t ∈ Icc 0 L) :=
    wj7 hh hL hA hδ hf zO hmin ht
  have hsign := wj8 (by linarith : 0 < L) hpos hf
    (fun u hu => (hv u hu).continuousAt.continuousWithinAt) habs aAg
  intro t ht
  simpa only [abs_of_pos (hsign t ht)] using habs t ht
theorem wka
    {f v acc : ℝ → ℝ} {L r ε h C δ : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (aHu : ε < 1 / 2)
    (hh : 0 < h) (hL : 2 * h ≤ L)
    (hf : ∀ u ∈ Icc 0 L, Qs f (v u) u)
    (hv : ∀ u ∈ Icc 0 L, Qs v (acc u) u)
    (hacc : ∀ u ∈ Icc 0 L, |acc u| ≤ δ)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
      a ≤ b → b - a ≤ r * Real.sqrt (1 + ε) * (|f b - f a| + C))
    (aAg : f 0 < f L)
    (hpos : 0 < (r * Real.sqrt (1 + ε))⁻¹ - C / h - δ * h) :
    ∀ t ∈ Icc 0 L,
      (r * Real.sqrt (1 + ε))⁻¹ - C / h - δ * h ≤ v t := by
  have hA : 0 < r * Real.sqrt (1 + ε) := by
    exact mul_pos hr (Real.sqrt_pos.mpr (by linarith))
  have hL0 : 0 ≤ L := by linarith
  have hδ : 0 ≤ δ := (abs_nonneg (acc 0)).trans (hacc 0 ⟨le_rfl, hL0⟩)
  exact wj9 hh hL hA hδ hf hv hacc hmin aAg hpos
theorem wkb
    {f v acc : ℝ → ℝ} {L r ε C δ : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (aHu : ε < 1 / 2)
    (hL : r / (100 * ε) < L)
    (hf : ∀ u ∈ Icc 0 L, Qs f (v u) u)
    (hv : ∀ u ∈ Icc 0 L, Qs v (acc u) u)
    (hacc : ∀ u ∈ Icc 0 L, |acc u| ≤ δ)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
      a ≤ b → b - a ≤ r * Real.sqrt (1 + ε) * (|f b - f a| + C))
    (aAg : f 0 < f L)
    (hpos : 0 < (r * Real.sqrt (1 + ε))⁻¹ -
      C / (r / (200 * Real.sqrt ε)) - δ * (r / (200 * Real.sqrt ε))) :
    ∀ t ∈ Icc 0 L,
      (r * Real.sqrt (1 + ε))⁻¹ -
        C / (r / (200 * Real.sqrt ε)) - δ * (r / (200 * Real.sqrt ε)) ≤ v t := by
  have gk3 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have yT : ε ≤ Real.sqrt ε := by
    apply (Real.le_sqrt hε.le (by positivity)).mpr
    nlinarith [hε.le, aHu]
  have ko : 2 * (r / (200 * Real.sqrt ε)) ≤ L := by
    have wkc : 0 < 100 * Real.sqrt ε := by positivity
    have wkd : 0 < 100 * ε := by positivity
    have acM : r / (100 * Real.sqrt ε) ≤ r / (100 * ε) := by
      apply (div_le_div_iff₀ wkc wkd).mpr
      nlinarith
    calc
      2 * (r / (200 * Real.sqrt ε)) = r / (100 * Real.sqrt ε) := by ring
      _ ≤ r / (100 * ε) := acM
      _ ≤ L := hL.le
  exact wka hr hε aHu
    (by positivity) ko hf hv hacc hmin aAg hpos
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ENNReal
namespace Poincare
theorem jK7
    {f : ℕ → ℝ≥0∞} {V : ℝ → ℝ≥0∞} {r : ℝ} (n : ℕ)
    (hV : ContinuousAt V r)
    (j4 : ∀ C : ℝ, 1 < C → ∀ᶠ k in atTop,
      f k ≤ ENNReal.ofReal C ^ n * V (C * r))
    (jG : ∀ C : ℝ, 1 < C → ∀ᶠ k in atTop,
      V (r / C) ≤ ENNReal.ofReal C ^ n * f k) :
    Tendsto f atTop (𝓝 (V r)) := by
  have aoK : Tendsto (fun C : ℝ => ENNReal.ofReal C ^ n) (𝓝 1) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one, one_pow] using
      ((ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal).tendsto 1
  have hmul : Tendsto (fun C : ℝ => C * r) (𝓝 1) (𝓝 r) := by
    have h : ContinuousAt (fun C : ℝ => C * r) 1 := by fun_prop
    simpa only [one_mul] using h.tendsto
  have hdiv : Tendsto (fun C : ℝ => r / C) (𝓝 1) (𝓝 r) := by
    have h : ContinuousAt (fun C : ℝ => r / C) 1 := by fun_prop (disch := norm_num)
    simpa only [div_one] using h.tendsto
  have hU : Tendsto (fun C : ℝ => ENNReal.ofReal C ^ n * V (C * r))
      (𝓝 1) (𝓝 (V r)) := by
    simpa using ENNReal.Tendsto.mul aoK (Or.inl one_ne_zero)
      (hV.tendsto.comp hmul) (Or.inr ENNReal.one_ne_top)
  have hL : Tendsto (fun C : ℝ => V (r / C) / ENNReal.ofReal C ^ n)
      (𝓝 1) (𝓝 (V r)) := by
    simpa using ENNReal.Tendsto.div (hV.tendsto.comp hdiv) (Or.inr one_ne_zero)
      aoK (Or.inl ENNReal.one_ne_top)
  have qkM : ∀ᶠ C : ℝ in 𝓝[>] 1, 1 < C := self_mem_nhdsWithin
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨C, hC, haC⟩ := (qkM.and
      ((hL.eventually_const_lt ha).filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [jG C hC] with k hk
    apply haC.trans_le
    exact (ENNReal.div_le_iff'
      (pow_ne_zero n (ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans hC)))
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mpr hk
  · intro b hb
    obtain ⟨C, hC, hCb⟩ := (qkM.and
      ((hU.eventually_lt_const hb).filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [j4 C hC] with k hk
    exact hk.trans_lt hCb
end Poincare
end
section
set_option backward.isDefEq.respectTransparency false
open Set
namespace PoincareMT.aaI
theorem fgB
    {E : Type*} [Qb E] [Qc ℝ E]
    {f : ℝ → E} {J : Set ℝ} (hJ : Convex ℝ J) (h0 : (0 : ℝ) ∈ J)
    (hf : ∀ t ∈ J, DifferentiableAt ℝ f t)
    {C K D : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (oC : ‖f 0‖ ≤ D)
    (hbound : ∀ t ∈ J, ‖deriv f t‖ ≤ C + K * ‖f t‖)
    {t : ℝ} (ht : t ∈ J) :
    ‖f t‖ ≤ max D 1 * Real.exp ((C + K) * |t|) := by
  let q : ℝ → E × ℝ := fun s => (f (s * t), 1)
  let q' : ℝ → E × ℝ := fun s => (t • deriv f (s * t), 0)
  have acW {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * t ∈ J := by
    simpa only [smul_eq_mul, mul_zero, zero_add] using
      hJ h0 ht (sub_nonneg.mpr hs.2) hs.1 (by ring : (1 - s) + s = 1)
  have hq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Qs q (q' s) s := by
    have w8 := (hasDerivAt_id s).mul_const t
    have hcomp := ((hf _ (acW hs)).hasDerivAt.scomp s w8).prodMk
      (hasDerivAt_const s (1 : ℝ))
    simpa only [q, q', one_mul, Function.comp_def, id_eq] using hcomp
  have bj8 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖q' s‖ ≤ ((C + K) * |t|) * ‖q s‖ + 0 := by
    have cRi : C ≤ C * max ‖f (s * t)‖ 1 := by
      simpa using mul_le_mul_of_nonneg_left (le_max_right ‖f (s * t)‖ 1) hC
    have aj7 : K * ‖f (s * t)‖ ≤ K * max ‖f (s * t)‖ 1 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hK
    have hderiv : ‖deriv f (s * t)‖ ≤ (C + K) * max ‖f (s * t)‖ 1 := by
      nlinarith only [hbound _ (acW hs), cRi, aj7]
    simpa only [q', q, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
      max_eq_left (mul_nonneg (abs_nonneg t) (norm_nonneg _)),
      norm_one, add_zero, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hderiv (abs_nonneg t)
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hq hs).continuousAt.continuousWithinAt)
    (fun s hs => (hq (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (show ‖q 0‖ ≤ max D 1 by simpa [q, Prod.norm_def] using max_le_max oC (le_refl (1 : ℝ)))
    (fun s hs => bj8 (Ico_subset_Icc_self hs)) 1 (by constructor <;> norm_num)
  rw [gronwallBound_ε0] at hgr
  have hnorm : ‖f t‖ ≤ ‖q 1‖ := by
    simpa only [q, one_mul] using norm_fst_le (q 1)
  exact hnorm.trans (by simpa using hgr)
end PoincareMT.aaI
end
section
namespace PoincareMT.aaH
theorem uWD
    {c b d L G Θ τ W η : ℝ}
    (hc : 0 < c) (hb : 0 ≤ b) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hG : 0 ≤ G) (hΘ : 0 ≤ Θ) (hτ : 0 < τ) (hτΘ : τ ≤ Θ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hW : 0 ≤ W)
    (hineq : c * (W - η * b) ^ 2 ≤ d * η ^ 2 + τ * (L + 2 * G) * W) :
    W ≤ max (2 * b) (max 1 (4 * (d + Θ * (L + 2 * G)) / c)) := by
  by_contra hnot
  have hmax : max (2 * b) (max 1 (4 * (d + Θ * (L + 2 * G)) / c)) < W :=
    lt_of_not_ge hnot
  have hW1 : 1 < W := lt_of_le_of_lt
    ((le_max_left (1 : ℝ) _).trans (le_max_right _ _)) hmax
  have bx1 : 0 < W := lt_trans (by positivity) hW1
  have h2b : 2 * b < W := lt_of_le_of_lt (le_max_left _ _) hmax
  have hηb : η * b ≤ b := by
    have := mul_le_mul_of_nonneg_right hη1 hb
    simpa using this
  have kF : W / 2 < W - η * b := by
    nlinarith
  have hsq : W ^ 2 / 4 < (W - η * b) ^ 2 := by
    nlinarith [sq_nonneg (W / 2), sq_nonneg (W - η * b)]
  have hA : 0 ≤ L + 2 * G := by linarith
  have boi : η ^ 2 ≤ 1 := by nlinarith
  have hta : τ * (L + 2 * G) ≤ Θ * (L + 2 * G) :=
    mul_le_mul_of_nonneg_right hτΘ hA
  have fO : d * η ^ 2 ≤ d := by
    have h := mul_le_mul_of_nonneg_left boi hd
    simpa using h
  have kJ : τ * (L + 2 * G) * W ≤
      Θ * (L + 2 * G) * W :=
    mul_le_mul_of_nonneg_right hta bx1.le
  have liJ : d * η ^ 2 + τ * (L + 2 * G) * W ≤
      (d + Θ * (L + 2 * G)) * W := by
    calc
      d * η ^ 2 + τ * (L + 2 * G) * W ≤
          d + Θ * (L + 2 * G) * W := add_le_add fO kJ
      _ ≤ (d + Θ * (L + 2 * G)) * W := by
        nlinarith
  have hleft : c * W ^ 2 / 4 < c * (W - η * b) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hsq hc
    nlinarith
  have hX : 4 * (d + Θ * (L + 2 * G)) / c < W :=
    have uWE : 4 * (d + Θ * (L + 2 * G)) / c ≤
        max (2 * b) (max 1 (4 * (d + Θ * (L + 2 * G)) / c)) :=
      (le_max_right (1 : ℝ) _).trans (le_max_right (2 * b) _)
    lt_of_le_of_lt uWE hmax
  have afR : c * W ^ 2 / 4 <
      (d + Θ * (L + 2 * G)) * W :=
    lt_of_lt_of_le hleft (hineq.trans liJ)
  have hcW : 4 * (d + Θ * (L + 2 * G)) < c * W :=
    by simpa [mul_comm] using (div_lt_iff₀ hc).mp hX
  have hmul := mul_lt_mul_of_pos_right hcW bx1
  have hcontra : (d + Θ * (L + 2 * G)) * W < c * W ^ 2 / 4 := by
    nlinarith [hmul]
  exact (lt_asymm afR hcontra)
end PoincareMT.aaH
end
section
open Filter Topology
open scoped BigOperators ContDiff
namespace PoincareMT.aaH
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ
set_option backward.isDefEq.respectTransparency false in
theorem uVR
    (f : E → ℝ)
    (c b : ℕ → ℝ)
    (A : ℕ → E →L[ℝ] ℝ)
    (H : ℕ → E →L[ℝ] E →L[ℝ] ℝ)
    (ρ C M Λ : ℝ)
    (hρ : 0 < ρ)
    (hC : 0 ≤ C)
    (hc : Tendsto c atTop (𝓝 (f 0)))
    (hb : Tendsto b atTop (𝓝 Λ))
    (hA : ∀ j, ‖A j‖ ≤ 1)
    (hH : ∀ j, ‖H j‖ ≤ M)
    (fMx : ∀ j v w, H j v w = H j w v)
    (htrace : ∀ j, ∑ i, H j (e i) (e i) ≤ b j)
    (arJ : ∀ j x, ‖x‖ < ρ →
      f x ≤ c j + A j x + (1 / 2 : ℝ) * H j x x + C * ‖x‖ ^ 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (P : E → ℝ) (r : ℝ),
      0 < r ∧ r ≤ ρ ∧
      Jo ℝ ∞ P ∧
      P 0 = f 0 ∧
      (∀ x, ‖x‖ < r → f x ≤ P x) ∧
      ‖fderiv ℝ P 0‖ ≤ 1 ∧
      (∑ i, fderiv ℝ (fderiv ℝ P) 0 (e i) (e i)) ≤ Λ + ε := by
  classical
  letI : FiniteDimensional ℝ (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.finiteDimensional
  letI : FiniteDimensional ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.finiteDimensional
  letI : Jp (E →L[ℝ] ℝ) :=
    FiniteDimensional.proper ℝ (E →L[ℝ] ℝ)
  letI : Jp (E →L[ℝ] E →L[ℝ] ℝ) :=
    FiniteDimensional.proper ℝ (E →L[ℝ] E →L[ℝ] ℝ)
  have hcompact : Qq
      (Metric.closedBall (0 : E →L[ℝ] ℝ) 1 ×ˢ
        Metric.closedBall (0 : E →L[ℝ] E →L[ℝ] ℝ) M) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hmem (j : ℕ) : (A j, H j) ∈
      Metric.closedBall (0 : E →L[ℝ] ℝ) 1 ×ˢ
        Metric.closedBall (0 : E →L[ℝ] E →L[ℝ] ℝ) M := by
    constructor
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hA j
    · simpa +instances only [Metric.mem_closedBall] using!
        (dist_zero_right (H j)).le.trans (hH j)
  obtain ⟨⟨a, B⟩, hab, σ, hσ, hlim⟩ := hcompact.tendsto_subseq hmem
  have ha : ‖a‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hab.1
  have a0q : Tendsto (fun j => A (σ j)) atTop (𝓝 a) :=
    (continuous_fst.tendsto (a, B)).comp hlim
  have a7x : Tendsto (fun j => H (σ j)) atTop (𝓝 B) :=
    (continuous_snd.tendsto (a, B)).comp hlim
  have uVS (x : E) : Tendsto (fun j => A (σ j) x) atTop (𝓝 (a x)) := by
    have hcont : Jd (fun l : E →L[ℝ] ℝ => l x) :=
      continuous_id.clm_apply continuous_const
    exact (hcont.tendsto a).comp a0q
  have gwz (v w : E) :
      Tendsto (fun j => H (σ j) v w) atTop (𝓝 (B v w)) := by
    have hcont : Jd (fun Q : E →L[ℝ] E →L[ℝ] ℝ => Q v w) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    exact (hcont.tendsto B).comp a7x
  have ibP (v w : E) : B v w = B w v := by
    apply le_antisymm
    · exact le_of_tendsto_of_tendsto' (gwz v w) (gwz w v)
        (fun j => (fMx (σ j) v w).le)
    · exact le_of_tendsto_of_tendsto' (gwz w v) (gwz v w)
        (fun j => (fMx (σ j) w v).le)
  have liw : (∑ i, B (e i) (e i)) ≤ Λ := by
    have ht : Tendsto (fun j => ∑ i, H (σ j) (e i) (e i))
        atTop (𝓝 (∑ i, B (e i) (e i))) :=
      tendsto_finsetSum Finset.univ (fun i _ => gwz (e i) (e i))
    exact le_of_tendsto_of_tendsto' ht (hb.comp hσ.tendsto_atTop)
      (fun j => htrace (σ j))
  have uVT (x : E) (hx : ‖x‖ < ρ) :
      f x ≤ f 0 + a x + (1 / 2 : ℝ) * B x x + C * ‖x‖ ^ 3 := by
    have ht : Tendsto
        (fun j => c (σ j) + A (σ j) x +
          (1 / 2 : ℝ) * H (σ j) x x + C * ‖x‖ ^ 3)
        atTop (𝓝 (f 0 + a x + (1 / 2 : ℝ) * B x x + C * ‖x‖ ^ 3)) :=
      (((hc.comp hσ.tendsto_atTop).add (uVS x)).add
        (tendsto_const_nhds.mul (gwz x x))).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht
      (fun j => arJ (σ j) x hx)
  let μ : ℝ := ε / (2 * ((n : ℝ) + 1))
  have hμ : 0 < μ := by
    dsimp [μ]
    positivity
  have hC1 : 0 < C + 1 := by linarith
  let r : ℝ := min (ρ / 2) (μ / (C + 1))
  have hr : 0 < r := lt_min (by positivity) (div_pos hμ hC1)
  have hrρ : r ≤ ρ := (min_le_left _ _).trans (by linarith)
  let J : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ (innerₗ E) 1 (fun v w => by
      simpa only [innerₗ_apply_apply, one_mul] using norm_inner_le_norm v w)
  have hJ (v w : E) : J v w = inner ℝ v w := rfl
  let Q : E →L[ℝ] E →L[ℝ] ℝ :=
    B + (2 * μ) • J
  have lir (v w : E) : Q v w = Q w v := by
    simp only [Q, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hJ]
    rw [ibP v w, real_inner_comm v w]
  let P : E → ℝ := fun x => f 0 + a x + (1 / 2 : ℝ) * Q x x
  have dBc : Jo ℝ ∞ P := by
    exact (contDiff_const.add a.contDiff).add
      (contDiff_const.mul (Q.contDiff.clm_apply contDiff_id))
  have liv (x : E) (hx : ‖x‖ < r) : f x ≤ P x := by
    have hxρ : ‖x‖ < ρ := hx.trans_le hrρ
    have hxn : ‖x‖ ≤ μ / (C + 1) := hx.le.trans (min_le_right _ _)
    have hxn' : ‖x‖ * (C + 1) ≤ μ := (le_div_iff₀ hC1).mp hxn
    have uVU : C * ‖x‖ ≤ μ := by nlinarith only [hxn', norm_nonneg x]
    have c7S : C * ‖x‖ ^ 3 ≤ μ * ‖x‖ ^ 2 := by
      calc
        C * ‖x‖ ^ 3 = (C * ‖x‖) * ‖x‖ ^ 2 := by ring
        _ ≤ μ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right uVU (sq_nonneg _)
    calc
      f x ≤ f 0 + a x + (1 / 2 : ℝ) * B x x + C * ‖x‖ ^ 3 :=
        uVT x hxρ
      _ ≤ f 0 + a x + (1 / 2 : ℝ) * B x x + μ * ‖x‖ ^ 2 :=
        add_le_add_right c7S _
      _ = P x := by
        simp only [P, Q, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, hJ, real_inner_self_eq_norm_sq]
        ring
  have hdiag (x : E) :
      Qu (fun y : E => (1 / 2 : ℝ) * Q y y) (Q x) x := by
    have hd := (Q.hasFDerivAt_of_bilinear
      (hasFDerivAt_id x) (hasFDerivAt_id x)).const_smul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) •
        (Q.precompR E x (ContinuousLinearMap.id ℝ E) +
          Q.precompL E (ContinuousLinearMap.id ℝ E) x) = Q x := by
      ext v
      change (1 / 2 : ℝ) * (Q x v + Q v x) = Q x v
      rw [lir v x]
      ring
    simp only [id_eq] at hd
    rw [heq] at hd
    simpa +instances only [Pi.smul_apply, smul_eq_mul] using! hd
  have cQ9 (x : E) : Qu P (a + Q x) x := by
    simpa +instances only [P, Pi.add_apply, zero_add] using!
      ((hasFDerivAt_const (f 0) x).add a.hasFDerivAt).add (hdiag x)
  have hPf : fderiv ℝ P = fun x => a + Q x :=
    funext fun x => (cQ9 x).fderiv
  have uVV : fderiv ℝ P 0 = a := by
    rw [hPf]
    simp
  have ibQ : fderiv ℝ (fderiv ℝ P) 0 = Q := by
    rw [hPf]
    exact (Q.hasFDerivAt.const_add a).fderiv
  have lix : (∑ i, Q (e i) (e i)) =
      (∑ i, B (e i) (e i)) + (2 * μ) * (n : ℝ) := by
    simp only [Q, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hJ, OrthonormalBasis.inner_eq_one, mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have liy : μ * (2 * ((n : ℝ) + 1)) = ε := by
    dsimp [μ]
    exact div_mul_cancel₀ ε (by positivity)
  have uVW : (2 * μ) * (n : ℝ) ≤ ε := by
    nlinarith only [hμ.le, liy]
  refine ⟨P, r, hr, hrρ, dBc, ?_, liv, ?_, ?_⟩
  · simp [P]
  · simpa only [uVV] using ha
  · rw [ibQ, lix]
    exact add_le_add liw uVW
end PoincareMT.aaH
end
section
namespace PoincareMT.aaH
private theorem uWz
    (y c : ℝ) (hc : 0 < c) (hy : 0 ≤ y)
    (hδ : |y - c ^ 2| ≤ c ^ 2 / 2) :
    Real.sqrt y ≤ c + (y - c ^ 2) / (2 * c) -
      (y - c ^ 2) ^ 2 / (8 * c ^ 3) + |y - c ^ 2| ^ 3 / c ^ 5 := by
  let δ : ℝ := y - c ^ 2
  let h : ℝ := Real.sqrt y - c
  have hs : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hs2 : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
  have c0C : δ = h * (Real.sqrt y + c) := by
    dsimp [δ, h]
    nlinarith only [hs2]
  have uWA : δ = h * (2 * c + h) := by
    dsimp [δ, h]
    nlinarith only [hs2]
  have hah : |h| ≤ |δ| / c := by
    apply (le_div_iff₀ hc).mpr
    calc
      |h| * c ≤ |h| * (Real.sqrt y + c) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs) (abs_nonneg h)
      _ = |δ| := by
        rw [c0C, abs_mul, abs_of_nonneg (add_nonneg hs hc.le)]
  have hahc : |h| ≤ c / 2 := by
    have hbound : |δ| / c ≤ c / 2 := by
      apply (div_le_iff₀ hc).mpr
      change |y - c ^ 2| ≤ c / 2 * c
      nlinarith only [hδ]
    exact hah.trans hbound
  have xg : |4 * c + h| ≤ 8 * c := by
    calc
      |4 * c + h| ≤ |4 * c| + |h| := abs_add_le _ _
      _ = 4 * c + |h| := by rw [abs_of_nonneg (by positivity)]
      _ ≤ 8 * c := by linarith
  have hid : h - δ / (2 * c) + δ ^ 2 / (8 * c ^ 3) =
      h ^ 3 * (4 * c + h) / (8 * c ^ 3) := by
    rw [uWA]
    field_simp [ne_of_gt hc] <;> ring
  have awd : h ^ 3 * (4 * c + h) / (8 * c ^ 3) ≤ |δ| ^ 3 / c ^ 5 := by
    calc
      h ^ 3 * (4 * c + h) / (8 * c ^ 3) ≤
          |h ^ 3 * (4 * c + h) / (8 * c ^ 3)| := le_abs_self _
      _ = |h| ^ 3 * |4 * c + h| / (8 * c ^ 3) := by
        rw [abs_div, abs_mul, abs_pow,
          abs_of_pos (show 0 < 8 * c ^ 3 by positivity)]
      _ ≤ |h| ^ 3 * (8 * c) / (8 * c ^ 3) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left xg (by positivity)) (by positivity)
      _ = |h| ^ 3 / c ^ 2 := by
        field_simp [ne_of_gt hc] <;> ring
      _ ≤ (|δ| / c) ^ 3 / c ^ 2 := by
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg h) hah 3) (by positivity)
      _ = |δ| ^ 3 / c ^ 5 := by
        field_simp [ne_of_gt hc] <;> ring
  change Real.sqrt y ≤ c + δ / (2 * c) - δ ^ 2 / (8 * c ^ 3) +
    |δ| ^ 3 / c ^ 5
  have hbound := hid.le.trans awd
  change Real.sqrt y - c - δ / (2 * c) + δ ^ 2 / (8 * c ^ 3) ≤
    |δ| ^ 3 / c ^ 5 at hbound
  linarith only [hbound]
variable {V : Type*} [Qb V] [Qc ℝ V]
theorem uVM
    (d L0 Q0 C0 ρ0 : ℝ) (hd : 0 < d)
    (hL0 : 0 ≤ L0) (hQ0 : 0 ≤ Q0) (hC0 : 0 ≤ C0) (hρ0 : 0 < ρ0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ ρ0 ∧ 0 ≤ C ∧
      ∀ (c : ℝ) (E : V → ℝ) (L : V →L[ℝ] ℝ)
        (Q : V →L[ℝ] V →L[ℝ] ℝ),
        d ≤ c → ‖L‖ ≤ L0 → ‖Q‖ ≤ Q0 →
        (∀ z, ‖z‖ < ρ0 →
          |E z - c ^ 2 - L z - Q z z / 2| ≤ C0 * ‖z‖ ^ 3) →
        ∀ z, ‖z‖ < ρ →
          d ^ 2 / 2 ≤ E z ∧
          Real.sqrt (E z) ≤ c + L z / (2 * c) + Q z z / (4 * c) -
            (L z) ^ 2 / (8 * c ^ 3) + C * ‖z‖ ^ 3 := by
  let D0 : ℝ := L0 + Q0 + C0 + 1
  let ρ : ℝ := min ρ0 (min 1 (d ^ 2 / (2 * D0)))
  let C : ℝ := D0 ^ 3 / d ^ 5 + C0 / d + (Q0 + C0) * (D0 + L0) / d ^ 3
  have hD0 : 0 < D0 := by dsimp [D0]; positivity
  have hρ : 0 < ρ := lt_min hρ0 (lt_min zero_lt_one (by positivity))
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ibO : ρ ≤ ρ0 := min_le_left _ _
  have gsh : ρ ≤ d ^ 2 / (2 * D0) := (min_le_right _ _).trans (min_le_right _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨ρ, C, hρ, hρ1, ibO, hC, ?_⟩
  intro c E L Q hdc hL hQ hE z hz
  let r : ℝ := ‖z‖
  let δ : ℝ := E z - c ^ 2
  have hc : 0 < c := hd.trans_le hdc
  have hr : 0 ≤ r := norm_nonneg z
  have hr1 : r ≤ 1 := hz.le.trans hρ1
  have hz0 : ‖z‖ < ρ0 := hz.trans_le ibO
  have hr2 : r ^ 2 ≤ r := by
    nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr1)]
  have jzc : r ^ 3 ≤ r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)
    nlinarith only [this]
  have hr3 : r ^ 3 ≤ r := jzc.trans hr2
  have hLz : |L z| ≤ L0 * r := by
    simpa only [Real.norm_eq_abs] using
      (L.le_opNorm z).trans (mul_le_mul_of_nonneg_right hL hr)
  have hQz : |Q z z| ≤ Q0 * r ^ 2 := by
    have h := (Q.le_opNorm₂ z z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ hr) hr)
    simpa only [Real.norm_eq_abs, r, pow_two, mul_assoc] using h
  have oKU : |Q z z / 2| ≤ Q0 * r ^ 2 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hQz (by norm_num)
  have zL : |δ - L z - Q z z / 2| ≤ C0 * r ^ 3 := hE z hz0
  have cO8 : |δ| ≤ D0 * r := by
    calc
      |δ| = |(δ - L z - Q z z / 2) + L z + Q z z / 2| := by
        congr 1
        ring
      _ ≤ |δ - L z - Q z z / 2| + |L z| + |Q z z / 2| := by
        exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ C0 * r ^ 3 + L0 * r + Q0 * r ^ 2 / 2 := by
        gcongr
      _ ≤ D0 * r := by
        dsimp [D0]
        have hq := mul_le_mul_of_nonneg_left hr2 hQ0
        have he := mul_le_mul_of_nonneg_left hr3 hC0
        nlinarith only [hq, he, hr, mul_nonneg hQ0 hr]
  have aqE : |δ| ≤ d ^ 2 / 2 := by
    have hrad : r ≤ d ^ 2 / (2 * D0) := hz.le.trans gsh
    have gwC := (le_div_iff₀ (by positivity : 0 < 2 * D0)).mp hrad
    nlinarith only [cO8, gwC]
  have oKV : d ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hd.le hdc 2
  have zQ : d ^ 2 / 2 ≤ E z := by
    have nW := (abs_le.mp aqE).1
    dsimp only [δ] at nW
    linarith only [nW, oKV]
  have cOU : 0 ≤ E z := (by positivity : 0 ≤ d ^ 2 / 2).trans zQ
  have uWB : |E z - c ^ 2| ≤ c ^ 2 / 2 := by
    change |δ| ≤ c ^ 2 / 2
    linarith only [aqE, oKV]
  have yT := uWz (E z) c hc cOU uWB
  change Real.sqrt (E z) ≤ c + δ / (2 * c) - δ ^ 2 / (8 * c ^ 3) +
    |δ| ^ 3 / c ^ 5 at yT
  have c7S : |δ| ^ 3 / c ^ 5 ≤ (D0 ^ 3 / d ^ 5) * r ^ 3 := by
    calc
      |δ| ^ 3 / c ^ 5 ≤ (D0 * r) ^ 3 / d ^ 5 :=
        div_le_div₀ (by positivity)
          (pow_le_pow_left₀ (abs_nonneg δ) cO8 3) (by positivity)
          (pow_le_pow_left₀ hd.le hdc 5)
      _ = (D0 ^ 3 / d ^ 5) * r ^ 3 := by ring
  have aj7 : δ / (2 * c) ≤ L z / (2 * c) + Q z z / (4 * c) +
      (C0 / d) * r ^ 3 := by
    have he := div_le_div_of_nonneg_right ((le_abs_self _).trans zL)
      (by positivity : 0 ≤ 2 * c)
    have hb : C0 * r ^ 3 / (2 * c) ≤ (C0 / d) * r ^ 3 := by
      calc
        C0 * r ^ 3 / (2 * c) ≤ C0 * r ^ 3 / d :=
          div_le_div_of_nonneg_left (by positivity) hd (by linarith)
        _ = (C0 / d) * r ^ 3 := by ring
    have heq : (δ - L z - Q z z / 2) / (2 * c) =
        δ / (2 * c) - L z / (2 * c) - Q z z / (4 * c) := by
      field_simp [ne_of_gt hc] <;> ring
    rw [heq] at he
    linarith only [he, hb]
  have aec : |δ - L z| ≤ (Q0 + C0) * r ^ 2 := by
    calc
      |δ - L z| = |(δ - L z - Q z z / 2) + Q z z / 2| := by
        congr 1
        ring
      _ ≤ |δ - L z - Q z z / 2| + |Q z z / 2| := abs_add_le _ _
      _ ≤ C0 * r ^ 3 + Q0 * r ^ 2 / 2 := by gcongr
      _ ≤ (Q0 + C0) * r ^ 2 := by
        have he := mul_le_mul_of_nonneg_left jzc hC0
        nlinarith only [he, mul_nonneg hQ0 (sq_nonneg r)]
  have aeB : |δ + L z| ≤ (D0 + L0) * r := by
    calc
      |δ + L z| ≤ |δ| + |L z| := abs_add_le _ _
      _ ≤ D0 * r + L0 * r := by gcongr
      _ = (D0 + L0) * r := by ring
  have aek : |δ ^ 2 - (L z) ^ 2| ≤ (Q0 + C0) * (D0 + L0) * r ^ 3 := by
    calc
      |δ ^ 2 - (L z) ^ 2| = |δ - L z| * |δ + L z| := by
        rw [← abs_mul]
        congr 1
        ring
      _ ≤ ((Q0 + C0) * r ^ 2) * ((D0 + L0) * r) :=
        mul_le_mul aec aeB (abs_nonneg _) (by positivity)
      _ = (Q0 + C0) * (D0 + L0) * r ^ 3 := by ring
  have abH : -(δ ^ 2 / (8 * c ^ 3)) ≤ -((L z) ^ 2 / (8 * c ^ 3)) +
      ((Q0 + C0) * (D0 + L0) / d ^ 3) * r ^ 3 := by
    have hnum : (L z) ^ 2 - δ ^ 2 ≤ (Q0 + C0) * (D0 + L0) * r ^ 3 := by
      apply (le_abs_self _).trans
      simpa only [abs_sub_comm] using aek
    have hden : d ^ 3 ≤ 8 * c ^ 3 := by
      have uWC := pow_le_pow_left₀ hd.le hdc 3
      nlinarith only [uWC, pow_nonneg hc.le 3]
    have hfrac := div_le_div₀ (by positivity) hnum (by positivity : 0 < d ^ 3) hden
    rw [sub_div] at hfrac
    have heq : (Q0 + C0) * (D0 + L0) * r ^ 3 / d ^ 3 =
        ((Q0 + C0) * (D0 + L0) / d ^ 3) * r ^ 3 := by ring
    rw [heq] at hfrac
    linarith only [hfrac]
  refine ⟨zQ, ?_⟩
  change Real.sqrt (E z) ≤ c + L z / (2 * c) + Q z z / (4 * c) -
    (L z) ^ 2 / (8 * c ^ 3) + C * r ^ 3
  dsimp only [C]
  linarith only [yT, c7S, aj7, abH]
end PoincareMT.aaH
end
section
open Set
open scoped ContDiff NNReal
namespace PoincareMT.aaH
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem uXo
    {a b : ℝ} (hab : a < b) (t₀ : Icc a b)
    (A P : ℝ → E →L[ℝ] E)
    (G G' : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hP : ∀ t ∈ Icc a b,
      Qk P (-((A t).comp (P t))) (Icc a b) t)
    (hG : ∀ t ∈ Icc a b,
      Qk G (G' t) (Icc a b) t)
    (lV : ∀ t ∈ Icc a b, ∀ v w,
      G' t v w = G t (A t v) w + G t v (A t w)) :
    ∀ t ∈ Icc a b, ∀ v w,
      G t (P t v) (P t w) =
        G (t₀ : ℝ) (P (t₀ : ℝ) v) (P (t₀ : ℝ) w) := by
  intro t ht v w
  let S : Set ℝ := Icc a b
  let h : ℝ → ℝ := fun s => G s (P s v) (P s w)
  have hderiv (s : ℝ) (hs : s ∈ S) :
      Qk h 0 S s := by
    have hpv : Qk (fun r => P r v)
        ((-((A s).comp (P s))) v) S s := by
      simpa using (hP s hs).clm_apply (hasDerivWithinAt_const s S v)
    have hpw : Qk (fun r => P r w)
        ((-((A s).comp (P s))) w) S s := by
      simpa using (hP s hs).clm_apply (hasDerivWithinAt_const s S w)
    have uXp : Qk (fun r => G r (P r v))
        (G' s (P s v) + G s ((-((A s).comp (P s))) v)) S s := by
      simpa using (hG s hs).clm_apply hpv
    have hall := uXp.clm_apply hpw
    have hzero :
        G' s (P s v) (P s w) +
            G s ((-((A s).comp (P s))) v) (P s w) +
            G s (P s v) ((-((A s).comp (P s))) w) = 0 := by
      rw [lV s hs]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg]
      ring
    simpa only [h, add_apply, hzero] using hall
  have hdiff : Jc ℝ h S := by
    intro s hs
    exact (hderiv s hs).differentiableWithinAt
  have hconst : ∀ s ∈ S, h s = h a := by
    apply constant_of_derivWithin_zero hdiff
    intro s hs
    exact (hderiv s (Ico_subset_Icc_self hs)).derivWithin
      ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt (Ico_subset_Icc_self hs))
  exact (hconst t ht).trans (hconst (t₀ : ℝ) t₀.property).symm
theorem uXn
    {a b : ℝ} (hab : a < b) (t₀ : Icc a b)
    (A : ℝ → E →L[ℝ] E)
    (hA : Qh A (Icc a b))
    (K : ℝ≥0)
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ (K : ℝ))
    (tO : b - a ≤ 1 / (2 * (K : ℝ) + 1))
    (P₀ : E →L[ℝ] E) :
    ∃ P : ℝ → E →L[ℝ] E,
      Qj ℝ 1 P (Icc a b) ∧
      P (t₀ : ℝ) = P₀ ∧
      ∀ t ∈ Icc a b,
        Qk P (-((A t).comp (P t))) (Icc a b) t := by
  let f : ℝ → (E →L[ℝ] E) → E →L[ℝ] E := fun t P => -((A t).comp P)
  let r₀ : ℝ≥0 := ‖P₀‖₊ + 1
  let a₀ : ℝ≥0 := 2 * r₀
  let L₀ : ℝ≥0 := 2 * K * r₀
  have hf : IsPicardLindelof f t₀ (0 : E →L[ℝ] E) a₀ r₀ L₀ K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul (fun P hP Q hQ => ?_)
      change dist (-((A t).comp P)) (-((A t).comp Q)) ≤
        (K : ℝ) * dist P Q
      rw [dist_neg_neg, dist_eq_norm, dist_eq_norm,
        ← ContinuousLinearMap.comp_sub]
      calc
        ‖(A t).comp (P - Q)‖ ≤ ‖A t‖ * ‖P - Q‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K : ℝ) * ‖P - Q‖ :=
          mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _)
    · intro P hP
      have hcomp : Qh (fun t => (A t).comp P) (Icc a b) :=
        hA.clm_comp continuousOn_const
      exact hcomp.neg
    · intro t ht P hP
      have d7A : ‖P‖ ≤ (a₀ : ℝ) := by
        simpa [Metric.mem_closedBall, dist_zero_right, a₀] using hP
      calc
        ‖f t P‖ = ‖(A t).comp P‖ := by simp [f]
        _ ≤ ‖A t‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K : ℝ) * (a₀ : ℝ) := by
          exact mul_le_mul (hK t ht) d7A (norm_nonneg _) K.2
        _ = (L₀ : ℝ) := by simp [L₀, a₀]; ring
    · have hspan : max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a) ≤ b - a := by
        apply max_le <;> linarith [t₀.2.1, t₀.2.2]
      have hden : 0 < 2 * (K : ℝ) + 1 := by positivity
      have hfrac : 2 * (K : ℝ) / (2 * (K : ℝ) + 1) ≤ 1 := by
        apply (div_le_iff₀ hden).2
        nlinarith [K.2]
      have hmax : max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a) ≤
          1 / (2 * (K : ℝ) + 1) := hspan.trans tO
      have hkd : 2 * (K : ℝ) * max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a) ≤ 1 := by
        calc
          2 * (K : ℝ) * max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a) ≤
              2 * (K : ℝ) * (1 / (2 * (K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
          _ = 2 * (K : ℝ) / (2 * (K : ℝ) + 1) := by ring
          _ ≤ 1 := hfrac
      change (2 * (K : ℝ) * (r₀ : ℝ)) *
        max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a) ≤ 2 * (r₀ : ℝ) - (r₀ : ℝ)
      calc
        (2 * (K : ℝ) * (r₀ : ℝ)) * max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a) =
            (r₀ : ℝ) * (2 * (K : ℝ) * max (b - (t₀ : ℝ)) ((t₀ : ℝ) - a)) := by ring
        _ ≤ (r₀ : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hkd (by positivity)
        _ = 2 * (r₀ : ℝ) - (r₀ : ℝ) := by ring
  have hP₀ : P₀ ∈ Metric.closedBall (0 : E →L[ℝ] E) r₀ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖P₀‖ ≤ ‖P₀‖ + 1
    linarith
  obtain ⟨P, uXq, eL3⟩ :=
    IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt hf hP₀
  have jzf : ∀ t ∈ Icc a b,
      Qk P (-((A t).comp (P t))) (Icc a b) t := by
    intro t ht
    simpa [f] using eL3 t ht
  have dBc : Qh P (Icc a b) := by
    intro t ht
    exact (jzf t ht).continuousWithinAt
  have liZ : Jc ℝ P (Icc a b) := by
    intro t ht
    exact (jzf t ht).differentiableWithinAt
  have bFH : Qh (fun t => -((A t).comp (P t))) (Icc a b) := by
    exact (hA.clm_comp dBc).neg
  have gwG : Qh (derivWithin P (Icc a b)) (Icc a b) := by
    apply bFH.congr
    intro t ht
    exact (jzf t ht).derivWithin
      ((uniqueDiffOn_Icc hab).uniqueDiffWithinAt ht)
  refine ⟨P, ?_, uXq, jzf⟩
  exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨liZ, gwG⟩
end PoincareMT.aaH
end
section
open Set MeasureTheory
open scoped BigOperators
namespace PoincareMT.aaH
variable {V ι : Type*} [Qb V] [Qc ℝ V] [Fintype ι]
noncomputable def fMy (a b : ι → ℝ) (e : ι → ℝ → V → ℝ)
    (z : V) : ℝ := ∑ i, ∫ t in a i..b i, e i t z
noncomputable def fMz (a b : ι → ℝ) (e : ι → ℝ → V → ℝ) :
    V →L[ℝ] ℝ := ∑ i, ∫ t in a i..b i, fderiv ℝ (e i t) 0
noncomputable def eOl (a b : ι → ℝ) (e : ι → ℝ → V → ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ := ∑ i, ∫ t in a i..b i, fderiv ℝ (fderiv ℝ (e i t)) 0
theorem oKK
    (a b : ι → ℝ) (e : ι → ℝ → V → ℝ) (hab : ∀ i, a i ≤ b i)
    (hL : ∀ i, Qh (fun t => fderiv ℝ (e i t) 0) (Icc (a i) (b i)))
    (v : V) :
    fMz a b e v = ∑ i, ∫ t in a i..b i, fderiv ℝ (e i t) 0 v := by
  classical
  simp only [fMz, sum_apply]
  exact Finset.sum_congr rfl (fun i _ => ContinuousLinearMap.intervalIntegral_apply
    (ContinuousOn.intervalIntegrable_of_Icc (hab i) (hL i)) v)
theorem jzp
    (a b : ι → ℝ) (e : ι → ℝ → V → ℝ) (hab : ∀ i, a i ≤ b i)
    (hQ : ∀ i, Qh (fun t => fderiv ℝ (fderiv ℝ (e i t)) 0)
      (Icc (a i) (b i))) (v w : V) :
    eOl a b e v w =
      ∑ i, ∫ t in a i..b i, fderiv ℝ (fderiv ℝ (e i t)) 0 v w := by
  classical
  simp only [eOl, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.intervalIntegral_apply
    (ContinuousOn.intervalIntegrable_of_Icc (hab i) (hQ i)) v]
  exact ContinuousLinearMap.intervalIntegral_apply
    (ContinuousOn.intervalIntegrable_of_Icc (hab i)
      ((hQ i).clm_apply continuousOn_const)) w
theorem uV5
    {κ : Type*} [Fintype κ] (a b : ι → ℝ) (e : ι → ℝ → V → ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hQ : ∀ i, Qh (fun t => fderiv ℝ (fderiv ℝ (e i t)) 0)
      (Icc (a i) (b i))) (v : κ → V) :
    (∑ j, eOl a b e (v j) (v j)) =
      ∑ i, ∫ t in a i..b i, ∑ j, fderiv ℝ (fderiv ℝ (e i t)) 0 (v j) (v j) := by
  classical
  simp_rw [jzp a b e hab hQ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact (intervalIntegral.integral_finsetSum (fun j _ =>
    ContinuousOn.intervalIntegrable_of_Icc (hab i)
      (((hQ i).clm_apply continuousOn_const).clm_apply continuousOn_const))).symm
private theorem ljk
    {Y : Type*} [Qb Y] [Qc ℝ Y]
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) (hsize : ∑ i, (b i - a i) = 1)
    (f : ι → ℝ → Y) (C : ℝ)
    (hf : ∀ i t, t ∈ Icc (a i) (b i) → ‖f i t‖ ≤ C) :
    ‖∑ i, ∫ t in a i..b i, f i t‖ ≤ C := by
  classical
  calc
    ‖∑ i, ∫ t in a i..b i, f i t‖ ≤ ∑ i, ‖∫ t in a i..b i, f i t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, C * (b i - a i) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_of_nonneg (sub_nonneg.mpr (hab i))] using
        intervalIntegral.norm_integral_le_of_norm_le_const
          (a := a i) (b := b i) (f := f i) (C := C) (fun t ht =>
          hf i t (Ioc_subset_Icc_self (by simpa only [uIoc_of_le (hab i)] using ht)))
    _ = C := by rw [← Finset.mul_sum, hsize, mul_one]
set_option maxHeartbeats 600000 in
theorem uWr
    (a b : ι → ℝ) (e : ι → ℝ → V → ℝ)
    (hab : ∀ i, a i ≤ b i) (hsize : ∑ i, (b i - a i) = 1)
    (ρ B : ℝ) (hρ : 0 < ρ)
    (he : ∀ i z, ‖z‖ < ρ → Qh (fun t => e i t z) (Icc (a i) (b i)))
    (hL : ∀ i, Qh (fun t => fderiv ℝ (e i t) 0) (Icc (a i) (b i)))
    (hQ : ∀ i, Qh (fun t => fderiv ℝ (fderiv ℝ (e i t)) 0)
      (Icc (a i) (b i)))
    (hbound : ∀ i t, t ∈ Icc (a i) (b i) →
      ‖fderiv ℝ (e i t) 0‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (e i t)) 0‖ ≤ B ∧
      (∀ v w, fderiv ℝ (fderiv ℝ (e i t)) 0 v w =
        fderiv ℝ (fderiv ℝ (e i t)) 0 w v) ∧
      ∀ z, ‖z‖ < ρ →
        |e i t z - e i t 0 - fderiv ℝ (e i t) 0 z -
          fderiv ℝ (fderiv ℝ (e i t)) 0 z z / 2| ≤ B * ‖z‖ ^ 3) :
    ‖fMz a b e‖ ≤ B ∧
      ‖eOl a b e‖ ≤ B ∧
      (∀ v w, eOl a b e v w =
        eOl a b e w v) ∧
      ∀ z, ‖z‖ < ρ →
        |fMy a b e z - fMy a b e 0 -
          fMz a b e z - eOl a b e z z / 2| ≤
            B * ‖z‖ ^ 3 := by
  classical
  refine ⟨ljk a b hab hsize _ B
    (fun i t ht => (hbound i t ht).1),
    ljk a b hab hsize _ B
      (fun i t ht => (hbound i t ht).2.1), ?_, ?_⟩
  · intro v w
    rw [jzp a b e hab hQ,
      jzp a b e hab hQ]
    apply Finset.sum_congr rfl
    intro i _
    apply intervalIntegral.integral_congr
    intro t ht
    exact (hbound i t (by simpa only [uIcc_of_le (hab i)] using ht)).2.2.1 v w
  · intro z hz
    let R : ι → ℝ → ℝ := fun i t => e i t z - e i t 0 -
      fderiv ℝ (e i t) 0 z - fderiv ℝ (fderiv ℝ (e i t)) 0 z z / 2
    have hR : ‖∑ i, ∫ t in a i..b i, R i t‖ ≤ B * ‖z‖ ^ 3 :=
      ljk a b hab hsize R (B * ‖z‖ ^ 3)
        (fun i t ht => by simpa only [R, Real.norm_eq_abs] using
          (hbound          i t ht).2.2.2 z hz)
    have hint (i : ι) : (∫ t in a i..b i, R i t) =
        (∫ t in a i..b i, e i t z) - (∫ t in a i..b i, e i t 0) -
          (∫ t in a i..b i, fderiv ℝ (e i t) 0 z) -
          (∫ t in a i..b i, fderiv ℝ (fderiv ℝ (e i t)) 0 z z) / 2 := by
      have hez : Qy (fun t => e i t z) volume (a i) (b i) :=
        ContinuousOn.intervalIntegrable_of_Icc (hab i) (he i z hz)
      have he0 : Qy (fun t => e i t 0) volume (a i) (b i) :=
        ContinuousOn.intervalIntegrable_of_Icc (hab i)
        (he i 0 (by simpa using hρ))
      have hLv : Qy (fun t => fderiv ℝ (e i t) 0 z)
          volume (a i) (b i) := ContinuousOn.intervalIntegrable_of_Icc (hab i)
        ((hL i).clm_apply continuousOn_const)
      have uYy : Qy (fun t => fderiv ℝ (fderiv ℝ (e i t)) 0 z z)
          volume (a i) (b i) := ContinuousOn.intervalIntegrable_of_Icc (hab i)
        (((hQ i).clm_apply continuousOn_const).clm_apply continuousOn_const)
      dsimp only [R]
      rw [intervalIntegral.integral_sub ((hez.sub he0).sub hLv) (uYy.div_const 2),
        intervalIntegral.integral_sub (hez.sub he0) hLv,
        intervalIntegral.integral_sub hez he0, intervalIntegral.integral_div]
    rw [oKK a b e hab hL,
      jzp a b e hab hQ]
    simp only [hint, Finset.sum_sub_distrib, ← Finset.sum_div, Real.norm_eq_abs] at hR
    exact hR
end PoincareMT.aaH
end
section
open Filter Set Topology
open scoped ContDiff
namespace PoincareMT.aaH
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
noncomputable def bdM
    (x : V) (A : V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (z : V) : V :=
  x + A z + (1 / 2 : ℝ) • B z z
noncomputable def daQ
    (a b : ℝ) (x : ℝ → V)
    (A : ℝ → V →L[ℝ] V)
    (B : ℝ → V →L[ℝ] V →L[ℝ] V)
    (left right : V → V) (t : ℝ) (z : V) : V :=
  bdM (x t) (A t) (B t) z +
    ((b - t) / (b - a)) •
      (left z - bdM (x a) (A a) (B a) z) +
    ((t - a) / (b - a)) •
      (right z - bdM (x b) (A b) (B b) z)
set_option backward.isDefEq.respectTransparency false in
theorem oKL
    (a b t : ℝ) (z : V)
    (x : ℝ → V) (A : ℝ → V →L[ℝ] V)
    (B : ℝ → V →L[ℝ] V →L[ℝ] V)
    (left right : V → V)
    (X : V) (A1 : V →L[ℝ] V) (B1 : V →L[ℝ] V →L[ℝ] V)
    (hx : Qk x X (Icc a b) t)
    (hA : Qk A A1 (Icc a b) t)
    (hB : Qk B B1 (Icc a b) t) :
    Qk
      (fun s => daQ a b x A B left right s z)
      (X + A1 z + (1 / 2 : ℝ) • B1 z z + (b - a)⁻¹ •
        ((right z - bdM (x b) (A b) (B b) z) -
          (left z - bdM (x a) (A a) (B a) z)))
      (Icc a b) t := by
  have hAz : Qk (fun s => A s z) (A1 z) (Icc a b) t := by
    simpa only [map_zero, add_zero] using
      hA.clm_apply (hasDerivWithinAt_const t (Icc a b) z)
  have hBz : Qk (fun s => B s z z) (B1 z z) (Icc a b) t := by
    simpa only [map_zero, add_zero] using
      (hB.clm_apply (hasDerivWithinAt_const t (Icc a b) z)).clm_apply
        (hasDerivWithinAt_const t (Icc a b) z)
  have hq : Qk
      (fun s => bdM (x s) (A s) (B s) z)
      (X + A1 z + (1 / 2 : ℝ) • B1 z z) (Icc a b) t := by
    simpa +instances only [bdM, Pi.add_apply, Pi.smul_apply] using!
      HasDerivWithinAt.add (HasDerivWithinAt.add hx hAz)
        (hBz.const_smul (1 / 2 : ℝ))
  have hla : Qk (fun s : ℝ => (b - s) / (b - a))
      (-(b - a)⁻¹) (Icc a b) t := by
    simpa +instances only [Pi.sub_apply, id_eq, zero_sub, neg_div, one_div] using!
      (HasDerivWithinAt.sub (hasDerivWithinAt_const t (Icc a b) b)
        (hasDerivWithinAt_id t (Icc a b))).div_const (b - a)
  have hra : Qk (fun s : ℝ => (s - a) / (b - a))
      (b - a)⁻¹ (Icc a b) t := by
    simpa +instances only [Pi.sub_apply, id_eq, sub_zero, one_div] using!
      (HasDerivWithinAt.sub (hasDerivWithinAt_id t (Icc a b))
        (hasDerivWithinAt_const t (Icc a b) a)).div_const (b - a)
  have hd := HasDerivWithinAt.add (HasDerivWithinAt.add hq (hla.smul_const
    (left z - bdM (x a) (A a) (B a) z)))
      (hra.smul_const (right z - bdM (x b) (A b) (B b) z))
  have heq : X + A1 z + (1 / 2 : ℝ) • B1 z z +
      (-(b - a)⁻¹) • (left z - bdM (x a) (A a) (B a) z) +
      (b - a)⁻¹ • (right z - bdM (x b) (A b) (B b) z) =
      X + A1 z + (1 / 2 : ℝ) • B1 z z + (b - a)⁻¹ •
        ((right z - bdM (x b) (A b) (B b) z) -
          (left z - bdM (x a) (A a) (B a) z)) := by
    module
  simpa +instances only [daQ, Pi.add_apply] using!
    hd.congr_deriv heq
end PoincareMT.aaH
end
section
open Set Filter Topology
open scoped ContDiff BigOperators
namespace PoincareMT.aaH
variable {P V : Type*}
  [Qb P] [Qc ℝ P]
  [Qb V] [Qc ℝ V]
private theorem oLB
    {O : Set P} (hO : IsOpen O) {f : P → ℝ}
    (hf : Qj ℝ 3 f O) (A : V →L[ℝ] P) (b : P)
    {x : V} (hx : b + A x ∈ O) {k : ℕ} (hk : (k : ℕ∞ω) ≤ 3) :
    iteratedFDeriv ℝ k (fun z => f (b + A z)) x =
      (iteratedFDeriv ℝ k f (b + A x)).compContinuousLinearMap (fun _ => A) := by
  let U : Set P := (fun y => b + y) ⁻¹' O
  have hU : IsOpen U := hO.preimage (continuous_const.add continuous_id)
  have hg : Qj ℝ 3 (fun y => f (b + y)) U :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hy => hy)
  have hAx : A x ∈ U := hx
  have hpre : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
  have hga := hg.contDiffAt (hU.mem_nhds hAx)
  have hcomp : Qz ℝ 3 (fun z => f (b + A z)) x :=
    hga.comp x A.contDiff.contDiffAt
  have h := A.iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn
    hpre.uniqueDiffOn hAx hk
  simp only [Function.comp_def] at h
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn
    (hcomp.of_le hk) hAx,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hga.of_le hk) hAx] at h
  simpa only [Function.comp_def, iteratedFDeriv_comp_add_left] using h
private theorem ljl
    {O : Set (P × V)} (hO : IsOpen O) {f : P × V → ℝ}
    (hf : Qj ℝ 3 f O) {p : P} {z : V} (hpz : (p, z) ∈ O)
    {k : ℕ} (hk : (k : ℕ∞ω) ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun w => f (p, w)) z‖ ≤
      ‖iteratedFDeriv ℝ k f (p, z)‖ := by
  have he : iteratedFDeriv ℝ k (fun w => f (p, w)) z =
      (iteratedFDeriv ℝ k f (p, z)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P V) := by
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
      oLB hO hf (ContinuousLinearMap.inr ℝ P V)
        (p, (0 : V)) (by simpa using hpz) hk
  rw [he]
  refine ((iteratedFDeriv ℝ k f (p, z)).norm_compContinuousLinearMap_le
    (fun _ => ContinuousLinearMap.inr ℝ P V)).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ P V)
private theorem ljm
    {O : Set V} (hO : IsOpen O) {f : V → ℝ}
    (hf : Qj ℝ 3 f O) (z : V) {t : ℝ} (ht : t • z ∈ O)
    {k : ℕ} (hk : (k : ℕ∞ω) ≤ 3) :
    iteratedDeriv k (fun s : ℝ => f (s • z)) t =
      iteratedFDeriv ℝ k f (t • z) (fun _ => z) := by
  unfold iteratedDeriv
  have h := oLB hO hf
    (ContinuousLinearMap.toSpanSingleton ℝ z) (0 : V) (by simpa using ht) hk
  simpa only [zero_add, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, one_smul] using
    congrArg (fun A => A (fun _ : Fin k => (1 : ℝ))) h
set_option maxHeartbeats 800000 in
theorem uYx [FiniteDimensional ℝ V]
    (K : Set P) (hK : Qq K) (O : Set (P × V)) (hO : IsOpen O)
    (f : P × V → ℝ) (hf : Qj ℝ 3 f O)
    (hzero : ∀ p ∈ K, (p, (0 : V)) ∈ O) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ B ∧
      K ×ˢ Metric.closedBall (0 : V) ρ ⊆ O ∧
      ∀ p ∈ K,
        ‖fderiv ℝ (fun z => f (p, z)) 0‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (fun z => f (p, z))) 0‖ ≤ B ∧
        (∀ v w, fderiv ℝ (fderiv ℝ (fun z => f (p, z))) 0 v w =
          fderiv ℝ (fderiv ℝ (fun z => f (p, z))) 0 w v) ∧
        ∀ z, ‖z‖ ≤ ρ →
          |f (p, z) - f (p, 0) - fderiv ℝ (fun w => f (p, w)) 0 z -
              fderiv ℝ (fderiv ℝ (fun w => f (p, w))) 0 z z / 2| ≤
            B * ‖z‖ ^ 3 := by
  obtain ⟨U, W, _hU, hW, hKU, h0W, hUW⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := (0 : V))) hO
      (by
        rintro ⟨p, z⟩ ⟨hp, hz⟩
        rcases mem_singleton_iff.mp hz with rfl
        exact hzero p hp)
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW 0 (h0W (mem_singleton 0))
  let ρ : ℝ := min 1 (r / 2)
  have hρ : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρr : ρ < r := (min_le_right _ _).trans_lt (by linarith)
  have hKO : K ×ˢ Metric.closedBall (0 : V) ρ ⊆ O := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    exact hUW ⟨hKU hp, hrW ((Metric.mem_ball).2
      ((Metric.mem_closedBall.mp hz).trans_lt hρr))⟩
  have hcompact : Qq (K ×ˢ Metric.closedBall (0 : V) ρ) :=
    hK.prod (isCompact_closedBall _ _)
  obtain ⟨b₁, hb₁⟩ := hcompact.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (k := 1) hf hO
      (by norm_num : (1 : ℕ∞ω) ≤ 3)).mono hKO)
  obtain ⟨b₂, hb₂⟩ := hcompact.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (k := 2) hf hO
      (by norm_num : (2 : ℕ∞ω) ≤ 3)).mono hKO)
  obtain ⟨b₃, hb₃⟩ := hcompact.exists_bound_of_continuousOn
    ((ContinuousOn.continuousOn_iteratedFDeriv (k := 3) hf hO
      (by norm_num : (3 : ℕ∞ω) ≤ 3)).mono hKO)
  let B : ℝ := max 1 (max b₁ (max b₂ b₃))
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have uYz : b₁ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have uYA : b₂ ≤ B :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have uYB : b₃ ≤ B :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ρ, B, hρ, hρ1, hB, hKO, ?_⟩
  intro p hp
  let slice : V → ℝ := fun z => f (p, z)
  let S : Set V := (fun z => (p, z)) ⁻¹' O
  have hS : IsOpen S := hO.preimage (continuous_const.prodMk continuous_id)
  have sO : Qj ℝ 3 slice S :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => hz)
  have hS0 : (0 : V) ∈ S := hzero p hp
  have uYC : Qz ℝ 3 slice 0 := sO.contDiffAt (hS.mem_nhds hS0)
  have hp0 : (p, (0 : V)) ∈ K ×ˢ Metric.closedBall (0 : V) ρ :=
    ⟨hp, Metric.mem_closedBall_self hρ.le⟩
  have fO : ‖fderiv ℝ slice 0‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one]
    exact (ljl hO hf (hzero p hp) (by norm_num)).trans
      ((hb₁ _ hp0).trans uYz)
  have kJ : ‖fderiv ℝ (fderiv ℝ slice) 0‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (ljl hO hf (hzero p hp) (by norm_num)).trans
      ((hb₂ _ hp0).trans uYA)
  refine ⟨fO, kJ, uYC.isSymmSndFDerivAt (by norm_num [minSmoothness]), ?_⟩
  intro z hz
  let line : ℝ → ℝ := fun t => slice (t • z)
  have htz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (p, t • z) ∈ K ×ˢ Metric.closedBall (0 : V) ρ := by
    refine ⟨hp, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    simpa only [one_mul] using mul_le_mul ht.2 hz (norm_nonneg z) zero_le_one
  have jzq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Qz ℝ 3 line t := by
    have hs : Qz ℝ 3 slice (t • z) :=
      sO.contDiffAt (hS.mem_nhds (hKO (htz t ht)))
    have jg : Qz ℝ 3 (fun s : ℝ => s • z) t :=
      contDiffAt_id.smul contDiffAt_const
    have hcomp := hs.comp t jg
    exact hcomp
  have w8 : Qj ℝ 3 line (Icc (0 : ℝ) 1) :=
    fun t ht => (jzq t ht).contDiffWithinAt
  have apq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin 3 line (Icc (0 : ℝ) 1) t‖ ≤ B * ‖z‖ ^ 3 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (jzq t ht) ht]
    rw [ljm hS sO z (hKO (htz t ht)) (by norm_num)]
    have hn : ‖iteratedFDeriv ℝ 3 slice (t • z)‖ ≤ B :=
      (ljl hO hf (hKO (htz t ht)) (by norm_num)).trans
        ((hb₃ _ (htz t ht)).trans uYB)
    calc
      ‖iteratedFDeriv ℝ 3 slice (t • z) (fun _ => z)‖ ≤
          ‖iteratedFDeriv ℝ 3 slice (t • z)‖ * ∏ _ : Fin 3, ‖z‖ :=
        (iteratedFDeriv ℝ 3 slice (t • z)).le_opNorm _
      _ ≤ B * ‖z‖ ^ 3 := by
        simpa using mul_le_mul_of_nonneg_right hn
          (pow_nonneg (norm_nonneg z) 3)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd₁ : iteratedDerivWithin 1 line (Icc (0 : ℝ) 1) 0 =
      fderiv ℝ slice 0 z := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((jzq 0 h01).of_le (by norm_num)) h01]
    simpa only [zero_smul, iteratedFDeriv_one_apply] using
      ljm hS sO z (by simpa using hS0)
        (k := 1) (t := 0) (by norm_num)
  have hd₂ : iteratedDerivWithin 2 line (Icc (0 : ℝ) 1) 0 =
      fderiv ℝ (fderiv ℝ slice) 0 z z := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((jzq 0 h01).of_le (by norm_num)) h01]
    simpa only [zero_smul, iteratedFDeriv_two_apply] using
      ljm hS sO z (by simpa using hS0)
        (k := 2) (t := 0) (by norm_num)
  have am5 : taylorWithinEval line 2 (Icc (0 : ℝ) 1) 0 1 =
      slice 0 + fderiv ℝ slice 0 z + fderiv ℝ (fderiv ℝ slice) 0 z z / 2 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hd₁, hd₂, line] <;> ring
  have cYf := taylor_mean_remainder_bound (f := line) (n := 2)
    (C := B * ‖z‖ ^ 3) (a := 0) (b := 1) (x := 1)
    zero_le_one w8 ⟨zero_le_one, le_rfl⟩ apq
  rw [am5] at cYf
  have harg : line 1 - (slice 0 + fderiv ℝ slice 0 z +
      fderiv ℝ (fderiv ℝ slice) 0 z z / 2) =
      f (p, z) - f (p, 0) - fderiv ℝ slice 0 z -
        fderiv ℝ (fderiv ℝ slice) 0 z z / 2 := by
    dsimp [line, slice]
    simp only [one_smul]
    ring
  rw [harg, Real.norm_eq_abs] at cYf
  norm_num only [sub_zero, one_pow, mul_one, Nat.factorial, Nat.cast_ofNat] at cYf
  change |f (p, z) - f (p, 0) - fderiv ℝ slice 0 z -
    fderiv ℝ (fderiv ℝ slice) 0 z z / 2| ≤ B * ‖z‖ ^ 3
  nlinarith [show 0 ≤ B * ‖z‖ ^ 3 by positivity]
end PoincareMT.aaH
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff
namespace PoincareMT.aaE.Variation.Geometry
variable {V : Type*} [Qb V] [Qc ℝ V]
  [FiniteDimensional ℝ V]
noncomputable def fpL (A : MultilinearMap ℝ (fun _ : Fin 2 ↦ V) ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    (MultilinearMap.ofSubsingletonₗ ℝ ℝ V ℝ (0 : Fin 1)).symm.toLinearMap.comp A.curryLeft
  ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).toLinearMap.comp
    L).toContinuousLinearMap
variable {n : ℕ} {M : Type*} [Qa M]
  [Qd (Qf ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
theorem iDO
    {W : Type*} [Qb W] [Qc ℝ W]
    {k : WithTop ℕ∞} {f : M → V →L[ℝ] W} {U : Set M} :
    Qg (𝓡 n) (𝓘(ℝ, V →L[ℝ] W)) k f U ↔
      ∀ v, Qg (𝓡 n) (𝓘(ℝ, W)) k (fun q ↦ f q v) U := by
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
    Qg (𝓡 n) (𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) k f U ↔
      ∀ v w, Qg (𝓡 n) (𝓘(ℝ, ℝ)) k (fun q ↦ f q v w) U := by
  rw [iDO]
  simp_rw [iDO]
end PoincareMT.aaE.Variation.Geometry
end
section
namespace PoincareMT
theorem oL0 (w0 : ℝ) (hw : 0 ≤ w0) :
    let c : ℝ := 2 + w0 / (2 * Real.pi)
    let T : ℝ := (c ^ 4 - 1) / 4
    0 ≤ T ∧
      w0 * Real.rpow ((1 + 4 * T) / (1 + 4 * (0 : ℝ))) ((3 : ℝ) / 4) +
        2 * Real.pi * Real.rpow (1 + 4 * (0 : ℝ)) ((1 : ℝ) / 4) *
          Real.rpow (1 + 4 * T) ((3 : ℝ) / 4) -
        2 * Real.pi * (1 + 4 * T) < 0 := by
  dsimp only
  set c : ℝ := 2 + w0 / (2 * Real.pi)
  set T : ℝ := (c ^ 4 - 1) / 4
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hc : 2 ≤ c := by
    dsimp [c]
    linarith [div_nonneg hw hpi.le]
  have hcpos : 0 < c := by linarith
  have hc4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith : 1 ≤ c)
  have lB : 1 + 4 * T = c ^ 4 := by
    dsimp [T]
    ring
  have aoK : (c ^ (4 : ℕ)) ^ ((3 : ℝ) / 4) = c ^ 3 := by
    rw [← Real.rpow_natCast_mul hcpos.le]
    norm_num
  constructor
  · exact div_nonneg (sub_nonneg.mpr hc4) (by norm_num : (0 : ℝ) ≤ 4)
  · simp only [Real.rpow_eq_pow, mul_zero, add_zero, div_one, Real.one_rpow,
      mul_one, lB, aoK]
    have hcw : 2 * Real.pi * c = 4 * Real.pi + w0 := by
      dsimp [c]
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hpi)]
      ring
    calc
      w0 * c ^ 3 + 2 * Real.pi * c ^ 3 - 2 * Real.pi * c ^ 4 =
          (w0 + 2 * Real.pi - 2 * Real.pi * c) * c ^ 3 := by ring
      _ = -(2 * Real.pi * c ^ 3) := by rw [hcw]; ring
      _ < 0 := neg_neg_of_pos (mul_pos hpi (pow_pos hcpos 3))
end PoincareMT
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace PoincareMT
noncomputable def gwY (r : ℝ → ℝ) (a w s : ℝ) : ℝ :=
  Real.exp (-(∫ v in a..s, r v / 2)) *
    (w - 2 * Real.pi * ∫ v in a..s, Real.exp (∫ x in a..v, r x / 2))
theorem u0K (r : ℝ → ℝ) (a w : ℝ) :
    gwY r a w a = w := by
  simp [gwY]
theorem u0L {r : ℝ → ℝ} {a b w : ℝ}
    (hab : a ≤ b) (hr : Qh r (Icc a b)) :
    Qk (gwY r a w)
      (-2 * Real.pi - r a / 2 * w) (Icc a b) a := by
  let : Fact (a ∈ Icc a b) := ⟨⟨le_rfl, hab⟩⟩
  have hc : Qh (fun x => r x / 2) (Icc a b) := hr.div_const 2
  have hi : Qy (fun x => r x / 2) volume a b :=
    hc.intervalIntegrable_of_Icc hab
  have hd : Qk (fun s => ∫ v in a..s, r v / 2)
      (r a / 2) (Icc a b) a :=
    intervalIntegral.integral_hasDerivWithinAt_right (by simp)
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc a)
      (hc a ⟨le_rfl, hab⟩)
  have hp : Qh (fun s => ∫ v in a..s, r v / 2) (Icc a b) := by
    simpa [uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc : a ∈ uIcc a b))
  have he := Real.continuous_exp.comp_continuousOn hp
  have hde : Qk
      (fun s => ∫ v in a..s, Real.exp (∫ x in a..v, r x / 2))
      1 (Icc a b) a := by
    simpa using intervalIntegral.integral_hasDerivWithinAt_right (a := a) (b := a)
      (by simp : IntervalIntegrable
        (fun v => Real.exp (∫ x in a..v, r x / 2)) volume a a)
      (he.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc a)
      (he a ⟨le_rfl, hab⟩)
  have aDT := hd.neg.exp.mul ((hasDerivWithinAt_const a (Icc a b) w).sub
    (hde.const_mul (2 * Real.pi)))
  simp only [Pi.neg_apply, Pi.sub_apply, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
    mul_zero, sub_zero, one_mul, zero_sub] at aDT
  have heq : -(r a / 2) * w + -(2 * Real.pi) = -2 * Real.pi - r a / 2 * w := by ring
  rw [heq] at aDT
  exact aDT
theorem u0A {r : ℝ → ℝ} {a b w : ℝ}
    (hab : a ≤ b) (hr : Qh r (Icc a b))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc a b, a < s → s < a + delta →
      (gwY r a w s - w) / (s - a) ≤
        -2 * Real.pi - r a / 2 * w + epsilon := by
  have h := (u0L (w := w) hab hr).limsup_slope_le
    (lt_add_of_pos_right _ hepsilon)
  rcases Metric.mem_nhdsWithin_iff.mp h with ⟨delta, hdelta, hball⟩
  refine ⟨delta, hdelta, ?_⟩
  intro s hs has hsd
  have dzG : s ∈ Metric.ball a delta := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr has)]
    linarith
  have hbound := hball ⟨dzG, hs, by simpa using ne_of_gt has⟩
  change slope (gwY r a w) a s < _ at hbound
  rw [slope_def_field, u0K] at hbound
  exact hbound.le
end PoincareMT
end
section
open Set
universe u v
namespace PoincareMT
def cH6 {J : Type u} [LinearOrder J] (events : Finset J)
    (a b : J) : Prop := a ≤ b ∧ Disjoint (↑events : Set J) (Ioc a b)
theorem cH6.refl {J : Type u} [LinearOrder J]
    (events : Finset J) (a : J) : cH6 events a a := by
  simp [cH6]
theorem cH6.trans {J : Type u} [LinearOrder J]
    {events : Finset J} {a b c : J}
    (hab : cH6 events a b) (hbc : cH6 events b c) :
    cH6 events a c := by
  refine ⟨hab.1.trans hbc.1, Set.disjoint_left.mpr ?_⟩
  intro t ht htc
  by_cases htb : t ≤ b
  · exact Set.disjoint_left.mp hab.2 ht ⟨htc.1, htb⟩
  · exact Set.disjoint_left.mp hbc.2 ht ⟨lt_of_not_ge htb, htc.2⟩
theorem u3f
    {J : Type u} [LinearOrder J] (zero : J) (hzero : ∀ t : J, zero ≤ t)
    (events : Finset J) (u3v : zero ∉ events)
    (before : ∀ s : J, s ∈ events → J)
    (u3w : ∀ s hs, before s hs < s)
    (U : J → Type v) (initial : U zero)
    (regular : ∀ a b, cH6 events a b → U a → U b)
    (u3x : ∀ a h x, regular a a h x = x)
    (u3y : ∀ a b c hab hbc x,
      regular b c hbc (regular a b hab x) =
        regular a c (hab.trans hbc) x)
    (event : ∀ s hs, U (before s hs) → U s) :
    ∃ sol : ∀ t, U t,
      sol zero = initial ∧
      (∀ a b h, regular a b h (sol a) = sol b) ∧
      (∀ s hs, sol s = event s hs (sol (before s hs))) := by
  classical
  let stages : Finset J := insert zero events
  let Stage := {t : J // t ∈ stages}
  let jAr (t : J) : Finset J := stages.filter (· ≤ t)
  have lkm (t : J) : (jAr t).Nonempty :=
    ⟨zero, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hzero t⟩⟩
  let last (t : J) : Stage :=
    ⟨(jAr t).max' (lkm t),
      (Finset.mem_filter.mp ((jAr t).max'_mem (lkm t))).1⟩
  have icV (t : J) : (last t).val ≤ t :=
    (Finset.mem_filter.mp ((jAr t).max'_mem (lkm t))).2
  have le_last (s : Stage) (t : J) (hst : s.val ≤ t) : s.val ≤ (last t).val :=
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨s.property, hst⟩)
  have u3z (s : Stage) : last s.val = s := by
    apply Subtype.ext
    exact le_antisymm (icV _) (le_last s s.val le_rfl)
  have gxb (t : J) : cH6 events (last t).val t := by
    refine ⟨icV t, Set.disjoint_left.mpr ?_⟩
    intro s hs hst
    have agz : s ∈ stages := Finset.mem_insert_of_mem hs
    exact (not_lt_of_ge (le_last ⟨s, agz⟩ t hst.2)) hst.1
  have gxc (s : Stage) (hs : s.val ≠ zero) : s.val ∈ events :=
    (Finset.mem_insert.mp s.property).resolve_left hs
  have hwf : WellFounded ((· < ·) : Stage → Stage → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  let seed : ∀ s : Stage, U s.val := hwf.fix fun s rec =>
    if hs : s.val = zero then hs.symm ▸ initial
    else event s.val (gxc s hs)
      (regular (last (before s.val (gxc s hs))).val
        (before s.val (gxc s hs)) (gxb _)
        (rec (last (before s.val (gxc s hs)))
          ((icV _).trans_lt (u3w s.val (gxc s hs)))))
  have lkn (s : Stage) (hs : s.val = zero) : seed s = hs.symm ▸ initial := by
    rw [show seed s = _ from hwf.fix_eq _ s]
    rw [dif_pos hs]
  have u3A (s : Stage) (hs : s.val ∈ events) :
      seed s = event s.val hs
        (regular (last (before s.val hs)).val (before s.val hs) (gxb _)
          (seed (last (before s.val hs)))) := by
    have hne : s.val ≠ zero := fun h => u3v (h ▸ hs)
    rw [show seed s = _ from hwf.fix_eq _ s]
    rw [dif_neg hne]
  let sol (t : J) : U t := regular (last t).val t (gxb t) (seed (last t))
  have oNk (a b : Stage) (h : a = b) (t : J)
      (ha : cH6 events a.val t)
      (hb : cH6 events b.val t) :
      regular a.val t ha (seed a) = regular b.val t hb (seed b) := by
    subst b
    rfl
  have oNl (s : Stage) : sol s.val = seed s := by
    exact (oNk (last s.val) s (u3z s) s.val
      (gxb s.val) (cH6.refl events s.val)).trans
        (u3x _ _ _)
  refine ⟨sol, ?_, ?_, ?_⟩
  · have h := oNl ⟨zero, Finset.mem_insert_self _ _⟩
    exact h.trans (lkn _ rfl)
  · intro a b hab
    have hl : last a = last b := by
      apply Subtype.ext
      apply le_antisymm
      · exact le_last (last a) b ((icV a).trans hab.1)
      · apply le_last (last b) a
        by_contra hn
        have hn' : a < (last b).val := lt_of_not_ge hn
        have hne : (last b).val ≠ zero := by
          intro h
          exact (not_lt_of_ge (hzero a)) (h ▸ hn')
        exact Set.disjoint_left.mp hab.2 (gxc (last b) hne)
          ⟨hn', icV b⟩
    dsimp only [sol]
    exact (u3y _ _ _ _ _ _).trans
      (oNk (last a) (last b) hl b
        ((gxb a).trans hab) (gxb b))
  · intro s hs
    exact (oNl ⟨s, Finset.mem_insert_of_mem hs⟩).trans
      (u3A ⟨s, Finset.mem_insert_of_mem hs⟩ hs)
end PoincareMT
end
section
open Set
open scoped ENNReal NNReal Topology
namespace Metric
theorem u5u
    {C N : Type*} [PseudoEMetricSpace C] [PseudoEMetricSpace N]
    {f : C → N} (hf : Topology.IsEmbedding f) {x : N} {c : C}
    {R r₀ r₁ ρ : ℝ≥0∞} {L : ℝ≥0}
    (hrange : range f = eball x R)
    (hcompact : Qq (closure (eball x R)))
    (hc : edist x (f c) ≤ r₀)
    (hbound : ∀ z, edist (f c) (f z) ≤ (L : ℝ≥0∞) * edist c z)
    (adr : r₀ + (L : ℝ≥0∞) * ρ ≤ r₁) (cQ : r₁ < R) :
    Qq (closure (eball c ρ)) := by
  have hsub : closedEBall x r₁ ⊆ eball x R :=
    fun _ hz => (mem_closedEBall.mp hz).trans_lt cQ
  have hK : Qq (closedEBall x r₁) :=
    hcompact.of_isClosed_subset isClosed_closedEBall (hsub.trans subset_closure)
  have hKr : closedEBall x r₁ ⊆ range f := by
    rw [hrange]
    exact hsub
  have hpre := hf.isInducing.isCompact_preimage' hK hKr
  apply hpre.of_isClosed_subset isClosed_closure
  intro z hz
  have hz' : z ∈ closedEBall c ρ :=
    (closure_minimal eball_subset_closedEBall isClosed_closedEBall) hz
  apply mem_closedEBall'.mpr
  calc
    edist x (f z) ≤ edist x (f c) + edist (f c) (f z) := edist_triangle _ _ _
    _ ≤ r₀ + (L : ℝ≥0∞) * ρ :=
      add_le_add hc ((hbound z).trans (mul_le_mul_right (mem_closedEBall'.mp hz') _))
    _ ≤ r₁ := adr
end Metric
end
section
open Set
open scoped Manifold ContDiff
theorem ContMDiffOn.lkR
    {E : Type*} [Qb E] [Qc ℝ E]
    {H : Type*} [Qa H] {I : Qe ℝ E H}
    {M : Type*} [Qa M] [Qd H M]
    {k : ENat} {f : ℝ → M} {U : Set ℝ} {a b : ℝ}
    (hf : Qg 𝓘(ℝ) I k f U) (hab : a ≤ b)
    (hU : IsOpen U) (hI : Icc a b ⊆ U) :
    ∃ g : ℝ → M, Qo 𝓘(ℝ) I k g ∧ EqOn g f (Icc a b) := by
  obtain ⟨la, ra, ha, hUa⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hI (left_mem_Icc.mpr hab)))
  obtain ⟨lb, rb, hb, hUb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (hI (right_mem_Icc.mpr hab)))
  have hVI : Icc a b ⊆ Ioo la rb := by
    intro t ht
    exact ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have hVU : Ioo la rb ⊆ U := by
    intro t ht
    by_cases hta : t < a
    · exact hUa ⟨ht.1, hta.trans ha.2⟩
    by_cases hbt : b < t
    · exact hUb ⟨hb.1.trans hbt, ht.2⟩
    exact hI ⟨le_of_not_gt hta, le_of_not_gt hbt⟩
  obtain ⟨φ, hzero, hone, hφ⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ) (n := k) isOpen_Ioo.isClosed_compl isClosed_Icc
      (disjoint_left.mpr (fun _ ht hi => ht (hVI hi)))
  let ρ : ℝ → ℝ := fun t => (1 - φ t) * a + φ t * t
  have hρ : Qo 𝓘(ℝ) 𝓘(ℝ) k ρ :=
    ((contMDiff_const.sub φ.contMDiff).mul contMDiff_const).add
      (φ.contMDiff.mul contMDiff_id)
  have hρV (t : ℝ) : ρ t ∈ Ioo la rb := by
    by_cases ht : t ∈ Ioo la rb
    · simpa only [ρ, smul_eq_mul] using
        (convex_Ioo la rb) (hVI (left_mem_Icc.mpr hab)) ht
          (sub_nonneg.mpr (hφ t).2) (hφ t).1 (sub_add_cancel 1 (φ t))
    · have hz : φ t = 0 := hzero ht
      simpa only [ρ, hz, sub_zero, one_mul, zero_mul, add_zero] using
        hVI (left_mem_Icc.mpr hab)
  refine ⟨f ∘ ρ, hf.comp_contMDiff hρ (fun t => hVU (hρV t)), ?_⟩
  intro t ht
  have ho : φ t = 1 := hone ht
  simp only [Function.comp_apply, ρ, ho, sub_self, zero_mul, one_mul, zero_add]
end
section
open Filter MeasureTheory
open scoped Topology
namespace MeasureTheory
theorem u5y {α : Type*} [Jn α]
    {μ : Measure α} {f : α → ℝ} {s : Set α} {a : ℝ}
    (hf : Measurable f) (hs : MeasurableSet s)
    (hint : Integrable (fun x => Real.exp (-f x / 2)) μ)
    (ha : ∀ x ∈ s, a ≤ f x) :
    IntegrableOn (fun x => Real.exp (-f x)) s μ ∧
      (∫ x in s, Real.exp (-f x) ∂μ) ≤
        Real.exp (-a / 2) * ∫ x, Real.exp (-f x / 2) ∂μ := by
  have hpoint (x : α) (hx : x ∈ s) :
      Real.exp (-f x) ≤ Real.exp (-a / 2) * Real.exp (-f x / 2) := by
    calc
      Real.exp (-f x) = Real.exp (-f x / 2) * Real.exp (-f x / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-a / 2) * Real.exp (-f x / 2) :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [ha x hx])) (Real.exp_pos _).le
  have aPA : IntegrableOn
      (fun x => Real.exp (-a / 2) * Real.exp (-f x / 2)) s μ :=
    (hint.const_mul _).integrableOn
  have cQ : IntegrableOn (fun x => Real.exp (-f x)) s μ := by
    apply aPA.mono' hf.neg.exp.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpoint x hx
  refine ⟨cQ, ?_⟩
  calc
    (∫ x in s, Real.exp (-f x) ∂μ) ≤
        ∫ x in s, Real.exp (-a / 2) * Real.exp (-f x / 2) ∂μ :=
      setIntegral_mono_on cQ aPA hs hpoint
    _ = Real.exp (-a / 2) * ∫ x in s, Real.exp (-f x / 2) ∂μ :=
      integral_const_mul _ _
    _ ≤ Real.exp (-a / 2) * ∫ x, Real.exp (-f x / 2) ∂μ :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hint (Filter.Eventually.of_forall
          (fun x => (Real.exp_pos (-f x / 2)).le))) (Real.exp_pos _).le
end MeasureTheory
namespace Real
theorem u5A (C p : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      C * Real.exp (-b / ε) ≤ Real.rpow ε p := by
  have hlim : Tendsto
      (fun ε : ℝ => C * (Real.rpow ε⁻¹ p * Real.exp (-b * ε⁻¹)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, Real.rpow_eq_pow] using tendsto_const_nhds.mul
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb).comp
        tendsto_inv_nhdsGT_zero)
  have cQ : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      C * (Real.rpow ε⁻¹ p * Real.exp (-b * ε⁻¹)) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨η, hη, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp cQ
  change 0 < η at hη
  refine ⟨η / 2, by linarith, ?_⟩
  intro ε hε hεη
  have hlt : C * (Real.rpow ε⁻¹ p * Real.exp (-b * ε⁻¹)) < 1 :=
    hbound ⟨hε, by linarith⟩
  have hid : C * (Real.rpow ε⁻¹ p * Real.exp (-b * ε⁻¹)) =
      (C * Real.exp (-b / ε)) / Real.rpow ε p := by
    simp only [Real.rpow_eq_pow, Real.inv_rpow hε.le, div_eq_mul_inv]
    ring
  rw [hid] at hlt
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hε p)).mp hlt.le
  simpa only [one_mul, Real.rpow_eq_pow] using h
end Real
end
section
open Set
open scoped Manifold ContDiff Topology
theorem IsLocalDiffeomorph.u5T
    {𝕜 : Type*} [Qn 𝕜]
    {E : Type*} [Qb E] [Qc 𝕜 E]
    {F : Type*} [Qb F] [Qc 𝕜 F]
    {H : Type*} [Qa H]
    {H' : Type*} [Qa H']
    {I : Qe 𝕜 E H} {J : Qe 𝕜 F H'}
    {M : Type*} [Qa M] [Qd H M] [Nonempty M]
    {N : Type*} [Qa N] [Qd H' N]
    {k : WithTop ℕ∞} {f : M → N}
    (hf : Qv I J k f) (hinj : Function.Injective f) :
    Qg J I k (Function.invFun f) (Set.range f) := by
  rintro _ ⟨x, rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply (hf x).localInverse_contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(hf x).localInverse.open_source.mem_nhds
    (hf x).localInverse_mem_source] with y hy
  apply hinj
  exact (Function.invFun_eq ⟨(hf x).localInverse y, (hf x).localInverse_right_inv hy⟩).trans
    ((hf x).localInverse_right_inv hy).symm
end
section
open MeasureTheory
open scoped BigOperators
variable {n : ℕ} {E : Type*} [Qb E] [Qc ℝ E]
theorem Module.Basis.u5Q
    (b : Module.Basis (Fin n) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (z : Fin n → ℝ) :
    B (b.equivFun.symm z) (b.equivFun.symm z) = ∑ i, z i ^ 2 := by
  simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul,
    sum_apply, smul_eq_mul]
  simp [hb, mul_ite, pow_two]
namespace MeasureTheory
variable [FiniteDimensional ℝ E] [Jn E] [BorelSpace E]
theorem oOm
    (b : Module.Basis (Fin n) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    {c : ℝ} (hc : 0 < c) :
    (∫ v, Real.exp (-c * B v v) ∂Measure.map b.equivFun.symm volume) =
      Real.rpow (Real.pi / c) ((n : ℝ) / 2) := by
  let e := b.equivFun.toContinuousLinearEquiv.symm
  change (∫ v, Real.exp (-c * B v v) ∂Measure.map e.toHomeomorph volume) = _
  rw [e.toHomeomorph.measurableEmbedding.integral_map]
  change (∫ z : Fin n → ℝ,
    Real.exp (-c * B (b.equivFun.symm z) (b.equivFun.symm z))) = _
  simp_rw [b.u5Q B hb]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := Qf ℝ (Fin n)) hc
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding] at h
  simpa [EuclideanSpace.real_norm_sq_eq] using h
theorem u5w
    (b : Module.Basis (Fin n) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun v => Real.exp (-c * B v v))
      (Measure.map b.equivFun.symm volume) := by
  by_contra h
  have hvalue := oOm b B hb hc
  rw [integral_undef h] at hvalue
  exact (ne_of_gt (Real.rpow_pos_of_pos (div_pos Real.pi_pos hc) _)) hvalue.symm
end MeasureTheory
end
section
open Filter Set
open scoped Topology
namespace Real
theorem u5O {v v' : ℝ → ℝ} {a b S : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : 0 ≤ S)
    (hv : Qh v (Icc 0 S))
    (hv' : ∀ s ∈ Ioo 0 S, Qs v (v' s) s)
    (hbound : ∀ s ∈ Ioo 0 S, v' s ≤ 2 * a * s * v s + 2 * b * s ^ 2) :
    ∀ s ∈ Icc 0 S,
      v s ≤ exp (a * s ^ 2) * (v 0 + (2 / 3 : ℝ) * b * s ^ 3) := by
  let f := fun s => exp (-a * s ^ 2) * v s - (2 / 3 : ℝ) * b * s ^ 3
  let f' := fun s => exp (-a * s ^ 2) * (v' s - 2 * a * s * v s) -
    2 * b * s ^ 2
  have hf : Qh f (Icc 0 S) := by
    dsimp [f]
    fun_prop
  have hf' (s : ℝ) (hs : s ∈ Ioo 0 S) : Qs f (f' s) s := by
    convert (((((hasDerivAt_id s).pow 2).const_mul (-a)).exp.mul (hv' s hs)).sub
      (((hasDerivAt_id s).pow 3).const_mul ((2 / 3 : ℝ) * b))) using 1 <;>
      first | rfl | (dsimp [f, f']; ring)
  have hf'_nonpos (s : ℝ) (hs : s ∈ Ioo 0 S) : f' s ≤ 0 := by
    have he : exp (-a * s ^ 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    have h₁ := mul_le_mul_of_nonneg_left (hbound s hs) (exp_pos (-a * s ^ 2)).le
    have h₂ := mul_le_mul_of_nonneg_right he
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb) (sq_nonneg s))
    dsimp [f']
    nlinarith
  have hanti : AntitoneOn f (Icc 0 S) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 S) hf
    · intro s hs
      exact (hf' s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt
    · intro s hs
      exact hf'_nonpos s (by simpa only [interior_Icc] using hs)
  intro s hs
  have h := hanti ⟨le_rfl, hS⟩ hs hs.1
  dsimp [f] at h
  norm_num at h
  have hstep : exp (-a * s ^ 2) * v s ≤ v 0 + (2 / 3 : ℝ) * b * s ^ 3 := by
    simpa only [neg_mul] using h
  have hcancel : exp (a * s ^ 2) * exp (-a * s ^ 2) = 1 := by
    rw [← exp_add]
    simp
  have hmul := mul_le_mul_of_nonneg_left hstep (exp_pos (a * s ^ 2)).le
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul
theorem u5P {q q' : ℝ → ℝ} {a b S : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : 0 ≤ S)
    (hq : Qh q (Icc 0 S)) (lkP : ∀ s ∈ Icc 0 S, 0 ≤ q s)
    (hq' : ∀ s ∈ Ioo 0 S, Qs q (q' s) s)
    (hbound : ∀ s ∈ Ioo 0 S,
      q' s ≤ 4 * a * s * q s + 4 * b * s ^ 2 * sqrt (q s)) :
    ∀ s ∈ Icc 0 S,
      sqrt (q s) ≤ exp (a * s ^ 2) * (sqrt (q 0) + (2 / 3 : ℝ) * b * s ^ 3) := by
  intro s hs
  have h3z (η : ℝ) (hη : 0 < η) :
      sqrt (q s) ≤ exp (a * s ^ 2) *
        (sqrt (q 0 + η ^ 2) + (2 / 3 : ℝ) * b * s ^ 3) := by
    have mo (t : ℝ) (ht : t ∈ Icc 0 S) : 0 < q t + η ^ 2 :=
      add_pos_of_nonneg_of_pos (lkP t ht) (sq_pos_of_pos hη)
    have hv' (t : ℝ) (ht : t ∈ Ioo 0 S) :
        Qs (fun t => sqrt (q t + η ^ 2))
          (q' t / (2 * sqrt (q t + η ^ 2))) t :=
      ((hq' t ht).add_const (η ^ 2)).sqrt (ne_of_gt (mo t (Ioo_subset_Icc_self ht)))
    have ckJ (t : ℝ) (ht : t ∈ Ioo 0 S) :
        q' t / (2 * sqrt (q t + η ^ 2)) ≤
          2 * a * t * sqrt (q t + η ^ 2) + 2 * b * t ^ 2 := by
      apply (div_le_iff₀ (mul_pos (by norm_num) (sqrt_pos.mpr
        (mo t (Ioo_subset_Icc_self ht))))).2
      have hqv : q t ≤ sqrt (q t + η ^ 2) ^ 2 := by
        rw [sq_sqrt (mo t (Ioo_subset_Icc_self ht)).le]
        nlinarith [sq_nonneg η]
      have hroot : sqrt (q t) ≤ sqrt (q t + η ^ 2) :=
        sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg η))
      have h₁ := mul_le_mul_of_nonneg_left hqv
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha) ht.1.le)
      have h₂ := mul_le_mul_of_nonneg_left hroot
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hb) (sq_nonneg t))
      nlinarith [hbound t ht]
    exact (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg η))).trans
      (u5O ha hb hS (hq.add continuousOn_const).sqrt
        hv' ckJ s hs)
  have hlim : Tendsto
      (fun η : ℝ => exp (a * s ^ 2) *
        (sqrt (q 0 + η ^ 2) + (2 / 3 : ℝ) * b * s ^ 3))
      (𝓝[>] (0 : ℝ))
      (𝓝 (exp (a * s ^ 2) * (sqrt (q 0) + (2 / 3 : ℝ) * b * s ^ 3))) := by
    have hc : ContinuousAt
        (fun η : ℝ => exp (a * s ^ 2) *
          (sqrt (q 0 + η ^ 2) + (2 / 3 : ℝ) * b * s ^ 3)) 0 := by
      fun_prop
    have ht : Tendsto
        (fun η : ℝ => exp (a * s ^ 2) *
          (sqrt (q 0 + η ^ 2) + (2 / 3 : ℝ) * b * s ^ 3)) (𝓝 (0 : ℝ))
        (𝓝 (exp (a * s ^ 2) * (sqrt (q 0) + (2 / 3 : ℝ) * b * s ^ 3))) := by
      simpa using hc.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact h3z η hη
end Real
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.Generalized.asS
theorem oOs (n : ℕ) (A : ℝ) :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 2 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ oB →
        Real.exp (2 * (n : ℝ) * epsilon) ≤ 4 / 3 ∧
        (2 / 3 : ℝ) * A * epsilon ^ 2 ≤ 1 / 16 := by
  have hf : ContinuousAt (fun e : ℝ => Real.exp (2 * (n : ℝ) * e)) 0 := by fun_prop
  have hg : ContinuousAt (fun e : ℝ => (2 / 3 : ℝ) * A * e ^ 2) 0 := by fun_prop
  have hf' : ∀ᶠ e : ℝ in 𝓝 0, Real.exp (2 * (n : ℝ) * e) < 4 / 3 :=
    hf (Iio_mem_nhds (by norm_num))
  have hg' : ∀ᶠ e : ℝ in 𝓝 0, (2 / 3 : ℝ) * A * e ^ 2 < 1 / 16 :=
    hg (Iio_mem_nhds (by norm_num))
  have hN := hf'.and hg'
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨min (1 / 2) (delta / 2), lt_min (by norm_num) (half_pos hdelta),
    min_le_left _ _, ?_⟩
  intro epsilon hepsilon aQs
  have bWZ : epsilon < delta :=
    (aQs.trans (min_le_right _ _)).trans_lt (half_lt_self hdelta)
  have hmem : epsilon ∈ Metric.ball (0 : ℝ) delta := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hepsilon] using bWZ
  exact ⟨(hball hmem).1.le, (hball hmem).2.le⟩
theorem u6w
    (n : ℕ) {A r epsilon q s : ℝ}
    (hA : 0 ≤ A) (hr : 0 < r) (hepsilon : 0 < epsilon)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 / (4 * Real.sqrt epsilon))
    (hs0 : 0 ≤ s) (hs : s ≤ Real.sqrt epsilon * r)
    (hexp : Real.exp (2 * (n : ℝ) * epsilon) ≤ 4 / 3)
    (clY : (2 / 3 : ℝ) * A * epsilon ^ 2 ≤ 1 / 16) :
    Real.exp (2 * (n : ℝ) * (r⁻¹) ^ 2 * s ^ 2) *
      (q + (2 / 3 : ℝ) * (A / r ^ 3) * s ^ 3) ≤
        5 / (12 * Real.sqrt epsilon) := by
  have hw := Real.sqrt_pos.mpr hepsilon
  have aek : (r⁻¹) ^ 2 * s ^ 2 ≤ epsilon := by
    calc
      _ ≤ (r⁻¹) ^ 2 * (Real.sqrt epsilon * r) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 2) (sq_nonneg _)
      _ = epsilon := by
        rw [mul_pow, Real.sq_sqrt hepsilon.le]
        field_simp
  have eHj : Real.exp (2 * (n : ℝ) * (r⁻¹) ^ 2 * s ^ 2) ≤ 4 / 3 := by
    apply (Real.exp_le_exp.mpr ?_).trans hexp
    nlinarith only [mul_le_mul_of_nonneg_left aek
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n))]
  have hq' : q * Real.sqrt epsilon ≤ 1 / 4 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hw)).mp hq
    linarith
  have hterm : (2 / 3 : ℝ) * (A / r ^ 3) * s ^ 3 * Real.sqrt epsilon ≤ 1 / 16 := by
    calc
      _ ≤ (2 / 3 : ℝ) * (A / r ^ 3) * (Real.sqrt epsilon * r) ^ 3 *
          Real.sqrt epsilon :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs 3) (by positivity)) hw.le
      _ = (2 / 3 : ℝ) * A * epsilon ^ 2 := by
        calc
          _ = (2 / 3 : ℝ) * A * ((Real.sqrt epsilon) ^ 2) ^ 2 := by
            field_simp
          _ = _ := by rw [Real.sq_sqrt hepsilon.le]
      _ ≤ _ := clY
  have am5 : 0 ≤ q + (2 / 3 : ℝ) * (A / r ^ 3) * s ^ 3 := by positivity
  apply (mul_le_mul_of_nonneg_right eHj am5).trans
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 12) hw)).mpr
  nlinarith only [hq', hterm]
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle ContinuousLinearMap
open scoped Manifold ContDiff Topology
variable {𝕜 E H M E' H' N EP HP P : Type*} [Qn 𝕜]
  [Qb E] [Qc 𝕜 E] [Qx E]
  [Qa H] {I : Qe 𝕜 E H}
  [Qa M] [Qd H M] [Qi I 1 M]
  [Qb E'] [Qc 𝕜 E']
  [Qa H'] {J : Qe 𝕜 E' H'}
  [Qa N] [Qd H' N] [Qi J 1 N]
  [Qb EP] [Qc 𝕜 EP]
  [Qa HP] {L : Qe 𝕜 EP HP}
  [Qa P] [Qd HP P]
  {m n : ℕ∞ω} {f : M → N} {x : M}
theorem ContMDiffAt.vFe
    (hf : Qr I J n f x) (hinv : (mfderiv I J f x).IsInvertible)
    (hmn : m + 1 ≤ n) :
    Qr I 𝓘(𝕜, E' →L[𝕜] E) m
      (fun y => inCoordinates E' (Ql J : N → Type _) E
        (Ql I : M → Type _) (f x) (f y) x y (mfderiv I J f y).inverse) x := by
  have hd : Qr I 𝓘(𝕜, E →L[𝕜] E') m
      (fun y => inCoordinates E (Ql I : M → Type _) E'
        (Ql J : N → Type _) x y (f x) (f y) (mfderiv I J f y)) x :=
    hf.mfderiv_const hmn
  have hi : Qr I 𝓘(𝕜, E' →L[𝕜] E) m
      (ContinuousLinearMap.inverse ∘ (fun y => inCoordinates E
        (Ql I : M → Type _) E' (Ql J : N → Type _)
        x y (f x) (f y) (mfderiv I J f y))) x := by
    apply ContMDiffAt.comp x _ hd
    apply ContDiffAt.contMDiffAt
    apply IsInvertible.contDiffAt_map_inverse
    rw [inCoordinates_eq (FiberBundle.mem_baseSet_trivializationAt' x)
      (FiberBundle.mem_baseSet_trivializationAt' (f x))]
    exact isInvertible_equiv.comp (hinv.comp isInvertible_equiv)
  apply hi.congr_of_eventuallyEq
  have hsrc := (trivializationAt E (Ql I : M → Type _) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)
  have aKg := hf.continuousAt.preimage_mem_nhds
    ((trivializationAt E' (Ql J : N → Type _) (f x)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (f x)))
  filter_upwards [hsrc, aKg] with y hy hfy
  simp only [Function.comp_apply]
  rw [inCoordinates_eq hfy hy, inCoordinates_eq hy hfy]
  simp only [inverse_equiv_comp, inverse_comp_equiv, ContinuousLinearEquiv.symm_symm]
  rfl
theorem ContMDiffWithinAt.vBO
    {b : P → M} {Y : ∀ z, Ql J (f (b z))} {S : Set P} {z : P}
    (hY : Je L J.tangent m
      (fun w => TotalSpace.mk' E' (f (b w)) (Y w)) S z)
    (hb : Je L I m b S z) (hf : Qr I J n f (b z))
    (hinv : (mfderiv I J f (b z)).IsInvertible) (hmn : m + 1 ≤ n) :
    Je L I.tangent m
      (fun w => TotalSpace.mk' E (b w) ((mfderiv I J f (b w)).inverse (Y w))) S z := by
  have hi := (hf.vFe hinv hmn).comp_contMDiffWithinAt z hb
  exact hi.clm_apply_of_inCoordinates hY hb
end
section
open scoped Manifold ContDiff Bundle
namespace Bundle
variable {B C EB EC HB HC F : Type*}
  [Qb EB] [Qc ℝ EB]
  [Qb EC] [Qc ℝ EC]
  [Qb F] [Qc ℝ F]
  [Qa HB] [Qa HC]
  {IB : Qe ℝ EB HB} {IC : Qe ℝ EC HC}
  [Qa B] [Qa C]
  [Qd HB B] [Qd HC C]
  {E : B → Type*} [∀ b, Nonempty (E b)]
  [∀ b, Qa (E b)] [Qa (TotalSpace F E)]
  [FiberBundle F E] {k : ℕ∞ω}
set_option backward.isDefEq.respectTransparency false in
theorem dR4
    (f : ContMDiffMap IC IB C B k) (v : ∀ z : C, E (f z))
    (S : Set C) (z : C) :
    Je IC (IC.prod 𝓘(ℝ, F)) k
        (fun w => TotalSpace.mk' F (E := (f : C → B) *ᵖ E) w (v w)) S z ↔
      Je IC (IB.prod 𝓘(ℝ, F)) k
        (fun w => TotalSpace.mk' F (f w) (v w)) S z := by
  rw [contMDiffWithinAt_section, contMDiffWithinAt_totalSpace]
  change Je IC 𝓘(ℝ, F) k
      (fun w => (trivializationAt F E (f z) (TotalSpace.mk' F (f w) (v w))).2) S z ↔
    Je IC IB k f S z ∧ _
  exact (and_iff_right (f.contMDiff z).contMDiffWithinAt).symm
end Bundle
end
section
open scoped Manifold
variable {𝕜 E H M : Type*} [Qn 𝕜]
  [Qb E] [Qc 𝕜 E]
  [Qa H] {I : Qe 𝕜 E H}
  [Qa M] [Qd H M]
set_option backward.isDefEq.respectTransparency false in
theorem oZu (F : 𝕜 × M → 𝕜)
    {γ : 𝕜 → M} {J : Set 𝕜} {s : 𝕜}
    (hF : Qp ((𝓘(𝕜, 𝕜)).prod I) (𝓘(𝕜, 𝕜)) F (s, γ s))
    (hγ : MDifferentiableWithinAt (𝓘(𝕜, 𝕜)) I γ J s)
    (hJ : UniqueDiffWithinAt 𝕜 J s) :
    Qk (fun r => F (r, γ r))
      (deriv (fun r => F (r, γ s)) s +
        mvfderiv I (fun p => F (s, p)) (γ s)
          (mfderivWithin (𝓘(𝕜, 𝕜)) I γ J s (1 : 𝕜))) J s := by
  have r7 := mdifferentiableWithinAt_id.prodMk hγ
  have hcomp := (hF.comp_mdifferentiableWithinAt s r7).differentiableWithinAt.hasDerivWithinAt
  have h := congrArg (fun L => L (1 : 𝕜))
    (mfderiv_comp_mfderivWithin s hF r7 hJ.uniqueMDiffWithinAt)
  rw [mfderivWithin_prodMk mdifferentiableWithinAt_id hγ hJ.uniqueMDiffWithinAt,
    mfderivWithin_id hJ.uniqueMDiffWithinAt] at h
  change mfderivWithin (𝓘(𝕜, 𝕜)) (𝓘(𝕜, 𝕜)) (fun r => F (r, γ r)) J s (1 : 𝕜) =
    mfderiv ((𝓘(𝕜, 𝕜)).prod I) (𝓘(𝕜, 𝕜)) F (s, γ s)
      ((1 : 𝕜), mfderivWithin (𝓘(𝕜, 𝕜)) I γ J s (1 : 𝕜)) at h
  erw [mfderiv_prod_eq_add_apply hF] at h
  have hscalar (f : 𝕜 → 𝕜) :
      mfderiv (𝓘(𝕜, 𝕜)) (𝓘(𝕜, 𝕜)) f s (1 : 𝕜) = deriv f s := by
    have hf := congrArg (fun L : 𝕜 →L[𝕜] 𝕜 => L 1)
      (mfderiv_eq_fderiv (𝕜 := 𝕜) (f := f) (x := s))
    exact hf.trans fderiv_apply_one_eq_deriv
  have ars (f : 𝕜 → 𝕜) :
      mfderivWithin (𝓘(𝕜, 𝕜)) (𝓘(𝕜, 𝕜)) f J s (1 : 𝕜) = derivWithin f J s := by
    exact congrArg (fun L : 𝕜 →L[𝕜] 𝕜 => L 1)
      (mfderivWithin_eq_fderivWithin (𝕜 := 𝕜) (f := f) (s := J) (x := s))
  dsimp only [Prod.fst, Prod.snd] at h
  rw [ars, hscalar] at h
  convert hcomp using 1 <;> first | rfl | exact h.symm
end
section
open scoped Manifold
variable {𝕜 E H M F : Type*} [Qn 𝕜]
  [Qb E] [Qc 𝕜 E]
  [Qa H] {I : Qe 𝕜 E H}
  [Qa M] [Qd H M]
  [Qb F] [Qc 𝕜 F]
set_option backward.isDefEq.respectTransparency false in
theorem oZF (f : 𝕜 × M → F)
    {γ : 𝕜 → M} {J : Set 𝕜} {s : 𝕜}
    (hf : Qp ((𝓘(𝕜, 𝕜)).prod I) (𝓘(𝕜, F)) f (s, γ s))
    (hγ : MDifferentiableWithinAt (𝓘(𝕜, 𝕜)) I γ J s)
    (hJ : UniqueDiffWithinAt 𝕜 J s) :
    Qk (fun r => f (r, γ r))
      (deriv (fun r => f (r, γ s)) s +
        mvfderiv I (fun p => f (s, p)) (γ s)
          (mfderivWithin (𝓘(𝕜, 𝕜)) I γ J s (1 : 𝕜))) J s := by
  have r7 := mdifferentiableWithinAt_id.prodMk hγ
  have hcomp := (hf.comp_mdifferentiableWithinAt s r7).differentiableWithinAt.hasDerivWithinAt
  have h := congrArg (fun L => L (1 : 𝕜))
    (mfderiv_comp_mfderivWithin s hf r7 hJ.uniqueMDiffWithinAt)
  rw [mfderivWithin_prodMk mdifferentiableWithinAt_id hγ hJ.uniqueMDiffWithinAt,
    mfderivWithin_id hJ.uniqueMDiffWithinAt] at h
  change mfderivWithin (𝓘(𝕜, 𝕜)) (𝓘(𝕜, F)) (fun r => f (r, γ r)) J s (1 : 𝕜) =
    mfderiv ((𝓘(𝕜, 𝕜)).prod I) (𝓘(𝕜, F)) f (s, γ s)
      ((1 : 𝕜), mfderivWithin (𝓘(𝕜, 𝕜)) I γ J s (1 : 𝕜)) at h
  erw [mfderiv_prod_eq_add_apply hf] at h
  have hderiv (g : 𝕜 → F) :
      mfderiv (𝓘(𝕜, 𝕜)) (𝓘(𝕜, F)) g s (1 : 𝕜) = deriv g s := by
    have hg := congrArg (fun L : 𝕜 →L[𝕜] F => L 1)
      (mfderiv_eq_fderiv (𝕜 := 𝕜) (f := g) (x := s))
    exact hg.trans fderiv_apply_one_eq_deriv
  have ars (g : 𝕜 → F) :
      mfderivWithin (𝓘(𝕜, 𝕜)) (𝓘(𝕜, F)) g J s (1 : 𝕜) = derivWithin g J s := by
    exact congrArg (fun L : 𝕜 →L[𝕜] F => L 1)
      (mfderivWithin_eq_fderivWithin (𝕜 := 𝕜) (f := g) (s := J) (x := s))
  dsimp only [Prod.fst, Prod.snd] at h
  rw [ars, hderiv] at h
  convert hcomp using 1 <;> first | rfl | exact h.symm
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.k6
variable {𝕜 : Type*} [Qn 𝕜]
  {E : Type*} [Qb E] [Qc 𝕜 E] [Qx E]
  {F : Type*} [Qb F] [Qc 𝕜 F]
theorem vFd {f : E → F} {g : F → E}
    {S : Set E} {T : Set F} (hS : UniqueDiffOn 𝕜 S)
    (hf : Qj 𝕜 ∞ f S) (hg : Qh g T)
    (hmap : MapsTo g T S) (hfg : ∀ y ∈ T, f (g y) = y)
    (hinv : ∀ z ∈ S, (fderivWithin 𝕜 f S z).IsInvertible) :
    Qj 𝕜 ∞ g T := by
  let D : F → F →L[𝕜] E := fun y =>
    ContinuousLinearMap.inverse (fderivWithin 𝕜 f S (g y))
  have hD (y : F) (hy : y ∈ T) : Jg g (D y) T y := by
    obtain ⟨e, he⟩ := hinv (g y) (hmap hy)
    have hfe : Jg f (e : E →L[𝕜] F) S (g y) := by
      rw [he]
      exact (hf.differentiableOn (by simp) _ (hmap hy)).hasFDerivWithinAt
    have hd := HasFDerivWithinAt.of_local_left_inverse
      ((hg y hy).tendsto_nhdsWithin hmap) hfe hy
      (eventually_nhdsWithin_of_forall hfg)
    simpa only [D, ← he, ContinuousLinearMap.inverse_equiv] using hd
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr hg
  | succ k ih =>
    have hf' : Qj 𝕜 k (fderivWithin 𝕜 f S) S :=
      hf.fderivWithin hS (by exact_mod_cast (le_top : (k + 1 : ℕ∞) ≤ ⊤))
    have hDs : Qj 𝕜 k D T := by
      intro y hy
      exact (hinv (g y) (hmap hy)).contDiffAt_map_inverse.comp_contDiffWithinAt y
        ((hf' (g y) (hmap hy)).comp y (ih y hy) hmap)
    rw [Nat.cast_succ]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).mpr
    intro y hy
    refine ⟨T, ?_, by simp, D, hD, hDs⟩
    simpa only [insert_eq_of_mem hy] using (self_mem_nhdsWithin : T ∈ 𝓝[T] y)
end PoincareMT.k6
end
section
open scoped Manifold ContDiff Bundle
variable {𝕜 E E' H M : Type*} [Qn 𝕜]
  [Qb E] [Qc 𝕜 E]
  [Qb E'] [Qc 𝕜 E']
  [Qa H] {I : Qe 𝕜 E' H}
  [Qa M] [Qd H M] [Qi I 1 M]
  {U : Set E} {α : E → M} {m k : ℕ∞ω}
theorem ContMDiffOn.gzW
    (hα : Qg (𝓘(𝕜, E)) I m α U) (hU : UniqueDiffOn 𝕜 U)
    (v : E) (hkm : k + 1 ≤ m) :
    Qg (𝓘(𝕜, E)) I.tangent k
      (fun s => Bundle.TotalSpace.mk' E' (α s)
        (mfderivWithin (𝓘(𝕜, E)) I α U s v)) U := by
  have hv : Qo (𝓘(𝕜, E)) (𝓘(𝕜, E)).tangent k
      (fun s : E => (⟨s, v⟩ : Jl (𝓘(𝕜, E)) E)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  exact (hα.contMDiffOn_tangentMapWithin hkm hU.uniqueMDiffOn).comp
    hv.contMDiffOn (fun _ hs => hs)
end
section
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace PoincareMT.k6
variable {E : Type*} [Qb E] [Qc ℝ E]
omit [Qc ℝ E] in
theorem vEa {d : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hd : MemLp d 2 (volume.restrict (Icc a b))) :
    (∫ s in a..b, ‖d s‖) ≤
      Real.sqrt (∫ s in a..b, ‖d s‖ ^ 2) * Real.sqrt (b - a) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun s => norm_nonneg (d s)))
    (ae_of_all _ (fun _ => (zero_le_one : (0 : ℝ) ≤ 1)))
    (by simpa using hd.norm) (memLp_const (1 : ℝ))
  simpa only [mul_one, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] using h
theorem o0a {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : Qh f (Icc a b)) (hdf : Jc ℝ f (Ioo a b))
    (hd : MemLp (deriv f) 2 (volume.restrict (Icc a b))) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * ∫ s in a..b, ‖deriv f s‖ ^ 2 := by
  have hi : Qy (fun s => ‖deriv f s‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hd.norm.integrable (by norm_num))
  have aWY := norm_sub_le_integral_of_norm_deriv_le_of_le hab hf hdf
    (ae_of_all _ (fun _ _ => le_rfl)) hi
  have hbound := aWY.trans (vEa hab hd)
  have zQ : 0 ≤ ∫ s in a..b, ‖deriv f s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hsq := sq_le_sq₀ (norm_nonneg (f b - f a)) (by positivity) |>.mpr hbound
  rw [mul_pow, Real.sq_sqrt zQ, Real.sq_sqrt (sub_nonneg.mpr hab), mul_comm] at hsq
  exact hsq
theorem jFN {f : ℝ → E} {a b s : ℝ}
    (hf : Qh f (Icc a b)) (hdf : Jc ℝ f (Ioo a b))
    (hd : MemLp (deriv f) 2 (volume.restrict (Icc a b))) (hs : s ∈ Icc a b) :
    ‖f b - f s‖ ^ 2 ≤ (b - s) * ∫ t in a..b, ‖deriv f t‖ ^ 2 := by
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have hder := hd.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h := o0a hs.2 (hf.mono hsub)
    (hdf.mono (Ioo_subset_Ioo hs.1 le_rfl)) hder
  have he : Qy (fun t => ‖deriv f t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hs.1.trans hs.2)).mpr
      ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd)
  exact h.trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
      (ae_of_all _ (fun _ => sq_nonneg _)) he) (sub_nonneg.mpr hs.2))
end PoincareMT.k6
end
section
namespace PoincareMT.k6
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem vDT
    (B₀ B₁ DBw : E →L[ℝ] E →L[ℝ] ℝ) (v d w : E)
    (V₀ V₁ DVw m K M : ℝ) (hm : 0 < m) (hK : 0 ≤ K) (hv : ‖v‖ ≤ M)
    (hsym : B₁ d v = B₁ v d) (hpos : m * ‖d‖ ^ 2 ≤ B₁ d d)
    (hstep : ‖B₁ - B₀‖ ≤ K * ‖w‖)
    (awd : ‖B₁ - B₀ - DBw‖ ≤ K * ‖w‖ ^ 2)
    (hV : -(K * ‖w‖ ^ 2) ≤ V₁ - V₀ - DVw) :
    m / 4 * ‖d‖ ^ 2 - (K * M ^ 2 / 2 + K + (K * M) ^ 2 / m) * ‖w‖ ^ 2 ≤
      (B₁ (v + d) (v + d) / 2 + V₁) - (B₀ v v / 2 + V₀) -
        (DBw v v / 2 + B₀ v d + DVw) := by
  have hM : 0 ≤ M := (norm_nonneg v).trans hv
  have mD : |(B₁ - B₀) v d| ≤ K * M * ‖w‖ * ‖d‖ := by
    calc
      _ = ‖(B₁ - B₀) v d‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B₁ - B₀‖ * ‖v‖ * ‖d‖ := (B₁ - B₀).le_opNorm₂ v d
      _ ≤ (K * ‖w‖) * M * ‖d‖ := by gcongr
      _ = _ := by ring
  have cYf : |(B₁ - B₀ - DBw) v v| ≤ K * M ^ 2 * ‖w‖ ^ 2 := by
    calc
      _ = ‖(B₁ - B₀ - DBw) v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B₁ - B₀ - DBw‖ * ‖v‖ * ‖v‖ := (B₁ - B₀ - DBw).le_opNorm₂ v v
      _ ≤ (K * ‖w‖ ^ 2) * M * M := by gcongr
      _ = _ := by ring
  have aRM : K * M * ‖w‖ * ‖d‖ ≤
      m / 4 * ‖d‖ ^ 2 + (K * M) ^ 2 / m * ‖w‖ ^ 2 := by
    have hcancel : (K * M) ^ 2 / m * m = (K * M) ^ 2 := div_mul_cancel₀ _ hm.ne'
    apply (mul_le_mul_iff_right₀ hm).mp
    nlinarith [sq_nonneg (m / 2 * ‖d‖ - K * M * ‖w‖)]
  have ae3S := (abs_le.mp mD).1
  have ae3T := (abs_le.mp cYf).1
  have hid : (B₁ (v + d) (v + d) / 2 + V₁) - (B₀ v v / 2 + V₀) -
      (DBw v v / 2 + B₀ v d + DVw) =
      B₁ d d / 2 + (B₁ - B₀) v d +
        (B₁ - B₀ - DBw) v v / 2 + (V₁ - V₀ - DVw) := by
    simp only [map_add, add_apply, sub_apply, hsym]
    ring
  rw [hid]
  linarith
end PoincareMT.k6
end
section
open Set
open scoped NNReal
namespace PoincareMT.k6
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F]
theorem oZ6 {S : Set E} {f : E → F}
    {f' : E → E →L[ℝ] F} {K : ℝ≥0} (hS : Convex ℝ S)
    (hf : ∀ z ∈ S, Jg f (f' z) S z)
    (zO : Jr K f' S) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y - f x - f' x (y - x)‖ ≤ (K : ℝ) * ‖y - x‖ ^ 2 := by
  have acW : segment ℝ x y ⊆ S := hS.segment_subset hx hy
  have hder : ∀ z ∈ segment ℝ x y,
      Jg (fun z => f z - f' x z) (f' z - f' x)
        (segment ℝ x y) z := by
    intro z hz
    exact ((hf z (acW hz)).mono acW).sub (f' x).hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ x y,
      ‖f' z - f' x‖ ≤ (K : ℝ) * ‖y - x‖ := by
    intro z hz
    exact (zO.norm_sub_le (acW hz) hx).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) K.coe_nonneg)
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hder hbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa only [map_sub, sub_sub_sub_comm, mul_assoc, ← pow_two] using h
end PoincareMT.k6
end
section
open Set
open scoped Topology
namespace PoincareMT.k6
variable {X E : Type*} [Qa X]
  [Qb E] [Qc ℝ E] [Jp E]
theorem vEu {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) (f : X → E) (hf : Qh f U)
    {V : Set E} (hV : IsOpen V) (hfx : f x ∈ V) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧
      ∃ S : Set E, Qq S ∧ Convex ℝ S ∧ S ⊆ V ∧ MapsTo f O S := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hfx)
  refine ⟨U ∩ f ⁻¹' Metric.ball (f x) r,
    hf.isOpen_inter_preimage hU Metric.isOpen_ball,
    ⟨hx, Metric.mem_ball_self hr⟩, inter_subset_left,
    Metric.closedBall (f x) r, isCompact_closedBall _ _, convex_closedBall _ _, hball, ?_⟩
  exact fun _ hy => Metric.ball_subset_closedBall hy.2
end PoincareMT.k6
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.k6
variable {A B C : Type*} [Qa A] [Qa B] [Qa C]
theorem luH {K : Set A} {U : Set B} {V : Set C}
    {f : A × B → C} (hK : Qq K) (hU : IsOpen U)
    (hf : Qh f (K ×ˢ U)) (hV : IsOpen V)
    {b : B} (hb : b ∈ U) (hcenter : ∀ a ∈ K, f (a, b) ∈ V) :
    ∃ N : Set B, IsOpen N ∧ b ∈ N ∧ N ⊆ U ∧ ∀ a ∈ K, ∀ y ∈ N, f (a, y) ∈ V := by
  obtain ⟨Ω, hΩ, heq⟩ := continuousOn_iff'.mp hf V hV
  have vEp (a : A) (ha : a ∈ K) : (a, b) ∈ Ω := by
    have hz : (a, b) ∈ f ⁻¹' V ∩ (K ×ˢ U) := ⟨hcenter a ha, ha, hb⟩
    rw [heq] at hz
    exact hz.1
  have iJ : ∀ᶠ y in 𝓝 b, ∀ a ∈ K, (a, y) ∈ Ω := by
    apply hK.eventually_forall_of_forall_eventually
    intro a ha
    exact (hΩ.preimage continuous_swap).mem_nhds (vEp a ha)
  obtain ⟨N, bqs, hN, hbN⟩ := mem_nhds_iff.mp iJ
  refine ⟨N ∩ U, hN.inter hU, ⟨hbN, hb⟩, inter_subset_right, ?_⟩
  intro a ha y hy
  have hz : (a, y) ∈ Ω ∩ (K ×ˢ U) := ⟨bqs hy.1 a ha, ha, hy.2⟩
  rw [← heq] at hz
  exact hz.1
end PoincareMT.k6
end
section
open Set
namespace PoincareMT.k6
theorem jwG {X : Type*} [Qa X]
    {γ : ℝ → X} {a b : ℝ} (hγ : Qh γ (Icc a b))
    {O : Set X} (hO : IsOpen O) (ha : γ a ∈ O)
    (eNm : ∃ s ∈ Icc a b, γ s ∉ O) :
    ∃ c ∈ Ioc a b, γ c ∉ O ∧ MapsTo γ (Ico a c) O ∧
      MapsTo γ (Icc a c) (closure O) := by
  let S := Icc a b ∩ γ ⁻¹' Oᶜ
  have hS : IsClosed S := hγ.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
  have hnon : S.Nonempty := by
    obtain ⟨s, hs, hsO⟩ := eNm
    exact ⟨s, hs, hsO⟩
  have hbound : BddBelow S := ⟨a, fun _ hs => hs.1.1⟩
  obtain ⟨hc, asM⟩ := hS.isLeast_csInf hnon hbound
  have hac : a < sInf S := lt_of_le_of_ne hc.1.1 (by
    intro h
    exact hc.2 (h ▸ ha))
  have hpre : MapsTo γ (Ico a (sInf S)) O := by
    intro s hs
    by_contra hnot
    exact (not_le_of_gt hs.2) (asM ⟨⟨hs.1, hs.2.le.trans hc.1.2⟩, hnot⟩)
  have hcont : Qh γ (closure (Ico a (sInf S))) := by
    rw [closure_Ico hac.ne]
    exact hγ.mono (Icc_subset_Icc le_rfl hc.1.2)
  refine ⟨sInf S, ⟨hac, hc.1.2⟩, hc.2, hpre, ?_⟩
  have hcl := hpre.closure_of_continuousOn hcont
  rwa [closure_Ico hac.ne] at hcl
end PoincareMT.k6
end
section
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace intervalIntegral
variable {E : Type*} [Qb E] [Qc ℝ E]
  {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
theorem vD1 {a b : ℝ} (hab : a ≤ b)
    {P : Set ℝ} (hP : IsOpen P) (L L' : ℝ × ℝ → E)
    (hL : Qh L (Icc a b ×ˢ P)) (hL' : Qh L' (Icc a b ×ˢ P))
    (hd : ∀ s ∈ Icc a b, ∀ v ∈ P, Qs (fun w => L (s, w)) (L' (s, v)) v)
    {v : ℝ} (hv : v ∈ P) :
    Qy (fun s => L' (s, v)) μ a b ∧
      Qs (fun w => ∫ s in a..b, L (s, w) ∂μ)
        (∫ s in a..b, L' (s, v) ∂μ) v := by
  have sO (w : ℝ) (hw : w ∈ P) : Qh (fun s => L (s, w)) (Icc a b) :=
    hL.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hw⟩)
  have c8R (w : ℝ) (hw : w ∈ P) : Qh (fun s => L' (s, w)) (Icc a b) :=
    hL'.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs, hw⟩)
  obtain ⟨l, r, _, iJ, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hP.mem_nhds hv)
  have hcompact : Qq (Icc a b ×ˢ Icc l r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hcompact.exists_bound_of_continuousOn
    (hL'.mono (prod_mono Subset.rfl hsub))
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w s => L (s, w)) (F' := fun w s => L' (s, w))
    (bound := fun _ => K) iJ ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hP.mem_nhds hv] with w hw
    exact ((sO w hw).intervalIntegrable_of_Icc hab).aestronglyMeasurable_restrict_uIoc
  · exact (sO v hv).intervalIntegrable_of_Icc hab
  · exact ((c8R v hv).intervalIntegrable_of_Icc hab).aestronglyMeasurable_restrict_uIoc
  · exact Eventually.of_forall (fun s hs w hw => hK (s, w)
      ⟨Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab] using hs), hw⟩)
  · exact Eventually.of_forall (fun s hs w hw => hd s
      (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hab] using hs)) w (hsub hw))
end intervalIntegral
end
section
open Set Filter
open scoped ContDiff Topology NNReal
namespace PoincareMT.k6
variable {E : Type*} [Qb E] [Qc ℝ E]
  {F : Type*} [Qb F] [Qc ℝ F]
theorem o0d {f : E → F} {S : Set E}
    (hSc : Convex ℝ S) (hS : UniqueDiffOn ℝ S) (hf : Qj ℝ 1 f S)
    {x : E} (hx : x ∈ S) (c : ℝ≥0) (hc : 0 < c) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ApproximatesLinearOn f (fderivWithin ℝ f S x) (U ∩ S) c := by
  let L := fderivWithin ℝ f S x
  let D : E → E →L[ℝ] F := fun y => fderivWithin ℝ f S y - L
  have hder (y : E) (hy : y ∈ S) :
      Jg (fun z => f z - L z) (D y) S y :=
    (hf.differentiableOn_one y hy).hasFDerivWithinAt.sub L.hasFDerivAt.hasFDerivWithinAt
  have hcont : ContinuousWithinAt D S x :=
    (hf.continuousOn_fderivWithin hS le_rfl x hx).sub continuousWithinAt_const
  have hzero : ‖D x‖₊ < c := by simpa only [D, L, sub_self, nnnorm_zero] using hc
  obtain ⟨V, hV, zO⟩ :=
    hSc.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt_of_nnnorm_lt
      (eventually_nhdsWithin_of_forall hder) hcont c hzero
  obtain ⟨U, hU, hxU, hUV⟩ := mem_nhdsWithin.mp hV
  exact ⟨U, hU, hxU, (zO.mono hUV).approximatesLinearOn⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
variable {E H M : Type*} [Qb E] [Qc ℝ E]
  [Qa H] {I : Qe ℝ E H}
  [Qa M] [Qd H M] [Qi I ∞ M]
  {γ : ℝ → M} {J : Set ℝ}
theorem vEi (hJ : IsOpen J)
    (hγ : MDifferentiableOn (𝓘(ℝ, ℝ)) I γ J) (k : ℕ)
    (hV : Qg (𝓘(ℝ, ℝ)) I.tangent k
      (fun t => Bundle.TotalSpace.mk' E (γ t)
        (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))) J) :
    Qg (𝓘(ℝ, ℝ)) I ((k : ℕ∞ω) + 1) γ J := by
  intro s hs
  let c := extChartAt I (γ s)
  let O := J ∩ γ ⁻¹' (chartAt H (γ s)).source
  have hO : IsOpen O := hγ.continuousOn.isOpen_inter_preimage hJ (chartAt H (γ s)).open_source
  have hsO : s ∈ O := ⟨hs, mem_chart_source H (γ s)⟩
  have hc : Qg I (𝓘(ℝ, E)) ∞ c (chartAt H (γ s)).source := contMDiffOn_extChartAt
  have hγd (t : ℝ) (ht : t ∈ O) : Qp (𝓘(ℝ, ℝ)) I γ t :=
    (hγ t ht.1).mdifferentiableAt (hJ.mem_nhds ht.1)
  have hcd (t : ℝ) (ht : t ∈ O) : Qp I (𝓘(ℝ, E)) c (γ t) :=
    ((hc _ ht.2).contMDiffAt ((chartAt H (γ s)).open_source.mem_nhds ht.2)).mdifferentiableAt
      (by simp)
  have jU : Jc ℝ (c ∘ γ) O :=
    fun t ht => ((hcd t ht).comp t (hγd t ht)).differentiableAt.differentiableWithinAt
  have htc := hc.contMDiffOn_tangentMapWithin (m := (k : ℕ∞ω))
    (by exact_mod_cast (le_top : (k : ℕ∞) + 1 ≤ ⊤))
    (chartAt H (γ s)).open_source.uniqueMDiffOn
  have fhB := (contMDiff_snd_tangentBundle_modelSpace E (𝓘(ℝ, E))).comp_contMDiffOn
    (htc.comp (hV.mono inter_subset_left) (fun _ ht => ht.2))
  have hderiv : Qj ℝ k (deriv (c ∘ γ)) O := by
    apply fhB.contDiffOn.congr
    intro t ht
    change deriv (c ∘ γ) t = mfderivWithin I (𝓘(ℝ, E)) c (chartAt H (γ s)).source (γ t)
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
    rw [mfderivWithin_of_mem_nhds ((chartAt H (γ s)).open_source.mem_nhds ht.2)]
    have hd := mfderiv_comp_apply t (hcd t ht) (hγd t ht) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at hd
    change deriv (c ∘ γ) t = _ at hd
    exact hd
  have l7 : Qj ℝ ((k : ℕ∞ω) + 1) (c ∘ γ) O :=
    (contDiffOn_succ_iff_deriv_of_isOpen hO).mpr ⟨jU, by simp, hderiv⟩
  exact (contMDiffAt_iff_target.mpr ⟨(hγd s hsO).continuousAt,
    (l7.contMDiffOn s hsO).contMDiffAt (hO.mem_nhds hsO)⟩).contMDiffWithinAt
theorem vEj (hJ : IsOpen J)
    (hγ : MDifferentiableOn (𝓘(ℝ, ℝ)) I γ J)
    (V : ℝ → ∀ q : M, Ql I q) {U : Set (ℝ × M)}
    (hV : Qg ((𝓘(ℝ, ℝ)).prod I) I.tangent ∞
      (fun z => Bundle.TotalSpace.mk' E z.2 (V z.1 z.2)) U)
    (r7 : ∀ t ∈ J, (t, γ t) ∈ U)
    (hderiv : ∀ t ∈ J, mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) = V t (γ t)) :
    Qg (𝓘(ℝ, ℝ)) I ∞ γ J := by
  rw [contMDiffOn_infty]
  intro k
  induction k with
  | zero => exact contMDiffOn_zero_iff.mpr hγ.continuousOn
  | succ k hk =>
    have hv := (hV.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).comp
      (contMDiffOn_id.prodMk hk) r7
    have adD : Qg (𝓘(ℝ, ℝ)) I.tangent k
        (fun t => Bundle.TotalSpace.mk' E (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))) J := by
      apply hv.congr
      intro t ht
      simp only [Function.comp_apply, id_eq, hderiv t ht]
    exact vEi hJ hγ k adD
end
section
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace PoincareMT.k6
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem oXZ {F : ℝ → E} {a b k : ℝ}
    (hab : a < b) (hF : Qy F volume a b) (hk : 0 < k) :
    Tendsto (fun d => ∫ s in a..(b - k * d), F s)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in a..b, F s)) := by
  have hi : IntegrableOn F (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hF
  have hcont := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hab.le] at hcont
  have hmap : Tendsto (fun d : ℝ => b - k * d) (𝓝[>] 0) (𝓝[Icc a b] b) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Jd (fun d : ℝ => b - k * d) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      simpa only [mul_zero, sub_zero] using
        (h.continuousAt (x := 0)).tendsto.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hab) hk)] with d hd
      have cQ := (lt_div_iff₀ hk).mp hd.2
      exact ⟨by nlinarith, by nlinarith [mul_pos hk hd.1]⟩
  exact (hcont b ⟨hab.le, le_rfl⟩).tendsto.comp hmap
theorem vEx {F : ℝ → E} {a b c : ℝ}
    (hF : Qy F volume a b) (hc : c ∈ Ioo a b) (k : ℝ) :
    Tendsto (fun d => ∫ s in (c - k * d)..b, F s)
      (𝓝 (0 : ℝ)) (𝓝 (∫ s in c..b, F s)) := by
  have hab : a ≤ b := (hc.1.trans hc.2).le
  have hi : IntegrableOn F (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hF
  have hcont := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hab] at hcont
  have h := (hcont c (Ioo_subset_Icc_self hc)).continuousAt (Icc_mem_nhds hc.1 hc.2)
  have hm : Jd (fun d : ℝ => c - k * d) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hmap : Tendsto (fun d : ℝ => c - k * d) (𝓝 0) (𝓝 c) := by
    simpa only [mul_zero, sub_zero] using (hm.continuousAt (x := 0)).tendsto
  exact h.tendsto.comp hmap
end PoincareMT.k6
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.k6
variable {P M : Type*} [Qa P] [Qa M]
theorem vBY {f : ℝ × P → M} {c : ℝ} {p : P}
    (hf : ContinuousAt f (c, p)) {V : Set M} (hV : IsOpen V) (hfp : f (c, p) ∈ V)
    {J : Set ℝ} (hJ : IsOpen J) (hc : c ∈ J) :
    ∃ N : Set P, IsOpen N ∧ p ∈ N ∧ ∃ χ : ℝ → ℝ, Jo ℝ ∞ χ ∧
      χ c = 1 ∧ tsupport χ ⊆ J ∧ ∀ s ∈ tsupport χ, ∀ q ∈ N, f (s, q) ∈ V := by
  obtain ⟨B, N, hB, hcB, hN, hpN, hsub⟩ :=
    mem_nhds_prod_iff'.mp (hf.preimage_mem_nhds (hV.mem_nhds hfp))
  obtain ⟨χ, hsupport, _, hχ, _, hχc⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) ((hB.inter hJ).mem_nhds ⟨hcB, hc⟩)
  exact ⟨N, hN, hpN, χ, hχ, hχc, fun _ hs => (hsupport hs).2,
    fun s hs q hq => hsub ⟨(hsupport hs).1, hq⟩⟩
end PoincareMT.k6
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.k6
theorem o0c {E : Type*} [Qa E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {a b : ℝ} (hab : a < b) {S : Set (E × ℝ)}
    (hS : S ∈ 𝓝[U ×ˢ Icc a b] (x, a)) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ d : ℝ, a < d ∧ d ≤ b ∧ V ×ˢ Icc a d ⊆ S := by
  rw [nhdsWithin_prod_eq, nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hS
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hS
  obtain ⟨V, asj, hV, hxV⟩ := mem_nhds_iff.mp (inter_mem hA (hU.mem_nhds hx))
  obtain ⟨N, hN, haN, hNB⟩ := mem_nhdsWithin.mp hB
  obtain ⟨l, u, ⟨hla, hau⟩, hln⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hN.mem_nhds haN)
  obtain ⟨d, had, hd⟩ := exists_between (lt_min hab hau)
  have hdb : d ≤ b := hd.le.trans (min_le_left _ _)
  refine ⟨V, hV, hxV, fun _ hy => (asj hy).2, d, had, hdb, ?_⟩
  intro z hz
  exact hAB ⟨(asj hz.1).1, hNB
    ⟨hln ⟨hla.trans_le hz.2.1, hz.2.2.trans_lt (hd.trans_le (min_le_right _ _))⟩,
      hz.2.1, hz.2.2.trans hdb⟩⟩
end PoincareMT.k6
end
section
open scoped ENNReal
namespace MeasureTheory
theorem vEh {α : Type*} [Jn α]
    {μ : Measure α} {S : Set α} {f : α → ℝ} {c V : ℝ}
    (hc : 0 ≤ c) (hf : IntegrableOn f S μ) (hμ : ENNReal.ofReal V ≤ μ S)
    (hbound : ∀ᵐ q ∂μ.restrict S, c ≤ f q) : c * V ≤ ∫ q in S, f q ∂μ := by
  have hf0 : 0 ≤ᵐ[μ.restrict S] f := hbound.mono (fun _ hq => hc.trans hq)
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hf0)).mp
  calc
    ENNReal.ofReal (c * V) = ENNReal.ofReal c * ENNReal.ofReal V :=
      ENNReal.ofReal_mul hc
    _ ≤ ENNReal.ofReal c * μ S := mul_le_mul_right hμ _
    _ = ∫⁻ _q in S, ENNReal.ofReal c ∂μ := by simp
    _ ≤ ∫⁻ q in S, ENNReal.ofReal (f q) ∂μ :=
      lintegral_mono_ae (hbound.mono (fun _ hq => ENNReal.ofReal_le_ofReal hq))
    _ = ENNReal.ofReal (∫ q in S, f q ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hf hf0).symm
end MeasureTheory
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.k6
theorem vB6 {C D : Set ℝ} {t : ℝ}
    (hC : OrdConnected C) (ht : t ∈ C)
    (hleft : (∃ a ∈ D, a < t) → ∃ a ∈ C, a < t)
    (hright : (∃ b ∈ D, t < b) → ∃ b ∈ C, t < b) : C ∈ 𝓝[D] t := by
  have hl : ∃ a < t, ∀ s ∈ D, a < s → s ≤ t → s ∈ C := by
    by_cases aeH : ∃ a ∈ D, a < t
    · obtain ⟨a, ha, hat⟩ := hleft aeH
      exact ⟨a, hat, fun _ _ has hst => hC.out ha ht ⟨has.le, hst⟩⟩
    · refine ⟨t - 1, by linarith, ?_⟩
      intro s hs _ hst
      have heq : s = t := le_antisymm hst (le_of_not_gt (fun hlt => aeH ⟨s, hs, hlt⟩))
      simpa only [heq] using ht
  have hr : ∃ b > t, ∀ s ∈ D, t ≤ s → s < b → s ∈ C := by
    by_cases hnext : ∃ b ∈ D, t < b
    · obtain ⟨b, hb, htb⟩ := hright hnext
      exact ⟨b, htb, fun _ _ hts hsb => hC.out ht hb ⟨hts, hsb.le⟩⟩
    · refine ⟨t + 1, by linarith, ?_⟩
      intro s hs hts _
      have heq : s = t := le_antisymm (le_of_not_gt (fun hlt => hnext ⟨s, hs, hlt⟩)) hts
      simpa only [heq] using ht
  obtain ⟨a, ha, hla⟩ := hl
  obtain ⟨b, hb, hrb⟩ := hr
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hb)]
    with s hs hab
  rcases le_total s t with hst | hts
  · exact hla s hs hab.1 hst
  · exact hrb s hs hts hab.2
end PoincareMT.k6
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology intervalIntegral
variable {E : Type*} [Qb E] [Qc ℝ E] [Qx E]
theorem ContinuousOn.lvg {a b : ℝ}
    (hab : a < b) {f : ℝ → E} (hf : Qh f (Icc a b))
    (af3 : ∀ ψ : ℝ → ℝ, Jo ℝ ∞ ψ → Jq ψ →
      tsupport ψ ⊆ Ioo a b → (∫ s in a..b, ψ s • f s) = 0) :
    EqOn f 0 (Icc a b) := by
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    ((hf.mono Ioo_subset_Icc_self).locallyIntegrableOn (μ := volume) measurableSet_Ioo)
    (fun ψ hψ hψc hψs => by
      rw [← intervalIntegral.integral_eq_integral_of_support_subset
        (f := fun s => ψ s • f s)
        ((Function.support_smul_subset_left ψ f).trans
          ((subset_tsupport ψ).trans (hψs.trans Ioo_subset_Ioc_self)))]
      exact af3 ψ hψ hψc hψs)
  have bZF : f =ᵐ[volume.restrict (Icc a b)] 0 := by
    change ∀ᵐ s ∂volume.restrict (Icc a b), f s = 0
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    exact hae
  exact Measure.eqOn_Icc_of_ae_eq volume hab.ne bZF hf continuousOn_const
end
section
open scoped Manifold
variable {E H M V W : Type*} [Qb E] [Qc ℝ E]
  [Qa H] {I : Qe ℝ E H}
  [Qa M] [Qd H M]
  [Qb V] [Qc ℝ V] [Qb W] [Qc ℝ W]
set_option backward.isDefEq.respectTransparency false in
theorem oZX {f : M → V →L[ℝ] W}
    {γ : ℝ → M} {v : ℝ → V} {s : ℝ} {k : V}
    (hf : Qp I 𝓘(ℝ, V →L[ℝ] W) f (γ s))
    (hγ : Qp 𝓘(ℝ) I γ s) (hv : Qs v k s) :
    Qs (fun r => f (γ r) (v r))
      (mvfderiv I (fun p => f p (v s)) (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) +
        f (γ s) k) s := by
  have hc := (hf.comp s hγ).differentiableAt.hasDerivAt
  have hconst := hc.clm_apply (hasDerivAt_const s (v s))
  have nT := ((hf.clm_apply (mdifferentiableAt_const (c := v s))).hasMFDerivAt.comp s
    hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change Qs (fun r => f (γ r) (v s))
    (mvfderiv I (fun p => f p (v s)) (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ))) s at nT
  have hd : deriv (f ∘ γ) s (v s) =
      mvfderiv I (fun p => f p (v s)) (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) := by
    simpa only [map_zero, add_zero] using hconst.unique nT
  convert! hc.clm_apply hv using 1
  exact congrArg (fun w => w + f (γ s) k) hd.symm
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.k6
theorem vAG
    {E F : Type*} [Qb E] [Qc ℝ E]
    [Qb F] [Qc ℝ F]
    {C U : Set E} (hU : IsOpen U) {ρ : E → ℝ} {f : E → F}
    (hρ : Jo ℝ ∞ ρ) (hf : Qj ℝ ∞ f (C ∩ U))
    (hsupport : tsupport ρ ⊆ U) : Qj ℝ ∞ (fun x => ρ x • f x) C := by
  intro x hx
  by_cases hs : x ∈ tsupport ρ
  · apply (hρ.contDiffAt.contDiffWithinAt.smul (hf x ⟨hx, hsupport hs⟩)).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hsupport hs)))
  · have heq : (fun x => ρ x • f x) =ᶠ[𝓝 x] fun _ => (0 : F) := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffWithinAt_const.congr_of_eventuallyEq
      (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds
end PoincareMT.k6
end
section
open Set
open scoped NNReal
namespace PoincareMT.k6
variable {E : Type*} [Qb E] [Qc ℝ E]
  {F : Type*} [Qb F] [Qc ℝ F] [FiniteDimensional ℝ F]
set_option backward.isDefEq.respectTransparency false in
theorem vEw
    {f : E × ℝ → F × ℝ} {L : (E × ℝ) ≃L[ℝ] (F × ℝ)}
    {S : Set (E × ℝ)} {c : ℝ≥0}
    (hf : ApproximatesLinearOn f (L : (E × ℝ) →L[ℝ] (F × ℝ)) S c)
    (hft : ∀ z ∈ S, (f z).2 = z.2) (hLt : ∀ z, (L z).2 = z.2)
    (hc : lipschitzExtensionConstant F * c <
      ‖(L.symm : (F × ℝ) →L[ℝ] (E × ℝ))‖₊⁻¹) :
    ∃ g : (E × ℝ) ≃ₜ (F × ℝ), EqOn f g S ∧ ∀ z, (g z).2 = z.2 := by
  have hsp : Jr c (fun z => (f z - L z).1) S := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro z hz w hw
    exact (norm_fst_le ((f z - L z) - (f w - L w))).trans
      ((lipschitzOnWith_iff_norm_sub_le.mp hf.lipschitzOnWith) hz hw)
  obtain ⟨u, hu, heq⟩ := hsp.extend_finite_dimension
  let g : E × ℝ → F × ℝ := fun z => L z + (u z, 0)
  have hgf : EqOn f g S := by
    intro z hz
    apply Prod.ext
    · change (f z).1 = (L z).1 + u z
      rw [← heq hz]
      change (f z).1 = (L z).1 + ((f z).1 - (L z).1)
      abel
    · change (f z).2 = (L z).2 + 0
      rw [add_zero, hft z hz, hLt z]
  have yJ : LipschitzWith (lipschitzExtensionConstant F * c)
      (fun z => (u z, (0 : ℝ))) := by
    simpa only [max_eq_left (zero_le : 0 ≤ lipschitzExtensionConstant F * c)] using
      hu.prodMk (LipschitzWith.const (0 : ℝ))
  have hg : ApproximatesLinearOn g (L : (E × ℝ) →L[ℝ] (F × ℝ)) univ
      (lipschitzExtensionConstant F * c) := by
    apply LipschitzOnWith.approximatesLinearOn
    rw [lipschitzOnWith_univ]
    convert! yJ using 1
    funext z
    exact add_sub_cancel_left (L z) (u z, 0)
  let : FiniteDimensional ℝ (E × ℝ) := L.symm.finiteDimensional
  exact ⟨hg.toHomeomorph g (Or.inr hc), hgf, fun z => by
    change (L z).2 + 0 = z.2
    rw [add_zero, hLt z]⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
variable {E H M : Type*} [Qb E] [Qc ℝ E]
  [Qa H] (I : Qe ℝ E H)
  [Qa M] [Qd H M] [Qi I ∞ M]
namespace VectorField
noncomputable def oX (x : M) (v : E) (y : M) : Ql I y :=
  (trivializationAt E (Ql I) x).symmL ℝ y v
theorem aXO (x : M) (v : E) :
    Qg I I.tangent ∞ (T% (oX I x v)) (chartAt H x).source := by
  let e := trivializationAt E (Ql I) x
  have hmap : Qg I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => (y, v)) e.baseSet := contMDiffOn_id.prodMk contMDiffOn_const
  apply (e.contMDiffOn_symm.comp hmap (fun y hy => e.mem_target.mpr hy)).congr
  intro y hy
  rw [show oX I x v y = e.symm y v from Trivialization.symmL_apply e hy v]
  exact e.mk_symm hy v
theorem ii8 {x y : M} (hy : y ∈ (chartAt H x).source) (v : E) :
    oX I x v y = mpullback I 𝓘(ℝ, E) (extChartAt I x) (fun _ => v) y := by
  symm
  have hy' : y ∈ (extChartAt I x).source := by simpa only [extChartAt_source] using hy
  apply (isInvertible_mfderiv_extChartAt (I := I) hy').inverse_apply_eq.mpr
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact ((trivializationAt E (Ql I) x).continuousLinearMapAt_symmL
    (R := ℝ) hy v).symm
variable [Qx E]
theorem dbP {x y : M} (hy : y ∈ (chartAt H x).source) (v w : E) :
    mlieBracket I (oX I x v) (oX I x w) y = 0 := by
  have htwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  let : Qi I (minSmoothness ℝ 2) M := IsManifold.of_le htwo
  have heq (z : E) : oX I x z =ᶠ[𝓝 y]
      mpullback I 𝓘(ℝ, E) (extChartAt I x) (fun _ => z) := by
    filter_upwards [(chartAt H x).open_source.mem_nhds hy] with p hp
    exact ii8 I hp z
  rw [(heq v).mlieBracket_vectorField_eq (heq w)]
  have hconst (z : E) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt
      (𝕜 := ℝ) (V := fun _ => z) (x := extChartAt I x y) (n := (1 : ℕ∞ω))).mpr
      contDiffAt_const).mdifferentiableAt one_ne_zero
  have lC : Qr I 𝓘(ℝ, E) ∞ (extChartAt I x) y :=
    contMDiffAt_extChartAt' (I := I) (n := ∞) hy
  rw [← mpullback_mlieBracket (hconst v) (hconst w) lC htwo]
  have hzero : mlieBracket 𝓘(ℝ, E) (fun _ : E => v) (fun _ : E => w) = 0 := by
    funext q
    change mlieBracketWithin 𝓘(ℝ, E) (fun _ => v) (fun _ => w) univ q = 0
    rw [mlieBracketWithin_eq_lieBracketWithin]
    simp [lieBracketWithin]
  rw [hzero, mpullback_zero]
  rfl
omit [Qx E] in
theorem vEd {x y : M} (hy : y ∈ (chartAt H x).source)
    (v : Ql I y) :
    oX I x (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v) y = v := by
  rw [oX, ← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact (trivializationAt E (Ql I) x).symmL_continuousLinearMapAt hy v
omit [Qx E] in
theorem lvD {γ : ℝ → M} {x : M} {s : ℝ}
    (hx : γ s ∈ (chartAt H x).source)
    (hγ : Qp 𝓘(ℝ) I γ s) :
    oX I x (deriv ((extChartAt I x) ∘ γ) s) (γ s) =
      mfderiv 𝓘(ℝ) I γ s (1 : ℝ) := by
  have hc := (contMDiffAt_extChartAt' (I := I) (n := ∞) hx).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply s hc hγ (1 : ℝ)
  have hderiv : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) ((extChartAt I x) ∘ γ) s (1 : ℝ) =
      deriv ((extChartAt I x) ∘ γ) s := by
    exact (congrArg (fun L : ℝ →L[ℝ] E => L 1)
      (mfderiv_eq_fderiv (f := (extChartAt I x) ∘ γ) (x := s))).trans
        fderiv_apply_one_eq_deriv
  have hd : deriv ((extChartAt I x) ∘ γ) s =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) := by
    exact hderiv.symm.trans h
  rw [hd]
  exact vEd I hx _
end VectorField
end
section
open Bundle
open scoped Topology
namespace PoincareMT.k6
theorem vBd {B : Type*} (F : Type*) (E : B → Type*)
    [Qa B] [Qa F] [∀ b, Qa (E b)]
    [Qa (TotalSpace F E)] [FiberBundle F E] [T2Space B] [T2Space F] :
    T2Space (TotalSpace F E) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hne
  by_cases hbase : x.proj = y.proj
  · let e := trivializationAt F E x.proj
    have hx : x ∈ e.source := e.mem_source.mpr (mem_baseSet_trivializationAt F E x.proj)
    have hy : y ∈ e.source := e.mem_source.mpr
      (hbase ▸ mem_baseSet_trivializationAt F E x.proj)
    have he : e x ≠ e y := fun h => hne (e.toOpenPartialHomeomorph.injOn hx hy h)
    exact (e.toOpenPartialHomeomorph.continuousAt hx).disjoint
      (disjoint_nhds_nhds.mpr he) (e.toOpenPartialHomeomorph.continuousAt hy)
  · exact (FiberBundle.continuous_proj F E).continuousAt.disjoint
      (disjoint_nhds_nhds.mpr hbase) (FiberBundle.continuous_proj F E).continuousAt
end PoincareMT.k6
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace FiberBundle
variable {E H M F : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa H] {I : Qe ℝ E H}
  [Qa M] [Qd H M] [Qi I ∞ M] [T2Space M]
  [Qb F] [Qc ℝ F] {V : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Qa (V x)]
  [Qa (Bundle.TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
theorem gzI {x : M} (v : V x) :
    ∃ W : (q : M) → V q,
      Qo I (I.prod 𝓘(ℝ, F)) ∞
        (fun q => Bundle.TotalSpace.mk' F q (W q)) ∧ W x = v := by
  obtain ⟨U, hU, hZ⟩ := exists_contMDiffOn_extend (I := I) (F := F) (k := ∞) v
  obtain ⟨O, hOU, hO, xQ⟩ := mem_nhds_iff.mp hU
  obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    (hO.mem_nhds xQ)
  have hW := f.contMDiff.contMDiffOn.smul_section_of_tsupport hO hf (hZ.mono hOU)
  refine ⟨fun q => f q • extend F v q, hW, ?_⟩
  change f x • extend F v x = v
  rw [f.eventuallyEq_one.eq_of_nhds, Pi.one_apply, one_smul, extend_apply_self]
end FiberBundle
end
section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
variable {𝕜 E H M F : Type*} [Qn 𝕜]
  [Qb E] [Qc 𝕜 E]
  [Qa H] {I : Qe 𝕜 E H}
  [Qa M] [Qd H M]
  [Qb F] [Qc 𝕜 F]
  {V : M → Type*} [Qa (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, Qa (V x)] [FiberBundle F V]
  [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
namespace Bundle.Trivialization
variable (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
  [MemTrivializationAtlas e]
theorem lv3
    {σ : ∀ x, V x} {x : M} (hx : x ∈ e.baseSet)
    (hσ : Qp I (I.prod 𝓘(𝕜, F)) (T% σ) x) :
    Qp I 𝓘(𝕜, F)
      (fun p => e.continuousLinearMapAt 𝕜 p (σ p)) x := by
  have h := (e.mdifferentiableAt_section_iff I σ hx).mp hσ
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with p hp
  exact e.continuousLinearMapAt_apply_of_mem 𝕜 hp (σ p)
noncomputable def jFS (σ : ∀ x, V x) (x : M) :
    Ql I x →L[𝕜] V x :=
  (e.symmL 𝕜 x).comp
    (mvfderiv I (fun p => e.continuousLinearMapAt 𝕜 p (σ p)) x)
variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
theorem lvJ :
    IsCovariantDerivativeOn F (e.jFS (I := I)) e.baseSet where
  add hσ hτ hx := by
    have hσc := e.lv3 hx hσ
    have hτc := e.lv3 hx hτ
    ext v
    simp only [jFS, Pi.add_apply, map_add,
      mvfderiv_fun_add hσc hτc, ContinuousLinearMap.comp_apply, add_apply]
  leibniz := by
    intro σ f x hσ hf hx
    have hσc := e.lv3 hx hσ
    ext v
    simp only [jFS, Pi.smul_apply', map_smul,
      mvfderiv_fun_smul hf hσc, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, map_add]
    rw [e.symmL_continuousLinearMapAt hx]
variable [Qx 𝕜] [FiniteDimensional 𝕜 F]
theorem jFF
    {cov : (∀ x, V x) → ∀ x, Ql I x →L[𝕜] V x}
    (hcov : IsCovariantDerivativeOn F cov e.baseSet)
    {σ : ∀ x, V x} {x : M} (hx : x ∈ e.baseSet)
    (hσ : Qp I (I.prod 𝓘(𝕜, F)) (T% σ) x)
    (v : Ql I x) :
    cov σ x v =
      e.symmL 𝕜 x (mvfderiv I (fun p => e.continuousLinearMapAt 𝕜 p (σ p)) x v) +
        hcov.difference e.lvJ x (σ x) v := by
  rw [IsCovariantDerivativeOn.difference_apply hcov
    e.lvJ hx hσ]
  simp only [sub_apply, jFS, ContinuousLinearMap.comp_apply]
  abel
end Bundle.Trivialization
end
section
open Set Filter
open scoped Manifold Topology
namespace PoincareMT.k6
variable {E H M : Type*} [Qb E] [Qc ℝ E]
  [Qa H] (IM : Qe ℝ E H)
  [Qa M] [Qd H M]
theorem vEy {k : WithTop ℕ∞} {a l c r : ℝ}
    (hlc : l < c) {f g : ℝ → M}
    (hf : Qg (𝓘(ℝ, ℝ)) IM k f (Icc a c))
    (hg : Qg (𝓘(ℝ, ℝ)) IM k g (Icc l r))
    (heq : EqOn f g (Icc l c)) :
    Qg (𝓘(ℝ, ℝ)) IM k (fun s => if s ≤ c then f s else g s) (Icc a r) := by
  have hleft : EqOn (fun s => if s ≤ c then f s else g s) f (Icc a c) :=
    fun s hs => if_pos hs.2
  have hright : EqOn (fun s => if s ≤ c then f s else g s) g (Icc l r) := by
    intro s hs
    by_cases hsc : s ≤ c
    · exact (if_pos hsc).trans (heq ⟨hs.1, hsc⟩)
    · exact if_neg hsc
  intro s hs
  by_cases hsc : s < c
  · have cA8 : s ∈ Icc a c := ⟨hs.1, hsc.le⟩
    apply ((hf s cA8).congr_of_mem hleft cA8).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio c, Iio_mem_nhds hsc, fun _ ht => ⟨ht.2.1, ht.1.le⟩⟩
  · have hcs : c ≤ s := le_of_not_gt hsc
    have eui : s ∈ Icc l r := ⟨hlc.le.trans hcs, hs.2⟩
    apply ((hg s eui).congr_of_mem hright eui).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi l, Ioi_mem_nhds (hlc.trans_le hcs), fun _ ht => ⟨ht.1.le, ht.2.2⟩⟩
end PoincareMT.k6
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.k6
theorem ija {a b t : ℝ} (hat : a < t) (htb : t ≤ b)
    {S : Set ℝ} (hS : S ∈ 𝓝[Icc a b] t) :
    ∃ c d : ℝ, a < c ∧ c < t ∧ t ≤ d ∧ d ≤ b ∧ Icc c d ⊆ S ∧
      Icc c d ∈ 𝓝[Icc a b] t := by
  obtain ⟨N, hN, htN, hNS⟩ := mem_nhdsWithin.mp hS
  obtain ⟨l, u, ⟨hlt, htu⟩, hln⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hN.mem_nhds htN)
  let c := (max a l + t) / 2
  let e := (t + u) / 2
  let d := min b e
  have hmt : max a l < t := max_lt hat hlt
  have hmc : max a l < c := by dsimp only [c]; linarith
  have hct : c < t := by dsimp only [c]; linarith
  have hac : a < c := (le_max_left _ _).trans_lt hmc
  have hlc : l < c := (le_max_right _ _).trans_lt hmc
  have hte : t < e := by dsimp only [e]; linarith
  have heu : e < u := by dsimp only [e]; linarith
  have htd : t ≤ d := le_min htb hte.le
  refine ⟨c, d, hac, hct, htd, min_le_left _ _, ?_, ?_⟩
  · intro s hs
    exact hNS ⟨hln ⟨hlc.trans_le hs.1, hs.2.trans_lt ((min_le_right _ _).trans_lt heu)⟩,
      hac.le.trans hs.1, hs.2.trans (min_le_left _ _)⟩
  · exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioo c e, Ioo_mem_nhds hct hte, fun s hs => ⟨hs.1.1.le, le_min hs.2.2 hs.1.2.le⟩⟩
theorem lu5 {a b c d t : ℝ} (hat : a < t) (htb : t ≤ b)
    (iJ : Icc c d ∈ 𝓝[Icc a b] t) : c < t := by
  obtain ⟨l, r, _, hlt, htr, _, hsub, _⟩ := ija hat htb iJ
  exact (hsub ⟨le_rfl, hlt.le.trans htr⟩).1.trans_lt hlt
end PoincareMT.k6
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace PoincareMT.k6
variable {E F : Type*} [Qb E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qc ℝ F]
theorem lv9 {C : Set ℝ} {U : Set E} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : Qj ℝ ∞ f (C ×ˢ U)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r > (0 : ℝ), ∃ g : ℝ × E → F,
      closedBall x₀ r ⊆ U ∧ Qj ℝ ∞ g (C ×ˢ univ) ∧
        EqOn g f (C ×ˢ closedBall x₀ r) := by
  obtain ⟨e, he, heU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let χ : ContDiffBump x₀ := {
    rIn := e / 4
    rOut := e / 2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith }
  let g : ℝ × E → F := fun z => χ z.2 • f z
  have hsupport : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    intro x hx
    apply heU
    have hd : dist x x₀ ≤ e / 2 := hx
    change dist x x₀ < e
    linarith
  have hχ : Jo ℝ ∞ (fun z : ℝ × E => χ z.2) := χ.contDiff.comp contDiff_snd
  have hlocal : Qj ℝ ∞ g (C ×ˢ U) := hχ.contDiffOn.smul hf
  have hg : Qj ℝ ∞ g (C ×ˢ univ) := by
    intro z hz
    by_cases hx : z.2 ∈ U
    · apply (hlocal z ⟨hz.1, hx⟩).mono_of_mem_nhdsWithin
      have hN : (univ : Set ℝ) ×ˢ U ∈ 𝓝 z :=
        (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with y hy hyU
      exact ⟨hy.1, hyU.2⟩
    · have hnot : z.2 ∉ tsupport χ := fun h => hx (hsupport h)
      have hzero : g =ᶠ[𝓝 z] fun _ => (0 : F) := by
        filter_upwards [continuousAt_snd.tendsto.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)] with y hy
        change χ y.2 • f y = 0
        simp only [hy, Pi.zero_apply, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hzero).contDiffWithinAt
  refine ⟨e / 4, by positivity, g, ?_, hg, ?_⟩
  · intro x hx
    apply heU
    have hd : dist x x₀ ≤ e / 4 := hx
    change dist x x₀ < e
    linarith
  · intro z hz
    change χ z.2 • f z = f z
    rw [χ.one_of_mem_closedBall hz.2, one_smul]
end PoincareMT.k6
end
section
open Set Filter
open scoped Manifold Topology
namespace PoincareMT.k6
variable {E F H M : Type*} [Qb E] [Qc ℝ E]
  [Qb F] [Qc ℝ F] [Qa H]
  (IM : Qe ℝ F H) [Qa M] [Qd H M]
theorem vEI {k : WithTop ℕ∞} {U : Set E} {a l c d : ℝ}
    (hlc : l < c) {f : E × ℝ → M}
    (hleft : Qg ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) IM k f (U ×ˢ Icc a c))
    (hright : Qg ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) IM k f (U ×ˢ Icc l d)) :
    Qg ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) IM k f (U ×ˢ Icc a d) := by
  intro z hz
  by_cases hzc : z.2 < c
  · apply (hleft z ⟨hz.1, hz.2.1, hzc.le⟩).mono_of_mem_nhdsWithin
    have iJ : {w : E × ℝ | w.2 < c} ∈ 𝓝 z :=
      (isOpen_Iio.preimage continuous_snd).mem_nhds hzc
    filter_upwards [mem_nhdsWithin_of_mem_nhds iJ, self_mem_nhdsWithin] with w hw hdom
    exact ⟨hdom.1, hdom.2.1, hw.le⟩
  · have hlz : l < z.2 := hlc.trans_le (le_of_not_gt hzc)
    apply (hright z ⟨hz.1, hlz.le, hz.2.2⟩).mono_of_mem_nhdsWithin
    have iJ : {w : E × ℝ | l < w.2} ∈ 𝓝 z :=
      (isOpen_Ioi.preimage continuous_snd).mem_nhds hlz
    filter_upwards [mem_nhdsWithin_of_mem_nhds iJ, self_mem_nhdsWithin] with w hw hdom
    exact ⟨hdom.1, hw.le, hdom.2.2⟩
end PoincareMT.k6
end
section
open Set Metric
open scoped ContDiff NNReal
namespace PoincareMT.k6
variable {E : Type*} [Qb E] [Qc ℝ E] [Jp E]
theorem vEU {a b : ℝ} (hab : a < b)
    {U : Set E} (hU : IsOpen U) (V : ℝ × E → E)
    (hV : Qj ℝ ∞ V (Icc a b ×ˢ U)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ A L K : ℝ≥0, 0 < A ∧ 0 < L ∧ closedBall x₀ (A : ℝ) ⊆ U ∧
      (∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ (A : ℝ), ‖V (t, x)‖ ≤ L) ∧
      ∀ t ∈ Icc a b, Jr K (fun x => V (t, x)) (closedBall x₀ (A : ℝ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let A : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  have hA : 0 < A := half_pos hr
  have hAU : closedBall x₀ (A : ℝ) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  let D := Icc a b ×ˢ U
  let S := Icc a b ×ˢ closedBall x₀ (A : ℝ)
  have hSD : S ⊆ D := prod_mono Subset.rfl hAU
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod hU.uniqueDiffOn
  have hS : Qq S := isCompact_Icc.prod (isCompact_closedBall x₀ (A : ℝ))
  obtain ⟨L₀, hL₀⟩ := hS.exists_bound_of_continuousOn (hV.continuousOn.mono hSD)
  obtain ⟨K₀, hK₀⟩ := hS.exists_bound_of_continuousOn
    ((hV.fderivWithin hD (m := ∞) (by simp)).continuousOn.mono hSD)
  let L : ℝ≥0 := ⟨|L₀| + 1, by positivity⟩
  let K : ℝ≥0 := ⟨|K₀|, abs_nonneg _⟩
  have hbound : ∀ z ∈ S, ‖fderivWithin ℝ V D z‖₊ ≤ K := by
    intro z hz
    exact_mod_cast (hK₀ z hz).trans (le_abs_self K₀)
  have zO : Jr K V S :=
    Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun z hz => ((hV z (hSD hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt.mono hSD)
      hbound ((convex_Icc a b).prod (convex_closedBall x₀ (A : ℝ)))
  refine ⟨A, L, K, hA, show (0 : ℝ) < |L₀| + 1 by positivity, hAU, ?_, ?_⟩
  · intro t ht x hx
    exact (hL₀ (t, x) ⟨ht, hx⟩).trans
      (show L₀ ≤ |L₀| + 1 by linarith [le_abs_self L₀])
  · intro t ht x hx y hy
    simpa only [Prod.edist_eq, edist_self,
      max_eq_right (show 0 ≤ edist x y from bot_le)] using
        zO (x := (t, x)) (y := (t, y)) ⟨ht, hx⟩ ⟨ht, hy⟩
end PoincareMT.k6
end
section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.k6
variable {E : Type*} [Qb E] [Qc ℝ E]
theorem vES {a b t₀ : ℝ} (hab : a < b)
    {U : Set E} (hU : IsOpen U) (V : ℝ × E → E)
    (hV : Qj ℝ ∞ V (Icc a b ×ˢ U))
    {f g : ℝ → E} (ht₀ : t₀ ∈ Icc a b) (hf₀ : f t₀ ∈ U)
    (hf : ∀ t ∈ Icc a b, Qk f (V (t, f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, Qk g (V (t, g t)) (Icc a b) t)
    (heq : f t₀ = g t₀) : f =ᶠ[𝓝[Icc a b] t₀] g := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (f t₀) hf₀
  let S := Icc a b ×ˢ ball (f t₀) r
  have hS : Convex ℝ S := (convex_Icc a b).prod (convex_ball _ _)
  have jyT : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod isOpen_ball.uniqueDiffOn
  have hVS : Qj ℝ ∞ V S := hV.mono (prod_mono Subset.rfl hball)
  have h₀S : (t₀, f t₀) ∈ S := ⟨ht₀, mem_ball_self hr⟩
  obtain ⟨K, Q, hQ, zO⟩ := hS.exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt
    (eventually_nhdsWithin_of_forall (fun z hz =>
      ((hVS z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt))
    ((hVS.fderivWithin jyT (m := ∞) (by simp)).continuousOn _ h₀S)
  have sO (t : ℝ) : Jr K (fun z => V (t, z)) {z | (t, z) ∈ Q} := by
    intro z hz w hw
    simpa only [Prod.edist_eq, edist_self,
      max_eq_right (show 0 ≤ edist z w from bot_le)] using zO hz hw
  obtain ⟨ε, hε, a1B⟩ := Metric.mem_nhdsWithin_iff.mp hQ
  have hfc : Qh f (Icc a b) := HasDerivWithinAt.continuousOn hf
  have hgc : Qh g (Icc a b) := HasDerivWithinAt.continuousOn hg
  have hfQ : ∀ᶠ t in 𝓝[Icc a b] t₀, (t, f t) ∈ Q := by
    filter_upwards [self_mem_nhdsWithin,
      (continuousWithinAt_id.prodMk (hfc t₀ ht₀)).preimage_mem_nhdsWithin
        (ball_mem_nhds (t₀, f t₀) hε),
      (hfc t₀ ht₀).preimage_mem_nhdsWithin (ball_mem_nhds (f t₀) hr)] with t ht htf hfr
    exact a1B ⟨htf, ht, hfr⟩
  have hgQ : ∀ᶠ t in 𝓝[Icc a b] t₀, (t, g t) ∈ Q := by
    have hp : ball (t₀, f t₀) ε ∈ 𝓝 (t₀, g t₀) := by
      rw [← heq]
      exact ball_mem_nhds _ hε
    have hb : ball (f t₀) r ∈ 𝓝 (g t₀) := by
      rw [← heq]
      exact ball_mem_nhds _ hr
    filter_upwards [self_mem_nhdsWithin,
      (continuousWithinAt_id.prodMk (hgc t₀ ht₀)).preimage_mem_nhdsWithin hp,
      (hgc t₀ ht₀).preimage_mem_nhdsWithin hb] with t ht htg hgr
    exact a1B ⟨htg, ht, hgr⟩
  obtain ⟨δ, hδ, z4⟩ := Metric.mem_nhdsWithin_iff.mp (hfQ.and hgQ)
  rw [Real.ball_eq_Ioo] at z4
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht htI
  rw [Real.ball_eq_Ioo] at ht
  by_cases horder : t₀ ≤ t
  · have ahG : Icc t₀ t ⊆ Ioo (t₀ - δ) (t₀ + δ) ∩ Icc a b := by
      intro r hr
      exact ⟨⟨by linarith [hr.1], hr.2.trans_lt ht.2⟩,
        ht₀.1.trans hr.1, hr.2.trans htI.2⟩
    have hsub : Icc t₀ t ⊆ Icc a b := fun r hr => (ahG hr).2
    exact ODE_solution_unique_of_mem_Icc_right (fun r _ => sO r)
      (hfc.mono hsub)
      (fun r hr => (hf r (hsub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hr.1, hr.2.trans_le htI.2⟩))
      (fun r hr => (z4 (ahG (Ico_subset_Icc_self hr))).1)
      (hgc.mono hsub)
      (fun r hr => (hg r (hsub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₀.1.trans hr.1, hr.2.trans_le htI.2⟩))
      (fun r hr => (z4 (ahG (Ico_subset_Icc_self hr))).2) heq ⟨horder, le_rfl⟩
  · have hle : t ≤ t₀ := (lt_of_not_ge horder).le
    have ahG : Icc t t₀ ⊆ Ioo (t₀ - δ) (t₀ + δ) ∩ Icc a b := by
      intro r hr
      exact ⟨⟨ht.1.trans_le hr.1, by linarith [hr.2]⟩,
        htI.1.trans hr.1, hr.2.trans ht₀.2⟩
    have hsub : Icc t t₀ ⊆ Icc a b := fun r hr => (ahG hr).2
    exact ODE_solution_unique_of_mem_Icc_left (fun r _ => sO r)
      (hfc.mono hsub)
      (fun r hr => (hf r (hsub (Ioc_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨htI.1.trans_lt hr.1, hr.2.trans ht₀.2⟩))
      (fun r hr => (z4 (ahG (Ioc_subset_Icc_self hr))).1)
      (hgc.mono hsub)
      (fun r hr => (hg r (hsub (Ioc_subset_Icc_self hr))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨htI.1.trans_lt hr.1, hr.2.trans ht₀.2⟩))
      (fun r hr => (z4 (ahG (Ioc_subset_Icc_self hr))).2) heq ⟨le_rfl, hle⟩
theorem lwf {a b t₀ : ℝ} (hab : a < b)
    {U : Set E} (hU : IsOpen U) (V : ℝ × E → E)
    (hV : Qj ℝ ∞ V (Icc a b ×ˢ U))
    {f g : ℝ → E} (hsrc : MapsTo f (Icc a b) U)
    (hf : ∀ t ∈ Icc a b, Qk f (V (t, f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc a b, Qk g (V (t, g t)) (Icc a b) t)
    (ht₀ : t₀ ∈ Icc a b) (heq : f t₀ = g t₀) : EqOn f g (Icc a b) := by
  let : Jf (Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let A : Set (Icc a b) := {t | f t = g t}
  have hfc : Qh f (Icc a b) := HasDerivWithinAt.continuousOn hf
  have hgc : Qh g (Icc a b) := HasDerivWithinAt.continuousOn hg
  have hclosed : IsClosed A := isClosed_eq hfc.domRestrict hgc.domRestrict
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hlocal := vES hab hU V hV t.property
      (hsrc t.property) hf hg ht
    exact (eventually_nhds_subtype_iff (Icc a b) t (fun r => f r = g r)).mpr hlocal
  have bFk : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨t₀, ht₀⟩, heq⟩
  intro t ht
  have hm : (⟨t, ht⟩ : Icc a b) ∈ A := by rw [bFk]; trivial
  exact hm
end PoincareMT.k6
end
section
open Set Filter Asymptotics
open scoped Topology ContDiff
namespace PoincareMT.k6
variable {P F : Type*} [Qb P] [Qc ℝ P]
  [Qb F] [Qc ℝ F] {a b : ℝ}
noncomputable def dbR (hab : a ≤ b) (Φ : P → C(Icc a b, F)) (z : P × ℝ) : F :=
  Φ z.1 (projIcc a b hab z.2)
omit [Qc ℝ P] [Qc ℝ F] in
theorem vE4 (hab : a ≤ b) {U : Set P}
    {Φ : P → C(Icc a b, F)} (hΦ : Qh Φ U) :
    Qh (dbR hab Φ) (U ×ˢ univ) := by
  have hπ : Jd (projIcc a b hab) := continuous_projIcc
  exact continuous_eval.comp_continuousOn
    ((hΦ.comp continuous_fst.continuousOn (fun _ hz => hz.1)).prodMk
      (hπ.comp continuous_snd).continuousOn)
variable [FiniteDimensional ℝ P]
theorem vE5 (hab : a ≤ b)
    {Φ : P → C(Icc a b, F)} {x : P} {A : P →L[ℝ] C(Icc a b, F)}
    (hΦ : Qu Φ A x) (t : Icc a b) {v : F}
    (ht : Qk (fun s => dbR hab Φ (x, s)) v
      (Icc a b) t.val) :
    Jg (dbR hab Φ)
      (((ContinuousMap.evalCLM (R := ℝ) t).comp A).coprod
        ((1 : ℝ →L[ℝ] ℝ).smulRight v)) (univ ×ˢ Icc a b) (x, t.val) := by
  let B : ℝ → P →L[ℝ] F := fun s => (ContinuousMap.evalCLM (R := ℝ)
    (projIcc a b hab s)).comp A
  have hB : Jd B := continuous_clm_apply.mpr fun h =>
    (A h).continuous.comp continuous_projIcc
  have hpt : projIcc a b hab t.val = t := projIcc_of_mem hab t.property
  have hBt : B t.val = (ContinuousMap.evalCLM (R := ℝ) t).comp A := by
    dsimp only [B]
    rw [hpt]
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  have hp := (hasFDerivAt_iff_isLittleO.mp hΦ).bound he
  have htime := ht.isLittleO.bound he
  have hb : ∀ᶠ s in 𝓝 t.val, ‖B s - B t.val‖ ≤ ε / 3 := by
    filter_upwards [hB.continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (B t.val) he)] with s hs
    exact (show ‖B s - B t.val‖ < ε / 3 by simpa only [Metric.mem_ball, dist_eq_norm] using hs).le
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  filter_upwards [tendsto_fst.eventually hp, tendsto_snd.eventually htime,
    tendsto_snd.eventually (hb.filter_mono nhdsWithin_le_nhds)] with z hz ht' hb'
  have hxnorm : ‖z.1 - x‖ ≤ ‖z - (x, t.val)‖ := by
    exact le_max_left _ _
  have eqJ : ‖z.2 - t.val‖ ≤ ‖z - (x, t.val)‖ := by
    exact le_max_right _ _
  have hr₁ : ‖Φ z.1 (projIcc a b hab z.2) - Φ x (projIcc a b hab z.2) -
      A (z.1 - x) (projIcc a b hab z.2)‖ ≤ (ε / 3) * ‖z - (x, t.val)‖ :=
    ((Φ z.1 - Φ x - A (z.1 - x)).norm_coe_le_norm _).trans
      (hz.trans (mul_le_mul_of_nonneg_left hxnorm he.le))
  have hr₂ : ‖A (z.1 - x) (projIcc a b hab z.2) - A (z.1 - x) t‖ ≤
      (ε / 3) * ‖z - (x, t.val)‖ := by
    have h := (B z.2 - B t.val).le_opNorm (z.1 - x)
    rw [hBt] at h
    exact h.trans (mul_le_mul (by simpa only [hBt] using hb') hxnorm (norm_nonneg _) he.le)
  have hr₃ : ‖Φ x (projIcc a b hab z.2) - Φ x t - (z.2 - t.val) • v‖ ≤
      (ε / 3) * ‖z - (x, t.val)‖ := by
    simp only [dbR, hpt] at ht'
    exact ht'.trans (mul_le_mul_of_nonneg_left eqJ he.le)
  have heq : dbR hab Φ z - dbR hab Φ (x, t.val) -
      (((ContinuousMap.evalCLM (R := ℝ) t).comp A).coprod
        ((1 : ℝ →L[ℝ] ℝ).smulRight v)) (z - (x, t.val)) =
      (Φ z.1 (projIcc a b hab z.2) - Φ x (projIcc a b hab z.2) -
        A (z.1 - x) (projIcc a b hab z.2)) +
      (A (z.1 - x) (projIcc a b hab z.2) - A (z.1 - x) t) +
      (Φ x (projIcc a b hab z.2) - Φ x t - (z.2 - t.val) • v) := by
    simp only [dbR, hpt, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      Prod.fst_sub, Prod.snd_sub]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    ((add_le_add (add_le_add hr₁ hr₂) hr₃).trans_eq (by ring)))
end PoincareMT.k6
end
section
open Set
open scoped Topology intervalIntegral
namespace PoincareMT.k6
variable {E : Type*} [Qb E] [Qc ℝ E]
  {a b : ℝ}
noncomputable def clc (t₀ : Icc a b) :
    C(Icc a b, E) →L[ℝ] C(Icc a b, E) := by
  let π : C(ℝ, Icc a b) := ⟨projIcc a b (t₀.property.1.trans t₀.property.2), continuous_projIcc⟩
  let L : C(Icc a b, E) →ₗ[ℝ] C(Icc a b, E) := {
    toFun := fun v => ⟨fun r => ∫ s in (t₀ : ℝ)..(r : ℝ), v (π s),
      (intervalIntegral.continuous_primitive
        (fun c d => (v.continuous.comp π.continuous).intervalIntegrable c d) t₀.val).comp
          continuous_subtype_val⟩
    map_add' := by
      intro v w
      ext r
      exact intervalIntegral.integral_add
        ((v.continuous.comp π.continuous).intervalIntegrable _ _)
        ((w.continuous.comp π.continuous).intervalIntegrable _ _)
    map_smul' := by
      intro c v
      ext r
      exact intervalIntegral.integral_smul c _ }
  refine L.mkContinuous (b - a) ?_
  intro v
  apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr
    (t₀.property.1.trans t₀.property.2)) (norm_nonneg v))).2
  intro r
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (t₀ : ℝ)) (b := (r : ℝ)) (fun s _ => v.norm_coe_le_norm (π s))
  have hdist : |(r : ℝ) - t₀.val| ≤ b - a := abs_le.mpr
    ⟨by linarith [r.property.1, t₀.property.2], by linarith [r.property.2, t₀.property.1]⟩
  exact hbound.trans ((mul_le_mul_of_nonneg_left hdist (norm_nonneg v)).trans_eq (mul_comm _ _))
theorem jqQ (t₀ : Icc a b) (v : C(Icc a b, E)) (r : Icc a b) :
    clc t₀ v r =
      ∫ s in (t₀ : ℝ)..(r : ℝ), v (projIcc a b (t₀.property.1.trans t₀.property.2) s) := rfl
theorem vER (t₀ : Icc a b) :
    ‖clc (E := E) t₀‖ ≤ b - a := by
  unfold clc
  exact LinearMap.mkContinuous_norm_le _ (sub_nonneg.mpr (t₀.property.1.trans t₀.property.2)) _
variable [Qx E]
theorem o0h (t₀ r : Icc a b) (v : C(Icc a b, E)) :
    Qk
      (fun s => clc t₀ v (projIcc a b (t₀.property.1.trans t₀.property.2) s))
      (v r) (Icc a b) r.val := by
  let π : C(ℝ, Icc a b) := ⟨projIcc a b (t₀.property.1.trans t₀.property.2), continuous_projIcc⟩
  have hd := ((v.continuous.comp π.continuous).integral_hasStrictDerivAt t₀.val r.val).hasDerivAt
  have hπ : π r.val = r := projIcc_of_mem (t₀.property.1.trans t₀.property.2) r.property
  dsimp only [Function.comp_def] at hd
  rw [hπ] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ r.property
  intro s hs
  rw [jqQ, projIcc_of_mem (t₀.property.1.trans t₀.property.2) hs]
  rfl
end PoincareMT.k6
end
section
open Set
namespace PoincareMT.k6
variable {P K F : Type*} [Qa P] [Qa K] [Qa F]
theorem o0m {U : Set P} (f : P × K → F)
    (hf : Qh f (U ×ˢ univ)) (fallback : C(K, F)) :
    ∃ Φ : P → C(K, F), Qh Φ U ∧ ∀ p ∈ U, ∀ k, Φ p k = f (p, k) := by
  classical
  let Φ : P → C(K, F) := fun p => if hp : p ∈ U then
    ⟨fun k => f (p, k), hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hp, mem_univ _⟩)⟩ else fallback
  have heq (p : P) (hp : p ∈ U) (k : K) : Φ p k = f (p, k) := by
    simp only [Φ, dif_pos hp, ContinuousMap.coe_mk]
  refine ⟨Φ, ContinuousMap.continuousOn_of_continuousOn_uncurry Φ ?_, heq⟩
  exact hf.congr (fun z hz => heq z.1 hz.1 z.2)
end PoincareMT.k6
end
section
namespace LinearMap.BilinForm
theorem vKM
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : Type*} [AddCommMonoid V] [Module ℝ V]
    [AddCommMonoid W] [Module ℝ W]
    (b : Module.Basis ι ℝ V) (c : Module.Basis ι ℝ W)
    (g : LinearMap.BilinForm ℝ W)
    (hc : ∀ i j, g (c i) (c j) = if i = j then 1 else 0)
    (A : V →ₗ[ℝ] W) :
    Real.sqrt (max 0 (Matrix.det (fun i j => g (A (b i)) (A (b j))))) =
      |Matrix.det (LinearMap.toMatrix b c A)| := by
  have hg : toMatrix c g = 1 := by
    ext i j
    simpa only [toMatrix_apply, Matrix.one_apply] using hc i j
  have hm : (fun i j => g (A (b i)) (A (b j))) =
      (LinearMap.toMatrix b c A).transpose * LinearMap.toMatrix b c A := by
    have h := toMatrix_comp c b g A A
    rw [hg, Matrix.mul_one] at h
    have heq : (fun i j => g (A (b i)) (A (b j))) = toMatrix b (g.comp A A) := by
      ext i j
      simp only [toMatrix_apply, comp_apply]
    exact heq.trans h
  have hd : Matrix.det (fun i j => g (A (b i)) (A (b j))) =
      Matrix.det (LinearMap.toMatrix b c A) ^ 2 := by
    rw [hm, Matrix.det_mul, Matrix.det_transpose, pow_two]
  rw [hd, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs]
end LinearMap.BilinForm
end
section
namespace PoincareMT.k6
theorem vKP
    {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ V) (B : LinearMap.BilinForm ℝ V) (C : V ≃ₗ[ℝ] V) :
    Real.sqrt (max 0 (Matrix.det (fun i j => B (C (b i)) (C (b j))))) =
      |LinearMap.det C.toLinearMap| *
        Real.sqrt (max 0 (Matrix.det (fun i j => B (b i) (b j)))) := by
  have hm := LinearMap.BilinForm.toMatrix_comp b b B C.toLinearMap C.toLinearMap
  have hd := congrArg Matrix.det hm
  simp only [Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix] at hd
  have hg : Matrix.det (fun i j => B (C (b i)) (C (b j))) =
      LinearMap.det C.toLinearMap ^ 2 * Matrix.det (fun i j => B (b i) (b j)) := by
    have hleft : (fun i j => B (C (b i)) (C (b j))) =
        LinearMap.BilinForm.toMatrix b (B.comp C.toLinearMap C.toLinearMap) := by
      ext i j
      simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply]
      rfl
    have hright : (fun i j => B (b i) (b j)) = LinearMap.BilinForm.toMatrix b B := by
      ext i j
      simp only [LinearMap.BilinForm.toMatrix_apply]
    rw [hleft, hright, hd]
    ring
  rw [hg]
  have hmax : max 0 (LinearMap.det C.toLinearMap ^ 2 *
      Matrix.det (fun i j => B (b i) (b j))) =
      LinearMap.det C.toLinearMap ^ 2 * max 0 (Matrix.det (fun i j => B (b i) (b j))) := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
  rw [hmax, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
end PoincareMT.k6
end
section
namespace Module.Basis
variable {ι : Type*} [Fintype ι] {V : Type*}
  [AddCommGroup V] [Module ℝ V] [Qa V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
noncomputable def bTr (b : Module.Basis ι ℝ V) :
    Qf ℝ ι ≃L[ℝ] V :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).trans
    b.equivFun.symm.toContinuousLinearEquiv
theorem o2w (b : Module.Basis ι ℝ V) (i : ι) :
    b.bTr (EuclideanSpace.basisFun ι ℝ i) = b i := by
  classical
  change b.equivFun.symm (WithLp.ofLp (EuclideanSpace.basisFun ι ℝ i)) = b i
  apply b.equivFun.injective
  ext j
  simp [Module.Basis.equivFun_self]
theorem o2E [Jn V] [BorelSpace V]
    (b : Module.Basis ι ℝ V) :
    MeasureTheory.Measure.map b.bTr MeasureTheory.volume =
      MeasureTheory.Measure.map b.equivFun.symm MeasureTheory.volume := by
  change MeasureTheory.Measure.map (b.equivFun.symm ∘ WithLp.ofLp)
    MeasureTheory.volume = _
  have hm : Measurable (b.equivFun.symm : (ι → ℝ) → V) :=
    b.equivFun.symm.toContinuousLinearEquiv.continuous.measurable
  rw [← MeasureTheory.Measure.map_map hm
    (PiLp.volume_preserving_ofLp ι).measurable,
    (PiLp.volume_preserving_ofLp ι).map_eq]
theorem lxu [Jn V] [BorelSpace V]
    {F : Type*} [Qb F] (b : Module.Basis ι ℝ V)
    (f : V → F) (S : Set V) :
    MeasureTheory.IntegrableOn f S
        (MeasureTheory.Measure.map b.equivFun.symm MeasureTheory.volume) ↔
      MeasureTheory.IntegrableOn (f ∘ b.bTr)
        (b.bTr ⁻¹' S) MeasureTheory.volume := by
  let e := b.bTr.toHomeomorph.toMeasurableEquiv
  rw [← b.o2E]
  change MeasureTheory.Integrable f
    ((MeasureTheory.volume.map e).restrict S) ↔
      MeasureTheory.Integrable (f ∘ e) (MeasureTheory.volume.restrict (e ⁻¹' S))
  rw [e.restrict_map, MeasureTheory.integrable_map_equiv]
theorem lxv [Jn V] [BorelSpace V]
    {F : Type*} [Qb F] [Qc ℝ F]
    (b : Module.Basis ι ℝ V) (f : V → F) (S : Set V) :
    (∫ y in S, f y ∂MeasureTheory.Measure.map b.equivFun.symm MeasureTheory.volume) =
      ∫ z in b.bTr ⁻¹' S, (f ∘ b.bTr) z := by
  let e := b.bTr.toHomeomorph.toMeasurableEquiv
  rw [← b.o2E]
  change (∫ y, f y ∂(MeasureTheory.volume.map e).restrict S) =
    ∫ z, f (e z) ∂MeasureTheory.volume.restrict (e ⁻¹' S)
  rw [e.restrict_map, MeasureTheory.integral_map_equiv]
end Module.Basis
end
section
namespace PoincareMT.k6
theorem vyO {t : ℝ} (ht : 0 < t)
    (n L R K A B C : ℝ)
    (hA : A = R - L / t + K / (2 * t * Real.sqrt t))
    (hC : C = L / t - K / (t * Real.sqrt t) - R) :
    let d := n / (2 * t) - R - K / (2 * t * Real.sqrt t) - B
    (A + B - (n / 2 - L) / t = -d) ∧
      (A - B + C - R + n / (2 * t) = d) ∧
      (2 * B - C + R + (L - n) / t = -2 * d) := by
  dsimp only
  rw [hA, hC]
  constructor
  · field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']
    ring
  constructor
  · field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']
    ring
  · field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']
    ring
end PoincareMT.k6
end
section
namespace Poincare.bY.ad8
lemma phA
    {q u w C α δ : ℝ} (hδ : 0 < δ)
    (hα : C + C ^ 2 / (2 * δ) < α)
    (jG : -C * w ^ 2 - C * u * w ≤ q)
    (hnonzero : u ≠ 0 ∨ w ≠ 0) :
    0 < q + α * w ^ 2 + δ * u ^ 2 := by
  have o8 : C ^ 2 < (α - C) * (2 * δ) :=
    (div_lt_iff₀ (mul_pos (by norm_num) hδ)).mp (by linarith only [hα])
  have hbound :
      ((2 * δ * (α - C) - C ^ 2) * w ^ 2 + δ ^ 2 * u ^ 2) ≤
        2 * δ * (q + α * w ^ 2 + δ * u ^ 2) := by
    have h := mul_le_mul_of_nonneg_left jG hδ.le
    nlinarith only [h, sq_nonneg (δ * u - C * w)]
  have mo : 0 < (2 * δ * (α - C) - C ^ 2) * w ^ 2 + δ ^ 2 * u ^ 2 := by
    rcases hnonzero with hu | hw
    · have hp := mul_pos (sq_pos_of_pos hδ) (sq_pos_of_ne_zero hu)
      have hn := mul_nonneg (show 0 ≤ 2 * δ * (α - C) - C ^ 2 by linarith)
        (sq_nonneg w)
      linarith only [hp, hn]
    · have hp := mul_pos (show 0 < 2 * δ * (α - C) - C ^ 2 by linarith)
        (sq_pos_of_ne_zero hw)
      have hn := mul_nonneg (sq_nonneg δ) (sq_nonneg u)
      linarith only [hp, hn]
  exact pos_of_mul_pos_right (mo.trans_le hbound) (by positivity)
lemma lGV
    {C ε δ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioc 0 t₀,
      ∀ q u w α ψ : ℝ,
        -C * w ^ 2 - C * u * w ≤ q → u ≠ 0 ∨ w ≠ 0 →
        ε / t ≤ α → δ ≤ ψ → 0 < q + α * w ^ 2 + ψ * u ^ 2 := by
  let B := C + C ^ 2 / (2 * δ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨ε / B, div_pos hε hB, ?_⟩
  intro t ht q u w α ψ jG hnonzero hα hψ
  have hBt : B * t ≤ ε := by
    have h := (le_div_iff₀ hB).mp ht.2
    linarith only [h]
  have hBα : B ≤ α := ((le_div_iff₀ ht.1).mpr hBt).trans hα
  have hp := phA hδ
    (show C + C ^ 2 / (2 * δ) < α by dsimp [B] at hBα; linarith)
    jG hnonzero
  have hψu := mul_le_mul_of_nonneg_right hψ (sq_nonneg u)
  linarith only [hp, hψu]
end Poincare.bY.ad8
end
section
open scoped BigOperators Kronecker
open Matrix
namespace Poincare.bY.ad8
variable {I : Type*} [Fintype I]
lemma wyA {A : Matrix I I ℝ}
    (hA : A.PosSemidef) (K : Matrix I I ℝ) :
    0 ≤ ∑ i, ∑ k, ∑ j, ∑ l, K i k * (A i j * A k l) * K j l := by
  have h := (hA.kronecker hA).dotProduct_mulVec_nonneg
    (fun ik : I × I => K ik.1 ik.2)
  simpa only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply,
    star_trivial, Matrix.kronecker_apply, Finset.mul_sum, mul_assoc] using h
lemma wyB
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef) :
    0 ≤ 2 * (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b) -
      2 * (∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b) +
      8 * (∑ a, ∑ c, ∑ b, ∑ d, ∑ e, R a c d e * P c b e * U a b * W d) +
      4 * (∑ a, ∑ c, ∑ b, ∑ d, ∑ e, ∑ f,
        R a c d e * R b c f e * U a b * U d f) := by
  classical
  let A : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ := Matrix.fromBlocks
    (fun ac bd => R ac.1 ac.2 bd.1 bd.2) (fun ac d => P ac.1 ac.2 d)
    (fun c bd => P bd.1 bd.2 c) M
  let K : Matrix ((I × I) ⊕ I) ((I × I) ⊕ I) ℝ := Matrix.fromBlocks
    (fun ac bd => if ac.2 = bd.2 then -2 * U ac.1 bd.1 else 0)
    (fun ac d => if ac.2 = d then W ac.1 else 0)
    (fun c bd => if c = bd.2 then -W bd.1 else 0) 0
  have h := wyA (A := A) hQ K
  simp only [A, K, Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  dsimp [Matrix.fromBlocks] at h
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_add_distrib,
    Finset.sum_const_zero, add_zero, Finset.sum_ite_eq,
    Finset.sum_ite_irrel, Finset.mem_univ, if_true, ite_self] at h
  have h2 :
      (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
        -2 * U a b * (P a c d * R b c e d) * -W e) =
      (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
        -2 * U a b * (R a c d e * P b c e) * W d) := by
    let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
      { toFun := fun (a, c, b, d, e) => (b, c, a, e, d)
        invFun := fun (a, c, b, d, e) => (b, c, a, e, d)
        left_inv := by rintro ⟨a, c, b, d, e⟩; rfl
        right_inv := by rintro ⟨a, c, b, d, e⟩; rfl }
    have he := Fintype.sum_equiv σ
      (fun (a, c, b, d, e) => -2 * U a b * (P a c d * R b c e d) * -W e)
      (fun (a, c, b, d, e) => -2 * U a b * (R a c d e * P b c e) * W d)
      (by rintro ⟨a, c, b, d, e⟩; dsimp [σ]; rw [hU a b]; ring)
    simpa only [Fintype.sum_prod_type] using he
  have h3 :
      (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
        W a * (R a c b d * P e d c) * (-2 * U b e)) =
      (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
        -2 * U a b * (R a c d e * P b c e) * W d) := by
    let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
      { toFun := fun (a, c, b, d, e) => (b, d, e, a, c)
        invFun := fun (a, c, b, d, e) => (d, e, a, c, b)
        left_inv := by rintro ⟨a, c, b, d, e⟩; rfl
        right_inv := by rintro ⟨a, c, b, d, e⟩; rfl }
    have he := Fintype.sum_equiv σ
      (fun (a, c, b, d, e) => W a * (R a c b d * P e d c) * (-2 * U b e))
      (fun (a, c, b, d, e) => -2 * U a b * (R a c d e * P b c e) * W d)
      (by rintro ⟨a, c, b, d, e⟩; dsimp [σ]; rw [hR a c b d]; ring)
    simpa only [Fintype.sum_prod_type] using he
  have h4 :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        -W b * (P c d a * R b a e d) * (-2 * U c e)) =
      (∑ a, ∑ c, ∑ b, ∑ d, ∑ e,
        -2 * U a b * (R a c d e * P b c e) * W d) := by
    let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
      { toFun := fun (a, b, c, d, e) => (e, d, c, b, a)
        invFun := fun (a, b, c, d, e) => (e, d, c, b, a)
        left_inv := by rintro ⟨a, b, c, d, e⟩; rfl
        right_inv := by rintro ⟨a, b, c, d, e⟩; rfl }
    have he := Fintype.sum_equiv σ
      (fun (a, b, c, d, e) => -W b * (P c d a * R b a e d) * (-2 * U c e))
      (fun (a, c, b, d, e) => -2 * U a b * (R a c d e * P b c e) * W d)
      (by rintro ⟨a, b, c, d, e⟩; dsimp [σ]; rw [hR b a e d, hU c e]; ring)
    simpa only [Fintype.sum_prod_type] using he
  have hM :
      (∑ a, ∑ b, ∑ c, ∑ d, -W b * (M a c * R b a d c) * -W d) =
      (∑ a, ∑ c, ∑ b, ∑ d, W a * (R a c b d * M c d) * W b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hPP :
      (∑ a, ∑ b, ∑ c, ∑ d, -W b * (P c d a * P b a d) * W c) =
      (∑ a, ∑ c, ∑ d, ∑ b, W a * (P a c d * P b d c) * -W b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [h2, h3, h4, hM, hPP] at h
  have afR (u v r s : ℝ) :
      -2 * u * (r * s) * (-2 * v) = 4 * (r * s * u * v) := by ring
  have mD (a c b d e : I) :
      -2 * U a b * (R a c d e * P b c e) * W d =
        2 * (R a c d e * P c b e * U a b * W d) := by
    rw [hP b c e]
    ring
  have aj7 (a c b d : I) :
      W a * (R a c b d * M c d) * W b = R a c b d * M c d * W a * W b := by
    ring
  have abH (a c d b : I) :
      W a * (P a c d * P b d c) * -W b = -(P a c d * P b d c * W a * W b) := by
    ring
  simp_rw [afR, mD, aj7, abH, ← Finset.mul_sum,
    Finset.sum_neg_distrib] at h
  linarith only [h]
lemma wyC
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef) :
    0 ≤ 2 * (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b) -
      2 * (∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b) +
      8 * (∑ a, ∑ c, ∑ b, ∑ d, ∑ e, R a c d e * P c b e * U a b * W d) +
      4 * (∑ a, ∑ c, ∑ b, ∑ d, ∑ e, ∑ f,
        R a c d e * R b c f e * U a b * U d f) +
      ∑ a, ∑ b, ((∑ c, P a b c * W c) + (∑ c, ∑ d, R a b c d * U c d)) ^ 2 := by
  exact add_nonneg (wyB R P M U W hR hP hU hQ)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
lemma fTY
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) :
    let A := Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M
    let z : ((I × I) ⊕ I) → ℝ := Sum.elim (fun ac => U ac.1 ac.2) W
    z ⬝ᵥ (A *ᵥ z) =
      (∑ a, ∑ b, M a b * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) := by
  dsimp only
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type]
  dsimp [Matrix.fromBlocks]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have mD : (∑ a, ∑ b, ∑ c, W a * (P b c a * U b c)) =
      ∑ a, ∑ b, ∑ c, U a b * (P a b c * W c) := by
    rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [mD]
  have hmul (u r v : ℝ) : u * (r * v) = r * u * v := by ring
  simp_rw [hmul]
  have htwo (p u w : ℝ) : p * u * 2 * w = 2 * (p * u * w) := by ring
  simp_rw [htwo, ← Finset.mul_sum]
  ring
lemma plX
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (hM : ∀ a b, M a b = M b a) :
    (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef ↔
    ∀ (U : I → I → ℝ) (W : I → ℝ),
      0 ≤ (∑ a, ∑ b, M a b * W a * W b) +
        2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
        (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) := by
  let A := Matrix.fromBlocks
    (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
    (fun (ac : I × I) d => P ac.1 ac.2 d)
    (fun c (bd : I × I) => P bd.1 bd.2 c) M
  constructor
  · intro hQ U W
    have h := hQ.dotProduct_mulVec_nonneg (Sum.elim (fun ac : I × I => U ac.1 ac.2) W)
    simpa only [star_trivial, fTY] using h
  · intro hQ
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · change A.conjTranspose = A
      ext (ac | a) (bd | b)
      · exact hR bd.1 bd.2 ac.1 ac.2
      · rfl
      · rfl
      · exact hM b a
    · intro z
      have hz : Sum.elim (fun ac : I × I => z (.inl ac)) (fun a => z (.inr a)) = z := by
        funext i
        cases i <;> rfl
      have h := hQ (fun a b => z (.inl (a, b))) (fun a => z (.inr a))
      rw [← fTY] at h
      simpa only [star_trivial, hz] using h
lemma wyD
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (hM : ∀ a b, M a b = M b a)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef)
    (U : I → I → ℝ) (W : I → ℝ) :
    0 ≤ (∑ a, ∑ b, M a b * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) := by
  exact (plX R P M hR hM).mp hQ U W
private lemma lJj (A U : I → I → ℝ)
    (hA : ∀ a b, A a b = -A b a) :
    (∑ a, ∑ b, A a b * ((U a b - U b a) / 2)) =
      ∑ a, ∑ b, A a b * U a b := by
  have hs : (∑ a, ∑ b, A a b * U b a) = -(∑ a, ∑ b, A a b * U a b) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hA b a]
    ring
  calc
    _ = ((∑ a, ∑ b, A a b * U a b) - (∑ a, ∑ b, A a b * U b a)) / 2 := by
      simp only [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [hs]; ring
private lemma fbj (f : I → I → I → I → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [Finset.sum_comm_cycle]
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.sum_comm_cycle
lemma kI0
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hP : ∀ a b c, P a b c = -P b a c) :
    let S := fun a b => (U a b - U b a) / 2
    (∑ a, ∑ b, M a b * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * S a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * S a b * S c d) =
    (∑ a, ∑ b, M a b * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) := by
  dsimp only
  have aIE (c : I) :
      (∑ a, ∑ b, P a b c * ((U a b - U b a) / 2) * W c) =
      ∑ a, ∑ b, P a b c * U a b * W c := by
    simpa only [Finset.sum_mul] using congrArg (fun z : ℝ => z * W c)
      (lJj (fun a b => P a b c) U (fun a b => hP a b c))
  have aPp :
      (∑ a, ∑ b, ∑ c, P a b c * ((U a b - U b a) / 2) * W c) =
      ∑ a, ∑ b, ∑ c, P a b c * U a b * W c := by
    rw [Finset.sum_comm_cycle]
    simp_rw [aIE]
    exact Finset.sum_comm_cycle.symm
  have hright (a b : I) :
      (∑ c, ∑ d, R a b c d * ((U a b - U b a) / 2) * ((U c d - U d c) / 2)) =
      ∑ c, ∑ d, R a b c d * ((U a b - U b a) / 2) * U c d := by
    apply lJj
    intro c d
    rw [hlast a b c d]
    ring
  have hleft (c d : I) :
      (∑ a, ∑ b, R a b c d * ((U a b - U b a) / 2) * U c d) =
      ∑ a, ∑ b, R a b c d * U a b * U c d := by
    simpa only [Finset.sum_mul] using congrArg (fun z : ℝ => z * U c d)
      (lJj (fun a b => R a b c d) U
        (fun a b => fO a b c d))
  rw [aPp]
  congr 1
  simp_rw [hright]
  rw [fbj]
  simp_rw [hleft]
  exact (fbj _).symm
lemma wyE
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (hR : ∀ a b c d, R a b c d = R c d a b)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hM : ∀ a b, M a b = M b a)
    (hQ : ∀ (U : I → I → ℝ) (W : I → ℝ), (∀ a b, U a b = -U b a) →
      0 ≤ (∑ a, ∑ b, M a b * W a * W b) +
        2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
        (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d)) :
    (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef := by
  apply (plX R P M hR hM).mpr
  intro U W
  have h := hQ (fun a b => (U a b - U b a) / 2) W (by intros; ring)
  rwa [kI0 R P M U W fO hlast hP] at h
lemma wyF
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef)
    (aag : (∑ a, ∑ b, M a b * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) = 0) :
    (∀ a b, (∑ c, P a b c * W c) + (∑ c, ∑ d, R a b c d * U c d) = 0) ∧
    (∀ a, (∑ c, ∑ d, P c d a * U c d) + (∑ b, M a b * W b) = 0) := by
  let A := Matrix.fromBlocks
    (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
    (fun (ac : I × I) d => P ac.1 ac.2 d)
    (fun c (bd : I × I) => P bd.1 bd.2 c) M
  let z : ((I × I) ⊕ I) → ℝ := Sum.elim (fun ac => U ac.1 ac.2) W
  have hz : A *ᵥ z = 0 := by
    apply hQ.dotProduct_mulVec_zero_iff z |>.mp
    simpa only [star_trivial, A, z, fTY] using aag
  constructor
  · intro a b
    have h := congrFun hz (.inl (a, b))
    simp only [A, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type] at h
    dsimp [Matrix.fromBlocks] at h
    exact (add_comm _ _).trans h
  · intro a
    have h := congrFun hz (.inr a)
    simp only [A, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type] at h
    exact h
lemma wyG
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef)
    (aag : (∑ a, ∑ b, M a b * W a * W b) +
      2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) +
      (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * U a b * U c d) = 0) :
    (∑ a, ∑ b, M a b * W a * W b) +
      (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) = 0 := by
  have hz := (wyF R P M U W hQ aag).2
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun a _ => congrArg (fun v : ℝ => v * W a) (hz a))
  have mD : (∑ a, ∑ c, ∑ d, P c d a * U c d * W a) =
      ∑ a, ∑ b, ∑ c, P a b c * U a b * W c := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  have hmul (a b) : M a b * W b * W a = M a b * W a * W b := by ring
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, zero_mul,
    Finset.sum_const_zero, mD, hmul] at hs
  linarith only [hs]
end Poincare.bY.ad8
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Poincare.air.alU
variable {A B ι : Type*} [Ji A] [Ji B]
theorem pkc [CompactSpace A]
    {l : Filter ι} {f : ι → A → B} {e : A → B} (he : Isometry e)
    (hpoint : ∀ x, Tendsto (fun k => f k x) l (𝓝 (e x)))
    (hdist : Jk (fun k => fun q : A × A => dist (f k q.1) (f k q.2))
      (fun q => dist q.1 q.2) l) : Jk f e l := by
  rw [Metric.tendstoUniformly_iff] at hdist ⊢
  intro ε hε
  have cQ : 0 < ε / 5 := by positivity
  obtain ⟨s, _, hs, hcover⟩ :=
    (isCompact_univ : Qq (univ : Set A)).finite_cover_balls cQ
  have d6k : ∀ᶠ k in l, ∀ z ∈ s, dist (e z) (f k z) < ε / 5 := by
    apply hs.eventually_all.mpr
    intro z hz
    have h := (Metric.tendsto_nhds.mp (hpoint z)) (ε / 5) cQ
    simpa only [dist_comm] using h
  filter_upwards [d6k, hdist (ε / 5) cQ] with k hk hkd x
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  change dist x z < ε / 5 at hxz
  have hpair := hkd (z, x)
  rw [Real.dist_eq] at hpair
  have j4 : dist (f k z) (f k x) < dist z x + ε / 5 := by
    have hh := (abs_lt.mp hpair).1
    linarith
  calc
    dist (e x) (f k x) ≤ dist (e x) (e z) + dist (e z) (f k z) +
        dist (f k z) (f k x) := dist_triangle4 _ _ _ _
    _ < ε := by rw [he.dist_eq, dist_comm z x] at *; linarith [hk z hz]
theorem wtp [CompactSpace B]
    (f : ℕ → A → B)
    (hdist : ∀ x y, Tendsto (fun k => dist (f k x) (f k y)) atTop (𝓝 (dist x y))) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ e : A → B, Isometry e ∧ ∀ x, Tendsto (fun k => f k x) (U : Filter ℕ) (𝓝 (e x)) := by
  obtain ⟨e, _, he⟩ :=
    (isCompact_univ : Qq (univ : Set (A → B))).exists_mapClusterPt
      (f := atTop) (u := f) (by simp)
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp he
  have hpoint (x : A) : Tendsto (fun k => f k x) (U : Filter ℕ) (𝓝 (e x)) :=
    (continuous_apply x).continuousAt.tendsto.comp hlim
  refine ⟨U, hU, e, Isometry.of_dist_eq ?_, hpoint⟩
  intro x y
  exact tendsto_nhds_unique ((hpoint x).dist (hpoint y)) ((hdist x y).mono_left hU)
theorem lIA [CompactSpace A]
    {l : Filter ι} [l.NeBot] {f : ι → A → B} {e : A → B}
    (he : Jd e) (hlim : Jk f e l) {y : B}
    (iJ : ∀ ε > 0, ∀ᶠ k in l, ∃ x, dist (f k x) y < ε) : y ∈ range e := by
  have hclosed := (isCompact_range he).isClosed
  rw [← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have kF : 0 < ε / 2 := by positivity
  obtain ⟨k, hk, hx⟩ := ((Metric.tendstoUniformly_iff.mp hlim (ε / 2) kF).and
    (iJ (ε / 2) kF)).exists
  obtain ⟨x, hx⟩ := hx
  refine ⟨e x, mem_range_self x, ?_⟩
  calc
    dist y (e x) ≤ dist y (f k x) + dist (f k x) (e x) := dist_triangle _ _ _
    _ = dist (f k x) y + dist (e x) (f k x) := by congr 1 <;> exact dist_comm _ _
    _ < ε := by linarith [hk x]
theorem wtq [CompactSpace A] [CompactSpace B]
    (f : ℕ → A → B)
    (hdist : Jk (fun k => fun q : A × A => dist (f k q.1) (f k q.2))
      (fun q => dist q.1 q.2) atTop) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ e : A → B, Isometry e ∧ Jk f e (U : Filter ℕ) ∧
        ∀ y : B, (∀ ε > 0, ∀ᶠ k in atTop, ∃ x, dist (f k x) y < ε) → y ∈ range e := by
  obtain ⟨U, hU, e, he, hpoint⟩ := wtp f
    (fun x y => hdist.tendsto_at (x, y))
  have wtr : Jk
      (fun k => fun q : A × A => dist (f k q.1) (f k q.2))
      (fun q => dist q.1 q.2) (U : Filter ℕ) := by
    rw [Metric.tendstoUniformly_iff] at hdist ⊢
    exact fun ε hε => hU (hdist ε hε)
  have hlim := pkc he hpoint wtr
  refine ⟨U, hU, e, he, hlim, ?_⟩
  intro y hy
  exact lIA he.continuous hlim
    (fun ε hε => hU (hy ε hε))
end Poincare.air.alU
end
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
variable {X : Type*} [Ji X]
def awm (p : X) : Set (ℝ≥0 → X) :=
  {γ | γ 0 = p ∧ Isometry γ}
theorem wt7 (p : X) :
    IsClosed (awm p) := by
  have h0 : IsClosed {γ : ℝ≥0 → X | γ 0 = p} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have hdist : IsClosed {γ : ℝ≥0 → X | ∀ s t, dist (γ s) (γ t) = dist s t} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq ((continuous_apply s).dist (continuous_apply t)) continuous_const
  simpa only [awm, isometry_iff_dist_eq, ofPred_and] using h0.inter hdist
theorem wt8 [Jp X] (p : X) :
    Qq (awm p) := by
  have ahJ : Qq (Set.pi univ (fun t : ℝ≥0 => Metric.closedBall p (t : ℝ))) :=
    isCompact_univ_pi fun t : ℝ≥0 => isCompact_closedBall p (t : ℝ)
  apply ahJ.of_isClosed_subset (wt7 p)
  intro γ hγ t _
  rw [Metric.mem_closedBall, ← hγ.1, hγ.2.dist_eq]
  simp
instance ae7e [Jp X] (p : X) :
    CompactSpace (awm p) :=
  isCompact_iff_compactSpace.mp (wt8 p)
end Poincare.air.alU
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Topology
namespace Poincare.air.alU
variable {A B : Type*} [Ji A] [Ji B]
  (p : A) {R ρ : ℝ} (hR : 0 < R)
  (e : Metric.closedBall p R → B) (he : Isometry e)
  (hρ : 0 < ρ) (hρR : ρ < R)
  (hcover : Metric.ball (e ⟨p, Metric.mem_closedBall_self hR.le⟩) ρ ⊆ range e)
def pj4 :
    Metric.ball p ρ ≃ᵢ Metric.ball (e ⟨p, Metric.mem_closedBall_self hR.le⟩) ρ := by
  let F : Metric.ball p ρ → Metric.ball (e ⟨p, Metric.mem_closedBall_self hR.le⟩) ρ :=
    fun x => ⟨e ⟨x.1, x.property.le.trans hρR.le⟩, by
      change dist (e ⟨x.1, x.property.le.trans hρR.le⟩)
        (e ⟨p, Metric.mem_closedBall_self hR.le⟩) < ρ
      rw [he.dist_eq]
      exact x.property⟩
  have hF : Isometry F := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    exact he.dist_eq _ _
  have hsur : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := hcover y.property
    have apn : x.1 ∈ Metric.ball p ρ := by
      have hd := he.dist_eq x ⟨p, Metric.mem_closedBall_self hR.le⟩
      change dist (e x) (e ⟨p, Metric.mem_closedBall_self hR.le⟩) = dist x.1 p at hd
      change dist x.1 p < ρ
      rw [← hd, hx]
      exact y.property
    exact ⟨⟨x.1, apn⟩, Subtype.ext hx⟩
  exact { Equiv.ofBijective F ⟨hF.injective, hsur⟩ with isometry_toFun := hF }
def dTC : Qm A B := by
  let S : Opens A := ⟨Metric.ball p ρ, Metric.isOpen_ball⟩
  let T : Opens B := ⟨Metric.ball (e ⟨p, Metric.mem_closedBall_self hR.le⟩) ρ, Metric.isOpen_ball⟩
  have hS : Nonempty S := ⟨⟨p, Metric.mem_ball_self hρ⟩⟩
  have hT : Nonempty T := ⟨⟨e ⟨p, Metric.mem_closedBall_self hR.le⟩, Metric.mem_ball_self hρ⟩⟩
  let F := (pj4 p hR e he hρR hcover).toHomeomorph.toOpenPartialHomeomorph
  exact (S.openPartialHomeomorphSubtypeCoe hS).symm.trans'
    (F.trans' (T.openPartialHomeomorphSubtypeCoe hT) rfl) rfl
theorem lIx :
    (dTC p hR e he hρ hρR hcover).source = Metric.ball p ρ := by
  dsimp only [dTC, OpenPartialHomeomorph.trans', PartialEquiv.trans']
  simp
theorem lIy :
    (dTC p hR e he hρ hρR hcover).target =
      Metric.ball (e ⟨p, Metric.mem_closedBall_self hR.le⟩) ρ := by
  dsimp only [dTC, OpenPartialHomeomorph.trans', PartialEquiv.trans']
  simp
theorem jMq {x : A} (hx : x ∈ Metric.ball p ρ) :
    dTC p hR e he hρ hρR hcover x =
      e ⟨x, hx.le.trans hρR.le⟩ := by
  let S : Opens A := ⟨Metric.ball p ρ, Metric.isOpen_ball⟩
  have hS : Nonempty S := ⟨⟨p, Metric.mem_ball_self hρ⟩⟩
  have hi : (S.openPartialHomeomorphSubtypeCoe hS).symm x = ⟨x, hx⟩ := by
    exact (S.openPartialHomeomorphSubtypeCoe hS).left_inv (x := ⟨x, hx⟩) (by simp)
  change (pj4 p hR e he hρR hcover
    ((S.openPartialHomeomorphSubtypeCoe hS).symm x)).1 = _
  rw [hi]
  rfl
theorem wti :
    dTC p hR e he hρ hρR hcover p =
      e ⟨p, Metric.mem_closedBall_self hR.le⟩ :=
  jMq p hR e he hρ hρR hcover (Metric.mem_ball_self hρ)
theorem pj5 {x y : A}
    (hx : x ∈ Metric.ball p ρ) (hy : y ∈ Metric.ball p ρ) :
    dist (dTC p hR e he hρ hρR hcover x)
      (dTC p hR e he hρ hρR hcover y) = dist x y := by
  rw [jMq p hR e he hρ hρR hcover hx,
    jMq p hR e he hρ hρR hcover hy]
  exact he.dist_eq _ _
theorem wtj {x y : B}
    (hx : x ∈ Metric.ball (e ⟨p, Metric.mem_closedBall_self hR.le⟩) ρ)
    (hy : y ∈ Metric.ball (e ⟨p, Metric.mem_closedBall_self hR.le⟩) ρ) :
    dist ((dTC p hR e he hρ hρR hcover).symm x)
      ((dTC p hR e he hρ hρR hcover).symm y) = dist x y := by
  let F := dTC p hR e he hρ hρR hcover
  have hxT : x ∈ F.target := by rwa [lIy]
  have hyT : y ∈ F.target := by rwa [lIy]
  have hxS : F.symm x ∈ Metric.ball p ρ := by
    rw [← lIx p hR e he hρ hρR hcover]
    exact F.map_target hxT
  have hyS : F.symm y ∈ Metric.ball p ρ := by
    rw [← lIx p hR e he hρ hρR hcover]
    exact F.map_target hyT
  have hd := pj5 p hR e he hρ hρR hcover hxS hyS
  change dist (F (F.symm x)) (F (F.symm y)) = dist (F.symm x) (F.symm y) at hd
  rw [F.right_inv hxT, F.right_inv hyT] at hd
  exact hd.symm
end Poincare.air.alU
end
end
section
open Set Filter Metric
open scoped Topology
namespace Poincare.air.alU
variable {X : Type*} [Ji X]
theorem wrh
    (o x z y : X) (dilate : ℝ → X → X)
    (hcone : ∀ a : ℝ, 0 < a → ∀ p q : X,
      dist p (dilate a q) ^ 2 = a ^ 2 * dist o q ^ 2 + dist o p ^ 2 -
        a * (dist o q ^ 2 + dist o p ^ 2 - dist p q ^ 2))
    (hxz : 0 < dist x z) (hzy : 0 < dist z y)
    (aAb : dist x y = dist x z + dist z y) :
    dist x y * dist o z ^ 2 = dist z y * dist o x ^ 2 + dist x z * dist o y ^ 2 -
      dist x y * dist x z * dist z y := by
  let P : X → ℝ → ℝ := fun p a =>
    a ^ 2 * dist o z ^ 2 + dist o p ^ 2 -
      a * (dist o z ^ 2 + dist o p ^ 2 - dist p z ^ 2)
  have dDP (p : X) : P p 1 = dist p z ^ 2 := by dsimp [P]; ring
  have eSM (p : X) : Real.sqrt (P p 1) = dist p z := by
    rw [dDP, Real.sqrt_sq (dist_nonneg : 0 ≤ dist p z)]
  have pjg (p : X) {a : ℝ} (ha : 0 < a) :
      Real.sqrt (P p a) = dist p (dilate a z) := by
    rw [show P p a = dist p (dilate a z) ^ 2 from (hcone a ha p z).symm,
      Real.sqrt_sq dist_nonneg]
  have cQ9 (p : X) : Qs (P p)
      (dist o z ^ 2 - dist o p ^ 2 + dist p z ^ 2) 1 := by
    convert! ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (dist o z ^ 2)).add
      (hasDerivAt_const 1 (dist o p ^ 2)) |>.sub
      ((hasDerivAt_id 1).mul_const (dist o z ^ 2 + dist o p ^ 2 - dist p z ^ 2))) using 1
    norm_num
    ring
  have hPx : P x 1 ≠ 0 := by rw [dDP]; exact pow_ne_zero 2 hxz.ne'
  have hPy : P y 1 ≠ 0 := by
    rw [dDP, dist_comm y z]
    exact pow_ne_zero 2 hzy.ne'
  let L : ℝ → ℝ := fun a => Real.sqrt (P x a) + Real.sqrt (P y a)
  have hmin : IsLocalMin L 1 := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with a ha
    change Real.sqrt (P x 1) + Real.sqrt (P y 1) ≤
      Real.sqrt (P x a) + Real.sqrt (P y a)
    rw [eSM x, eSM y, dist_comm y z, ← aAb,
      pjg x ha, pjg y ha, dist_comm y (dilate a z)]
    exact dist_triangle x (dilate a z) y
  have hd := ((cQ9 x).sqrt hPx).add ((cQ9 y).sqrt hPy)
  have hzero := hmin.hasDerivAt_eq_zero hd
  rw [eSM x, eSM y, dist_comm y z] at hzero
  have hcancel :
      (dist o z ^ 2 - dist o x ^ 2 + dist x z ^ 2) * dist z y +
      (dist o z ^ 2 - dist o y ^ 2 + dist z y ^ 2) * dist x z = 0 := by
    field_simp [hxz.ne', hzy.ne'] at hzero
    nlinarith [hzero]
  rw [aAb]
  nlinarith [hcancel]
theorem wri
    (o x y z : X) (dilate : ℝ → X → X)
    (hcone : ∀ a : ℝ, 0 < a → ∀ p q : X,
      dist p (dilate a q) ^ 2 = a ^ 2 * dist o q ^ 2 + dist o p ^ 2 -
        a * (dist o q ^ 2 + dist o p ^ 2 - dist p q ^ 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hxz : dist x z = t * dist x y) (hzy : dist z y = (1 - t) * dist x y) :
    dist o z ^ 2 = (1 - t) * dist o x ^ 2 + t * dist o y ^ 2 -
      t * (1 - t) * dist x y ^ 2 := by
  by_cases hxy : dist x y = 0
  · have hzx : z = x := (dist_eq_zero.mp (hxz.trans (by simp [hxy]))).symm
    have hyx : y = x := (dist_eq_zero.mp hxy).symm
    subst z
    subst y
    simp only [dist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    ring
  have io3 : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
  by_cases ht0 : t = 0
  · have hzx : z = x := (dist_eq_zero.mp (hxz.trans (by simp [ht0]))).symm
    subst z
    simp [ht0]
  by_cases ht1 : t = 1
  · have eaB : z = y := dist_eq_zero.mp (hzy.trans (by simp [ht1]))
    subst z
    simp [ht1]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have lHU : t < 1 := lt_of_le_of_ne ht.2 ht1
  have jMa : 0 < dist x z := by rw [hxz]; exact mul_pos htpos io3
  have jMb : 0 < dist z y := by rw [hzy]; exact mul_pos (sub_pos.mpr lHU) io3
  have aAb : dist x y = dist x z + dist z y := by rw [hxz, hzy]; ring
  have h := wrh o x z y dilate hcone jMa jMb aAb
  rw [hxz, hzy] at h
  apply mul_left_cancel₀ hxy
  nlinarith [h]
end Poincare.air.alU
end
section
open Filter Metric Set
open scoped Topology
namespace Poincare.air.Splitting
variable {M : Type*} [Ji M] [Jp M]
theorem wxB
    {p : M} {arc : ℕ → ℝ → M}
    (hbase : ∀ i, arc i 0 = p)
    (hdist : ∀ s t : ℝ,
      Tendsto (fun i => dist (arc i s) (arc i t)) atTop (𝓝 |s - t|)) :
    ∃ gamma : ℝ → M, Isometry gamma ∧ gamma 0 = p ∧
      ∀ t : ℝ, Tendsto (fun i => arc i t)
        (hyperfilter ℕ : Filter ℕ) (𝓝 (gamma t)) := by
  classical
  have hbounded : ∀ t : ℝ, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
      arc i t ∈ closedBall p (|t| + 1) := by
    intro t
    have hlim : Tendsto (fun i => dist (arc i t) p) atTop (𝓝 |t|) := by
      simpa only [hbase, sub_zero] using hdist t 0
    have hbound := hlim.eventually (eventually_lt_nhds (by linarith : |t| < |t| + 1))
    filter_upwards [hbound.filter_mono Nat.hyperfilter_le_atTop] with i hi
    exact hi.le
  have abE : ∀ t : ℝ, ∃ q : M,
      Tendsto (fun i => arc i t) (hyperfilter ℕ : Filter ℕ) (𝓝 q) := by
    intro t
    obtain ⟨q, _, hq⟩ := (isCompact_closedBall p (|t| + 1)).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map fun i => arc i t) (hbounded t)
    rw [Ultrafilter.coe_map] at hq
    exact ⟨q, hq⟩
  choose gamma kN using abE
  refine ⟨gamma, ?_, ?_, kN⟩
  · apply Isometry.of_dist_eq
    intro s t
    rw [Real.dist_eq]
    exact tendsto_nhds_unique ((kN s).dist (kN t))
      ((hdist s t).mono_left Nat.hyperfilter_le_atTop)
  · have hconst : Tendsto (fun i => arc i 0)
        (hyperfilter ℕ : Filter ℕ) (𝓝 p) := by
      simpa only [hbase] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => p)
          (hyperfilter ℕ : Filter ℕ) (𝓝 p))
    exact tendsto_nhds_unique (kN 0) hconst
end Poincare.air.Splitting
end
section
open Filter Set
open scoped Topology
namespace Poincare.air.Splitting
private theorem wxG
    {s t : ℝ} {d c : ℕ → ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hd : ∀ i, 0 ≤ d i) (hc : Tendsto c atTop (𝓝 (-1)))
    (jG : ∀ᶠ i in atTop, s ^ 2 + t ^ 2 - 2 * s * t * c i ≤ d i ^ 2)
    (j4 : ∀ᶠ i in atTop, d i ≤ s + t) :
    Tendsto d atTop (𝓝 (s + t)) := by
  have nW : Tendsto (fun i => s ^ 2 + t ^ 2 - 2 * s * t * c i)
      atTop (𝓝 ((s + t) ^ 2)) := by
    have h := (tendsto_const_nhds (x := s ^ 2 + t ^ 2)).sub
      ((tendsto_const_nhds (x := 2 * s * t)).mul hc)
    convert h using 1
    congr 1
    ring
  have apz : ∀ᶠ i in atTop, d i ^ 2 ≤ (s + t) ^ 2 := by
    filter_upwards [j4] with i hi
    exact pow_le_pow_left₀ (hd i) hi 2
  have hsq : Tendsto (fun i => d i ^ 2) atTop (𝓝 ((s + t) ^ 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' nW tendsto_const_nhds jG apz
  simpa only [Real.sqrt_sq (hd _), Real.sqrt_sq (add_nonneg hs ht)] using hsq.sqrt
noncomputable def bMq {X : Type*} [Ji X]
    (minus plus : ℝ → X) (a b : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2 - dist (minus a) (plus b) ^ 2) / (2 * a * b)
theorem wxH
    {X : ℕ → Type*} [∀ i, Ji (X i)]
    (p : ∀ i, X i) (minus plus : ∀ i, ℝ → X i) {a b : ℕ → ℝ}
    (cqO : ∀ i, minus i 0 = p i) (cx8 : ∀ i, plus i 0 = p i)
    (aec : ∀ i, ∀ s ∈ Icc (0 : ℝ) (a i), ∀ t ∈ Icc (0 : ℝ) (a i),
      dist (minus i s) (minus i t) = |s - t|)
    (aeB : ∀ i, ∀ s ∈ Icc (0 : ℝ) (b i), ∀ t ∈ Icc (0 : ℝ) (b i),
      dist (plus i s) (plus i t) = |s - t|)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hangle : Tendsto (fun i => bMq (minus i) (plus i) (a i) (b i))
      atTop (𝓝 (-1)))
    (mK : ∀ i, ∀ s ∈ Icc (0 : ℝ) (a i), ∀ t ∈ Icc (0 : ℝ) (b i),
      s ^ 2 + t ^ 2 - 2 * s * t *
          bMq (minus i) (plus i) (a i) (b i) ≤
        dist (minus i s) (plus i t) ^ 2) :
    ∃ arc : ∀ i, ℝ → X i,
      (∀ i, arc i 0 = p i) ∧
      (∀ i t, 0 ≤ t → arc i t = plus i t) ∧
      (∀ i t, 0 ≤ t → arc i (-t) = minus i t) ∧
      ∀ s t : ℝ, Tendsto (fun i => dist (arc i s) (arc i t)) atTop (𝓝 |s - t|) := by
  have mD : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      Tendsto (fun i => dist (minus i s) (plus i t)) atTop (𝓝 (s + t)) := by
    intro s t hs ht
    apply wxG hs ht (fun _ => dist_nonneg) hangle
    · filter_upwards [ha.eventually_ge_atTop s, hb.eventually_ge_atTop t] with i hsi hti
      exact mK i s ⟨hs, hsi⟩ t ⟨ht, hti⟩
    · filter_upwards [ha.eventually_ge_atTop s, hb.eventually_ge_atTop t] with i hsi hti
      have hleft : dist (minus i s) (p i) = s := by
        rw [← cqO i, aec i s ⟨hs, hsi⟩ 0 ⟨le_rfl, hs.trans hsi⟩,
          sub_zero, abs_of_nonneg hs]
      have hright : dist (p i) (plus i t) = t := by
        rw [← cx8 i, aeB i 0 ⟨le_rfl, ht.trans hti⟩ t ⟨ht, hti⟩,
          zero_sub, abs_neg, abs_of_nonneg ht]
      simpa only [hleft, hright] using dist_triangle (minus i s) (p i) (plus i t)
  let arc : ∀ i, ℝ → X i := fun i t => if 0 ≤ t then plus i t else minus i (-t)
  have hpos (i : ℕ) (t : ℝ) (ht : 0 ≤ t) : arc i t = plus i t := by simp [arc, ht]
  have hneg (i : ℕ) (t : ℝ) (ht : 0 ≤ t) : arc i (-t) = minus i t := by
    rcases eq_or_lt_of_le ht with rfl | ht
    · simp [arc, cx8, cqO]
    · simp [arc, show ¬0 ≤ -t by linarith]
  refine ⟨arc, (fun i => by simp [arc, cx8]), hpos, hneg, ?_⟩
  intro s t
  rcases le_or_gt 0 s with hs | hs
  · rcases le_or_gt 0 t with ht | ht
    · apply tendsto_const_nhds.congr'
      filter_upwards [hb.eventually_ge_atTop s, hb.eventually_ge_atTop t] with i hsi hti
      rw [hpos i s hs, hpos i t ht, aeB i s ⟨hs, hsi⟩ t ⟨ht, hti⟩]
    · have ht' : 0 ≤ -t := by linarith
      have h := mD (-t) s ht' hs
      convert h using 1
      · funext i
        rw [hpos i s hs, show arc i t = minus i (-t) from by simpa using hneg i (-t) ht',
          dist_comm]
      · rw [abs_of_nonneg (by linarith : 0 ≤ s - t)]
        congr 1
        ring
  · have hs' : 0 ≤ -s := by linarith
    rcases le_or_gt 0 t with ht | ht
    · have h := mD (-s) t hs' ht
      convert h using 1
      · funext i
        rw [hpos i t ht, show arc i s = minus i (-s) from by simpa using hneg i (-s) hs']
      · rw [abs_of_nonpos (by linarith : s - t ≤ 0)]
        congr 1
        ring
    · have ht' : 0 ≤ -t := by linarith
      apply tendsto_const_nhds.congr'
      filter_upwards [ha.eventually_ge_atTop (-s), ha.eventually_ge_atTop (-t)] with i hsi hti
      rw [show arc i s = minus i (-s) from by simpa using hneg i (-s) hs',
        show arc i t = minus i (-t) from by simpa using hneg i (-t) ht',
        aec i (-s) ⟨hs', hsi⟩ (-t) ⟨ht', hti⟩,
        show -s - -t = -(s - t) by ring, abs_neg]
end Poincare.air.Splitting
end
section
set_option autoImplicit true
open scoped BigOperators
namespace Poincare.bY.ad8
variable {I : Type*}
variable [Fintype I]
lemma wmt (Rm : I → I → I → I → ℝ) (Ric : I → I → ℝ)
    (m5 : ∀ k l, ∑ i, Rm k i l i = Ric k l) :
    (∑ i, ∑ k, ∑ l, Rm k i l i * Ric k l) =
      ∑ k, ∑ l, (Ric k l) ^ 2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_mul, m5, pow_two]
lemma wmu (Ric : I → I → ℝ)
    (hsymm : ∀ i k, Ric i k = Ric k i) :
    (∑ i, ∑ k, Ric i k * Ric k i) = ∑ i, ∑ k, (Ric i k) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [← hsymm i k, pow_two]
lemma wmv (Rm : I → I → I → I → ℝ)
    (Ric phr phs : I → I → ℝ) (lGS τ : ℝ)
    (m5 : ∀ k l, ∑ i, Rm k i l i = Ric k l)
    (hsymm : ∀ i k, Ric i k = Ric k i)
    (bgJ : ∑ i, phr i i = lGS) (cqT : ∑ i, phs i i = lGS) :
    (∑ i, (phr i i - phs i i / 2 +
      (2 * (∑ k, ∑ l, Rm k i l i * Ric k l) -
        ∑ k, Ric i k * Ric k i) + Ric i i / (2 * τ))) =
      lGS / 2 + (∑ i, ∑ k, (Ric i k) ^ 2) + (∑ i, Ric i i) / (2 * τ) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [bgJ, cqT, ← Finset.mul_sum, wmt Rm Ric m5,
    wmu Ric hsymm]
  ring
end Poincare.bY.ad8
end
section
noncomputable section
namespace PoincareMT.anS
variable {n : ℕ}
def quadratic (G : Matrix (Fin n) (Fin n) ℝ) (xi : Fin n → ℝ) : ℝ :=
  ∑ k, ∑ l, G k l * xi k * xi l
theorem vYb (G : Matrix (Fin n) (Fin n) ℝ)
    (xi : Fin n → ℝ) : quadratic G xi =
      dotProduct (Star.star xi) (Matrix.mulVec G xi) := by
  simp only [quadratic, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring
theorem vYc (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (xi : Fin n → ℝ) (hxi : xi ≠ 0) : 0 < quadratic G xi := by
  rw [vYb]
  exact hG.dotProduct_mulVec_pos hxi
end PoincareMT.anS
end
end
section
set_option autoImplicit true
namespace Poincare
theorem yUz (lam X Y : ℝ) :
    X * Y ^ 2 + lam * Y * (Y - X) + lam ^ 2 * (X - Y) =
      Y ^ 3 + (X - Y) * ((lam - Y / 2) ^ 2 + 3 * Y ^ 2 / 4) := by
  ring
theorem yUA {lam X Y : ℝ}
    (hX : 0 ≤ X) (hYX : Y ≤ X) (aq3 : -Y ≤ lam) :
    0 ≤ X * Y ^ 2 + lam * Y * (Y - X) + lam ^ 2 * (X - Y) := by
  have hXY : 0 ≤ X - Y := sub_nonneg.mpr hYX
  by_cases hY : Y ≤ 0
  · have dM3 : 0 ≤ lam := (neg_nonneg.mpr hY).trans aq3
    have afph : 0 ≤ -Y := neg_nonneg.mpr hY
    calc
      0 ≤ X * Y ^ 2 + lam * (-Y) * (X - Y) + lam ^ 2 * (X - Y) := by
        positivity
      _ = X * Y ^ 2 + lam * Y * (Y - X) + lam ^ 2 * (X - Y) := by ring
  · rw [yUz]
    have hY0 : 0 < Y := lt_of_not_ge hY
    positivity
theorem yUB (lam X Y : ℝ) :
    X * (X ^ 2 + Y ^ 2 + lam ^ 2 + X * Y - lam * (X + Y)) -
        ((lam - X - Y) + X) * (-X ^ 2 + Y * lam) =
      X ^ 3 + (X * Y ^ 2 + lam * Y * (Y - X) + lam ^ 2 * (X - Y)) := by
  ring
theorem yT6 {lam X Y : ℝ}
    (hX : 0 ≤ X) (hYX : Y ≤ X) (aq3 : -Y ≤ lam) :
    X ^ 3 ≤
      X * (X ^ 2 + Y ^ 2 + lam ^ 2 + X * Y - lam * (X + Y)) -
        ((lam - X - Y) + X) * (-X ^ 2 + Y * lam) := by
  rw [yUB]
  exact le_add_of_nonneg_right (yUA hX hYX aq3)
theorem yT8 {S X : ℝ → ℝ} {t dS dX : ℝ}
    (hS : Qs S dS t) (hX : Qs X dX t)
    (cBf : 0 < X t)
    (hineq : X t ^ 3 ≤ X t * dS - (S t + X t) * dX) :
    X t ≤ deriv (fun s => S s / X s - Real.log (X s)) t := by
  have eoB : X t ≠ 0 := ne_of_gt cBf
  have hderiv := (hS.div hX eoB).sub (hX.log eoB)
  change Qs (fun s => S s / X s - Real.log (X s))
    ((dS * X t - S t * dX) / X t ^ 2 - dX / X t) t at hderiv
  rw [hderiv.deriv]
  have hid : (dS * X t - S t * dX) / X t ^ 2 - dX / X t =
      (X t * dS - (S t + X t) * dX) / X t ^ 2 := by
    field_simp
    ring
  rw [hid]
  apply (le_div_iff₀ (sq_pos_of_pos cBf)).mpr
  convert hineq using 1 <;> first | rfl | ring
end Poincare
end
section
namespace Set
theorem p6W {α : Type*} (s : Set α) (n : ℕ)
    (bound : ∀ A : Finset α, (↑A : Set α) ⊆ s → A.card ≤ n) :
    s.Finite := by
  classical
  by_contra enX
  obtain ⟨A, hA, hcard⟩ := Set.Infinite.exists_subset_card_eq enX (n + 1)
  have hle : n + 1 ≤ n := by simpa only [hcard] using bound A hA
  exact Nat.not_succ_le_self n hle
end Set
end
