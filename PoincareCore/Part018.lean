/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Order.RelSeries
import Mathlib.Order.Fin.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Congr
import PoincareCore.Part012
import PoincareCore.Part013
import PoincareCore.Part014
import PoincareCore.Part011
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContDiffOn
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => OpenPartialHomeomorph
local notation:max "Qk" => MDifferentiableAt
local notation:max "Ql" => IsManifold
local notation:max "Qm" => HasCompactSupport
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => ContMDiff
local notation:max "Qq" => Continuous
local notation:max "Qr" => IsCompact
local notation:max "Qs" => MeasurableSpace
local notation:max "Qt" => InnerProductSpace
local notation:max "Qu" => ContDiff
local notation:max "Qv" => OrthonormalBasis
local notation:max "Qw" => DifferentiableAt
local notation:max "Qx" => IntervalIntegrable
local notation:max "Qy" => BorelSpace
local notation:max "Qz" => IsContinuousRiemannianBundle
local notation:max "Ja" => LipschitzOnWith
local notation:max "Jb" => ContMDiffAt
local notation:max "Jc" => HasFDerivAt
local notation:max "Jd" => CompleteSpace
local notation:max "Je" => PseudoMetricSpace
local notation:max "Jf" => LocallyCompactSpace
local notation:max "Jg" => MetricSpace
local notation:max "Jh" => EuclideanHalfSpace
local notation:max "Ji" => UniqueDiffOn
local notation:max "Jj" => TendstoUniformlyOn
local notation:max "Jk" => Diffeomorph
local notation:max "Jl" => NontriviallyNormedField
local notation:max "Jm" => IsLocalDiffeomorphOn
local notation:max "Jn" => HasDerivWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
open Set
open scoped ContDiff
namespace PoincareMT.u9
theorem tKh
    {E : Type*} [Qc E] [Qt ℝ E] [Jd E]
    {P : ℝ} (hP : 0 < P) {c : ℝ → E}
    (hc : Qu ℝ 2 c) (hp : Function.Periodic c P)
    (ajq : ∀ x, deriv c x ≠ 0) :
    ∃ (r : ℝ → E) (m M B rho eps eta : ℝ),
      Qu ℝ ∞ r ∧ Function.Periodic r P ∧
      0 < m ∧ 0 < M ∧ 0 < B ∧ 0 < rho ∧ 0 < eps ∧ 0 < eta ∧
      (∀ x, m ≤ ‖deriv r x‖) ∧ (∀ x, ‖deriv r x‖ ≤ M) ∧
      (∀ x, ‖deriv (deriv r) x‖ ≤ B) ∧
      2 * B * (eps + M * rho) ≤ m ^ 2 ∧
      4 * eps * M ≤ m ^ 2 * rho ∧
      2 * M * (eta + B * rho) ≤ m ^ 2 ∧
      (∀ x, ‖c x - r x‖ < eps / 2) ∧
      ∀ x, ‖deriv c x - deriv r x‖ < eta / 2 := by
  have hc₁ : Qu ℝ 1 (deriv c) := hc.deriv' (n := 1)
  have hp₁ := hp.a2J (hc.differentiable (by norm_num))
  have hp₂ := hp₁.a2J (hc₁.differentiable (by norm_num))
  have hK₁ := hp₁.compact_of_continuous hP.ne' hc₁.continuous
  have hK₂ := hp₂.compact_of_continuous hP.ne' hc₁.continuous_deriv_one
  obtain ⟨v, ⟨x₀, rfl⟩, hmin⟩ := hK₁.exists_isMinOn
    (range_nonempty (deriv c)) continuous_norm.continuousOn
  let m₀ := ‖deriv c x₀‖
  have hm₀ : 0 < m₀ := norm_pos_iff.mpr (ajq x₀)
  have jG (x : ℝ) : m₀ ≤ ‖deriv c x‖ := hmin (mem_range_self x)
  obtain ⟨M₀, oiy⟩ := hK₁.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨B₀, oiz⟩ := hK₂.exists_bound_of_continuousOn continuousOn_id
  have hM₀ : 0 ≤ M₀ := (norm_nonneg (deriv c 0)).trans
    (oiy (deriv c 0) (mem_range_self 0))
  have hB₀ : 0 ≤ B₀ := (norm_nonneg (deriv (deriv c) 0)).trans
    (oiz (deriv (deriv c) 0) (mem_range_self 0))
  let m := m₀ / 2
  let M := M₀ + 1
  let B := B₀ + 1
  let rho := m ^ 2 / (8 * B * M)
  let eps := min (m ^ 2 / (8 * B)) (m ^ 2 * rho / (8 * M))
  let eta := m ^ 2 / (8 * M)
  have hm : 0 < m := half_pos hm₀
  have hM : 0 < M := by dsimp only [M]; linarith
  have hB : 0 < B := by dsimp only [B]; linarith
  have jD : 0 < rho := by dsimp only [rho]; positivity
  have oQ : 0 < eps := by dsimp only [eps]; positivity
  have jh : 0 < eta := by dsimp only [eta]; positivity
  have tKi : M * rho = m ^ 2 / (8 * B) := by
    dsimp only [rho]
    field_simp
  have tKj : B * rho = m ^ 2 / (8 * M) := by
    dsimp only [rho]
    field_simp
  have cQ : 2 * B * (eps + M * rho) ≤ m ^ 2 := by
    calc
      2 * B * (eps + M * rho) ≤
          2 * B * (m ^ 2 / (8 * B) + m ^ 2 / (8 * B)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (min_le_left _ _) tKi.le) (by positivity)
      _ = m ^ 2 / 2 := by field_simp; ring
      _ ≤ m ^ 2 := by nlinarith [sq_nonneg m]
  have aby : 4 * eps * M ≤ m ^ 2 * rho := by
    calc
      4 * eps * M ≤ 4 * (m ^ 2 * rho / (8 * M)) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hM.le
      _ = m ^ 2 * rho / 2 := by field_simp; ring
      _ ≤ m ^ 2 * rho := by nlinarith [mul_nonneg (sq_nonneg m) jD.le]
  have adx : 2 * M * (eta + B * rho) ≤ m ^ 2 := by
    rw [tKj]
    change 2 * M * (m ^ 2 / (8 * M) + m ^ 2 / (8 * M)) ≤ m ^ 2
    have heq : 2 * M * (m ^ 2 / (8 * M) + m ^ 2 / (8 * M)) = m ^ 2 / 2 := by
      field_simp
      ring
    rw [heq]
    nlinarith [sq_nonneg m]
  let tol := min (eps / 2) (min (eta / 2) (min (m₀ / 2) (1 / 2)))
  have bgT : 0 < tol := by dsimp only [tol]; positivity
  have tKk : tol ≤ eps / 2 := min_le_left _ _
  have kZV : tol ≤ eta / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have tKl : tol ≤ m₀ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have oiA : tol ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r, hr, b5d, happ⟩ := oiB hP hc hp bgT
  refine ⟨r, m, M, B, rho, eps, eta, hr, b5d, hm, hM, hB, jD, oQ, jh,
    ?_, ?_, ?_, cQ, aby, adx, ?_, ?_⟩
  · intro x
    have hdiff := (happ x).2.1.trans_le tKl
    have ano := norm_sub_norm_le (deriv c x) (deriv r x)
    rw [norm_sub_rev] at ano
    have nW := jG x
    dsimp only [m]
    linarith
  · intro x
    have hdiff := (happ x).2.1.trans_le oiA
    have hbound : ‖deriv c x‖ ≤ M₀ := oiy (deriv c x) (mem_range_self x)
    have adp := norm_add_le (deriv r x - deriv c x) (deriv c x)
    rw [sub_add_cancel] at adp
    dsimp only [M]
    linarith
  · intro x
    have hdiff := (happ x).2.2.trans_le oiA
    have hbound : ‖deriv (deriv c) x‖ ≤ B₀ :=
      oiz (deriv (deriv c) x) (mem_range_self x)
    have adp := norm_add_le
      (deriv (deriv r) x - deriv (deriv c) x) (deriv (deriv c) x)
    rw [sub_add_cancel] at adp
    dsimp only [B]
    linarith
  · intro x
    rw [norm_sub_rev]
    exact (happ x).1.trans_le tKk
  · intro x
    rw [norm_sub_rev]
    exact (happ x).2.1.trans_le kZV
end PoincareMT.u9
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace Poincare.Geometry.Euclidean
variable {E : Type*} [Qc E] [Qt Real E]
  [FiniteDimensional Real E] (v : E)
omit [FiniteDimensional Real E] in
theorem nPc : (Real ∙ v)ᗮ = (Real ∙ (-v))ᗮ := by
  congr 1
  simpa only [Set.neg_singleton] using (Submodule.span_neg (R := Real) ({v} : Set E)).symm
def bVH : (Real ∙ v)ᗮ ≃ₗᵢ[Real] (Real ∙ (-v))ᗮ :=
  LinearIsometryEquiv.ofEq _ _ (nPc v)
omit [FiniteDimensional Real E] in
@[simp] theorem jfv (x : (Real ∙ v)ᗮ) :
    (bVH v x : E) = (x : E) := rfl
omit [FiniteDimensional Real E] in
@[simp] theorem aeWU (x : (Real ∙ (-v))ᗮ) :
    ((bVH v).symm x : E) = (x : E) := rfl
omit [FiniteDimensional Real E] in
theorem jfw (x : E) :
    bVH v ((Real ∙ v)ᗮ.orthogonalProjectionOnto x) =
      (Real ∙ (-v))ᗮ.orthogonalProjectionOnto x := by
  apply Subtype.ext
  rw [jfv]
  simp only [Submodule.coe_orthogonalProjectionOnto_apply, nPc v]
def eHz
    (A : (Real ∙ v)ᗮ ≃ₘ[Real] (Real ∙ v)ᗮ) :
    (Real ∙ (-v))ᗮ ≃ₘ[Real] (Real ∙ (-v))ᗮ :=
  let J := (bVH v).toContinuousLinearEquiv.toDiffeomorph
  let N := (ContinuousLinearEquiv.neg Real (M := ↥((Real ∙ v)ᗮ))).toDiffeomorph
  ((J.symm.trans N).trans A).trans J
omit [FiniteDimensional Real E] in
theorem nPd
    (A : (Real ∙ v)ᗮ ≃ₘ[Real] (Real ∙ v)ᗮ) (x : (Real ∙ v)ᗮ) :
    eHz v A (bVH v (-x)) = bVH v (A x) := by
  change bVH v (A (-((bVH v).symm
    (bVH v (-x))))) = _
  rw [(bVH v).symm_apply_apply, neg_neg]
theorem szM
    (A : (Real ∙ v)ᗮ ≃ₘ[Real] (Real ∙ v)ᗮ) (r : Real) :
    eHz v A '' Metric.sphere 0 r =
      bVH v '' (A '' Metric.sphere 0 r) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    let z := -((bVH v).symm x)
    have hz : z ∈ Metric.sphere 0 r := by
      simpa only [Metric.mem_sphere, dist_zero_right, z, norm_neg,
        (bVH v).symm.norm_map] using hx
    refine ⟨A z, ⟨z, hz, rfl⟩, ?_⟩
    have heq : bVH v (-z) = x := by
      simp only [z, neg_neg, (bVH v).apply_symm_apply]
    rw [← nPd, heq]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨bVH v (-x), ?_, nPd v A x⟩
    simpa only [Metric.mem_sphere, dist_zero_right, (bVH v).norm_map,
      norm_neg] using hx
omit [FiniteDimensional Real E] in
theorem szN
    (A : (Real ∙ v)ᗮ ≃ₘ[Real] (Real ∙ v)ᗮ) (x : E) :
    (eHz v A ((Real ∙ (-v))ᗮ.orthogonalProjectionOnto (-x)) : E) =
      (A ((Real ∙ v)ᗮ.orthogonalProjectionOnto x) : E) := by
  rw [← jfw]
  rw [map_neg]
  change (bVH v
    (A (-((bVH v).symm (bVH v
      (-((Real ∙ v)ᗮ.orthogonalProjectionOnto x)))))) : E) = _
  rw [(bVH v).symm_apply_apply, neg_neg, jfv]
theorem szO (hv : ‖v‖ = 1)
    (c s : Real) (hs : s ≠ 0) (A : (Real ∙ v)ᗮ ≃ₘ[Real] (Real ∙ v)ᗮ) (x : E) :
    agE (by simpa using hv : ‖-v‖ = 1)
        (-c) (-s) (neg_ne_zero.mpr hs) (eHz v A) (-x) =
      agE hv c s hs A x := by
  rw [bgG, bgG,
    szN, inner_neg_neg, smul_neg]
  congr 1
  rw [← neg_smul]
  congr 1
  ring
end Poincare.Geometry.Euclidean
end
end
section
set_option autoImplicit true
open Set Topology Manifold IsManifold
open scoped ContDiff
noncomputable section
namespace Poincare.Gluing
universe u v
variable {I : Type u} {E : Type v}
  [Qc E] [Qh ℝ E] [FiniteDimensional ℝ E]
variable (U : I → Set E) (hU : ∀ i, IsOpen (U i))
variable [∀ i, Nonempty (Piece U i)]
include hU in
def buN (D : avO (fun i => Piece U i)) : Prop :=
  ∀ i j,
    letI : Qe E (Piece U i) :=
      (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : Qe E (Piece U j) :=
      (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
    Qi (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞
      (D.transition i j) (D.transition i j).source
theorem aQU
    (D : avO (fun i => Piece U i))
    (hsmooth : buN U hU D) :
    letI := atE U hU D
    Ql (𝓘(ℝ, E)) ∞ (Quotient D.setoid) := by
  letI := atE U hU D
  apply isManifold_of_contDiffOn
  intro e e' he he'
  rcases he with ⟨i, rfl⟩
  rcases he' with ⟨j, rfl⟩
  let ci := a9K U hU D i
  let cj := a9K U hU D j
  let ei := (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  letI : Qe E (Piece U i) :=
    (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI : Qe E (Piece U j) :=
    (hU j).isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hc : Qf ℝ ∞ (ci.symm.trans cj) (ci.symm.trans cj).source := by
    have hs : Qf ℝ ∞
        (fun z => ((D.transition i j (ei.symm z) : Piece U j) : E))
        (ci.symm.trans cj).source := by
      intro x hx
      have hxi : x ∈ ei.target := by
        simpa [ci, ei, a9K] using hx.1
      have hxt : ei.symm x ∈ (D.transition i j).source := by
        exact nLV U hU D i j hx
      have hi : Jb 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ei.symm x := by
        apply (contMDiffOn_isOpenEmbedding_symm
          (I := 𝓘(ℝ, E)) (n := ∞) (hU i).isOpenEmbedding_subtypeVal).contMDiffAt
        simpa [ei] using ei.open_target.mem_nhds hxi
      have ht := (hsmooth i j).contMDiffAt
        ((D.transition i j).open_source.mem_nhds hxt)
      have hj := (contMDiff_isOpenEmbedding
        (I := 𝓘(ℝ, E)) (n := ∞) (hU j).isOpenEmbedding_subtypeVal).contMDiffAt
          (x := D.transition i j (ei.symm x))
      exact ((hj.comp x (ht.comp x hi)).contDiffAt).contDiffWithinAt
    apply hs.congr
    intro x hx
    exact spt U hU D i j hx
  simpa only [mfld_simps] using hc
theorem cxX
    (D : avO (fun i => Piece U i))
    (hsmooth : buN U hU D) (i : I) :
    letI : Qe E (Piece U i) :=
      (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := atE U hU D
    IsLocalDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (D.include i) := by
  letI : Qe E (Piece U i) :=
    (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI := atE U hU D
  letI := aQU U hU D hsmooth
  let ei := (hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let ci := a9K U hU D i
  have hci : ci ∈ maximalAtlas 𝓘(ℝ, E) ∞ (Quotient D.setoid) :=
    subset_maximalAtlas ⟨i, rfl⟩
  let de : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (Piece U i) E ∞ :=
    { toPartialEquiv := ei.toPartialEquiv
      open_source := ei.open_source
      open_target := ei.open_target
      contMDiffOn_toFun :=
        (contMDiff_isOpenEmbedding (I := 𝓘(ℝ, E))
          (n := ∞) (hU i).isOpenEmbedding_subtypeVal).contMDiffOn
      contMDiffOn_invFun := by
        simpa [ei] using contMDiffOn_isOpenEmbedding_symm
          (I := 𝓘(ℝ, E)) (n := ∞) (hU i).isOpenEmbedding_subtypeVal }
  let dc : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient D.setoid) E ∞ :=
    { toPartialEquiv := ci.toPartialEquiv
      open_source := ci.open_source
      open_target := ci.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hci
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hci }
  intro x
  refine ⟨de.trans dc.symm, ?_, ?_⟩
  · change x ∈ ei.source ∧ ei x ∈ ci.target
    constructor
    · simp [ei]
    · simpa [ei, ci, dju] using x.property
  · intro y hy
    change D.include i y = ci.symm (y : E)
    exact (d2p U hU D i y.property).symm
end Poincare.Gluing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Manifold Topology
namespace Poincare
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qe (Qa ℝ (Fin n)) M]
  [Qe (Qa ℝ (Fin n)) N]
  [Ql (𝓡 n) ∞ M] [Ql (𝓡 n) ∞ N]
theorem emz
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Jm (𝓡 n) (𝓡 n) ∞ f U := by
  intro x
  let c := chartAt (Qa ℝ (Fin n)) (x : M)
  let d := chartAt (Qa ℝ (Fin n)) (f x)
  let F := writtenInExtChartAt (𝓡 n) (𝓡 n) (x : M) f
  have hfx := hf.contMDiffAt (hU.mem_nhds x.property)
  have hF : Qo ℝ ∞ F (c x) := by
    simpa [F, c, writtenInExtChartAt, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp hfx).2
  have hderiv : mfderiv (𝓡 n) (𝓡 n) f x = fderiv ℝ F (c x) := by
    rw [mfderiv, if_pos (hfx.mdifferentiableAt (by simp))]
    simp [F, c]
  have bnS : Function.Bijective (fderiv ℝ F (c x)) := by
    rw [← hderiv]
    exact hbij x x.property
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hdF : Jc F A.toContinuousLinearMap (c x) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let Q := hF.toOpenPartialHomeomorph F hdF (by simp)
  let H := (c.trans (Q.trans d.symm)).restr (U ∩ f ⁻¹' d.source)
  have hFc (z : M) (hz : z ∈ c.source) : F (c z) = d (f z) := by
    change d (f (c.symm (c z))) = d (f z)
    rw [c.left_inv hz]
  have hxH : (x : M) ∈ H.source := by
    rw [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_source]
    refine ⟨⟨mem_chart_source _ _, ⟨hF.mem_toOpenPartialHomeomorph_source hdF (by simp),
      ?_⟩⟩, ?_⟩
    · change F (c x) ∈ d.target
      rw [hFc x (mem_chart_source _ _)]
      exact d.map_source (mem_chart_source _ _)
    · apply mem_interior_iff_mem_nhds.mpr
      exact inter_mem (hU.mem_nhds x.property)
        (hfx.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds (mem_chart_source _ _)))
  have hsub : H.source ⊆ U := fun z hz => (interior_subset hz.2).1
  have heq : EqOn f H H.source := by
    intro z hz
    have hsrc : f z ∈ d.source := (interior_subset hz.2).2
    change f z = d.symm (F (c z))
    rw [hFc z hz.1.1, d.left_inv hsrc]
  have hH : Qi (𝓡 n) (𝓡 n) ∞ H H.source :=
    (hf.mono hsub).congr heq.symm
  have hHi : Qi (𝓡 n) (𝓡 n) ∞ H.symm H.target := by
    intro y hy
    have hz := H.symm.map_source hy
    have hfy : f (H.symm y) = y := (heq hz).trans (H.right_inv hy)
    have hleft : ∀ᶠ z in 𝓝 (H.symm y), H.symm (f z) = z := by
      filter_upwards [H.open_source.mem_nhds hz] with z hzs
      rw [heq hzs]
      exact H.left_inv hzs
    have hs := cxZ
      (hf.contMDiffAt (hU.mem_nhds (hsub hz))) (hbij _ (hsub hz)) hleft
    rw [hfy] at hs
    exact hs.contMDiffWithinAt
  let Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M N ∞ := {
    toPartialEquiv := H.toPartialEquiv
    open_source := H.open_source
    open_target := H.open_target
    contMDiffOn_toFun := hH
    contMDiffOn_invFun := hHi }
  exact ⟨Φ, hxH, heq⟩
theorem cd8
    {f : M → N} (hf : Qp (𝓡 n) (𝓡 n) ∞ f)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f := by
  intro x
  exact emz isOpen_univ
    hf.contMDiffOn (fun y _ => hbij y) ⟨x, mem_univ x⟩
end Poincare
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold
variable {E F : Type*}
  [Qc E] [Qh ℝ E] [Jd E]
  [Qc F] [Qh ℝ F] [Jd F]
  {M N : Type*} [Qb M] [Qb N]
  [Qe E M] [Qe F N]
theorem fCp
    {f : M → N} {x : M} (hf : Jb 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    map f (𝓝 x) = 𝓝 (f x) := by
  let c := extChartAt 𝓘(ℝ, E) x
  let d := extChartAt 𝓘(ℝ, F) (f x)
  let A := writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f
  have hA : Qo ℝ 1 A (c x) := by
    simpa [A, c, writtenInExtChartAt, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).2
  have hderiv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x = fderiv ℝ A (c x) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [A, c]
  have dwV : Function.Bijective (fderiv ℝ A (c x)) := by rwa [hderiv] at hbij
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ A (c x))
    (LinearMap.ker_eq_bot.mpr dwV.1) (LinearMap.range_eq_top.mpr dwV.2)
  have hstrict : HasStrictFDerivAt A (L : E →L[ℝ] F) (c x) :=
    hA.hasStrictFDerivAt' (hA.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  have cxT : map c.symm (𝓝 (c x)) = 𝓝 x := by
    simpa [c] using map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℝ, E)) x
  have cFU : map d.symm (𝓝 (d (f x))) = 𝓝 (f x) := by
    simpa [d] using map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℝ, F)) (f x)
  have hfc : Tendsto (f ∘ c.symm) (𝓝 (c x)) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.comp cxT.le
  have heq : d.symm ∘ A =ᶠ[𝓝 (c x)] f ∘ c.symm := by
    filter_upwards [hfc.eventually
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, F)) (f x)).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, F)) (f x)))] with y hy
    exact d.left_inv hy
  have hAx : A (c x) = d (f x) := by simp [A, c, d, writtenInExtChartAt]
  calc
    map f (𝓝 x) = map (f ∘ c.symm) (𝓝 (c x)) := by rw [← map_map, cxT]
    _ = map (d.symm ∘ A) (𝓝 (c x)) := map_congr heq.symm
    _ = map d.symm (map A (𝓝 (c x))) := (map_map ..).symm
    _ = map d.symm (𝓝 (A (c x))) := by rw [hstrict.map_nhds_eq_of_equiv]
    _ = 𝓝 (f x) := by rw [hAx, cFU]
variable [Ql 𝓘(ℝ, E) ∞ M]
theorem gkx
    {f : M → N} {g : N → M} {x : M}
    (hf : Jb 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x))
    (hleft : ∀ᶠ z in 𝓝 x, g (f z) = z) :
    Jb 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ g (f x) := by
  let c := extChartAt 𝓘(ℝ, E) x
  let d := extChartAt 𝓘(ℝ, F) (f x)
  let A := writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f
  have hA : Qo ℝ ∞ A (c x) := by
    simpa [A, c, writtenInExtChartAt, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hf).2
  have hderiv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x = fderiv ℝ A (c x) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [A, c]
  have dwV : Function.Bijective (fderiv ℝ A (c x)) := by rwa [hderiv] at hbij
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ A (c x))
    (LinearMap.ker_eq_bot.mpr dwV.1) (LinearMap.range_eq_top.mpr dwV.2)
  have hdA : Jc A (L : E →L[ℝ] F) (c x) :=
    (hA.differentiableAt (by simp)).hasFDerivAt
  let i := hA.localInverse hdA (by simp)
  have hi : ContDiffAt ℝ ∞ i (A (c x)) := hA.to_localInverse hdA (by simp)
  have hix : i (A (c x)) = c x := hA.localInverse_apply_image hdA (by simp)
  have hAx : A (c x) = d (f x) := by simp [A, c, d, writtenInExtChartAt]
  have hil : ∀ᶠ z in 𝓝 (c x), i (A z) = z :=
    (hA.hasStrictFDerivAt' hdA (by simp)).eventually_left_inverse
  have hc : ContinuousAt c x := continuousAt_extChartAt x
  have heq : g =ᶠ[𝓝 (f x)] fun y => c.symm (i (d y)) := by
    rw [← fCp hf hbij]
    change ∀ᶠ z in 𝓝 x, g (f z) = c.symm (i (d (f z)))
    filter_upwards [hleft, hc.tendsto.eventually hil,
      (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds (mem_extChartAt_source x)]
      with z hz hzi hzc
    have hAz : A (c z) = d (f z) := by
      simp only [A, writtenInExtChartAt, Function.comp_apply]
      rw [c.left_inv hzc]
    rw [hz, ← hAz, hzi, c.left_inv hzc]
  have hd : Jb 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ d (f x) := contMDiffAt_extChartAt
  have hi' : Jb 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ i (d (f x)) := by
    rw [← hAx]
    exact hi.contMDiffAt
  have hcs : Jb 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (i (d (f x))) := by
    rw [← hAx, hix]
    exact (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x).mem_nhds (mem_extChartAt_target x))
  exact (hcs.comp (f x) (hi'.comp (f x) hd)).congr_of_eventuallyEq heq
end Poincare.Geometry.Manifold
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  [SigmaCompactSpace M]
theorem spz
    {φ : M × ℝ → ℝ}
    (hφ : Qp ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : Qm φ) :
    ∃ (s : Finset M) (w : M → M × ℝ → ℝ),
      (∀ i, Qp ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (w i)) ∧
      (∀ i, Qm (w i)) ∧
      (∀ i, tsupport (w i) ⊆ tsupport φ) ∧
      (∀ i, tsupport (w i) ⊆
        (chartAt (Qa ℝ (Fin n)) i).source ×ˢ univ) ∧
      (∀ i z, 0 ≤ φ z → 0 ≤ w i z) ∧
      ∀ z, ∑ i ∈ s, w i z = φ z := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 n) M
  have hfinite := ρ.locallyFinite.finite_nonempty_inter_compact
    (hφc.isCompact.image continuous_fst)
  refine ⟨hfinite.toFinset, fun i z => ρ i z.1 * φ z,
    (fun i => ((ρ i).contMDiff.comp contMDiff_fst).mul hφ),
    (fun _ => hφc.mul_left), (fun _ => tsupport_mul_subset_right), ?_,
    (fun i z hz => mul_nonneg (ρ.nonneg i z.1) hz), ?_⟩
  · intro i
    have hs : tsupport (fun z : M × ℝ => ρ i z.1 * φ z) ⊆
        Prod.fst ⁻¹' tsupport (ρ i) := by
      apply closure_minimal ?_ ((isClosed_tsupport _).preimage continuous_fst)
      intro z hz
      exact subset_tsupport _ (mul_ne_zero_iff.mp hz).1
    intro z hz
    exact ⟨hρ i (hs hz), mem_univ _⟩
  · intro z
    have hs : Function.support (fun i => ρ i z.1 * φ z) ⊆ hfinite.toFinset := by
      intro i hi
      apply hfinite.mem_toFinset.mpr
      refine ⟨z.1, (mul_ne_zero_iff.mp hi).1, ?_⟩
      exact mem_image_of_mem Prod.fst (subset_tsupport φ (mul_ne_zero_iff.mp hi).2)
    rw [← finsum_eq_sum_of_support_subset _ hs, ← finsum_mul,
      ρ.sum_eq_one (mem_univ z.1), one_mul]
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.aEk
variable {M F V : Type*} [Qb M] [Qb F] [Qb V]
  (f : M → F) (c : F) (e : Qj M (F × V))
  (he : ∀ y ∈ e.target, f (e.symm y) = y.1) (z₀ : (f ⁻¹' {c} : Set M))
include he in
theorem nMs {x : M} (hx : x ∈ e.source) : (e x).1 = f x := by
  have h := he (e x) (e.map_source hx)
  rw [e.left_inv hx] at h
  exact h.symm
open scoped Classical in
def bZs : Qj (f ⁻¹' {c} : Set M) V where
  toFun z := (e z).2
  invFun y := if hy : (c, y) ∈ e.target then
    ⟨e.symm (c, y), he (c, y) hy⟩ else z₀
  source := Subtype.val ⁻¹' e.source
  target := (fun y => (c, y)) ⁻¹' e.target
  map_source' z hz := by
    have hfst : (e z).1 = c := (nMs f e he hz).trans z.2
    change (c, (e z).2) ∈ e.target
    have hp : (c, (e z).2) = e z := Prod.ext hfst.symm rfl
    exact hp.symm ▸ e.map_source hz
  map_target' y hy := by
    change (c, y) ∈ e.target at hy
    simp only [mem_preimage, dif_pos hy]
    exact e.map_target hy
  left_inv' z hz := by
    have hfst : (e z).1 = c := (nMs f e he hz).trans z.2
    have hp : (c, (e z).2) = e z := Prod.ext hfst.symm rfl
    have ht : (c, (e z).2) ∈ e.target := hp.symm ▸ e.map_source hz
    rw [dif_pos ht]
    apply Subtype.ext
    change e.symm (c, (e z).2) = (z : M)
    rw [hp, e.left_inv hz]
  right_inv' y hy := by
    change (c, y) ∈ e.target at hy
    simp only [dif_pos hy]
    rw [e.right_inv hy]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    continuous_snd.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h))
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qq (fun y : ((fun y => (c, y)) ⁻¹' e.target : Set V) =>
        e.symm (c, (y : V))) :=
      e.symm.continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val) (fun y => y.2)
    have hs : Qq (fun y : ((fun y => (c, y)) ⁻¹' e.target : Set V) =>
        (⟨e.symm (c, (y : V)), he (c, (y : V)) y.2⟩ : (f ⁻¹' {c} : Set M))) :=
      hc.subtype_mk _
    convert hs using 1
    funext y
    exact dif_pos y.2
@[simp] theorem sof :
    (bZs f c e he z₀).source = Subtype.val ⁻¹' e.source := rfl
@[simp] theorem sog :
    (bZs f c e he z₀).target = (fun y => (c, y)) ⁻¹' e.target := rfl
@[simp] theorem jdO (z : (f ⁻¹' {c} : Set M)) :
    bZs f c e he z₀ z = (e z).2 := rfl
open scoped Classical in
theorem sqr {y : V} (hy : (c, y) ∈ e.target) :
    ((bZs f c e he z₀).symm y : M) = e.symm (c, y) := by
  change (dite ((c, y) ∈ e.target) _ _ : (f ⁻¹' {c} : Set M)).val = _
  rw [dif_pos hy]
end Poincare.Geometry.Manifold.aEk
end
end
section
set_option autoImplicit true
open Set Function
open scoped Manifold Topology ContDiff
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Poincare.Geometry.Manifold.ahV
variable {E : Type*} [Qc E] [Qh ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [Qb H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [Qb M] [Qe H M] [Ql I ∞ M]
  [I.Boundaryless]
def dLV (f : M → ℝ) (y : M) : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f y
@[simp] theorem snQ (f : M → ℝ) (y : M) (u : E) :
    dLV (I := I) f y u = fCb (I := I) f y u := rfl
theorem snR {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) :
    (dLV (I := I) f y : E →ₗ[ℝ] ℝ) ≠ 0 := by
  intro h0
  exact hdf (ContinuousLinearMap.ext fun u => DFunLike.congr_fun h0 u)
def cNV (f : M → ℝ) (y : M) : Submodule ℝ E :=
  LinearMap.ker (dLV (I := I) f y : E →ₗ[ℝ] ℝ)
theorem g5Q (f : M → ℝ) (y : M) (u : E) :
    u ∈ cNV (I := I) f y ↔ fCb (I := I) f y u = 0 :=
  LinearMap.mem_ker
def jdJ {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) : E :=
  have h : ∃ w : E, dLV (I := I) f y w ≠ 0 := by
    by_contra h
    push Not at h
    exact hdf (ContinuousLinearMap.ext fun v => by simpa using h v)
  (dLV (I := I) f y h.choose)⁻¹ • h.choose
@[simp] theorem snS {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) :
    dLV (I := I) f y (jdJ (I := I) hdf) = 1 := by
  have h : ∃ w : E, dLV (I := I) f y w ≠ 0 := by
    by_contra h
    push Not at h
    exact hdf (ContinuousLinearMap.ext fun v => by simpa using h v)
  rw [jdJ, map_smul, smul_eq_mul, inv_mul_cancel₀ h.choose_spec]
def g5R {f : M → ℝ} {y : M} (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) :
    E →L[ℝ] cNV (I := I) f y :=
  ContinuousLinearMap.codRestrict
    (ContinuousLinearMap.id ℝ E -
      (dLV (I := I) f y).smulRight (jdJ (I := I) hdf))
    (cNV (I := I) f y)
    (fun u => by
      simp only [g5Q, ← snQ,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, map_sub, map_smul, smul_eq_mul,
        snS hdf, mul_one, sub_self])
@[simp] theorem snT {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) (u : E) :
    (g5R (I := I) hdf u : E)
      = u - dLV (I := I) f y u • jdJ (I := I) hdf :=
  rfl
theorem nLi {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) {u : E}
    (hu : u ∈ cNV (I := I) f y) :
    (g5R (I := I) hdf u : E) = u := by
  have h : dLV (I := I) f y u = 0 :=
    (g5Q (I := I) f y u).1 hu
  rw [snT, h, zero_smul, sub_zero]
section Dimension
variable (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
theorem nLj {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) :
    Module.finrank ℝ (cNV (I := I) f y) = n := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero
    (snR (I := I) hdf)
  rw [Fact.out (p := Module.finrank ℝ E = n + 1)] at h
  show Module.finrank ℝ
    (LinearMap.ker (dLV (I := I) f y : E →ₗ[ℝ] ℝ)) = n
  omega
def jdK {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) :
    cNV (I := I) f y ≃L[ℝ] Qa ℝ (Fin n) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [nLj n hdf, finrank_euclideanSpace_fin])
def c60 {f : M → ℝ} {y : M} (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) :
    E →L[ℝ] Qa ℝ (Fin n) :=
  (jdK (I := I) n hdf : cNV (I := I) f y →L[ℝ] _)
    ∘L g5R (I := I) hdf
def a46 {f : M → ℝ} {y : M} (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) :
    Qa ℝ (Fin n) →L[ℝ] E :=
  (cNV (I := I) f y).subtypeL
    ∘L ((jdK (I := I) n hdf).symm :
      Qa ℝ (Fin n) →L[ℝ] cNV (I := I) f y)
theorem nLk {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) (z : Qa ℝ (Fin n)) :
    a46 (I := I) n hdf z ∈ cNV (I := I) f y :=
  ((jdK (I := I) n hdf).symm z).2
@[simp] theorem snU {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) (z : Qa ℝ (Fin n)) :
    c60 (I := I) n hdf (a46 (I := I) n hdf z) = z := by
  have hmem : a46 (I := I) n hdf z ∈ cNV (I := I) f y :=
    nLk (I := I) n hdf z
  have r8 : g5R (I := I) hdf (a46 (I := I) n hdf z)
      = ((jdK (I := I) n hdf).symm z) :=
    Subtype.ext (nLi (I := I) hdf hmem)
  simp only [c60, ContinuousLinearMap.coe_comp', Function.comp_apply,
    r8, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
theorem nLl {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) :
    Function.Injective ⇑(a46 (I := I) n hdf) := by
  intro u v huv
  simp only [a46, ContinuousLinearMap.coe_comp', Function.comp_apply,
    Submodule.subtypeL_apply, ContinuousLinearEquiv.coe_coe] at huv
  exact (ContinuousLinearEquiv.injective _) (Subtype.coe_injective huv)
theorem snV {f : M → ℝ} {y : M}
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) {u : E}
    (hu : u ∈ cNV (I := I) f y) :
    a46 (I := I) n hdf (c60 (I := I) n hdf u) = u := by
  have r8 : g5R (I := I) hdf u = (⟨u, hu⟩ : cNV (I := I) f y) :=
    Subtype.ext (nLi (I := I) hdf hu)
  simp only [c60, a46, ContinuousLinearMap.coe_comp',
    Function.comp_apply, r8, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, Submodule.subtypeL_apply]
end Dimension
section snW
variable {f : M → ℝ} (hf : Qp I 𝓘(ℝ, ℝ) ∞ f) (y : M)
  (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0)
def aAs : Qj E E :=
  (fCc hf y hdf).choose
theorem g5S :
    (aAs hf y hdf).source ⊆ (extChartAt I y).target :=
  (fCc
    hf y hdf).choose_spec.1
theorem g5O :
    extChartAt I y y ∈ (aAs hf y hdf).source :=
  (fCc
    hf y hdf).choose_spec.2.1
theorem kFk :
    aAs hf y hdf (extChartAt I y y) = extChartAt I y y :=
  (fCc
    hf y hdf).choose_spec.2.2.1
theorem nLm :
    extChartAt I y y ∈ (aAs hf y hdf).target := by
  have h := (aAs hf y hdf).map_source
    (g5O hf y hdf)
  rwa [kFk hf y hdf] at h
theorem snX :
    (aAs hf y hdf).symm (extChartAt I y y)
      = extChartAt I y y := by
  conv_lhs => rw [← kFk hf y hdf]
  exact (aAs hf y hdf).left_inv
    (g5O hf y hdf)
theorem kFf :
    Qf ℝ ∞ (aAs hf y hdf)
      (aAs hf y hdf).source :=
  (fCc
    hf y hdf).choose_spec.2.2.2.1
theorem jdL :
    Qf ℝ ∞ (aAs hf y hdf).symm
      (aAs hf y hdf).target :=
  (fCc
    hf y hdf).choose_spec.2.2.2.2.1
theorem nLn :
    ∀ v ∈ (aAs hf y hdf).target,
      f ((extChartAt I y).symm ((aAs hf y hdf).symm v))
        = f y + fCb (I := I) f y (v - extChartAt I y y) :=
  (fCc
    hf y hdf).choose_spec.2.2.2.2.2
theorem snY :
    (fderiv ℝ (aAs hf y hdf) (extChartAt I y y)) ∘L
      (fderiv ℝ (aAs hf y hdf).symm (extChartAt I y y))
      = ContinuousLinearMap.id ℝ E := by
  have d2n := nLm hf y hdf
  have bzF := g5O hf y hdf
  have hsymm : Jc (aAs hf y hdf).symm
      (fderiv ℝ (aAs hf y hdf).symm (extChartAt I y y))
      (extChartAt I y y) :=
    (((jdL hf y hdf).contDiffAt
      ((aAs hf y hdf).open_target.mem_nhds
        d2n)).differentiableAt (by simp)).hasFDerivAt
  have hG : Jc (aAs hf y hdf)
      (fderiv ℝ (aAs hf y hdf) (extChartAt I y y))
      ((aAs hf y hdf).symm (extChartAt I y y)) := by
    rw [snX hf y hdf]
    exact (((kFf hf y hdf).contDiffAt
      ((aAs hf y hdf).open_source.mem_nhds
        bzF)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hG.comp (extChartAt I y y) hsymm
  have hev : (id : E → E) =ᶠ[𝓝 (extChartAt I y y)]
      (⇑(aAs hf y hdf)
        ∘ ⇑(aAs hf y hdf).symm) :=
    (Filter.eventually_of_mem
      ((aAs hf y hdf).open_target.mem_nhds d2n)
      fun v hv => ((aAs hf y hdf).right_inv hv).symm)
  exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id _)
theorem nLo :
    Function.Injective
      ⇑(fderiv ℝ (aAs hf y hdf).symm (extChartAt I y y)) := by
  intro u v huv
  have h := congrArg
    (⇑(fderiv ℝ (aAs hf y hdf) (extChartAt I y y))) huv
  have hid := snY hf y hdf
  have hu := ContinuousLinearMap.ext_iff.1 hid u
  have hv := ContinuousLinearMap.ext_iff.1 hid v
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq] at hu hv
  rw [← hu, ← hv]
  exact h
theorem snZ {x : M} (hx : f x = f y)
    (hx1 : x ∈ (extChartAt I y).source)
    (hx2 : extChartAt I y x ∈ (aAs hf y hdf).source) :
    aAs hf y hdf (extChartAt I y x) - extChartAt I y y
      ∈ cNV (I := I) f y := by
  rw [g5Q]
  have hv : aAs hf y hdf (extChartAt I y x)
      ∈ (aAs hf y hdf).target :=
    (aAs hf y hdf).map_source hx2
  have h := nLn hf y hdf _ hv
  rw [(aAs hf y hdf).left_inv hx2,
    (extChartAt I y).left_inv hx1, hx] at h
  linarith
end snW
section sn0
variable {f : M → ℝ} (hf : Qp I 𝓘(ℝ, ℝ) ∞ f) (y : M)
  (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0)
def e8v : Set M :=
  (extChartAt I y).source
    ∩ extChartAt I y ⁻¹' (aAs hf y hdf).source
theorem sn1 : IsOpen (e8v hf y hdf) :=
  isOpen_extChartAt_preimage' y (aAs hf y hdf).open_source
theorem kFl : y ∈ e8v hf y hdf :=
  ⟨mem_extChartAt_source (I := I) y, g5O hf y hdf⟩
variable (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
def djq : Set (Qa ℝ (Fin n)) :=
  (fun z => extChartAt I y y + a46 (I := I) n hdf z)
    ⁻¹' (aAs hf y hdf).target
theorem nLp : IsOpen (djq hf y hdf n) :=
  (aAs hf y hdf).open_target.preimage
    (continuous_const.add (a46 (I := I) n hdf).continuous)
theorem sn2 (z : Qa ℝ (Fin n)) :
    fCb (I := I) f y (a46 (I := I) n hdf z) = 0 :=
  (g5Q (I := I) f y _).1 (nLk (I := I) n hdf z)
variable (c : ℝ)
theorem nLq {z : Qa ℝ (Fin n)}
    (hz : z ∈ djq hf y hdf n) (hy : f y = c) :
    (extChartAt I y).symm ((aAs hf y hdf).symm
      (extChartAt I y y + a46 (I := I) n hdf z)) ∈ (f ⁻¹' {c} : Set M) := by
  have h := nLn hf y hdf _ hz
  rw [mem_preimage, mem_singleton_iff, h, add_sub_cancel_left,
    sn2, add_zero, hy]
theorem sn3 {z : Qa ℝ (Fin n)}
    (hz : z ∈ djq hf y hdf n) :
    (extChartAt I y).symm ((aAs hf y hdf).symm
      (extChartAt I y y + a46 (I := I) n hdf z))
      ∈ e8v hf y hdf := by
  have h1 : (aAs hf y hdf).symm
      (extChartAt I y y + a46 (I := I) n hdf z)
      ∈ (aAs hf y hdf).source :=
    (aAs hf y hdf).map_target hz
  have h2 := g5S hf y hdf h1
  refine ⟨(extChartAt I y).map_target h2, ?_⟩
  rw [mem_preimage, (extChartAt I y).right_inv h2]
  exact h1
theorem kFm {x : M} (hxc : f x = f y)
    (hx : x ∈ e8v hf y hdf) :
    extChartAt I y y + a46 (I := I) n hdf (c60 (I := I) n hdf
      (aAs hf y hdf (extChartAt I y x) - extChartAt I y y))
      = aAs hf y hdf (extChartAt I y x) := by
  rw [snV (I := I) n hdf
    (snZ hf y hdf hxc hx.1 hx.2)]
  abel
theorem bKH (x : (f ⁻¹' {c} : Set M)) : f ↑x = c := x.2
open scoped Classical in
def dLW (hy : f y = c) :
    Qj (f ⁻¹' {c} : Set M) (Qa ℝ (Fin n)) where
  toFun x := c60 (I := I) n hdf
    (aAs hf y hdf (extChartAt I y ↑x) - extChartAt I y y)
  invFun z :=
    if hz : z ∈ djq hf y hdf n then
      ⟨(extChartAt I y).symm ((aAs hf y hdf).symm
        (extChartAt I y y + a46 (I := I) n hdf z)),
        nLq hf y hdf n c hz hy⟩
    else ⟨y, by simp [hy]⟩
  source := Subtype.val ⁻¹' e8v hf y hdf
  target := djq hf y hdf n
  map_source' x hx := by
    rw [mem_preimage] at hx
    have hxc : f ↑x = f y := by rw [bKH c x, hy]
    show extChartAt I y y + a46 (I := I) n hdf _
      ∈ (aAs hf y hdf).target
    rw [kFm hf y hdf n hxc hx]
    exact (aAs hf y hdf).map_source hx.2
  map_target' z hz := by
    rw [mem_preimage, dif_pos hz]
    exact sn3 hf y hdf n hz
  left_inv' x hx := by
    rw [mem_preimage] at hx
    have hxc : f ↑x = f y := by rw [bKH c x, hy]
    have hmem : c60 (I := I) n hdf
        (aAs hf y hdf (extChartAt I y ↑x) - extChartAt I y y)
        ∈ djq hf y hdf n := by
      show extChartAt I y y + a46 (I := I) n hdf _
        ∈ (aAs hf y hdf).target
      rw [kFm hf y hdf n hxc hx]
      exact (aAs hf y hdf).map_source hx.2
    rw [dif_pos hmem]
    refine Subtype.ext ?_
    show (extChartAt I y).symm ((aAs hf y hdf).symm _) = ↑x
    rw [kFm hf y hdf n hxc hx,
      (aAs hf y hdf).left_inv hx.2,
      (extChartAt I y).left_inv hx.1]
  right_inv' z hz := by
    rw [dif_pos hz]
    have h1 : (aAs hf y hdf).symm
        (extChartAt I y y + a46 (I := I) n hdf z)
        ∈ (aAs hf y hdf).source :=
      (aAs hf y hdf).map_target hz
    have h2 := g5S hf y hdf h1
    show c60 (I := I) n hdf
      (aAs hf y hdf (extChartAt I y ((extChartAt I y).symm
        ((aAs hf y hdf).symm
          (extChartAt I y y + a46 (I := I) n hdf z)))) - extChartAt I y y) = z
    rw [(extChartAt I y).right_inv h2,
      (aAs hf y hdf).right_inv hz, add_sub_cancel_left,
      snU]
  open_source :=
    (sn1 hf y hdf).preimage continuous_subtype_val
  open_target := nLp hf y hdf n
  continuousOn_toFun := by
    have h1 : Qg
        (fun x : M => aAs hf y hdf (extChartAt I y x))
        (e8v hf y hdf) :=
      (aAs hf y hdf).continuousOn.comp
        ((continuousOn_extChartAt (I := I) y).mono inter_subset_left)
        fun x hx => hx.2
    have h2 : Qg
        (fun x : (f ⁻¹' {c} : Set M) =>
          aAs hf y hdf (extChartAt I y ↑x))
        (Subtype.val ⁻¹' e8v hf y hdf) :=
      h1.comp continuous_subtype_val.continuousOn fun x hx => hx
    exact ((c60 (I := I) n hdf).continuous.comp
      (continuous_id.sub continuous_const)).comp_continuousOn h2
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    have hg : Qg (fun z => (extChartAt I y).symm
        ((aAs hf y hdf).symm
          (extChartAt I y y + a46 (I := I) n hdf z)))
        (djq hf y hdf n) := by
      refine (continuousOn_extChartAt_symm (I := I) y).comp
        ((aAs hf y hdf).continuousOn_symm.comp
          (continuous_const.add (a46 (I := I) n hdf).continuous).continuousOn
          fun z hz => hz) ?_
      exact fun z hz => g5S hf y hdf
        ((aAs hf y hdf).map_target hz)
    have hr : Qq fun z : (djq hf y hdf n) =>
        (⟨(extChartAt I y).symm ((aAs hf y hdf).symm
          (extChartAt I y y + a46 (I := I) n hdf ↑z)),
          nLq hf y hdf n c z.2 hy⟩ : (f ⁻¹' {c} : Set M)) :=
      (continuousOn_iff_continuous_restrict.1 hg).subtype_mk _
    convert hr using 1
    funext z
    simp only [restrict_apply, dif_pos z.2]
theorem nLr (hy : f y = c) (x : (f ⁻¹' {c} : Set M)) :
    dLW hf y hdf n c hy x
      = c60 (I := I) n hdf
          (aAs hf y hdf (extChartAt I y ↑x)
            - extChartAt I y y) := rfl
open scoped Classical in
theorem jdM (hy : f y = c)
    {z : Qa ℝ (Fin n)} (hz : z ∈ djq hf y hdf n) :
    ((dLW hf y hdf n c hy).symm z : M)
      = (extChartAt I y).symm ((aAs hf y hdf).symm
          (extChartAt I y y + a46 (I := I) n hdf z)) := by
  show (dite (z ∈ djq hf y hdf n) _ _ : (f ⁻¹' {c} : Set M)).val
    = _
  rw [dif_pos hz]
end sn0
section sn4
variable {f : M → ℝ} (hf : Qp I 𝓘(ℝ, ℝ) ∞ f)
  (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (c : ℝ)
@[reducible] def cj0
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    Qe (Qa ℝ (Fin n)) (f ⁻¹' {c} : Set M) where
  atlas := ⋃ x : (f ⁻¹' {c} : Set M),
    {dLW hf ↑x (hreg ↑x (bKH c x)) n c
      (bKH c x)}
  chartAt x := dLW hf ↑x (hreg ↑x (bKH c x)) n c
    (bKH c x)
  mem_chart_source x :=
    kFl hf ↑x (hreg ↑x (bKH c x))
  chart_mem_atlas x := mem_iUnion.2 ⟨x, rfl⟩
theorem sn5 (y y' : M)
    (hdf : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0) (hdf' : mfderiv I 𝓘(ℝ, ℝ) f y' ≠ 0)
    (hy : f y = c) (hy' : f y' = c) :
    Qf ℝ ∞
      (((dLW hf y hdf n c hy).symm.trans
        (dLW hf y' hdf' n c hy')) :
          Qa ℝ (Fin n) → Qa ℝ (Fin n))
      ((dLW hf y hdf n c hy).symm.trans
        (dLW hf y' hdf' n c hy')).source := by
  intro z hz
  have hz1 : z ∈ djq hf y hdf n := hz.1
  have hsymm := jdM hf y hdf n c hy hz1
  have hz2 : ((dLW hf y hdf n c hy).symm z : M)
      ∈ e8v hf y' hdf' := hz.2
  rw [hsymm] at hz2
  have ha : Qo ℝ ∞
      (fun w : Qa ℝ (Fin n) =>
        extChartAt I y y + a46 (I := I) n hdf w) z :=
    (contDiff_const.add (a46 (I := I) n hdf).contDiff).contDiffAt
  have hb : Qo ℝ ∞ (aAs hf y hdf).symm
      (extChartAt I y y + a46 (I := I) n hdf z) :=
    (jdL hf y hdf).contDiffAt
      ((aAs hf y hdf).open_target.mem_nhds hz1)
  have hsrc : ((extChartAt I y).symm ≫ extChartAt I y').source
      = (extChartAt I y).target
        ∩ (extChartAt I y).symm ⁻¹' (extChartAt I y').source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  have dwT : (aAs hf y hdf).symm
      (extChartAt I y y + a46 (I := I) n hdf z)
      ∈ ((extChartAt I y).symm ≫ extChartAt I y').source := by
    rw [hsrc]
    exact ⟨g5S hf y hdf
      ((aAs hf y hdf).map_target hz1), hz2.1⟩
  have bHx : IsOpen (((extChartAt I y).symm ≫ extChartAt I y').source) := by
    rw [hsrc]
    exact (continuousOn_extChartAt_symm (I := I) y).isOpen_inter_preimage
      (isOpen_extChartAt_target y) (isOpen_extChartAt_source y')
  have hc : Qo ℝ ∞ (extChartAt I y' ∘ (extChartAt I y).symm)
      ((aAs hf y hdf).symm
        (extChartAt I y y + a46 (I := I) n hdf z)) :=
    (contDiffOn_ext_coord_change y' y).contDiffAt (bHx.mem_nhds dwT)
  have hd : Qo ℝ ∞ (aAs hf y' hdf')
      (extChartAt I y' ((extChartAt I y).symm
        ((aAs hf y hdf).symm
          (extChartAt I y y + a46 (I := I) n hdf z)))) :=
    (kFf hf y' hdf').contDiffAt
      ((aAs hf y' hdf').open_source.mem_nhds hz2.2)
  have he : Qo ℝ ∞
      (fun u : E => c60 (I := I) n hdf' (u - extChartAt I y' y'))
      (aAs hf y' hdf'
        (extChartAt I y' ((extChartAt I y).symm
          ((aAs hf y hdf).symm
            (extChartAt I y y + a46 (I := I) n hdf z))))) :=
    ((c60 (I := I) n hdf').contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffAt
  have h1 : Qo ℝ ∞
      ((extChartAt I y' ∘ (extChartAt I y).symm)
        ∘ (aAs hf y hdf).symm)
      (extChartAt I y y + a46 (I := I) n hdf z) :=
    hc.comp _ hb
  have h2 : Qo ℝ ∞
      (((extChartAt I y' ∘ (extChartAt I y).symm)
          ∘ (aAs hf y hdf).symm)
        ∘ fun w : Qa ℝ (Fin n) =>
          extChartAt I y y + a46 (I := I) n hdf w) z :=
    h1.comp z ha
  have h3 : Qo ℝ ∞
      ((aAs hf y' hdf')
        ∘ (((extChartAt I y' ∘ (extChartAt I y).symm)
            ∘ (aAs hf y hdf).symm)
          ∘ fun w : Qa ℝ (Fin n) =>
            extChartAt I y y + a46 (I := I) n hdf w)) z :=
    hd.comp z h2
  have hcomp : Qo ℝ ∞
      ((fun u : E => c60 (I := I) n hdf' (u - extChartAt I y' y'))
        ∘ ((aAs hf y' hdf')
          ∘ (((extChartAt I y' ∘ (extChartAt I y).symm)
              ∘ (aAs hf y hdf).symm)
            ∘ fun w : Qa ℝ (Fin n) =>
              extChartAt I y y + a46 (I := I) n hdf w))) z :=
    he.comp z h3
  refine hcomp.contDiffWithinAt.congr ?_ ?_
  · intro w hw
    have hw1 : w ∈ djq hf y hdf n := hw.1
    rw [OpenPartialHomeomorph.trans_apply,
      nLr hf y' hdf' n c hy',
      jdM hf y hdf n c hy hw1]
    rfl
  · rw [OpenPartialHomeomorph.trans_apply,
      nLr hf y' hdf' n c hy',
      jdM hf y hdf n c hy hz1]
    rfl
theorem sn6
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    letI := cj0 hf n c hreg
    Ql (𝓡 n) ∞ (f ⁻¹' {c} : Set M) := by
  letI := cj0 hf n c hreg
  refine isManifold_of_contDiffOn (𝓡 n) ∞ (f ⁻¹' {c} : Set M) ?_
  intro e e' he he'
  obtain ⟨x, hx⟩ := mem_iUnion.1 he
  obtain ⟨x', hx'⟩ := mem_iUnion.1 he'
  rw [mem_singleton_iff] at hx hx'
  subst hx hx'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.inter_univ, Set.preimage_id, Function.comp_def, id_eq]
  exact sn5 hf n c ↑x ↑x' _ _ _ _
theorem sn7
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (x₀ : (f ⁻¹' {c} : Set M)) :
    (letI := cj0 hf n c hreg;
      extChartAt (𝓡 n) x₀ x₀) = 0 := by
  show c60 (I := I) n (hreg ↑x₀ (bKH c x₀))
    (aAs hf ↑x₀ (hreg ↑x₀ (bKH c x₀))
      (extChartAt I (↑x₀ : M) ↑x₀) - extChartAt I (↑x₀ : M) ↑x₀) = 0
  rw [kFk hf ↑x₀ (hreg ↑x₀ (bKH c x₀)),
    sub_self, map_zero]
theorem nLs
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (x₀ : (f ⁻¹' {c} : Set M)) :
    letI := cj0 hf n c hreg
    writtenInExtChartAt (𝓡 n) I x₀ ((↑) : (f ⁻¹' {c} : Set M) → M)
      =ᶠ[𝓝 (extChartAt (𝓡 n) x₀ x₀)]
      (⇑(aAs hf ↑x₀ (hreg ↑x₀ (bKH c x₀))).symm
        ∘ fun w => extChartAt I (↑x₀ : M) ↑x₀
          + a46 (I := I) n (hreg ↑x₀ (bKH c x₀)) w) := by
  letI := cj0 hf n c hreg
  have hy : f ↑x₀ = c := bKH c x₀
  have hdf : mfderiv I 𝓘(ℝ, ℝ) f ↑x₀ ≠ 0 := hreg ↑x₀ hy
  have hz₀ : extChartAt (𝓡 n) x₀ x₀ ∈ djq hf ↑x₀ hdf n :=
    (dLW hf ↑x₀ hdf n c hy).map_source
      (kFl hf ↑x₀ hdf)
  refine Filter.eventuallyEq_of_mem
    ((nLp hf ↑x₀ hdf n).mem_nhds hz₀) fun z hz => ?_
  have hval : (((extChartAt (𝓡 n) x₀).symm z : (f ⁻¹' {c} : Set M)) : M)
      = (extChartAt I (↑x₀ : M)).symm ((aAs hf ↑x₀ hdf).symm
          (extChartAt I (↑x₀ : M) ↑x₀ + a46 (I := I) n hdf z)) := by
    have h0 : (extChartAt (𝓡 n) x₀).symm z
        = (dLW hf ↑x₀ hdf n c hy).symm z := rfl
    rw [h0]
    exact jdM hf ↑x₀ hdf n c hy hz
  have hmem : (aAs hf ↑x₀ hdf).symm
      (extChartAt I (↑x₀ : M) ↑x₀ + a46 (I := I) n hdf z)
      ∈ (extChartAt I (↑x₀ : M)).target :=
    g5S hf ↑x₀ hdf
      ((aAs hf ↑x₀ hdf).map_target hz)
  show extChartAt I (↑x₀ : M) (((extChartAt (𝓡 n) x₀).symm z :
      (f ⁻¹' {c} : Set M)) : M) = _
  rw [hval, (extChartAt I (↑x₀ : M)).right_inv hmem]
  rfl
theorem kFe
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    letI := cj0 hf n c hreg
    Qp (𝓡 n) I ∞ ((↑) : (f ⁻¹' {c} : Set M) → M) := by
  letI := cj0 hf n c hreg
  intro x₀
  have hy : f ↑x₀ = c := bKH c x₀
  have hdf : mfderiv I 𝓘(ℝ, ℝ) f ↑x₀ ≠ 0 := hreg ↑x₀ hy
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hz₀ : extChartAt (𝓡 n) x₀ x₀ ∈ djq hf ↑x₀ hdf n :=
    (dLW hf ↑x₀ hdf n c hy).map_source
      (kFl hf ↑x₀ hdf)
  have ha : Qo ℝ ∞
      (fun w : Qa ℝ (Fin n) =>
        extChartAt I (↑x₀ : M) ↑x₀ + a46 (I := I) n hdf w)
      (extChartAt (𝓡 n) x₀ x₀) :=
    (contDiff_const.add (a46 (I := I) n hdf).contDiff).contDiffAt
  have hb : Qo ℝ ∞ (aAs hf ↑x₀ hdf).symm
      (extChartAt I (↑x₀ : M) ↑x₀
        + a46 (I := I) n hdf (extChartAt (𝓡 n) x₀ x₀)) :=
    (jdL hf ↑x₀ hdf).contDiffAt
      ((aAs hf ↑x₀ hdf).open_target.mem_nhds hz₀)
  have hcomp := hb.comp (extChartAt (𝓡 n) x₀ x₀) ha
  exact ((hcomp.congr_of_eventuallyEq
    (nLs hf n c hreg x₀)).contDiffWithinAt)
theorem nLt
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (x₀ : (f ⁻¹' {c} : Set M)) :
    letI := cj0 hf n c hreg
    HasMFDerivAt (𝓡 n) I ((↑) : (f ⁻¹' {c} : Set M) → M) x₀
      ((fderiv ℝ (aAs hf ↑x₀
          (hreg ↑x₀ (bKH c x₀))).symm
          (extChartAt I (↑x₀ : M) ↑x₀))
        ∘L a46 (I := I) n (hreg ↑x₀ (bKH c x₀))) := by
  letI := cj0 hf n c hreg
  have hy : f ↑x₀ = c := bKH c x₀
  have hdf : mfderiv I 𝓘(ℝ, ℝ) f ↑x₀ ≠ 0 := hreg ↑x₀ hy
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hev := nLs hf n c hreg x₀
  have hz0 := sn7 hf n c hreg x₀
  rw [hz0] at hev ⊢
  have hι : Jc
      (fun w : Qa ℝ (Fin n) =>
        extChartAt I (↑x₀ : M) ↑x₀ + a46 (I := I) n hdf w)
      (a46 (I := I) n hdf : Qa ℝ (Fin n) →L[ℝ] E) 0 :=
    (a46 (I := I) n hdf).hasFDerivAt.const_add _
  have hι0 : extChartAt I (↑x₀ : M) ↑x₀ + a46 (I := I) n hdf 0
      = extChartAt I (↑x₀ : M) ↑x₀ := by
    rw [map_zero, add_zero]
  have hGs : Jc (aAs hf ↑x₀ hdf).symm
      (fderiv ℝ (aAs hf ↑x₀ hdf).symm
        (extChartAt I (↑x₀ : M) ↑x₀))
      (extChartAt I (↑x₀ : M) ↑x₀ + a46 (I := I) n hdf 0) := by
    rw [hι0]
    have d2n := nLm hf ↑x₀ hdf
    exact (((jdL hf ↑x₀ hdf).contDiffAt
      ((aAs hf ↑x₀ hdf).open_target.mem_nhds
        d2n)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hGs.comp (0 : Qa ℝ (Fin n)) hι
  exact (hcomp.congr_of_eventuallyEq hev).hasFDerivWithinAt
theorem kFn
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (x₀ : (f ⁻¹' {c} : Set M)) :
    letI := cj0 hf n c hreg
    mfderiv (𝓡 n) I ((↑) : (f ⁻¹' {c} : Set M) → M) x₀
      = (fderiv ℝ (aAs hf ↑x₀
          (hreg ↑x₀ (bKH c x₀))).symm
          (extChartAt I (↑x₀ : M) ↑x₀))
        ∘L a46 (I := I) n (hreg ↑x₀ (bKH c x₀)) := by
  letI := cj0 hf n c hreg
  exact (nLt hf n c hreg x₀).mfderiv
theorem sn8
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (x₀ : (f ⁻¹' {c} : Set M)) :
    letI := cj0 hf n c hreg
    Function.Injective
      ⇑(mfderiv (𝓡 n) I ((↑) : (f ⁻¹' {c} : Set M) → M) x₀) := by
  letI := cj0 hf n c hreg
  rw [kFn hf n c hreg x₀]
  exact (nLo hf ↑x₀
    (hreg ↑x₀ (bKH c x₀))).comp
    (nLl n (hreg ↑x₀ (bKH c x₀)))
theorem sn9
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (x₀ : (f ⁻¹' {c} : Set M)) (v : Qa ℝ (Fin n)) :
    letI := cj0 hf n c hreg
    fCb (I := I) f ↑x₀
      (mfderiv (𝓡 n) I ((↑) : (f ⁻¹' {c} : Set M) → M) x₀ v) = 0 := by
  letI := cj0 hf n c hreg
  have hg : Qk I 𝓘(ℝ, ℝ) f ↑x₀ :=
    (hf ↑x₀).mdifferentiableAt (by simp)
  have hval : Qk (𝓡 n) I ((↑) : (f ⁻¹' {c} : Set M) → M) x₀ :=
    (nLt hf n c hreg x₀).mdifferentiableAt
  have hchain := mfderiv_comp x₀ hg hval
  have hconst : (f ∘ ((↑) : (f ⁻¹' {c} : Set M) → M)) = fun _ => c :=
    funext fun x => bKH c x
  rw [hconst, mfderiv_const] at hchain
  have h := ContinuousLinearMap.ext_iff.1 hchain.symm v
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at h
  exact h
theorem soa
    (hreg : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0)
    (x₀ : (f ⁻¹' {c} : Set M)) :
    letI := cj0 hf n c hreg
    (mfderiv (𝓡 n) I ((↑) : (f ⁻¹' {c} : Set M) → M) x₀ :
        Qa ℝ (Fin n) →L[ℝ] E).range
      = cNV (I := I) f ↑x₀ := by
  letI := cj0 hf n c hreg
  have sob : LinearMap.range
      ((((fderiv ℝ (aAs hf ↑x₀ (hreg ↑x₀ (bKH c x₀))).symm
          (extChartAt I (↑x₀ : M) ↑x₀))
        ∘L a46 (I := I) n (hreg ↑x₀ (bKH c x₀))) :
          Qa ℝ (Fin n) →L[ℝ] E) : Qa ℝ (Fin n) →ₗ[ℝ] E)
      = cNV (I := I) f ↑x₀ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro u hu
      obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hu
      have h := sn9 hf n c hreg x₀ v
      rw [kFn hf n c hreg x₀] at h
      exact (g5Q (I := I) f ↑x₀ _).2 h
    · have hinj : Function.Injective
          ⇑((((fderiv ℝ (aAs hf ↑x₀
                (hreg ↑x₀ (bKH c x₀))).symm
              (extChartAt I (↑x₀ : M) ↑x₀))
            ∘L a46 (I := I) n (hreg ↑x₀ (bKH c x₀))) :
              Qa ℝ (Fin n) →L[ℝ] E)) :=
        (nLo hf ↑x₀
          (hreg ↑x₀ (bKH c x₀))).comp
          (nLl n (hreg ↑x₀ (bKH c x₀)))
      rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
        nLj n (hreg ↑x₀ (bKH c x₀))]
  rw [kFn hf n c hreg x₀]
  exact sob
end sn4
end Poincare.Geometry.Manifold.ahV
end
end
section
set_option autoImplicit true
open Set Function TopologicalSpace Poincare.EuclideanSpace
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
namespace Poincare.Geometry.Manifold.ahV
theorem dLU
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin (n + 1))) M]
    [Ql (𝓡 (n + 1)) ∞ M]
    {f : M → ℝ} (hf : Qp (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (U : Opens M) {p : M} (hp : p ∈ U)
    (hreg : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ e : Qj (Qa ℝ (Fin (n + 1))) M,
      p ∈ e.target ∧ e.target ⊆ U ∧
      Qi (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e e.source ∧
      Qi (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e.symm e.target ∧
      ∀ y ∈ e.source, f (e y) = y 0 := by
  let E := Qa ℝ (Fin (n + 1))
  let κ : Qj M E := chartAt E p
  let F : E → ℝ := f ∘ κ.symm
  let a : E := κ p
  let V : Set E := κ.target ∩ κ.symm ⁻¹' U
  have hV : IsOpen V :=
    κ.continuousOn_symm.isOpen_inter_preimage κ.open_target U.isOpen
  have ha : a ∈ V := ⟨κ.map_source (mem_chart_source E p), by
    change κ.symm (κ p) ∈ U
    rwa [κ.left_inv (mem_chart_source E p)]⟩
  have hF : Qf ℝ ∞ F V :=
    (nLh hf p).mono (by
      intro x hx
      simpa [extChartAt, κ] using hx.1)
  have hder : Jc F (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f p) a :=
    kFh hf p
  let L := fderiv ℝ F a
  have hL : (L : E →ₗ[ℝ] ℝ) ≠ 0 := by
    intro hzero
    apply hreg
    rw [← hder.fderiv]
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hzero v
  obtain ⟨q, haq, hqV, hqa, hq, hqi, hqf, _⟩ :=
    Poincare.Analysis.kFi hV hF ha (LinearMap.surjective hL)
  have hdim : Module.finrank ℝ L.ker = n := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hL
    have hd : Module.finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
    rw [hd] at h
    omega
  let K : L.ker ≃L[ℝ] Qa ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, finrank_euclideanSpace_fin])
  let A : (ℝ × L.ker) ≃L[ℝ] E :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr K).trans (eGU n)
  let C := κ.trans (q.trans A.toHomeomorph.toOpenPartialHomeomorph)
  refine ⟨C.symm, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨mem_chart_source E p, haq, Set.mem_univ _⟩
  · intro x hx
    have hxV := (hqV hx.2.1).2
    change κ.symm (κ x) ∈ U at hxV
    rwa [κ.left_inv hx.1] at hxV
  · intro y hy
    have hyq : A.symm y ∈ q.target := hy.1.2
    have hyκ : q.symm (A.symm y) ∈ κ.target := hy.2
    have hA : Jb (𝓡 (n + 1)) 𝓘(ℝ, ℝ × L.ker) ∞ A.symm y :=
      A.symm.contDiff.contDiffAt.contMDiffAt
    have bZr := ((hqi _ hyq).contDiffAt (q.open_target.mem_nhds hyq)).contMDiffAt.comp y hA
    have snO : Jb (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ κ.symm
        (q.symm (A.symm y)) :=
      (contMDiffOn_extChartAt_symm (I := 𝓡 (n + 1)) (n := ∞) p).contMDiffAt
        (by simpa [extChartAt, κ] using κ.open_target.mem_nhds hyκ)
    exact (snO.comp y bZr).contMDiffWithinAt
  · intro x hx
    have hκ : Jb (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ κ x :=
      contMDiffAt_extChartAt' hx.1
    have cXU := ((hq _ hx.2.1).contDiffAt (q.open_source.mem_nhds hx.2.1)).contMDiffAt
    exact (A.contDiff.contDiffAt.contMDiffAt.comp x (cXU.comp x hκ)).contMDiffWithinAt
  · intro y hy
    have hx := C.symm.map_source hy
    have hfq := hqf (κ (C.symm y)) hx.2.1
    change (q (κ (C.symm y))).1 = f (κ.symm (κ (C.symm y))) at hfq
    rw [κ.left_inv hx.1] at hfq
    have aeV : A (q (κ (C.symm y))) = y := C.right_inv hy
    have fO := congrArg (fun v : E => v 0) aeV
    change (q (κ (C.symm y))).1 = y 0 at fO
    exact hfq.symm.trans fO
end Poincare.Geometry.Manifold.ahV
end
section
set_option autoImplicit true
open MeasureTheory Set
open scoped ContDiff Manifold Topology
namespace Poincare.Manifold
open Poincare.Analysis
theorem sqA
    {E : Type*} [Qc E] [Qh ℝ E]
    [FiniteDimensional ℝ E]
    (fCt : ∀ (V : Set E) (g : E → ℝ), IsOpen V →
      Qf ℝ ∞ g V →
      volume (g '' {x | x ∈ V ∧ ¬ Function.Surjective (fderiv ℝ g x)}) = 0)
    {M : Type*} [Qb M] [Qe E M]
    [Ql 𝓘(ℝ, E) ∞ M] [SecondCountableTopology M]
    {f : M → ℝ} (hf : Qp 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    volume (f '' {x | ¬ Function.Surjective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)}) = 0 := by
  let C : Set M := {x | ¬ Function.Surjective
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)}
  have hlocal (a : M) : volume (f '' (C ∩ (chartAt E a).source)) = 0 := by
    let e := chartAt E a
    let g : E → ℝ := f ∘ e.symm
    have he : Qi 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target :=
      contMDiffOn_chart_symm
    have hg : Qf ℝ ∞ g e.target :=
      (hf.comp_contMDiffOn he).contDiffOn
    apply measure_mono_null _ (fCt e.target g e.open_target hg)
    rintro y ⟨x, ⟨hxC, hxe⟩, rfl⟩
    refine ⟨e x, ⟨e.map_source hxe, ?_⟩, ?_⟩
    · have cd9 := (he (e x) (e.map_source hxe)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hxe))
      have hchain : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (e x) =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (e.symm (e x))).comp
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)) := by
        exact mfderiv_comp (e x) (hf.mdifferentiable (by simp) (e.symm (e x)))
          (cd9.mdifferentiableAt (by simp))
      have hnot : ¬ Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (e x)) := by
        rw [hchain]
        intro hsurj
        have aFj : e.symm (e x) ∈ C := (e.left_inv hxe).symm ▸ hxC
        apply aFj
        intro z
        obtain ⟨v, hv⟩ := hsurj z
        exact ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) v, hv⟩
      change ¬ Function.Surjective (fderiv ℝ g (e x))
      rw [mfderiv_eq_fderiv] at hnot
      exact hnot
    · exact congrArg f (e.left_inv hxe)
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : M => (chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  have aag : volume (⋃ a ∈ S, f '' (C ∩ (chartAt E a).source)) = 0 :=
    (measure_biUnion_null_iff hS).mpr (fun a _ => hlocal a)
  apply measure_mono_null _ aag
  rintro y ⟨x, hx, rfl⟩
  have hxc : x ∈ ⋃ a ∈ S, (chartAt E a).source := hcover.symm ▸ mem_univ x
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hxc
  exact mem_iUnion₂.mpr ⟨a, ha, ⟨x, ⟨hx, hxa⟩, rfl⟩⟩
end Poincare.Manifold
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold
variable {m : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin (m + 1))) M]
  {K C : Set M}
  [Qe (Jh (m + 1)) K]
  [Ql (𝓡∂ (m + 1)) ∞ K]
theorem spk
    (hK : Qr K)
    (hemb : _root_.Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞
      (Subtype.val : K → M))
    (hC : IsConnected C) (hCK : C ⊆ interior K) :
    ∃ (L : Set M) (CS : Qe (Jh (m + 1)) L),
      L ⊆ K ∧ Qr L ∧ IsConnected L ∧ C ⊆ interior L ∧
      @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ (m + 1)) ∞ L _ CS ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞
        (Subtype.val : L → M) := by
  classical
  obtain ⟨p, hp⟩ := hC.nonempty
  let pK : K := ⟨p, interior_subset (hCK hp)⟩
  let : LocallyPathConnectedSpace K := jdX (I := 𝓡∂ (m + 1))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : TopologicalSpace.Opens K := ⟨connectedComponent pK, isOpen_connectedComponent⟩
  have hS : Nonempty S := ⟨⟨pK, mem_connectedComponent⟩⟩
  let L : Set M := Subtype.val '' (S : Set K)
  let e : S ≃ₜ L := Topology.IsEmbedding.subtypeVal.homeomorphImage (S : Set K)
  let kFX := fun c : Qj K (Jh (m + 1)) =>
    (c.subtypeRestr hS).lift_openEmbedding e.isOpenEmbedding
  let CS : Qe (Jh (m + 1)) L := {
    atlas := kFX '' IsManifold.maximalAtlas (𝓡∂ (m + 1)) ∞ K
    chartAt := fun x => kFX (chartAt _ (e.symm x).val)
    mem_chart_source := by
      intro x
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using
        mem_chart_source (Jh (m + 1)) (e.symm x).val
    chart_mem_atlas := fun x =>
      ⟨chartAt _ (e.symm x).val, IsManifold.chart_mem_maximalAtlas _, rfl⟩ }
  let := CS
  have cj2 : Ql (𝓡∂ (m + 1)) ∞ L := {
    compatible := by
      rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
      rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
      apply (contDiffGroupoid ∞ (𝓡∂ (m + 1))).mem_of_eqOnSource
        (closedUnderRestriction'
          (StructureGroupoid.compatible_of_mem_maximalAtlas hc hd)
          (c.isOpen_inter_preimage_symm S.isOpen))
      exact c.subtypeRestr_symm_trans_subtypeRestr hS d }
  let := cj2
  have hCL : C ⊆ L := by
    change C ⊆ Subtype.val '' connectedComponent pK
    rw [← connectedComponentIn_eq_image pK.property]
    exact
      hC.isPreconnected.subset_connectedComponentIn hp
        (hCK.trans interior_subset)
  have spo : C ⊆ interior L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hCL hx
    rw [mem_interior_iff_mem_nhds]
    have hs := image_mem_map (m := (Subtype.val : K → M)) (S.isOpen.mem_nhds hy)
    rw [Topology.IsEmbedding.subtypeVal.map_nhds_of_mem y (by
      simpa only [Subtype.range_coe] using (mem_interior_iff_mem_nhds.mp (hCK hx)))] at hs
    exact hs
  refine ⟨L, CS, image_subset_iff.mpr (fun y _ => y.property),
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    spo, cj2, ?_⟩
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  refine ⟨hemb.isImmersion.complement, inferInstance, inferInstance, ?_⟩
  intro x
  have hi := hemb.isImmersion.isImmersionOfComplement_complement (e.symm x).val
  refine _root_.Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    continuous_subtype_val.continuousAt hi.equiv (kFX hi.domChart) hi.codChart
    ?_ ?_ ?_ hi.codChart_mem_maximalAtlas ?_
  · refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using
      hi.mem_domChart_source
  · convert hi.mem_codChart_source using 1
    change (x : M) = (e (e.symm x) : M)
    rw [e.apply_symm_apply]
  · exact IsManifold.subset_maximalAtlas ⟨hi.domChart, hi.domChart_mem_maximalAtlas, rfl⟩
  · intro z hz
    rw [OpenPartialHomeomorph.extend_target] at hz
    have hz' : z ∈ (hi.domChart.extend (𝓡∂ (m + 1))).target := by
      rw [OpenPartialHomeomorph.extend_target]
      exact ⟨hi.domChart.subtypeRestr_target_subset hS hz.1, hz.2⟩
    convert hi.writtenInCharts hz' using 1
    dsimp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm]
    apply congrArg (hi.codChart.extend (𝓡 (m + 1)))
    exact congrArg (Subtype.val : K → M) (hi.domChart.subtypeRestr_symm_apply hS hz.1)
end Poincare.Manifold
end
section
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold
theorem jdY
    {n : ℕ} {M : Type*} [Qb M] [T2Space M]
    [Qe (Qa ℝ (Fin (n + 1))) M]
    [Ql (𝓡 (n + 1)) ∞ M] [PreconnectedSpace M] [NoncompactSpace M]
    {K : Set M} [Qe (Jh (n + 1)) K]
    [Ql (𝓡∂ (n + 1)) ∞ K]
    (hK : Qr K) (hconn : IsConnected K)
    (hemb : _root_.Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞
      (Subtype.val : K → M)) : Nonempty (auB (n + 1) (interior K)) := by
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp hconn
  have himage := so8 hemb
  have hcl : closure (interior K) = K := by
    rw [← himage, hK.isClosed.isClosedEmbedding_subtypeVal.closure_image_eq,
      (kFP (I := 𝓡∂ (n + 1)) (M := K)).closure_eq,
      image_univ, Subtype.range_val]
  have hi : IsConnected (interior K) := by
    rw [← himage]
    exact (so6 (I := 𝓡∂ (n + 1)) (M := K)).isConnected.image
      _ continuous_subtype_val.continuousOn
  have hb : ((𝓡∂ (n + 1)).boundary K).Nonempty := by
    by_contra h
    have hinner : (𝓡∂ (n + 1)).interior K = univ := by
      rw [← compl_empty_iff, ModelWithCorners.compl_interior]
      exact not_nonempty_iff_eq_empty.mp h
    have hiK : interior K = K := by
      simpa only [hinner, image_univ, Subtype.range_val] using himage.symm
    have hopen : IsOpen K := hiK ▸ isOpen_interior
    have hKu : K = univ := (show IsClopen K from ⟨hK.isClosed, hopen⟩).eq_univ hconn.nonempty
    exact (not_compactSpace_iff.mpr ‹NoncompactSpace M›) (isCompact_univ_iff.mp (hKu ▸ hK))
  have ho : IsOpen (interior K) := isOpen_interior
  generalize hΩ : interior K = Ω at *
  cases hcl
  exact ⟨⟨ho, hi, hK, inferInstance, inferInstance, hemb, himage, hb⟩⟩
end Poincare.Manifold
end
section
set_option autoImplicit true
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare.Manifold
variable {E : Type*} [Qc E] [Qh ℝ E]
  [FiniteDimensional ℝ E]
theorem spp {n : ℕ} (hn : Module.finrank ℝ E = n + 1)
    (L : E →L[ℝ] ℝ) (hL : Surjective L) :
    ∃ A : (ℝ × L.ker) ≃L[ℝ] Qa ℝ (Fin (n + 1)),
      ∀ z, A z 0 = z.1 := by
  have hdim := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_self, hn]
    at hdim
  have hker : Module.finrank ℝ L.ker = Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_fin_fun]
    omega
  let B : L.ker ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq hker
  let A := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr B).trans
    ((Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)).trans
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (n + 1))).symm)
  refine ⟨A, ?_⟩
  intro z
  rfl
variable {M : Type*} [Qb M] [Qe E M]
  [Ql 𝓘(ℝ, E) ∞ M]
theorem kFY {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {f : M → ℝ}
    (hf : Qp 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (a : M) (c : ℝ)
    (hreg : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f a)) :
    ∃ e : Qj M (Qa ℝ (Fin (n + 1))),
      a ∈ e.source ∧
      Qi 𝓘(ℝ, E) 𝓘(ℝ, Qa ℝ (Fin (n + 1))) ∞ e e.source ∧
      Qi 𝓘(ℝ, Qa ℝ (Fin (n + 1))) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      (∀ x ∈ e.source, e x 0 = f x - c) ∧
      e.IsImage {x | c ≤ f x} {y | 0 ≤ y 0} := by
  let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f a
  obtain ⟨e0, ha, hea, he, hei, hef, dLY⟩ :=
    kFR hf a hreg
  obtain ⟨A, hA⟩ := spp hn L hreg
  let N : (ℝ × L.ker) ≃ₜ Qa ℝ (Fin (n + 1)) :=
    (Homeomorph.subRight (c, (0 : L.ker))).trans A.toHomeomorph
  have hN : Qu ℝ ∞ N := A.contDiff.comp (contDiff_id.sub contDiff_const)
  have hNi : Qu ℝ ∞ N.symm := A.symm.contDiff.add contDiff_const
  let e := e0.trans N.toOpenPartialHomeomorph
  have hs : e.source = e0.source := by simp [e]
  have ht : ∀ y ∈ e.target, N.symm y ∈ e0.target := by
    intro y hy
    exact hy.2
  have fO : ∀ x ∈ e.source, e x 0 = f x - c := by
    intro x hx
    change A (e0 x - (c, (0 : L.ker))) 0 = f x - c
    rw [hA]
    simp only [Prod.fst_sub, hef x (hs ▸ hx)]
  refine ⟨e, hs.symm ▸ ha, ?_, ?_, fO, ?_⟩
  · exact hN.contMDiff.comp_contMDiffOn (he.mono (fun x hx => hs ▸ hx))
  · exact hei.comp hNi.contMDiff.contMDiffOn ht
  · intro x hx
    change 0 ≤ e x 0 ↔ c ≤ f x
    rw [fO x hx]
    exact sub_nonneg
theorem kFZ {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {f : M → ℝ}
    (hf : Qq f) (c : ℝ) (a : M) (ha : c < f a) :
    ∃ e : Qj M (Qa ℝ (Fin (n + 1))),
      a ∈ e.source ∧
      Qi 𝓘(ℝ, E) 𝓘(ℝ, Qa ℝ (Fin (n + 1))) ∞ e e.source ∧
      Qi 𝓘(ℝ, Qa ℝ (Fin (n + 1))) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      e.IsImage {x | c ≤ f x} {y | 0 ≤ y 0} := by
  let B : E ≃L[ℝ] Qa ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hn)
  let φ := chartAt E a
  let v : Qa ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (n + 1))).symm
      (fun _ => 1 - B (φ a) 0)
  let N := B.toHomeomorph.trans (Homeomorph.addRight v)
  have hN : Qu ℝ ∞ N := B.contDiff.add contDiff_const
  have hNi : Qu ℝ ∞ N.symm :=
    B.symm.contDiff.comp (contDiff_id.add contDiff_const)
  let ψ := φ.trans N.toOpenPartialHomeomorph
  have hψa : a ∈ ψ.source := by simp [ψ, φ]
  have spr : ψ a 0 = 1 := by
    change B (φ a) 0 + (1 - B (φ a) 0) = 1
    ring
  have hpos : IsOpen {y : Qa ℝ (Fin (n + 1)) | 0 < y 0} :=
    isOpen_lt continuous_const (by fun_prop)
  let O := {x | c < f x} ∩ (ψ.source ∩ ψ ⁻¹' {y | 0 < y 0})
  have hO : IsOpen O := (isOpen_lt continuous_const hf).inter
    (ψ.continuousOn.isOpen_inter_preimage ψ.open_source hpos)
  let e := ψ.restrOpen O hO
  have hea : a ∈ e.source := ⟨hψa, ha, hψa, by simp [spr]⟩
  have hψ : Qi 𝓘(ℝ, E)
      𝓘(ℝ, Qa ℝ (Fin (n + 1))) ∞ ψ ψ.source :=
    hN.contMDiff.comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓘(ℝ, E))).mono (fun x hx => hx.1))
  have hψi : Qi 𝓘(ℝ, Qa ℝ (Fin (n + 1)))
      𝓘(ℝ, E) ∞ ψ.symm ψ.target :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E))).comp
      hNi.contMDiff.contMDiffOn (fun y hy => hy.2)
  refine ⟨e, hea, hψ.mono (fun x hx => hx.1),
    hψi.mono (fun y hy => hy.1), ?_⟩
  intro x hx
  change 0 ≤ e x 0 ↔ c ≤ f x
  exact iff_of_true (le_of_lt hx.2.2.2) (le_of_lt hx.2.1)
theorem spe {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {f : M → ℝ}
    (hf : Qp 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ)
    (hc : ∀ x, f x = c → Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x))
    (a : M) (ha : c ≤ f a) :
    ∃ e : Qj M (Qa ℝ (Fin (n + 1))),
      a ∈ e.source ∧
      Qi 𝓘(ℝ, E) 𝓘(ℝ, Qa ℝ (Fin (n + 1))) ∞ e e.source ∧
      Qi 𝓘(ℝ, Qa ℝ (Fin (n + 1))) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      e.IsImage {x | c ≤ f x} {y | 0 ≤ y 0} := by
  rcases ha.eq_or_lt with h | h
  · obtain ⟨e, he, hes, hei, hef, dLY⟩ :=
      kFY hn hf a c (hc a h.symm)
    exact ⟨e, he, hes, hei, dLY⟩
  · exact kFZ hn hf.continuous c a h
end Poincare.Manifold
end
section
set_option autoImplicit true
open Set Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace Poincare.Manifold
def nLP {X Y : Type*} [Qb X] [Qb Y]
    (e : Qj X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) :
    Qj (↥(e.source ∩ S)) (↥(e.target ∩ T)) := by
  let F : (↥(e.source ∩ S)) → (↥(e.target ∩ T)) := fun x =>
    ⟨e x, e.map_source x.2.1, (h.apply_mem_iff x.2.1).mpr x.2.2⟩
  let G : (↥(e.target ∩ T)) → (↥(e.source ∩ S)) := fun y =>
    ⟨e.symm y, e.symm.map_source y.2.1, (h.symm_apply_mem_iff y.2.1).mpr y.2.2⟩
  let p : PartialEquiv (↥(e.source ∩ S)) (↥(e.target ∩ T)) :=
    { toFun := F
      invFun := G
      source := Set.univ
      target := Set.univ
      map_source' := by simp
      map_target' := by simp
      left_inv' := by
        intro x hx
        apply Subtype.ext
        exact e.left_inv x.2.1
      right_inv' := by
        intro y hy
        apply Subtype.ext
        exact e.right_inv y.2.1 }
  refine
    { toPartialEquiv := p
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (e.continuousOn.comp continuous_subtype_val.continuousOn (by
      intro x hx
      exact x.2.1)).congr
    intro x hx
    rfl
  · apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (e.symm.continuousOn.comp continuous_subtype_val.continuousOn (by
      intro x hx
      exact x.2.1)).congr
    intro x hx
    rfl
@[simp] theorem aeWi
    {X Y : Type*} [Qb X] [Qb Y]
    (e : Qj X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (x : ↥(e.source ∩ S)) :
    ((nLP e h x : ↥(e.target ∩ T)) : Y) = e x := by
  rfl
@[simp] theorem aeWj
    {X Y : Type*} [Qb X] [Qb Y]
    (e : Qj X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (y : ↥(e.target ∩ T)) :
    (((nLP e h).symm y : ↥(e.source ∩ S)) : X) = e.symm y := by
  rfl
def fCl {X Y : Type*} [Qb X] [Qb Y]
    (e : Qj X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (a : S) (ha : (a : X) ∈ e.source) :
    Qj S T := by
  classical
  have haT : e a ∈ T := (h.apply_mem_iff ha).mpr a.2
  let F : S → T := fun x => if hx : (x : X) ∈ e.source then
    ⟨e x, (h.apply_mem_iff hx).mpr x.2⟩ else ⟨e a, haT⟩
  let G : T → S := fun y => if hy : (y : Y) ∈ e.target then
    ⟨e.symm y, (h.symm_apply_mem_iff hy).mpr y.2⟩ else a
  let p : PartialEquiv S T :=
    { toFun := F
      invFun := G
      source := Subtype.val ⁻¹' e.source
      target := Subtype.val ⁻¹' e.target
      map_source' := by
        intro x hx
        change (x : X) ∈ e.source at hx
        change (F x : Y) ∈ e.target
        simp [F, hx, e.map_source hx]
      map_target' := by
        intro y hy
        change (y : Y) ∈ e.target at hy
        change (G y : X) ∈ e.source
        simp [G, hy, e.symm.map_source hy]
      left_inv' := by
        intro x hx
        change (x : X) ∈ e.source at hx
        apply Subtype.ext
        simp [F, G, hx, e.map_source hx, e.left_inv hx]
      right_inv' := by
        intro y hy
        change (y : Y) ∈ e.target at hy
        apply Subtype.ext
        simp [F, G, hy, e.symm.map_source hy, e.right_inv hy] }
  refine
    { toPartialEquiv := p
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage continuous_subtype_val
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (e.continuousOn.comp continuous_subtype_val.continuousOn (by
      intro x hx
      exact hx)).congr
    intro x hx
    change (x : X) ∈ e.source at hx
    simp [p, F, hx]
  · apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply (e.symm.continuousOn.comp continuous_subtype_val.continuousOn (by
      intro y hy
      exact hy)).congr
    intro y hy
    change (y : Y) ∈ e.target at hy
    simp [p, G, hy]
@[simp] theorem nLQ
    {X Y : Type*} [Qb X] [Qb Y]
    (e : Qj X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (a : S) (ha : (a : X) ∈ e.source)
    {x : S} (hx : (x : X) ∈ e.source) :
    ((fCl e h a ha x : T) : Y) = e x := by
  simp [fCl, hx]
@[simp] theorem aeWk
    {X Y : Type*} [Qb X] [Qb Y]
    (e : Qj X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (a : S) (ha : (a : X) ∈ e.source) :
    (fCl e h a ha).source = Subtype.val ⁻¹' e.source := by
  rfl
@[simp] theorem aeWl
    {X Y : Type*} [Qb X] [Qb Y]
    (e : Qj X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (a : S) (ha : (a : X) ∈ e.source) :
    (fCl e h a ha).target = Subtype.val ⁻¹' e.target := by
  rfl
@[reducible] def kFQ {S H : Type*} [TopologicalSpace S]
    [Qb H] (charts : S → Qj S H)
    (hsource : ∀ x : S, x ∈ (charts x).source) : Qe H S :=
  { atlas := Set.range charts
    chartAt := charts
    mem_chart_source := hsource
    chart_mem_atlas := fun x => ⟨x, rfl⟩ }
@[simp] theorem nLR
    {X Y : Type*} [Qb X] [Qb Y]
    (e : Qj X Y) {S : Set X} {T : Set Y}
    (h : e.IsImage S T) (a : S) (ha : (a : X) ∈ e.source)
    {y : T} (hy : (y : Y) ∈ e.target) :
    (((fCl e h a ha).symm y : S) : X) = e.symm y := by
  simp [fCl, hy]
theorem so7
    {𝕜 E H : Type*} [Jl 𝕜]
    [Qc E] [Qh 𝕜 E] [Qb H]
    (I : ModelWithCorners 𝕜 E H) {k : E → E} {kc : H → H} {s r : Set E}
    (hs : IsOpen s) (hk : Qf 𝕜 ∞ k s)
    (hsub : r ⊆ s)
    (heq : EqOn (I ∘ kc ∘ I.symm) k r) :
    Qf 𝕜 ∞ (I ∘ kc ∘ I.symm) r := by
  apply (hk.mono hsub).congr
  intro x hx
  exact heq hx
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace Poincare.Geometry.Manifold
private theorem spZ
    {X F : Type*} [Qb X] [Qc F] [Qh ℝ F]
    {f : X → ℝ} {O : Set X} (hO : IsOpen O) {x : X} (hx : x ∈ O)
    (e : Qj X (ℝ × F)) (hxe : x ∈ e.source)
    (hef : ∀ y ∈ e.source, (e y).1 = f y) :
    Poincare.Topology.jd9 f O (f x) x := by
  have htarget : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e x) :=
    (e.symm.isOpen_inter_preimage hO).mem_nhds
      ⟨e.map_source hxe, by simpa only [mem_preimage, e.left_inv hxe] using hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp htarget
  have hBT : ball (e x) r ⊆ e.target := hball.trans inter_subset_left
  let V := e.symm '' ball (e x) r
  have hV : IsOpen V := e.isOpen_image_symm_of_subset_target isOpen_ball hBT
  have hxV : x ∈ V := ⟨e x, mem_ball_self hr, e.left_inv hxe⟩
  have hVO : V ⊆ O := by rintro y ⟨z, hz, rfl⟩; exact (hball hz).2
  have hVe : V ⊆ e.source := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_target (hBT hz)
  let A : Set (ℝ × F) := ball (e x) r ∩ {z | z.1 < f x}
  have hA : IsPreconnected A :=
    ((convex_ball (e x) r).inter
      (convex_halfSpace_lt (show IsLinearMap ℝ (Prod.fst : ℝ × F → ℝ) from
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (f x))).isPreconnected
  have himage : e.symm '' A = V ∩ f ⁻¹' Iio (f x) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
      have hval := hef (e.symm z) (e.map_target (hBT hz.1))
      rw [e.right_inv (hBT hz.1)] at hval
      change f (e.symm z) < f x
      rw [← hval]
      exact hz.2
    · rintro ⟨⟨z, hz, rfl⟩, hzy⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      have hval := hef (e.symm z) (e.map_target (hBT hz))
      rw [e.right_inv (hBT hz)] at hval
      change z.1 < f x
      rw [hval]
      exact hzy
  have g6b : e.IsImage (V ∩ f ⁻¹' Iio (f x)) A := by
    intro y hy
    constructor
    · intro hye
      rw [← himage]
      exact ⟨e y, hye, e.left_inv hy⟩
    · intro hyv
      rw [← himage] at hyv
      rcases hyv with ⟨z, hz, rfl⟩
      rwa [e.right_inv (hBT hz.1)]
  refine ⟨V, hV, hxV, hVO, ?_, ?_⟩
  · rw [← himage]
    exact hA.image e.symm (e.symm.continuousOn.mono (inter_subset_left.trans hBT))
  · intro y hy
    have hye := hVe hy.1
    apply (g6b.closure.apply_mem_iff hye).mp
    have azk : e y ∈ ball (e x) r := by
      rcases hy.1 with ⟨z, hz, rfl⟩
      simpa only [e.right_inv (hBT hz)] using hz
    have kF8 : e y ∈ closure ({z : ℝ × F | z.1 < f x}) := by
      have heq : {z : ℝ × F | z.1 < f x} = Iio (f x) ×ˢ (univ : Set F) := by ext z; simp
      rw [heq, closure_prod_eq, closure_Iio, closure_univ]
      exact ⟨by change (e y).1 ≤ f x; rw [hef y hye]; exact hy.2, mem_univ _⟩
    exact isOpen_ball.inter_closure ⟨azk, kF8⟩
theorem kF9
    {E : Type*} [Qc E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [Qb M] [Qe E M] [Ql 𝓘(ℝ, E) ∞ M]
    {f : M → ℝ} (hf : Qp 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ O)
    (hreg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Poincare.Topology.jd9 f O (f x) x := by
  let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  have hsurj : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) :=
    (LinearMap.surjective_iff_ne_zero (f := L.toLinearMap)).mpr (by
      intro heq
      apply hreg
      ext v
      exact congrArg (fun A : E →ₗ[ℝ] ℝ => A v) heq)
  obtain ⟨e, hxe, _, _, _, hef, _⟩ :=
    Poincare.Manifold.kFR hf x hsurj
  exact spZ hO hx e hxe hef
end Poincare.Geometry.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace Poincare.Geometry.Manifold
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
theorem b8N
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (E n) M] [Ql (𝓡 n) ∞ M]
    {f : M → ℝ} (hf : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hmin : IsLocalMin f x) : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = 0 := by
  have lC : IsLocalMin (f ∘ (extChartAt (𝓡 n) x).symm)
      (extChartAt (𝓡 n) x x) := by
    apply IsLocalMin.comp_continuous _ (continuousAt_extChartAt_symm (I := 𝓡 n) x)
    simpa only [(extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)] using hmin
  exact lC.hasFDerivAt_eq_zero (ahV.kFh hf x)
end Poincare.Geometry.Manifold
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
theorem pFJ
    {X : Type*} [Qb X] [Jf X] [SecondCountableTopology X]
    {U : Set X} (hU : IsOpen U) :
    ∃ A : ℕ → Set X, (∀ m, Qr (A m)) ∧ (∀ m, A m ⊆ U) ∧ Monotone A ∧
      ∀ K, Qr K → K ⊆ U → ∃ m, K ⊆ A m := by
  let : Jf U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  refine ⟨fun m => Subtype.val '' E m, fun m => (E.isCompact m).image continuous_subtype_val,
    fun _ _ hx => ?_, fun i j hij => image_mono (E.subset hij), ?_⟩
  · rcases hx with ⟨x, _, rfl⟩
    exact x.property
  · intro K hK hKU
    have hpre : Qr ((Subtype.val : U → X) ⁻¹' K) := by
      apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      rwa [image_preimage_eq_of_subset (by simpa only [Subtype.range_coe] using hKU)]
    obtain ⟨m, hm⟩ := E.exists_superset_of_isCompact hpre
    exact ⟨m, fun x hx => ⟨⟨x, hKU hx⟩, hm hx, rfl⟩⟩
namespace d5
attribute [local instance] topologicalSpace chartedSpace isManifold abd
theorem yDY {n : ℕ} (C : d5 n) :
    ∃ q : ℕ → C.carrier, ∀ x : C.carrier, ∃ i, x ∈ (extChartAt (𝓡 n) (q i)).source := by
  classical
  obtain ⟨s, hsc, hs⟩ := countable_cover_nhds
    (fun x : C.carrier => extChartAt_source_mem_nhds (I := 𝓡 n) x)
  obtain ⟨p, _⟩ := C.connected.nonempty
  let t := insert p s
  have htc : t.Countable := hsc.insert p
  let : Countable t := htc.to_subtype
  let : Nonempty t := ⟨⟨p, mem_insert p s⟩⟩
  obtain ⟨q, hq⟩ := exists_surjective_nat t
  refine ⟨fun i => q i, fun x => ?_⟩
  have hx : x ∈ ⋃ y ∈ s, (extChartAt (𝓡 n) y).source := hs.symm ▸ mem_univ x
  rcases mem_iUnion.mp hx with ⟨y, hy⟩
  rcases mem_iUnion.mp hy with ⟨hys, hxy⟩
  obtain ⟨i, hi⟩ := hq ⟨y, mem_insert_of_mem p hys⟩
  exact ⟨i, by simpa only [hi] using hxy⟩
structure mdh {n : ℕ} (C : d5 n) where
  center : ℕ → C.carrier
  covers : ∀ x : C.carrier, ∃ i, x ∈ (extChartAt (𝓡 n) (center i)).source
  compact : ℕ → ℕ → Set (ℝ × Qa ℝ (Fin n))
  isCompact : ∀ i m, Qr (compact i m)
  subset : ∀ i m, compact i m ⊆ Iio 1 ×ˢ (extChartAt (𝓡 n) (center i)).target
  monotone : ∀ i, Monotone (compact i)
  cofinal : ∀ i K, Qr K →
    K ⊆ Iio 1 ×ˢ (extChartAt (𝓡 n) (center i)).target → ∃ m, K ⊆ compact i m
theorem yDZ {n : ℕ} (C : d5 n) :
    Nonempty C.mdh := by
  classical
  obtain ⟨q, hq⟩ := C.yDY
  have af3 (i : ℕ) := pFJ
    (X := ℝ × Qa ℝ (Fin n))
    ((isOpen_Iio (a := (1 : ℝ))).prod (isOpen_extChartAt_target (I := 𝓡 n) (q i)))
  choose A hA hAU hmono aV7 using af3
  exact ⟨⟨q, hq, A, hA, hAU, hmono, aV7⟩⟩
noncomputable def yDp {n : ℕ} (C : d5 n) : C.mdh :=
  Classical.choice C.yDZ
end d5
end PoincareMT
end
section
noncomputable section
open Set Metric Topology
namespace PoincareMT.bcx
abbrev bjC := Qa ℝ (Fin 3)
private theorem p6x
    {S A B : Set bjC} {r : ℝ} (hr : 0 < r)
    (hSr : S ⊆ ball 0 r) (hA : IsOpen A) (hB : IsOpen B)
    (hdis : Disjoint A B) (hcover : A ∪ B = Sᶜ) (hbounded : Bornology.IsBounded A) :
    A ⊆ ball 0 r := by
  have hout : {x : bjC | r ≤ ‖x‖} ⊆ A ∪ B := by
    intro x hx
    rw [hcover]
    intro hxS
    have h := hSr hxS
    simp only [mem_ball, dist_zero_right] at h
    exact (not_le_of_gt h) hx
  have hpre := Poincare.Topology.jVo
    (E := bjC) (by rw [← Module.finrank_eq_rank]; simp) hr
  rcases hpre.subset_or_subset hA hB hdis hout with hleft | hright
  · have oL : (univ : Set bjC) ⊆ ball 0 r ∪ A := by
      intro x _
      by_cases hx : ‖x‖ < r
      · exact Or.inl (by simpa only [mem_ball, dist_zero_right] using hx)
      · exact Or.inr (hleft (le_of_not_gt hx))
    exact False.elim (NormedSpace.unbounded_univ ℝ bjC
      ((isBounded_ball.union hbounded).subset oL))
  · intro x hx
    simp only [mem_ball, dist_zero_right]
    by_contra h
    exact Set.disjoint_left.mp hdis hx (hright (le_of_not_gt h))
theorem p6y
    {A : Set bjC} (hA : IsOpen A) (hne : A.Nonempty)
    (hbounded : Bornology.IsBounded A) {f : bjC → ℝ}
    (hf : Qg f (closure A)) {c : ℝ}
    (fq : ∀ x ∈ frontier A, f x = c) :
    ∃ x ∈ A, fderiv ℝ f x = 0 := by
  have hcompact : Qr (closure A) := hbounded.isCompact_closure
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hne.closure hf
  by_cases hxA : x ∈ A
  · exact ⟨x, hxA, (hmax.isLocalMax
      (Filter.mem_of_superset (hA.mem_nhds hxA) subset_closure)).fderiv_eq_zero⟩
  have ag8 : x ∈ frontier A := ⟨hx, by simpa only [hA.interior_eq] using hxA⟩
  have hxc := fq x ag8
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn hne.closure hf
  by_cases hyA : y ∈ A
  · exact ⟨y, hyA, (hmin.isLocalMin
      (Filter.mem_of_superset (hA.mem_nhds hyA) subset_closure)).fderiv_eq_zero⟩
  have auv : y ∈ frontier A := ⟨hy, by simpa only [hA.interior_eq] using hyA⟩
  have hyc := fq y auv
  obtain ⟨z, hz⟩ := hne
  have hzc : f z = c := le_antisymm (hxc ▸ hmax (subset_closure hz))
    (hyc ▸ hmin (subset_closure hz))
  have dkw : IsMaxOn f (closure A) z := by
    intro w hw
    rw [hzc]
    exact hxc ▸ hmax hw
  exact ⟨z, hz, (dkw.isLocalMax
    (Filter.mem_of_superset (hA.mem_nhds hz) subset_closure)).fderiv_eq_zero⟩
theorem yH6
    {Y : Type*} [Qb Y] [CompactSpace Y] [ConnectedSpace Y]
    {U : Set bjC} (hU : IsOpen U) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (e : (Y × Ioo (-s) s) ≃ₜ U)
    (himage : range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hs, hs⟩) : bjC)) ⊆
      ball 0 r)
    {f : bjC → ℝ} (hf : Qg f (closedBall 0 r)) {c : ℝ}
    (oW : ∀ y : Y, f (e (y, ⟨0, neg_lt_zero.mpr hs, hs⟩)) = c) :
    ∃ x ∈ ball (0 : bjC) r, fderiv ℝ f x = 0 := by
  let S := range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hs, hs⟩) : bjC))
  obtain ⟨A, B, hA, hB, hAc, hBc, hdis, hcover, hAf, hBf, _, _⟩ :=
    Poincare.Topology.fkq hs hU e
  have hS : Qr S := isCompact_range
    (continuous_subtype_val.comp (e.continuous.comp
      (continuous_id.prodMk continuous_const)))
  have fq (x : bjC) (hx : x ∈ S) : f x = c := by
    rcases hx with ⟨y, rfl⟩
    exact oW y
  rcases Poincare.Topology.ioj
    hS hA hB hdis hcover with ⟨hAb, _⟩ | ⟨hBb, _⟩
  · have hsub := p6x hr himage hA hB hdis hcover hAb
    have hclosure : closure A ⊆ closedBall (0 : bjC) r :=
      (closure_mono hsub).trans (closure_ball_subset_closedBall)
    obtain ⟨x, hx, aqb⟩ := p6y
      hA hAc.nonempty hAb (hf.mono hclosure)
        (fun x hx => fq x (by rw [hAf] at hx; exact hx))
    exact ⟨x, hsub hx, aqb⟩
  · have asK : B ∪ A = Sᶜ := (union_comm B A).trans hcover
    have hsub := p6x hr himage hB hA hdis.symm asK hBb
    have hclosure : closure B ⊆ closedBall (0 : bjC) r :=
      (closure_mono hsub).trans (closure_ball_subset_closedBall)
    obtain ⟨x, hx, aqb⟩ := p6y
      hB hBc.nonempty hBb (hf.mono hclosure)
        (fun x hx => fq x (by rw [hBf] at hx; exact hx))
    exact ⟨x, hsub hx, aqb⟩
end PoincareMT.bcx
end
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Ql (𝓡 3) ∞ M] [Qs M] [Qy M]
  [T2Space M] [T3Space M]
abbrev vG :=
  {x : Qa ℝ (Fin 4) // x ∈ Metric.sphere (0 : Qa ℝ (Fin 4)) 1}
instance cby : Setoid vG where
  r x y := x = y ∨ x = -y
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; exact Or.inl rfl
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h]; simp)
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (by simpa [hxy] using hyz)
      · exact Or.inr (by simpa [hyz] using hxy)
      · exact Or.inl (by rw [hxy, hyz]; simp)
abbrev akp := Quotient cby
abbrev byA (p : akp) :=
  {q : akp // q ≠ p}
structure bMj (Q : Type u) [Qb Q]
    [Qe (Qa ℝ (Fin 3)) Q] where
  cover : vG → Q
  surjective : Function.Surjective cover
  fibers : ∀ x y, cover x = cover y ↔ x = y ∨ x = -y
  aHq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ cover
structure ata (Q : Type u) [Qb Q]
    [Qe (Qa ℝ (Fin 3)) Q]
    (p : akp) (U : Set Q) where
  cover : vG → Q
  image_eq : cover '' {x | Quotient.mk' x ≠ p} = U
  fibers : ∀ x y : vG, Quotient.mk' x ≠ p → Quotient.mk' y ≠ p →
    (cover x = cover y ↔ x = y ∨ x = -y)
  aHq : Jm (𝓡 3) (𝓡 3) ∞ cover
    {x | Quotient.mk' x ≠ p}
structure bhy (Q : Type u) [Qb Q]
    [Qe (Qa ℝ (Fin 3)) Q] where
  compact : Qr (Set.univ : Set Q)
  connected : IsConnected (Set.univ : Set Q)
  sphere : Set Q
  ayh : Set Q
  aGn : Set Q
  bC6 : IsOpen ayh
  bAM : IsOpen aGn
  disjoint : Disjoint ayh aGn
  bTw : Disjoint sphere (ayh ∪ aGn)
  cover : ayh ∪ aGn ∪ sphere = Set.univ
  cI9 : akp
  dDd : akp
  cJa : ata Q cI9 ayh
  fSg : ata Q dDd aGn
  collar : e8 → Q
  dSY : Jm ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (𝓡 3) ∞ collar (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  dck : Set.InjOn collar (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  bMk : IsOpen (collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
  c1S : collar '' (Set.univ ×ˢ ({0} : Set ℝ)) = sphere
  dSZ : collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) ⊆ ayh
  do5 : collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) ⊆ aGn
inductive bkU
  | euclidean
  | bcw
deriving DecidableEq
structure aRl (kind : bkU) (p : akp)
    (carrier : Set M) where
  model : Type u
  az6 : Qb model
  aEV : Qe (Qa ℝ (Fin 3)) model
  aKT : Ql (𝓡 3) ∞ model
  aXi :
    letI : Qb model := az6
    match kind with
    | .euclidean => model ≃ₜ ULift.{u} (Qa ℝ (Fin 3))
    | .bcw =>
        model ≃ₜ ULift.{u} (byA p)
  aZO :
    letI : Qb model := az6
    letI : Qe (Qa ℝ (Fin 3)) model := aEV
    match kind with
    | .euclidean => Nonempty (Jk (𝓡 3) (𝓡 3) model
        (Qa ℝ (Fin 3)) ∞)
    | .bcw =>
        Nonempty (ata model p Set.univ)
  forward : M → model
  inverse : model → M
  auh : ∀ y, inverse y ∈ carrier
  tA : ∀ x ∈ carrier, inverse (forward x) = x
  z7 : ∀ y, forward (inverse y) = y
  aa6 :
    letI : Qb model := az6
    letI : Qe (Qa ℝ (Fin 3)) model := aEV
    letI : Ql (𝓡 3) ∞ model := aKT
    Qi (𝓡 3) (𝓡 3) ∞ forward carrier
  yF :
    letI : Qb model := az6
    letI : Qe (Qa ℝ (Fin 3)) model := aEV
    letI : Ql (𝓡 3) ∞ model := aKT
    Qi (𝓡 3) (𝓡 3) ∞ inverse Set.univ
inductive bay
  | bFK
  | boG
  | cmQ
deriving DecidableEq
structure gCq (Y : Type u)
    (τ : Qb Y) where
  sphere : Set Y
  o9E : sphere ≃ₜ aZ
  gCr : Set Y
  gCs : Set Y
  union_eq : gCr ∪ gCs = Set.univ
  o9F : gCr ∩ gCs = sphere
  cI9 : akp
  dDd : akp
  o9G :
    letI : Qb Y := τ
    (gCr \ sphere : Set Y) ≃ₜ byA cI9
  o9H :
    letI : Qb Y := τ
    (gCs \ sphere : Set Y) ≃ₜ byA dDd
structure lB6 (kind : bay) where
  carrier : Type u
  bXs : Qb carrier
  compact : CompactSpace carrier
  connected : IsConnected (Set.univ : Set carrier)
  aXi :
    match kind with
    | .bFK => carrier ≃ₜ vG
    | .boG => carrier ≃ₜ akp
    | .cmQ =>
        gCq carrier bXs
structure bvX (kind : bay) (Y : Set M) where
  model : Type u
  az6 : Qb model
  aEV : Qe (Qa ℝ (Fin 3)) model
  aKT : Ql (𝓡 3) ∞ model
  aXi :
    letI : Qb model := az6
    match kind with
    | .bFK => model ≃ₜ vG
    | .boG => model ≃ₜ akp
    | .cmQ =>
        gCq model az6
  aZO :
    letI : Qb model := az6
    letI : Qe (Qa ℝ (Fin 3)) model := aEV
    match kind with
    | .bFK => Nonempty (Jk (𝓡 3) (𝓡 3) model vG ∞)
    | .boG => Nonempty (bMj model)
    | .cmQ => Nonempty (bhy model)
  forward : model → M
  inverse : M → model
  cBp : ∀ y, forward y ∈ Y
  tA : ∀ x ∈ Y, forward (inverse x) = x
  z7 : ∀ y, inverse (forward y) = y
  aa6 : Qp (𝓡 3) (𝓡 3) ∞ forward
  yF : Qi (𝓡 3) (𝓡 3) ∞ inverse Y
structure aDp (kind : bay) (Y : Set M) where
  model : lB6.{u} kind
  homeomorph :
    letI : Qb model.carrier := model.bXs
    Y ≃ₜ model.carrier
  connected : IsConnected Y
  compact : Qr Y
  component : ∃ x : M, Y = connectedComponent x
  bI9 : bvX kind Y
  dS0 :
    letI : Qb model.carrier := model.bXs
    letI : Qb bI9.model := bI9.az6
    ∃ e : model.carrier ≃ₜ bI9.model,
      ∀ x : Y, e (homeomorph x) = bI9.inverse x.1
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.b1A
noncomputable def coordinates : n6 ≃L[ℝ] n6 :=
  (ContinuousLinearEquiv.refl ℝ (Qa ℝ (Fin 2))).prodCongr
    (ContinuousLinearEquiv.neg ℝ)
@[simp] theorem a33 (p : n6) :
    coordinates p = (p.1, -p.2) := rfl
@[simp] theorem ae6u (p : n6) :
    coordinates (coordinates p) = p := by simp
def space (z : e8) : e8 := (z.1, -z.2)
@[simp] theorem ihO (z : e8) : space (space z) = z := by
  simp [space]
def sign (a : Fin 3) : ℝ := if a = 2 then -1 else 1
@[simp] theorem sign_mul_self (a : Fin 3) : sign a * sign a = 1 := by
  simp only [sign]
  split <;> norm_num
@[simp] theorem peY (a : Fin 3) : sign a ^ 2 = 1 := by
  simpa only [pow_two] using sign_mul_self a
@[simp] theorem sign_inv (a : Fin 3) : (sign a)⁻¹ = sign a := by
  simp only [sign]
  split <;> norm_num
theorem wgA (a : Fin 3) :
    coordinates (oK a) = sign a • oK a := by
  fin_cases a <;> simp [oK, sign]
def pullback (B : abl) : abl :=
  fun z v w => B (space z) (v.1, -v.2) (w.1, -w.2)
theorem fkk (B : abl)
    (hB : ∀ (z : e8) (a b : ℝ) (v w : aiK z),
      B z (a • v) (b • w) = a * b * B z v w)
    (c : Qj aZ (Qa ℝ (Fin 2)))
    (p : n6) (a b : Fin 3) :
    vh (pullback B) c p a b =
      sign a * sign b * vh B c (coordinates p) a b := by
  have hv (i : Fin 3) :
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (oK i).1,
        -(oK i).2) =
      sign i • (mfderiv (𝓡 2) (𝓡 2) c.symm p.1
        (oK i).1, (oK i).2) := by
    fin_cases i <;> simp [oK, sign]
  unfold vh pullback
  dsimp only [space, a33]
  rw [hv a, hv b, hB]
theorem wgB (f : n6 → ℝ)
    (p : n6) (a : Fin 3) :
    fderiv ℝ (fun q => f (coordinates q)) p (oK a) =
      sign a * fderiv ℝ f (coordinates p) (oK a) := by
  change fderiv ℝ (f ∘ coordinates) p _ = _
  rw [coordinates.comp_right_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    wgA, map_smul, smul_eq_mul]
theorem peX (s : ℝ) (f : n6 → ℝ)
    (p : n6) (a : Fin 3) :
    fderiv ℝ (fun q => s * f (coordinates q)) p (oK a) =
      s * sign a * fderiv ℝ f (coordinates p) (oK a) := by
  change fderiv ℝ (s • (f ∘ coordinates)) p _ = _
  rw [fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, Function.comp_def]
  rw [wgB]
  ring
end PoincareMT.b1A
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  [Qe (Qa ℝ (Fin n)) N] [Ql (𝓡 n) ∞ N]
theorem gIz
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {f : M → N} {γ : ℝ → M} {a b C : ℝ} (hC : 0 ≤ C)
    (hγ : Qp (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ)
    (hf : ∀ u ∈ Icc a b, Jb (𝓡 n) (𝓡 n) 1 f (γ u))
    (hbound : ∀ u ∈ Icc a b, ∀ v : Qd (𝓡 n) (γ u),
      h.cV (f (γ u)) (mfderiv (𝓡 n) (𝓡 n) f (γ u) v) ≤
        C * g.cV (γ u) v) :
    h.pathELength (f ∘ γ) a b ≤ ENNReal.ofReal C * g.pathELength γ a b := by
  rw [aUb, aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro u hu
  rw [mfderiv_comp_apply u ((hf u hu).mdifferentiableAt one_ne_zero)
    (hγ.mdifferentiable one_ne_zero u)]
  exact (ENNReal.ofReal_le_ofReal (hbound u hu _)).trans_eq (ENNReal.ofReal_mul hC)
end PoincareMT.RiemannianMetric
namespace PoincareMT
theorem zoH
    {X : Type*} [Qb X] {γ : ℝ → X} (hγ : Qq γ)
    {U : Set X} (hU : IsOpen U) (h0 : γ 0 ∈ U) (h1 : γ 1 ∉ U) :
    ∃ c ∈ Ioc (0 : ℝ) 1, γ c ∈ frontier U ∧ MapsTo γ (Icc 0 c) (closure U) := by
  let A := Icc (0 : ℝ) 1 ∩ γ ⁻¹' Uᶜ
  have hA : Qr A := isCompact_Icc.inter_right (hU.isClosed_compl.preimage hγ)
  obtain ⟨c, hc, asM⟩ := hA.exists_isLeast ⟨1, ⟨by norm_num, h1⟩⟩
  have hcpos : 0 < c := lt_of_le_of_ne hc.1.1 (by
    intro heq
    exact hc.2 (heq ▸ h0))
  have aeP : MapsTo γ (Ico 0 c) U := by
    intro t ht
    by_contra h
    exact (not_le_of_gt ht.2) (asM ⟨⟨ht.1, ht.2.le.trans hc.1.2⟩, h⟩)
  have hclosed : MapsTo γ (Icc 0 c) (closure U) := by
    have hh := aeP.closure_of_continuousOn hγ.continuousOn
    simpa only [closure_Ico hcpos.ne] using hh
  refine ⟨c, ⟨hcpos, hc.1.2⟩, ?_, hclosed⟩
  rw [frontier, hU.interior_eq]
  exact ⟨hclosed ⟨hcpos.le, le_rfl⟩, hc.2⟩
end PoincareMT
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
theorem j4r
    {X M : Type*} [Jg X] [Jg M]
    {e : X → M} (he : Topology.IsOpenEmbedding e)
    {x : X} {r c : ℝ} (hr : 0 < r)
    (hcompact : Qr (closedBall x r))
    (jG : ∀ y, c * dist y x ≤ dist (e y) (e x))
    (hconn : IsPreconnected (ball (e x) (c * r))) (hc : 0 < c) :
    ball (e x) (c * r) ⊆ e '' ball x r := by
  have hclosed : IsClosed (e '' closedBall x r) :=
    (hcompact.image he.continuous).isClosed
  have hclosure : closure (e '' ball x r) ⊆ e '' closedBall x r :=
    closure_minimal (image_mono ball_subset_closedBall) hclosed
  apply hconn.subset_of_closure_inter_subset (he.isOpenMap _ isOpen_ball)
  · exact ⟨e x, mem_ball_self (mul_pos hc hr), mem_image_of_mem e (mem_ball_self hr)⟩
  · rintro _ ⟨hy, azk⟩
    obtain ⟨y, hy, rfl⟩ := hclosure hy
    apply mem_image_of_mem
    have h := (jG y).trans_lt azk
    exact (mul_lt_mul_iff_right₀ hc).mp h
section Limits
variable {ι : Type*} {X : ι → Type*} [∀ i, Jg (X i)]
    {M : ℕ → Type*} [∀ k, Jg (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, X i × X j → ℝ}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
include hD he
theorem mnz
    {i j : ι} {x : X i} {K : Set (X j)} (hK : Qr K) (hne : K.Nonempty)
    (himage : ∀ᶠ k in atTop, e k i x ∈ e k j '' K) :
    ∃ y ∈ K, D i j (x, y) = 0 := by
  classical
  have hchoose (k : ℕ) : ∃ y ∈ K,
      e k i x ∈ e k j '' K → e k j y = e k i x := by
    by_cases hk : e k i x ∈ e k j '' K
    · obtain ⟨y, hy, heq⟩ := hk
      exact ⟨y, hy, fun _ => heq⟩
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, fun h => (hk h).elim⟩
  choose y hy hye using hchoose
  obtain ⟨z, hzK, σ, hσ, hz⟩ := hK.tendsto_subseq hy
  refine ⟨z, hzK, le_antisymm ?_ (nonneg hD i j x z)⟩
  have hlim := (hD i j x z).comp hσ.tendsto_atTop
  have hzero : Tendsto (fun k => (L j : ℝ) * dist (y (σ k)) z) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      (tendsto_iff_dist_tendsto_zero.mp hz)
  apply le_of_tendsto_of_tendsto hlim hzero
  filter_upwards [hσ.tendsto_atTop.eventually himage] with k hk
  dsimp only [Function.comp_apply]
  rw [← hye (σ k) hk]
  exact (he (σ k) j).dist_le_mul _ _
theorem znB [∀ i, Jf (X i)]
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    {i j : ι} {x : X i} {y : X j} (hxy : D i j (x, y) = 0) :
    ∀ᶠ x' in 𝓝 x, ∃ y' : X j, D i j (x', y') = 0 := by
  obtain ⟨r, hr, hK⟩ := exists_isCompact_closedBall y
  let δ : ℝ := c j * r / ((L i : ℝ) + 1)
  have hδ : 0 < δ := div_pos (mul_pos (hc j) hr) (by positivity)
  filter_upwards [ball_mem_nhds x hδ] with x' hx'
  have hd : D i j (x', y) < c j * r := by
    have htri := triangle hD i i j x' x y
    rw [hxy, add_zero] at htri
    have hu := upper hD L he i x' x
    have iJ : ((L i : ℝ) + 1) * dist x' x < c j * r := by
      have := (lt_div_iff₀ (by positivity : 0 < (L i : ℝ) + 1)).mp hx'
      simpa only [mul_comm] using this
    nlinarith [dist_nonneg (x := x') (y := x)]
  have himage : ∀ᶠ k in atTop, e k i x' ∈ e k j '' closedBall y r := by
    filter_upwards [(hD i j x' y).eventually (gt_mem_nhds hd)] with k hk
    exact image_mono ball_subset_closedBall
      (j4r (hopen k j) hr hK
        (fun z => jG k j z y) (hconn k _ _) (hc j) hk)
  obtain ⟨y', _, hy'⟩ := mnz hD L he hK
    ⟨y, mem_closedBall_self hr.le⟩ himage
  exact ⟨y', hy'⟩
end Limits
end PoincareMT.adN
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.adN
variable {ι : Type*} {X : ι → Type*} [∀ i, Qb (X i)]
    {M : ℕ → Type*} [∀ k, Je (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, X i × X j → ℝ}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : X i × X j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
include hD
theorem ips
    {i j : ι} (K : Set (X i × X j)) (hK : Qr K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ p ∈ K,
      |dist (e k i p.1) (e k j p.2) - D i j p| < ε := by
  have hconv := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((hD i j).tendstoLocallyUniformlyOn.mono (subset_univ K))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with k hk p hp
  simpa only [Real.dist_eq, abs_sub_comm] using hk p hp
end PoincareMT.adN
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem avC {x : M} (v : Qd (𝓡 n) x) :
    Qi (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (FiberBundle.extend (Qa ℝ (Fin n)) v))
      (trivializationAt (Qa ℝ (Fin n))
        (Qd (𝓡 n) : M → Type _) x).baseSet := by
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qd (𝓡 n) : M → Type _) x
  let w := (t ⟨x, v⟩).2
  intro y hy
  rw [t.contMDiffWithinAt_section _ hy]
  have hc : Qi (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n)) ∞
      (fun _ : M ↦ w) t.baseSet := contMDiffOn_const
  have jU : Qi (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n)) ∞
      (fun z ↦ (t ⟨z, FiberBundle.extend (Qa ℝ (Fin n)) v z⟩).2)
      t.baseSet := hc.congr (fun z hz ↦ by
        change (t ⟨z, t.symm z w⟩).2 = (t ⟨x, v⟩).2
        simpa [w] using congrArg Prod.snd (t.apply_mk_symm hz w))
  exact jU y hy
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem bFF (D : aO g)
    (X : (x : M) → Qd (𝓡 n) x)
    {Y Z : (x : M) → Qd (𝓡 n) x} {x : M}
    (hY : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x)
    (hZ : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) x) :
    mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) =
      g.inner x (D.connection Y x (X x)) (Z x) +
        g.inner x (Y x) (D.connection Z x (X x)) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact D.a7t.mvfderiv_inner_eq X hY hZ
theorem c0x (D : aO g)
    {X Y : (x : M) → Qd (𝓡 n) x} {x : M}
    (hX : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% X) x)
    (hY : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x) :
    D.connection Y x (X x) - D.connection X x (Y x) =
      VectorField.mlieBracket (𝓡 n) X Y x :=
  D.connection.torsion_eq_zero_iff.mp D.aTg hX hY
theorem ffI (D : aO g)
    {X Y Z : (x : M) → Qd (𝓡 n) x} {x : M}
    (hX : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% X) x)
    (hY : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x)
    (hZ : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) x) :
    2 * g.inner x (D.connection Y x (X x)) (Z x) =
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) +
      g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
      g.inner x (VectorField.mlieBracket (𝓡 n) Y Z x) (X x) +
      g.inner x (VectorField.mlieBracket (𝓡 n) Z X x) (Y x) := by
  have h1 := bFF D X hY hZ
  have h2 := bFF D Y hZ hX
  have h3 := bFF D Z hX hY
  have c1 := congrArg (fun v ↦ g.inner x v (Z x)) (c0x D hX hY)
  have c2 := congrArg (fun v ↦ g.inner x v (X x)) (c0x D hY hZ)
  have c3 := congrArg (fun v ↦ g.inner x v (Y x)) (c0x D hZ hX)
  simp only [map_sub, sub_apply] at c1 c2 c3
  rw [g.symm x (Y x) (D.connection Z x (X x))] at h1
  rw [g.symm x (Z x) (D.connection X x (Y x))] at h2
  rw [g.symm x (X x) (D.connection Y x (Z x))] at h3
  linarith only [h1, h2, h3, c1, c2, c3]
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
open Set
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem eKs
    (g : RiemannianMetric n M) (p : M) {r a b : ℝ}
    (hab : a ≤ b) {γ : ℝ → M}
    (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    (hγa : γ a = p)
    (tO : g.pathELength γ a b < ENNReal.ofReal r) :
    MapsTo γ (Icc a b) (g.ball p r) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro s hs
  change Manifold.riemannianEDist (𝓡 n) p (γ s) < ENNReal.ofReal r
  change Manifold.pathELength (𝓡 n) γ a b < ENNReal.ofReal r at tO
  have hmono : Manifold.pathELength (𝓡 n) γ a s ≤
      Manifold.pathELength (𝓡 n) γ a b := by
    exact Manifold.pathELength_mono le_rfl hs.2
  have hdist : Manifold.riemannianEDist (𝓡 n) (γ a) (γ s) ≤
      Manifold.pathELength (𝓡 n) γ a s := by
    exact Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc le_rfl hs.2)) rfl rfl hs.1
  have hchain : Manifold.riemannianEDist (𝓡 n) (γ a) (γ s) <
      ENNReal.ofReal r := by
    calc
      _ ≤ Manifold.pathELength (𝓡 n) γ a s := hdist
      _ ≤ Manifold.pathELength (𝓡 n) γ a b := hmono
      _ < ENNReal.ofReal r := tO
  simpa [hγa] using hchain
end PoincareMT.aaH
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.aaH
theorem uXV {v : ℝ → ℝ}
    (hv : Qq v) (hv0 : ∀ t, 0 ≤ v t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ ≃o ℝ, θ 0 = 0 ∧ θ 1 = 1 ∧ Qu ℝ 1 (θ : ℝ → ℝ) ∧
      ∀ u, Qn (θ : ℝ → ℝ)
        (((∫ s in (0 : ℝ)..1, v s) + δ) / (v (θ u) + δ)) u := by
  let A : ℝ := (∫ s in (0 : ℝ)..1, v s) + δ
  have hℓ : 0 ≤ ∫ s in (0 : ℝ)..1, v s :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => hv0 s)
  have hA : 0 < A := by dsimp [A]; linarith
  have hw : Qq (fun s => v s + δ) := hv.add continuous_const
  let τ : ℝ → ℝ := fun t => (∫ s in (0 : ℝ)..t, v s + δ) / A
  have li8 (t : ℝ) : Qn τ ((v t + δ) / A) t := by
    exact (intervalIntegral.integral_hasDerivAt_right
      (hw.intervalIntegrable 0 t)
      hw.aestronglyMeasurable.stronglyMeasurableAtFilter
      hw.continuousAt).div_const A
  have gwJ : Qq τ :=
    continuous_iff_continuousAt.mpr (fun t => (li8 t).continuousAt)
  have bOD (t : ℝ) : 0 < (v t + δ) / A :=
    div_pos (add_pos_of_nonneg_of_pos (hv0 t) hδ) hA
  have gqx : StrictMono τ := strictMono_of_hasDerivAt_pos li8 bOD
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτ1 : τ 1 = 1 := by
    have hi : (∫ s in (0 : ℝ)..1, v s + δ) = A := by
      rw [intervalIntegral.integral_add (hv.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      simp [A]
    dsimp only [τ]
    rw [hi, div_self hA.ne']
  have uXW (t : ℝ) (ht : 0 ≤ t) : δ * t / A ≤ τ t := by
    have hi : δ * t ≤ ∫ s in (0 : ℝ)..t, v s + δ := by
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        using intervalIntegral.integral_mono_on (μ := volume)
          (f := fun _ : ℝ => δ) (g := fun s => v s + δ) ht
          (continuous_const.intervalIntegrable 0 t) (hw.intervalIntegrable 0 t)
          (fun s _ => le_add_of_nonneg_left (hv0 s))
    exact div_le_div_of_nonneg_right hi hA.le
  have uXX (t : ℝ) (ht : t ≤ 0) : τ t ≤ δ * t / A := by
    have hi : δ * (0 - t) ≤ ∫ s in t..(0 : ℝ), v s + δ := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        using intervalIntegral.integral_mono_on (μ := volume)
          (f := fun _ : ℝ => δ) (g := fun s => v s + δ) ht
          (continuous_const.intervalIntegrable t 0) (hw.intervalIntegrable t 0)
          (fun s _ => le_add_of_nonneg_left (hv0 s))
    have hi' : (∫ s in (0 : ℝ)..t, v s + δ) ≤ δ * t := by
      rw [intervalIntegral.integral_symm]
      nlinarith
    exact div_le_div_of_nonneg_right hi' hA.le
  have uX0 : Function.Surjective τ := by
    intro y
    let B : ℝ := A * (|y| + 1) / δ
    have hB : 0 < B := by dsimp [B]; positivity
    have jg : δ * B / A = |y| + 1 := by
      dsimp [B]
      field_simp [hA.ne', hδ.ne']
    change y ∈ Set.range τ
    apply mem_range_of_exists_le_of_exists_ge gwJ
    · refine ⟨-B, (uXX (-B) (neg_nonpos.mpr hB.le)).trans ?_⟩
      rw [mul_neg, neg_div, jg]
      linarith [neg_abs_le y]
    · refine ⟨B, le_trans ?_ (uXW B hB.le)⟩
      rw [jg]
      linarith [le_abs_self y]
  let S : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective τ gqx uX0
  let θ : ℝ ≃o ℝ := S.symm
  have hτθ (u : ℝ) : τ (θ u) = u := S.apply_symm_apply u
  have hθ0 : θ 0 = 0 := by
    apply S.injective
    change τ (θ 0) = τ 0
    rw [hτθ, hτ0]
  have hθ1 : θ 1 = 1 := by
    apply S.injective
    change τ (θ 1) = τ 1
    rw [hτθ, hτ1]
  have gwK (u : ℝ) : Qn (θ : ℝ → ℝ) (A / (v (θ u) + δ)) u := by
    have h := HasDerivAt.of_local_left_inverse θ.continuous.continuousAt
      (li8 (θ u)) (bOD (θ u)).ne' (Eventually.of_forall hτθ)
    simpa only [inv_div] using h
  have djv : Qu ℝ 1 (θ : ℝ → ℝ) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun u => (gwK u).differentiableAt, ?_⟩
    have hder : deriv (θ : ℝ → ℝ) = fun u => A / (v (θ u) + δ) :=
      funext (fun u => (gwK u).deriv)
    rw [hder]
    exact continuous_const.div ((hv.comp θ.continuous).add continuous_const)
      (fun u => (add_pos_of_nonneg_of_pos (hv0 (θ u)) hδ).ne')
  exact ⟨θ, hθ0, hθ1, djv, gwK⟩
private theorem uX1 {v : ℝ → ℝ} (hv : Qq v) :
    (∫ t in (0 : ℝ)..1, v t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (v t) ^ 2 := by
  let ℓ : ℝ := ∫ t in (0 : ℝ)..1, v t
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (v t - ℓ) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
  have hid : (∫ t in (0 : ℝ)..1, (v t - ℓ) ^ 2) =
      (∫ t in (0 : ℝ)..1, (v t) ^ 2) - ℓ ^ 2 := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (v t) ^ 2 - (2 * ℓ) * v t + ℓ ^ 2 :=
        intervalIntegral.integral_congr (fun t _ => by ring)
      _ = _ := by
        have esf : Qx (fun t => (v t) ^ 2) volume 0 1 :=
          (hv.pow 2).intervalIntegrable _ _
        have ffQ : Qx (fun t => (2 * ℓ) * v t) volume 0 1 :=
          (continuous_const.mul hv).intervalIntegrable _ _
        rw [intervalIntegral.integral_add
          (esf.sub ffQ)
          (continuous_const.intervalIntegrable _ _)]
        rw [intervalIntegral.integral_sub esf ffQ]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        change (∫ t in (0 : ℝ)..1, (v t) ^ 2) - (2 * ℓ) * ℓ +
          (1 - 0) * ℓ ^ 2 = _
        ring
  rw [hid] at hnonneg
  dsimp only [ℓ] at hnonneg
  linarith
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
noncomputable def aPt (g : RiemannianMetric n M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
noncomputable def dnd (g : RiemannianMetric n M) (γ : ℝ → M) : ℝ :=
  ∫ t in (0 : ℝ)..1, g.inner (γ t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
theorem cGn (g : RiemannianMetric n M) (γ : ℝ → M) (t : ℝ) :
    0 ≤ aPt g γ t := Real.sqrt_nonneg _
theorem liI
    (g : RiemannianMetric n M) (γ : ℝ → M) :
    dnd g γ = ∫ t in (0 : ℝ)..1, (aPt g γ t) ^ 2 := by
  apply intervalIntegral.integral_congr
  intro t _
  apply (Real.sq_sqrt ?_).symm
  by_cases hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 = 0
  · simp [hv]
  · exact (g.pos (γ t) _ hv).le
theorem bR2 (g : RiemannianMetric n M) {γ : ℝ → M}
    (hγ : Qp 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) : Qq (aPt g γ) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have anc : Qq
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have aev : Qq (fun t : ℝ =>
      (⟨γ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1⟩ : TangentBundle (𝓡 n) M)) :=
    (hγ.continuous_tangentMap le_rfl).comp anc
  exact (aev.inner_bundle aev).sqrt
theorem cey
    (g : RiemannianMetric n M) {γ : ℝ → M}
    (hγ : Qp 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) {a b : ℝ} (hab : a ≤ b) :
    g.pathELength γ a b = ENNReal.ofReal (∫ t in a..b, aPt g γ t) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 n) γ a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hnorm (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ₑ =
      ENNReal.ofReal (aPt g γ t) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  simp_rw [hnorm]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (bR2 g hγ).continuousOn.integrableOn_Icc
    (Eventually.of_forall (cGn g γ))).symm
set_option backward.isDefEq.respectTransparency false in
theorem uX2
    (g : RiemannianMetric n M) {γ : ℝ → M}
    (hγ : Qp 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ → M, η 0 = γ 0 ∧ η 1 = γ 1 ∧
      Qp 𝓘(ℝ, ℝ) (𝓡 n) 1 η ∧
      η '' Icc (0 : ℝ) 1 = γ '' Icc (0 : ℝ) 1 ∧
      g.pathELength η 0 1 = g.pathELength γ 0 1 ∧
      (∀ t, aPt g η t ≤ (∫ s in (0 : ℝ)..1, aPt g γ s) + δ) ∧
      (∫ s in (0 : ℝ)..1, aPt g γ s) ^ 2 ≤ dnd g η ∧
      dnd g η ≤ ((∫ s in (0 : ℝ)..1, aPt g γ s) + δ) ^ 2 := by
  obtain ⟨θ, hθ0, hθ1, djv, gwK⟩ := uXV
    (bR2 g hγ) (cGn g γ) hδ
  let η : ℝ → M := γ ∘ (θ : ℝ → ℝ)
  let ℓ : ℝ := ∫ s in (0 : ℝ)..1, aPt g γ s
  let A : ℝ := ℓ + δ
  have hℓ : 0 ≤ ℓ := intervalIntegral.integral_nonneg zero_le_one
    (fun s _ => cGn g γ s)
  have hA : 0 < A := by dsimp only [A]; linarith
  have bxM : Qp 𝓘(ℝ, ℝ) (𝓡 n) 1 η :=
    hγ.comp djv.contMDiff
  have ffs : η '' Icc (0 : ℝ) 1 = γ '' Icc (0 : ℝ) 1 := by
    dsimp only [η]
    rw [Set.image_comp, θ.image_Icc, hθ0, hθ1]
  have uj : g.pathELength η 0 1 = g.pathELength γ 0 1 := by
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Manifold.pathELength (𝓡 n) (γ ∘ (θ : ℝ → ℝ)) 0 1 =
      Manifold.pathELength (𝓡 n) γ 0 1
    simpa only [hθ0, hθ1] using
      Manifold.pathELength_comp_of_monotoneOn (I := 𝓡 n) (M := M) (γ := γ)
        zero_le_one (θ.monotone.monotoneOn _)
        (djv.differentiable one_ne_zero).differentiableOn
        (hγ.mdifferentiable one_ne_zero).mdifferentiableOn
  have oM (t : ℝ) : aPt g η t =
      (A / (aPt g γ (θ t) + δ)) * aPt g γ (θ t) := by
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have xg : 0 ≤ A / (aPt g γ (θ t) + δ) :=
      (div_pos hA (add_pos_of_nonneg_of_pos (cGn g γ _) hδ)).le
    have uX3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (θ : ℝ → ℝ) t 1 =
        A / (aPt g γ (θ t) + δ) := by
      simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
        (gwK t).deriv
    have aev : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) η t 1 =
        (A / (aPt g γ (θ t) + δ)) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (θ t) 1 := by
      dsimp only [η]
      rw [mfderiv_comp_apply t (hγ.mdifferentiableAt one_ne_zero)
        (gwK t).differentiableAt.mdifferentiableAt, uX3]
      change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (θ t) (A / (aPt g γ (θ t) + δ)) =
        (A / (aPt g γ (θ t) + δ)) • mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (θ t) 1
      simpa only [smul_eq_mul, mul_one] using!
        map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ (θ t))
          (A / (aPt g γ (θ t) + δ)) (1 : ℝ)
    have hnorm (β : ℝ → M) (s : ℝ) : aPt g β s =
        ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) β s 1‖ := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    rw [hnorm η t, aev, norm_smul, Real.norm_of_nonneg xg, ← hnorm γ (θ t)]
  have hbound (t : ℝ) : aPt g η t ≤ A := by
    rw [oM, div_mul_eq_mul_div]
    apply (div_le_iff₀
      (add_pos_of_nonneg_of_pos (cGn g γ _) hδ)).mpr
    nlinarith [mul_nonneg hA.le hδ.le]
  have hint : (∫ t in (0 : ℝ)..1, aPt g η t) = ℓ := by
    rw [cey g bxM zero_le_one,
      cey g hγ zero_le_one] at uj
    exact (ENNReal.ofReal_eq_ofReal_iff
      (intervalIntegral.integral_nonneg zero_le_one
        (fun t _ => cGn g η t)) hℓ).mp uj
  have jG : ℓ ^ 2 ≤ dnd g η := by
    rw [liI]
    simpa only [hint] using uX1 (bR2 g bxM)
  have j4 : dnd g η ≤ A ^ 2 := by
    rw [liI]
    calc
      _ ≤ ∫ _t in (0 : ℝ)..1, A ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one
          (((bR2 g bxM).pow 2).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          (fun t _ => by
            change (aPt g η t) ^ 2 ≤ A ^ 2
            nlinarith [mul_nonneg (sub_nonneg.mpr (hbound t))
              (add_nonneg hA.le (cGn g η t))])
      _ = A ^ 2 := by simp
  exact ⟨η, by simp [η, hθ0], by simp [η, hθ1], bxM,
    ffs, uj, hbound, jG, j4⟩
theorem liE
    (g : RiemannianMetric n M) {p q : M} {R : ℝ}
    (hfinite : g.edist p q ≠ ⊤) (hR : (g.edist p q).toReal < R) :
    ∃ γ : ℕ → ℝ → M,
      (∀ j, γ j 0 = p ∧ γ j 1 = q ∧ Qp 𝓘(ℝ, ℝ) (𝓡 n) 1 (γ j)) ∧
      (∀ j, MapsTo (γ j) (Icc (0 : ℝ) 1) (g.ball p R)) ∧
      (∀ j t, t ∈ Icc (0 : ℝ) 1 → aPt g (γ j) t ≤ R) ∧
      (∀ j, (g.edist p q).toReal ^ 2 ≤ dnd g (γ j) ∧
        dnd g (γ j) ≤ R ^ 2) ∧
      Tendsto (fun j => dnd g (γ j)) atTop (𝓝 ((g.edist p q).toReal ^ 2)) := by
  classical
  let d : ℝ := (g.edist p q).toReal
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdR : d < R := hR
  have hRd : 0 < R - d := sub_pos.mpr hdR
  have hd : ENNReal.ofReal d = g.edist p q := ENNReal.ofReal_toReal hfinite
  let ε : ℕ → ℝ := fun j => ((R - d) / 4) * (1 / ((j : ℝ) + 1))
  have hεpos (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    positivity
  have hεle (j : ℕ) : ε j ≤ (R - d) / 4 := by
    have hi : 1 / ((j : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mpr
      have := Nat.cast_nonneg (α := ℝ) j
      linarith
    exact mul_le_of_le_one_right (by positivity) hi
  have bEN : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_const_nhds (x := (R - d) / 4)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have csc (j : ℕ) : 0 ≤ d + 2 * ε j := by
    have := hεpos j
    positivity
  have eMm (j : ℕ) : d + 2 * ε j ≤ R := by
    have := hεle j
    linarith
  have arf (j : ℕ) : ∃ γ : ℝ → M,
      γ 0 = p ∧ γ 1 = q ∧ Qp 𝓘(ℝ, ℝ) (𝓡 n) 1 γ ∧
      MapsTo γ (Icc (0 : ℝ) 1) (g.ball p R) ∧
      (∀ t, aPt g γ t ≤ R) ∧
      d ^ 2 ≤ dnd g γ ∧ dnd g γ ≤ (d + 2 * ε j) ^ 2 := by
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have ap3 : g.edist p q < ENNReal.ofReal (d + ε j) := by
      rw [← hd]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos hd0 (hεpos j))).mpr (by linarith [hεpos j])
    obtain ⟨β, hβ0, hβ1, esk, jzi, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt
        (I := 𝓡 n) ap3 zero_lt_one
    change g.pathELength β 0 1 < ENNReal.ofReal (d + ε j) at jzi
    let ℓ : ℝ := ∫ s in (0 : ℝ)..1, aPt g β s
    have hℓ0 : 0 ≤ ℓ := intervalIntegral.integral_nonneg zero_le_one
      (fun s _ => cGn g β s)
    have dQS : g.pathELength β 0 1 = ENNReal.ofReal ℓ :=
      cey g esk zero_le_one
    have hdist : g.edist p q ≤ g.pathELength β 0 1 :=
      Manifold.riemannianEDist_le_pathELength esk.contMDiffOn hβ0 hβ1 zero_le_one
    have hdℓ : d ≤ ℓ := by
      rw [← hd, dQS] at hdist
      exact (ENNReal.ofReal_le_ofReal_iff hℓ0).mp hdist
    have hℓlt : ℓ < d + ε j := by
      rw [dQS] at jzi
      exact (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos hd0 (hεpos j))).mp jzi
    have hβR : g.pathELength β 0 1 < ENNReal.ofReal R :=
      jzi.trans_le (ENNReal.ofReal_le_ofReal (by linarith [eMm j, hεpos j]))
    have uX5 : MapsTo β (Icc (0 : ℝ) 1) (g.ball p R) := by
      intro t ht
      have hprefix : g.edist p (β t) ≤ g.pathELength β 0 t :=
        Manifold.riemannianEDist_le_pathELength esk.contMDiffOn hβ0 rfl ht.1
      have hmono : g.pathELength β 0 t ≤ g.pathELength β 0 1 :=
        Manifold.pathELength_mono le_rfl ht.2
      exact (hprefix.trans hmono).trans_lt hβR
    obtain ⟨γ, hγ0, hγ1, aFm, ctf, _hlength, oM, jzk, jzl⟩ :=
      uX2 g esk (hεpos j)
    have lja : MapsTo γ (Icc (0 : ℝ) 1) (g.ball p R) := by
      rw [mapsTo_iff_image_subset, ctf]
      exact mapsTo_iff_image_subset.mp uX5
    have bRT (t : ℝ) : aPt g γ t ≤ R :=
      (oM t).trans (by change ℓ + ε j ≤ R; linarith [eMm j])
    have uX6 : d ^ 2 ≤ dnd g γ := by
      have hsq : d ^ 2 ≤ ℓ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hdℓ) (add_nonneg hℓ0 hd0)]
      exact hsq.trans jzk
    have uX7 : dnd g γ ≤ (d + 2 * ε j) ^ 2 := by
      apply jzl.trans
      change (ℓ + ε j) ^ 2 ≤ (d + 2 * ε j) ^ 2
      have := hεpos j
      nlinarith [mul_nonneg
        (show 0 ≤ d + 2 * ε j - (ℓ + ε j) by linarith)
        (show 0 ≤ d + 2 * ε j + (ℓ + ε j) by positivity)]
    exact ⟨γ, hγ0.trans hβ0, hγ1.trans hβ1, aFm,
      lja, bRT, uX6, uX7⟩
  choose γ hγ0 hγ1 aFm lja bRT jzk jzl using arf
  have uX8 : Tendsto (fun j => (d + 2 * ε j) ^ 2) atTop (𝓝 (d ^ 2)) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := d)).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul bEN)).pow 2
  refine ⟨γ, fun j => ⟨hγ0 j, hγ1 j, aFm j⟩, lja,
    fun j t _ => bRT j t, ?_, ?_⟩
  · intro j
    refine ⟨jzk j, (jzl j).trans ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr (eMm j))
      (add_nonneg (le_trans hd0 hdR.le) (csc j))]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      uX8 jzk jzl
end PoincareMT.aaH
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle ENNReal BigOperators
namespace PoincareMT.aaH
private theorem uYg
    (N : ℕ) (τ : ℕ → ℝ) (v : ℕ → ℝ → ℝ)
    (aIG : ∀ i, i < N → τ i ≤ τ (i + 1))
    (hspan : τ N - τ 0 = 1)
    (hv : ∀ i, i < N → Qg (v i) (Icc (τ i) (τ (i + 1)))) :
    (∑ i ∈ Finset.range N, ∫ t in τ i..τ (i + 1), v i t) ^ 2 ≤
      ∑ i ∈ Finset.range N, ∫ t in τ i..τ (i + 1), (v i t) ^ 2 := by
  let L : ℝ := ∑ i ∈ Finset.range N, ∫ t in τ i..τ (i + 1), v i t
  have liz (i : ℕ) (hi : i < N) :
      (∫ t in τ i..τ (i + 1), (v i t - L) ^ 2) =
        (∫ t in τ i..τ (i + 1), (v i t) ^ 2) -
          (2 * L) * (∫ t in τ i..τ (i + 1), v i t) +
          (τ (i + 1) - τ i) * L ^ 2 := by
    have esf : Qx (fun t => (v i t) ^ 2) volume
        (τ i) (τ (i + 1)) :=
      ContinuousOn.intervalIntegrable_of_Icc (aIG i hi) ((hv i hi).pow 2)
    have ffQ : Qx (fun t => (2 * L) * v i t) volume
        (τ i) (τ (i + 1)) :=
      ContinuousOn.intervalIntegrable_of_Icc (aIG i hi)
        (continuousOn_const.mul (hv i hi))
    calc
      _ = ∫ t in τ i..τ (i + 1),
          (v i t) ^ 2 - (2 * L) * v i t + L ^ 2 :=
        intervalIntegral.integral_congr (fun t _ => by ring)
      _ = _ := by
        rw [intervalIntegral.integral_add (esf.sub ffQ)
          (continuous_const.intervalIntegrable _ _)]
        rw [intervalIntegral.integral_sub esf ffQ,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range N,
      ((∫ t in τ i..τ (i + 1), (v i t) ^ 2) -
        (2 * L) * (∫ t in τ i..τ (i + 1), v i t) +
        (τ (i + 1) - τ i) * L ^ 2) := by
    apply Finset.sum_nonneg
    intro i hi
    rw [← liz i (Finset.mem_range.mp hi)]
    exact intervalIntegral.integral_nonneg (aIG i (Finset.mem_range.mp hi))
      (fun t _ => sq_nonneg _)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_range_sub, hspan] at hnonneg
  change 0 ≤ (∑ i ∈ Finset.range N, ∫ t in τ i..τ (i + 1), (v i t) ^ 2) -
    (2 * L) * L + 1 * L ^ 2 at hnonneg
  change L ^ 2 ≤ _
  nlinarith only [hnonneg]
universe u
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
noncomputable def dQT (g : RiemannianMetric n M)
    (γ : ℝ → M) (a b t : ℝ) : ℝ :=
  g.cV (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc a b) t 1)
noncomputable def fMB (g : RiemannianMetric n M)
    (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, g.inner (γ t)
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc a b) t 1)
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc a b) t 1)
theorem oLt (g : RiemannianMetric n M)
    (γ : ℝ → M) (a b t : ℝ) : 0 ≤ dQT g γ a b t :=
  Real.sqrt_nonneg _
theorem uYh
    (g : RiemannianMetric n M) (γ : ℝ → M) (a b : ℝ) :
    fMB g γ a b =
      ∫ t in a..b, (dQT g γ a b t) ^ 2 := by
  apply intervalIntegral.integral_congr
  intro t _
  apply (Real.sq_sqrt ?_).symm
  by_cases hv : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc a b) t 1 = 0
  · simp [hv]
  · exact (g.pos (γ t) _ hv).le
theorem ib6 (g : RiemannianMetric n M)
    {γ : ℝ → M} {a b : ℝ}
    (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b)) (hab : a < b) :
    Qg (dQT g γ a b) (Icc a b) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have anc : Qq
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have aev : Qg (fun t : ℝ =>
      (⟨γ t, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc a b) t 1⟩ :
        TangentBundle (𝓡 n) M)) (Icc a b) :=
    (hγ.continuousOn_tangentMapWithin le_rfl
      (uniqueDiffOn_Icc hab).uniqueMDiffOn).comp
        anc.continuousOn (fun t ht => ht)
  exact (aev.inner_bundle aev).sqrt
theorem ljd
    (g : RiemannianMetric n M) {γ : ℝ → M} {a b : ℝ}
    (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b)) (hab : a < b) :
    g.pathELength γ a b =
      ENNReal.ofReal (∫ t in a..b, dQT g γ a b t) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 n) γ a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  have hnorm (t : ℝ) : ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc a b) t 1‖ₑ =
      ENNReal.ofReal (dQT g γ a b t) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  simp_rw [hnorm]
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (ib6 g hγ hab).integrableOn_Icc
    (Eventually.of_forall (oLt g γ a b))).symm
theorem uWu
    (g : RiemannianMetric n M) (N : ℕ) (τ : ℕ → ℝ)
    (γ : ℕ → ℝ → M) (x : ℕ → M)
    (aIG : ∀ i, i < N → τ i < τ (i + 1))
    (hspan : τ N - τ 0 = 1)
    (hγ : ∀ i, i < N →
      Qi 𝓘(ℝ, ℝ) (𝓡 n) 1 (γ i) (Icc (τ i) (τ (i + 1))))
    (hleft : ∀ i, i < N → γ i (τ i) = x i)
    (hright : ∀ i, i < N → γ i (τ (i + 1)) = x (i + 1)) :
    g.edist (x 0) (x N) ≤ ENNReal.ofReal (Real.sqrt
      (∑ i ∈ Finset.range N, fMB g (γ i) (τ i) (τ (i + 1)))) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let ℓ : ℕ → ℝ := fun i =>
    ∫ t in τ i..τ (i + 1), dQT g (γ i) (τ i) (τ (i + 1)) t
  have hℓ0 (i : ℕ) (hi : i < N) : 0 ≤ ℓ i :=
    intervalIntegral.integral_nonneg (aIG i hi).le
      (fun t _ => oLt g (γ i) (τ i) (τ (i + 1)) t)
  have uj (i : ℕ) (hi : i < N) :
      g.pathELength (γ i) (τ i) (τ (i + 1)) = ENNReal.ofReal (ℓ i) :=
    ljd g (hγ i hi) (aIG i hi)
  have abf (i : ℕ) (hi : i < N) :
      g.edist (x i) (x (i + 1)) ≤ g.pathELength (γ i) (τ i) (τ (i + 1)) := by
    change Manifold.riemannianEDist (𝓡 n) (x i) (x (i + 1)) ≤
      Manifold.pathELength (𝓡 n) (γ i) (τ i) (τ (i + 1))
    exact Manifold.riemannianEDist_le_pathELength
      (hγ i hi) (hleft i hi) (hright i hi) (aIG i hi).le
  have hchain : ∀ k, k ≤ N → g.edist (x 0) (x k) ≤
      ∑ i ∈ Finset.range k, g.pathELength (γ i) (τ i) (τ (i + 1)) := by
    intro k
    induction k with
    | zero =>
        intro _
        change Manifold.riemannianEDist (𝓡 n) (x 0) (x 0) ≤ _
        simp only [Manifold.riemannianEDist_self, Finset.range_zero, Finset.sum_empty,
          le_refl]
    | succ k ih =>
        intro hk
        have hki : k < N := lt_of_lt_of_le (Nat.lt_succ_self k) hk
        have htri : g.edist (x 0) (x (k + 1)) ≤
            g.edist (x 0) (x k) + g.edist (x k) (x (k + 1)) := by
          change Manifold.riemannianEDist (𝓡 n) (x 0) (x (k + 1)) ≤
            Manifold.riemannianEDist (𝓡 n) (x 0) (x k) +
              Manifold.riemannianEDist (𝓡 n) (x k) (x (k + 1))
          exact Manifold.riemannianEDist_triangle
        simpa only [Finset.sum_range_succ] using
          htri.trans (add_le_add (ih hki.le) (abf k hki))
  have hsq : (∑ i ∈ Finset.range N, ℓ i) ^ 2 ≤
      ∑ i ∈ Finset.range N, fMB g (γ i) (τ i) (τ (i + 1)) := by
    simp_rw [uYh]
    exact uYg N τ
      (fun i => dQT g (γ i) (τ i) (τ (i + 1)))
      (fun i hi => (aIG i hi).le) hspan
      (fun i hi => ib6 g (hγ i hi) (aIG i hi))
  calc
    g.edist (x 0) (x N) ≤
        ∑ i ∈ Finset.range N, g.pathELength (γ i) (τ i) (τ (i + 1)) :=
      hchain N le_rfl
    _ = ∑ i ∈ Finset.range N, ENNReal.ofReal (ℓ i) :=
      Finset.sum_congr rfl (fun i hi => uj i (Finset.mem_range.mp hi))
    _ = ENNReal.ofReal (∑ i ∈ Finset.range N, ℓ i) :=
      (ENNReal.ofReal_sum_of_nonneg
        (fun i hi => hℓ0 i (Finset.mem_range.mp hi))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le hsq)
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem c64
    {J : Set ℝ} {U : Set M} {f : ℝ × M → ℝ} {h : M → ℝ} {t : ℝ} {x : M}
    (hU : IsOpen U)
    (hf : Qi (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ U))
    (ht : t ∈ interior J) (hx : x ∈ U)
    (htime : ∀ y ∈ U, Qn (fun s ↦ f (s, y)) (h y) t)
    (v : Qd (𝓡 n) x) :
    Qn (fun s ↦ mvfderiv (𝓡 n) (fun y ↦ f (s, y)) x v)
      (mvfderiv (𝓡 n) h x v) t := by
  let E := Qa ℝ (Fin n)
  let e := extChartAt (𝓡 n) x
  let z := e x
  have hex : e.symm z = x := e.left_inv (mem_extChartAt_source x)
  have heU : e.symm ⁻¹' U ∈ 𝓝 z := by
    apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
    change U ∈ 𝓝 (e.symm z)
    rw [hex]
    exact hU.mem_nhds hx
  obtain ⟨W, hWsub, hW, hzW⟩ := mem_nhds_iff.mp
    (inter_mem (extChartAt_target_mem_nhds (I := 𝓡 n) x) heU)
  let S := interior J ×ˢ W
  have hS : IsOpen S := isOpen_interior.prod hW
  have ffk : Qi 𝓘(ℝ, E) (𝓡 n) ∞ e.symm W :=
    (contMDiffOn_extChartAt_symm x).mono fun _ hq ↦ (hWsub hq).1
  let G : ℝ × E → ℝ := fun p ↦ f (p.1, e.symm p.2)
  let k : E → ℝ := fun q ↦ h (e.symm q)
  have hmap : Qi (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ (fun p : ℝ × E ↦ (p.1, e.symm p.2)) S :=
    contMDiffOn_fst.prodMk (ffk.comp contMDiffOn_snd (fun _ hp ↦ hp.2))
  have hGm := hf.comp hmap
    (show MapsTo (fun p : ℝ × E ↦ (p.1, e.symm p.2)) S (J ×ˢ U) from
      fun _ hp ↦ ⟨interior_subset hp.1, (hWsub hp.2).2⟩)
  have hG : Qf ℝ ∞ G S := by
    rw [← contMDiffOn_iff_contDiffOn]
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hGm
  have hG2 (s : ℝ) (q : E) (hs : s ∈ interior J) (hq : q ∈ W) :
      Qo ℝ 2 G (s, q) :=
    (contDiffOn_infty.mp hG 2).contDiffAt (hS.mem_nhds ⟨hs, hq⟩)
  have hD : Jc (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (t, z)) (t, z) :=
    (((hG2 t z ht hzW).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hkeq : k =ᶠ[𝓝 z] fun q ↦ fderiv ℝ G (t, q) ((1 : ℝ), (0 : E)) := by
    filter_upwards [hW.mem_nhds hzW] with q hq
    have w8 : Qn (fun s : ℝ ↦ (s, q)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
    have aox := ((hG2 t q ht hq).differentiableAt (by norm_num)).hasFDerivAt
    have hd : Qn (fun s ↦ G (s, q))
        (fderiv ℝ G (t, q) ((1 : ℝ), (0 : E))) t := by
      simpa only [Function.comp_apply] using! aox.comp_hasDerivAt t w8
    exact (htime (e.symm q) (hWsub hq).2).unique hd
  have oD : Jc (fun q : E ↦ (t, q))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have oJN := (hD.comp z oD).clm_apply
    (hasFDerivAt_const ((1 : ℝ), (0 : E)) z)
  have hk : Qw ℝ k z :=
    oJN.differentiableAt.congr_of_eventuallyEq hkeq
  have aCY : fderiv ℝ k z v =
      fderiv ℝ (fderiv ℝ G) (t, z) ((0 : ℝ), v) ((1 : ℝ), (0 : E)) := by
    rw [hkeq.fderiv_eq]
    have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) oJN.fderiv
    simpa only [Function.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply, zero_add, map_zero] using! heq
  have w8 : Qn (fun s : ℝ ↦ (s, z)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have uTQ := (hD.comp_hasDerivAt t w8).clm_apply
    (hasDerivAt_const t (((0 : ℝ), v) : ℝ × E))
  have uTR : Qn (fun s ↦ fderiv ℝ G (s, z) ((0 : ℝ), v))
      (fderiv ℝ k z v) t := by
    have hsym := ((hG2 t z ht hzW).isSymmSndFDerivAt (by norm_num)).eq
      ((1 : ℝ), (0 : E)) ((0 : ℝ), v)
    apply uTQ.congr_deriv
    simpa only [map_zero, add_zero, aCY] using hsym
  have uTS : (fun s ↦ fderiv ℝ (fun q : E ↦ G (s, q)) z v) =ᶠ[𝓝 t]
      (fun s ↦ fderiv ℝ G (s, z) ((0 : ℝ), v)) := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    have aQ8 : Jc (fun q : E ↦ (s, q))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) z :=
      (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
    have hcomp := ((hG2 s z hs hzW).differentiableAt (by norm_num)).hasFDerivAt.comp z aQ8
    have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hcomp.fderiv
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.id_apply] using! heq
  have uTT := uTR.congr_of_eventuallyEq uTS
  let : Ql (𝓡 n) 1 M := IsManifold.of_le (n := ∞)
    (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))
  have hh : Qk (𝓡 n) 𝓘(ℝ, ℝ) h x := by
    rw [← mdifferentiableWithinAt_univ]
    apply DifferentiableWithinAt.mdifferentiableWithinAt_of_comp_extChartAt_symm
    simpa only [preimage_univ, ModelWithCorners.range_eq_univ, inter_univ,
      differentiableWithinAt_univ] using! hk
  have lC {a : M → ℝ} (ha : Qk (𝓡 n) 𝓘(ℝ, ℝ) a x) :
      mvfderiv (𝓡 n) a x = fderiv ℝ (fun q : E ↦ a (e.symm q)) z := by
    simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, e, z,
      ModelWithCorners.range_eq_univ] using! ha.mvfderiv
  have fMp : (fun s ↦ mvfderiv (𝓡 n) (fun y ↦ f (s, y)) x v) =ᶠ[𝓝 t]
      (fun s ↦ fderiv ℝ (fun q : E ↦ G (s, q)) z v) := by
    filter_upwards [isOpen_interior.mem_nhds ht] with s hs
    have hsm : Qi (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M ↦ (s, y)) U := contMDiffOn_const.prodMk contMDiffOn_id
    have hsf := hf.comp hsm
      (show MapsTo (fun y : M ↦ (s, y)) U (J ×ˢ U) from
        fun _ hy ↦ ⟨interior_subset hs, hy⟩)
    have hdiff := (hsf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (lC hdiff)
    simpa only [Function.comp_apply, G] using! heq
  have hvalue : fderiv ℝ k z v = mvfderiv (𝓡 n) h x v := by
    have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (lC hh)
    simpa only [k] using! heq.symm
  exact (uTT.congr_deriv hvalue).congr_of_eventuallyEq fMp
end PoincareMT.aaH
end
section
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology NNReal ContDiff
namespace PoincareMT.bY.Frame
variable {V : Type*} [Qc V] [Qt ℝ V]
  [Jd V] [FiniteDimensional ℝ V]
private lemma exists_bound {A : ℝ → V →L[ℝ] V} {a b : ℝ}
    (hA : Qg A (Icc a b)) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hA.nnnorm
  exact ⟨K, fun t ht => hK (mem_image_of_mem _ ht)⟩
def fkx (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (hA : Qg A (Icc a b)) : ℝ → V →L[ℝ] V :=
  dCL A hab hA (exists_bound hA).choose_spec
@[simp] theorem pgJ
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (hA : Qg A (Icc a b)) :
    fkx A hab hA a = ContinuousLinearMap.id ℝ V :=
  o2V A hab hA _
theorem pgK
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a ≤ b)
    (hA : Qg A (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    Jn (fkx A hab hA)
      ((A t).comp (fkx A hab hA t)) (Icc a b) t :=
  o2W A hab hA _ ht
theorem wkZ
    (A : ℝ → V →L[ℝ] V) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hA : Qg A (Icc a b)) (hA' : Qg A (Icc a c)) :
    EqOn (fkx A hab hA)
      (fkx A (hab.trans hbc) hA') (Icc a b) := by
  apply wkX A hab hA _ (pgJ A _ _)
  intro t ht
  exact (pgK A (hab.trans hbc) hA'
    ⟨ht.1, ht.2.trans hbc⟩).mono (Icc_subset_Icc le_rfl hbc)
def dDz (A : ℝ → V →L[ℝ] V) (a b : ℝ)
    (hA : Qg A (Ico a b)) (t : ℝ) : V →L[ℝ] V :=
  if ht : t ∈ Ico a b then
    fkx A ht.1 (hA.mono (Icc_subset_Ico_right ht.2)) t
  else ContinuousLinearMap.id ℝ V
theorem wk0
    (A : ℝ → V →L[ℝ] V) {a b c : ℝ}
    (hA : Qg A (Ico a b)) (hac : a ≤ c) (hcb : c < b) :
    EqOn (dDz A a b hA)
      (fkx A hac (hA.mono (Icc_subset_Ico_right hcb))) (Icc a c) := by
  intro t ht
  have htb : t < b := ht.2.trans_lt hcb
  simp only [dDz, dif_pos (show t ∈ Ico a b from ⟨ht.1, htb⟩)]
  exact wkZ A ht.1 ht.2 _ _ ⟨ht.1, le_rfl⟩
@[simp] theorem pgL
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a < b)
    (hA : Qg A (Ico a b)) :
    dDz A a b hA a = ContinuousLinearMap.id ℝ V := by
  simp only [dDz, dif_pos (show a ∈ Ico a b from ⟨le_rfl, hab⟩),
    pgJ]
theorem pgM
    (A : ℝ → V →L[ℝ] V) {a b : ℝ}
    (hA : Qg A (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b) :
    Jn (dDz A a b hA)
      ((A t).comp (dDz A a b hA t)) (Ico a b) t := by
  obtain ⟨c, htc, hcb⟩ := exists_between ht.2
  have hac : a ≤ c := ht.1.trans htc.le
  have heq := wk0 A hA hac hcb
  have hset : (Icc a c : Set ℝ) =ᶠ[𝓝 t] Ico a b := by
    filter_upwards [isOpen_Iio.mem_nhds htc] with s hs
    exact propext ⟨fun h => ⟨h.1, h.2.trans_lt hcb⟩, fun h => ⟨h.1, hs.le⟩⟩
  have hd := pgK A hac
    (hA.mono (Icc_subset_Ico_right hcb)) (show t ∈ Icc a c from ⟨ht.1, htc.le⟩)
  rw [heq ⟨ht.1, htc.le⟩]
  apply (hd.congr_set hset).congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htc),
      self_mem_nhdsWithin] with s hs hs'
    exact heq ⟨hs'.1, hs.le⟩
  · exact heq ⟨ht.1, htc.le⟩
theorem wk1
    (A : ℝ → V →L[ℝ] V) {a b : ℝ}
    (hA : Qg A (Ico a b)) {t : ℝ} (ht : t ∈ Ico a b) :
    Function.Bijective (dDz A a b hA t) := by
  simp only [dDz, dif_pos ht, fkx]
  exact o2X A ht.1 _ _ ⟨ht.1, le_rfl⟩
theorem wk2
    (A : ℝ → V →L[ℝ] V) {a b : ℝ} (hab : a < b)
    (hA : Qg A (Ico a b))
    (g r : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hg : ∀ t ∈ Ico a b, Jn g ((-2 : ℝ) • r t) (Ico a b) t)
    (hleft : ∀ t ∈ Ico a b, ∀ v w, g t (A t v) w = r t v w)
    (hright : ∀ t ∈ Ico a b, ∀ v w, g t v (A t w) = r t v w)
    {t : ℝ} (ht : t ∈ Ico a b) (v w : V) :
    g t (dDz A a b hA t v) (dDz A a b hA t w) = g a v w := by
  let Φ := dDz A a b hA
  let f := fun s => g s (Φ s v) (Φ s w)
  have hzero : ∀ s ∈ Ico a b, Jn f 0 (Ico a b) s := by
    intro s hs
    have hd := pgM A hA hs
    have hv := hd.clm_apply (hasDerivWithinAt_const s (Ico a b) v)
    have hw := hd.clm_apply (hasDerivWithinAt_const s (Ico a b) w)
    have hp := ((hg s hs).clm_apply hv).clm_apply hw
    apply hp.congr_deriv
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_zero, add_zero]
    rw [hleft s hs, hright s hs]
    ring
  obtain ⟨c, htc, hcb⟩ := exists_between ht.2
  have hac : a < c := ht.1.trans_lt htc
  have hsub : Icc a c ⊆ Ico a b := Icc_subset_Ico_right hcb
  have hdiff : DifferentiableOn ℝ f (Icc a c) :=
    fun s hs => ((hzero s (hsub hs)).mono hsub).differentiableWithinAt
  have hderiv : ∀ s ∈ Ico a c, derivWithin f (Icc a c) s = 0 :=
    fun s hs => ((hzero s (hsub ⟨hs.1, hs.2.le⟩)).mono hsub).derivWithin
      (uniqueDiffOn_Icc hac s ⟨hs.1, hs.2.le⟩)
  have hconst := constant_of_derivWithin_zero hdiff hderiv t ⟨ht.1, htc.le⟩
  simpa only [f, Φ, pgL A hab hA, ContinuousLinearMap.id_apply] using hconst
end PoincareMT.bY.Frame
end
end
section
open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Generalized.asS
theorem u6x
    {n : ℕ} {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M]
    [Ql (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    {gamma : ℝ → M} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C)
    (kN : Qi 𝓘(ℝ) (𝓡 n) 1 gamma (Set.Icc a b))
    (oM : ∀ t ∈ Set.Icc a b,
      g.cV (gamma t)
        (mfderivWithin 𝓘(ℝ) (𝓡 n) gamma (Set.Icc a b) t 1) ≤ C) :
    g.edist (gamma a) (gamma b) ≤ ENNReal.ofReal (C * (b - a)) := by
  let : RiemannianBundle (Qd (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change riemannianEDist (𝓡 n) (gamma a) (gamma b) ≤ _
  apply (riemannianEDist_le_pathELength kN rfl rfl hab).trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  calc
    _ ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal C := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (oM t ht)
    _ = ENNReal.ofReal (C * (b - a)) := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_mul hC]
end PoincareMT.Generalized.asS
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
variable {𝕜 P F : Type*} [Jl 𝕜]
  [Qc P] [Qh 𝕜 P]
  [Qc F] [Qh 𝕜 F]
  {S : Set 𝕜} {U : Set P} {q : 𝕜 × P → F} {m k : ℕ∞ω}
theorem ContDiffOn.vE9 (hq : Qf 𝕜 m q (S ×ˢ U))
    (hS : Ji 𝕜 S) (hU : Ji 𝕜 U) (hkm : k + 1 ≤ m) :
    Qf 𝕜 k (fun z => _root_.derivWithin (fun r => q (r, z.2)) S z.1) (S ×ˢ U) := by
  have hM : Qi ((𝓘(𝕜, 𝕜)).prod (𝓘(𝕜, P))) 𝓘(𝕜, F) m q (S ×ˢ U) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hq.contMDiffOn
  have aks := hM.gzO hS hU (1 : 𝕜) hkm
  have h := (contMDiff_snd_tangentBundle_modelSpace F 𝓘(𝕜, F) (n := k)).comp_contMDiffOn aks
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  convert h.contDiffOn using 1
  funext z
  simp only [Function.comp_def, mfderivWithin_eq_fderivWithin, _root_.derivWithin]
  rfl
theorem ContDiffOn.vFa
    (hq : Qf 𝕜 ∞ q (S ×ˢ U)) (hS : Ji 𝕜 S)
    (hSc : Qr S) (hU : IsOpen U) {K : Set P}
    (hK : Qr K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ W ∈ K, ∀ r ∈ S,
      ‖_root_.derivWithin (fun t => q (t, W)) S r‖ ≤ M := by
  have hd := hq.vE9 hS hU.uniqueDiffOn
    (k := ∞) (by simp)
  obtain ⟨M, hM⟩ := (hSc.prod hK).exists_bound_of_continuousOn
    (hd.continuousOn.mono (fun _ hz => ⟨hz.1, hKU hz.2⟩))
  exact ⟨max M 0, le_max_right _ _, fun W hW r hr =>
    (hM (r, W) ⟨hr, hW⟩).trans (le_max_left _ _)⟩
end
section
open scoped Manifold ContDiff Bundle
variable {𝕜 E F E' H M : Type*} [Jl 𝕜]
  [Qc E] [Qh 𝕜 E]
  [Qc F] [Qh 𝕜 F]
  [Qc E'] [Qh 𝕜 E']
  [Qb H] {I : ModelWithCorners 𝕜 E' H}
  [Qb M] [Qe H M]
  {U : Set E} {C : Set F} {α : E × F → M} {m k : ℕ∞ω}
theorem ContMDiffOn.vE8
    [Ql I 1 M]
    (hα : Qi ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I m α (U ×ˢ C))
    (hU : IsOpen U) (hC : Ji 𝕜 C) (v : E) (hkm : k + 1 ≤ m) :
    Qi ((𝓘(𝕜, E)).prod (𝓘(𝕜, F))) I.tangent k
      (fun z => Bundle.TotalSpace.mk' E' (α z)
        (mfderiv (𝓘(𝕜, E)) I (fun r => α (r, z.2)) z.1 v)) (U ×ˢ C) := by
  apply (hα.gzO hU.uniqueDiffOn hC v hkm).congr
  intro z hz
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hz.1)]
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
variable {𝕜 E : Type*} [Jl 𝕜]
  [Qc E] [Qh 𝕜 E]
  {S P : Set 𝕜} {q : 𝕜 × 𝕜 → E} {m k : ℕ∞ω}
theorem ContDiffOn.vAy (hq : Qf 𝕜 m q (S ×ˢ P))
    (hS : Ji 𝕜 S) (hP : Ji 𝕜 P) (hkm : k + 1 ≤ m) :
    Qf 𝕜 k (fun z => _root_.derivWithin (fun r => q (r, z.2)) S z.1) (S ×ˢ P) := by
  have hM : Qi ((𝓘(𝕜, 𝕜)).prod (𝓘(𝕜, 𝕜))) (𝓘(𝕜, E)) m q (S ×ˢ P) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hq.contMDiffOn
  have aks := hM.gzO hS hP (1 : 𝕜) hkm
  have h := (contMDiff_snd_tangentBundle_modelSpace E (𝓘(𝕜, E)) (n := k)).comp_contMDiffOn aks
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  convert h.contDiffOn using 1
  funext z
  simp only [Function.comp_def, mfderivWithin_eq_fderivWithin, _root_.derivWithin]
  rfl
theorem ContDiffOn.oYJ (hq : Qf 𝕜 m q (S ×ˢ P))
    (hS : Ji 𝕜 S) (hP : IsOpen P) (hkm : k + 1 ≤ m) :
    Qf 𝕜 k (fun z => deriv (fun r => q (z.1, r)) z.2) (S ×ˢ P) := by
  have hM : Qi ((𝓘(𝕜, 𝕜)).prod (𝓘(𝕜, 𝕜))) (𝓘(𝕜, E)) m q (S ×ˢ P) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hq.contMDiffOn
  have aks := hM.luy hS hP (1 : 𝕜) hkm
  have h := (contMDiff_snd_tangentBundle_modelSpace E (𝓘(𝕜, E)) (n := k)).comp_contMDiffOn aks
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  convert h.contDiffOn using 1
  funext z
  simp only [Function.comp_def, mfderiv_eq_fderiv, deriv]
  rfl
end
section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT.k6
variable {E : Type*} [Qc E] [Qh ℝ E]
theorem oZ7 {a b α β : ℝ} (hab : a ≤ b) (hβ : 0 ≤ β)
    {f g L : ℝ → ℝ} (hf : Qx f volume a b)
    (hg : Qx g volume a b) (hL : Qx L volume a b)
    (aX7 : (∫ s in a..b, L s) = 0) {w : ℝ → E}
    (hw : Qg w (Icc a b)) (hwd : DifferentiableOn ℝ w (Ioo a b))
    (hd : MemLp (deriv w) 2 (volume.restrict (Icc a b))) (hb : w b = 0)
    (hpoint : ∀ s ∈ Ioo a b,
      α * ‖deriv w s‖ ^ 2 - β * ‖w s‖ ^ 2 ≤ g s - f s - L s) :
    (α - β * (b - a) ^ 2) * (∫ s in a..b, ‖deriv w s‖ ^ 2) ≤
      (∫ s in a..b, g s) - ∫ s in a..b, f s := by
  have he : Qx (fun s => ‖deriv w s‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd)
  have hp : Qx (fun s => ‖w s‖ ^ 2) volume a b :=
    ((continuous_pow 2).comp_continuousOn hw.norm).intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab
    ((he.const_mul α).sub (hp.const_mul β)) ((hg.sub hf).sub hL) hpoint
  rw [intervalIntegral.integral_sub (he.const_mul α) (hp.const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hg.sub hf) hL,
    intervalIntegral.integral_sub hg hf, aX7, sub_zero] at h
  have hP := mul_le_mul_of_nonneg_left
    (vD4 hab hw hwd hd hb) hβ
  nlinarith
theorem vDU {a b α β : ℝ}
    (hab : a ≤ b) (hβ : 0 ≤ β) (tO : 0 < α - β * (b - a) ^ 2)
    {f g L : ℝ → ℝ} (hf : Qx f volume a b)
    (hg : Qx g volume a b) (hL : Qx L volume a b)
    (aX7 : (∫ s in a..b, L s) = 0) {w : ℝ → E}
    (hw : Qg w (Icc a b)) (hwd : DifferentiableOn ℝ w (Ioo a b))
    (hd : MemLp (deriv w) 2 (volume.restrict (Icc a b))) (hb : w b = 0)
    (hpoint : ∀ s ∈ Ioo a b,
      α * ‖deriv w s‖ ^ 2 - β * ‖w s‖ ^ 2 ≤ g s - f s - L s)
    (afT : (∫ s in a..b, g s) ≤ ∫ s in a..b, f s) :
    ∀ s ∈ Icc a b, w s = 0 := by
  have h := oZ7 hab hβ hf hg hL aX7 hw hwd hd hb hpoint
  have he : 0 ≤ ∫ s in a..b, ‖deriv w s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun s _ => sq_nonneg ‖deriv w s‖)
  have hzero : (∫ s in a..b, ‖deriv w s‖ ^ 2) = 0 := by nlinarith
  exact fun _ hs => vD5 hw hwd hd hb hzero hs
end PoincareMT.k6
end
section
open Set Metric
open scoped ContDiff NNReal
namespace PoincareMT.k6
variable {E : Type*} [Qc E] [Qh ℝ E] [ProperSpace E]
theorem o0l {a b t₀ : ℝ} (hab : a < b)
    {U : Set E} (hU : IsOpen U) (V : ℝ × E → E)
    (hV : Qf ℝ ∞ V (Icc a b ×ˢ U))
    (ht₀ : t₀ ∈ Icc a b) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ),
      let C := Icc (max a (t₀ - δ)) (min b (t₀ + δ))
      max a (t₀ - δ) < min b (t₀ + δ) ∧
      ∃ α : E × ℝ → E, Qg α (closedBall x₀ r ×ˢ C) ∧
        ∀ x ∈ closedBall x₀ r, α (x, t₀) = x ∧
          MapsTo (fun t => α (x, t)) C U ∧ Qf ℝ ∞ (fun t => α (x, t)) C ∧
          ∀ t ∈ C, Jn (fun s => α (x, s)) (V (t, α (x, t))) C t := by
  obtain ⟨A, L, K, hA, hL, hAU, hnorm, zO⟩ :=
    vEU hab hU V hV hx₀
  have hA' : (0 : ℝ) < A := hA
  have hL' : (0 : ℝ) < L := hL
  let δ := (A : ℝ) / (2 * (L : ℝ))
  have hδ : 0 < δ := div_pos hA' (mul_pos (by norm_num) hL')
  let c := max a (t₀ - δ)
  let d := min b (t₀ + δ)
  have hcd : c < d := max_lt (lt_min hab (by linarith [ht₀.1]))
    (lt_min (by linarith [ht₀.2]) (by linarith))
  have htC : t₀ ∈ Icc c d :=
    ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hsub : Icc c d ⊆ Icc a b := fun t ht =>
    ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have hmax : max (d - t₀) (t₀ - c) ≤ δ := by
    apply max_le
    · have hd : d ≤ t₀ + δ := min_le_right _ _
      linarith
    · have hc : t₀ - δ ≤ c := le_max_right _ _
      linarith
  have jg : (L : ℝ) * δ = (A : ℝ) / 2 := by
    dsimp only [δ]
    field_simp
  let t₁ : Icc c d := ⟨t₀, htC⟩
  have hPL : IsPicardLindelof (fun t x => V (t, x)) t₁ x₀ A (A / 2) L K := by
    refine ⟨fun t ht => zO t (hsub ht), ?_,
      fun t ht x hx => hnorm t (hsub ht) x hx, ?_⟩
    · intro x hx
      exact hV.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨hsub ht, hAU hx⟩)
    · change (L : ℝ) * max (d - t₀) (t₀ - c) ≤ (A : ℝ) - ((A / 2 : ℝ≥0) : ℝ)
      have hmul : (L : ℝ) * max (d - t₀) (t₀ - c) ≤ (A : ℝ) / 2 :=
        (mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ (L : ℝ) from L.property)).trans_eq jg
      simpa only [NNReal.coe_div, NNReal.coe_ofNat] using
        hmul.trans (show (A : ℝ) / 2 ≤ (A : ℝ) - (A : ℝ) / 2 by linarith)
  obtain ⟨α, hc, hα⟩ := vEW hcd hPL hU hAU
    (hV.mono (prod_mono hsub Subset.rfl))
  refine ⟨δ, hδ, ((A / 2 : ℝ≥0) : ℝ), ?_, hcd, α, hc, hα⟩
  simpa only [NNReal.coe_div, NNReal.coe_ofNat] using half_pos hA'
end PoincareMT.k6
end
section
open scoped BigOperators
namespace Poincare.bY.ad8
variable {I : Type*} [Fintype I] [DecidableEq I]
lemma wAq
    (dP : I → I → I → I → ℝ) (Ric B : I → I → ℝ) (W : I → ℝ) (k : ℝ)
    (bgF : ∀ e a b c, dP e a b c = -dP e b a c)
    (hdiv : ∀ b c, (∑ e, dP e e b c) = B b c) :
    (∑ e, ∑ a, ∑ b, ∑ c, dP e a b c *
      (((Ric e a + k * (if e = a then 1 else 0)) * W b -
        W a * (Ric e b + k * (if e = b then 1 else 0))) / 2) * W c) =
      (∑ e, ∑ a, ∑ b, ∑ c, dP e a b c * Ric e a * W b * W c) +
        k * (∑ b, ∑ c, B b c * W b * W c) := by
  have nQ (e : I) :
      (∑ a, ∑ b, ∑ c, dP e a b c *
        (((Ric e a + k * (if e = a then 1 else 0)) * W b -
          W a * (Ric e b + k * (if e = b then 1 else 0))) / 2) * W c) =
        ∑ a, ∑ b, ∑ c, dP e a b c *
          (Ric e a + k * (if e = a then 1 else 0)) * W b * W c := by
    rw [Finset.sum_comm_cycle]
    conv_rhs => rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro c _
    simpa only [Finset.sum_mul] using congrArg (fun q : ℝ => q * W c)
      (iow (fun a b => dP e a b c)
        (fun a b => bgF e a b c)
        (fun a => Ric e a + k * (if e = a then 1 else 0)) W)
  simp_rw [nQ]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  have hdelta (e a b c : I) :
      dP e a b c * (k * (if e = a then 1 else 0)) * W b * W c =
        if a = e then k * (dP e e b c * W b * W c) else 0 := by
    by_cases h : a = e
    · subst a
      simp only [if_true, mul_one]
      ring
    · simp [h, Ne.symm h]
  simp_rw [hdelta]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.sum_mul, ← Finset.sum_mul, hdiv]
lemma wAr
    (dR : I → I → I → I → I → ℝ) (Ric : I → I → ℝ)
    (P : I → I → I → ℝ) (U : I → I → ℝ) (W : I → ℝ) (k : ℝ)
    (bgF : ∀ e a b c d, dR e a b c d = -dR e b a c d)
    (hdiv : ∀ b c d, (∑ e, dR e e b c d) = P c d b) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d *
      (((Ric e a + k * (if e = a then 1 else 0)) * W b -
        W a * (Ric e b + k * (if e = b then 1 else 0))) / 2) * U c d) =
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d * Ric e a * W b * U c d) +
        k * (∑ b, ∑ c, ∑ d, P c d b * W b * U c d) := by
  have nQ (e : I) :
      (∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d *
        (((Ric e a + k * (if e = a then 1 else 0)) * W b -
          W a * (Ric e b + k * (if e = b then 1 else 0))) / 2) * U c d) =
        ∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d *
          (Ric e a + k * (if e = a then 1 else 0)) * W b * U c d := by
    rw [Finset.sum_comm_cycle]
    conv_rhs => rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm_cycle]
    conv_rhs => rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro d _
    simpa only [Finset.sum_mul] using congrArg (fun q : ℝ => q * U c d)
      (iow (fun a b => dR e a b c d)
        (fun a b => bgF e a b c d)
        (fun a => Ric e a + k * (if e = a then 1 else 0)) W)
  simp_rw [nQ]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  have hdelta (e a b c d : I) :
      dR e a b c d * (k * (if e = a then 1 else 0)) * W b * U c d =
        if a = e then k * (dR e e b c d * W b * U c d) else 0 := by
    by_cases h : a = e
    · subst a
      simp only [if_true, mul_one]
      ring
    · simp [h, Ne.symm h]
  simp_rw [hdelta]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_mul, ← Finset.sum_mul, hdiv]
omit [DecidableEq I] in
lemma wAs
    (dR : I → I → I → I → I → ℝ) (Ric U : I → I → ℝ) (W : I → ℝ)
    (hpair : ∀ e a b c d, dR e a b c d = dR e c d a b)
    (hlast : ∀ e a b c d, dR e a b c d = -dR e a b d c) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d * Ric e a * W b * U c d) +
      (∑ a, ∑ b, ∑ c, ∑ e, ∑ d, Ric e d * dR e a b c d * U a b * W c) = 0 := by
  let σ : (I × I × I × I × I) ≃ (I × I × I × I × I) :=
    { toFun := fun (e, a, b, c, d) => (c, d, b, e, a)
      invFun := fun (a, b, c, e, d) => (e, d, c, a, b)
      left_inv := by rintro ⟨e, a, b, c, d⟩; rfl
      right_inv := by rintro ⟨a, b, c, e, d⟩; rfl }
  have he := Fintype.sum_equiv σ
    (fun (e, a, b, c, d) => dR e a b c d * Ric e a * W b * U c d)
    (fun (a, b, c, e, d) => -(Ric e d * dR e a b c d * U a b * W c))
    (by
      rintro ⟨e, a, b, c, d⟩
      dsimp [σ]
      rw [hpair e a b c d, hlast e c d a b]
      ring)
  simp only [Fintype.sum_prod_type, Finset.sum_neg_distrib] at he
  linarith only [he]
lemma wAt
    (R : I → I → I → I → ℝ) (Ric : I → I → ℝ) (W : I → ℝ) (k : ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (m5 : ∀ b d, (∑ e, R e b e d) = Ric b d)
    (hsymm : ∀ a b, Ric a b = Ric b a) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, R a b c d *
      (((Ric e a + k * (if e = a then 1 else 0)) * W b -
        W a * (Ric e b + k * (if e = b then 1 else 0))) / 2) *
      (((Ric e c + k * (if e = c then 1 else 0)) * W d -
        W c * (Ric e d + k * (if e = d then 1 else 0))) / 2)) =
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric e a * W b * Ric e c * W d) +
      2 * k * (∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric a c * W b * W d) +
      k ^ 2 * (∑ b, ∑ d, Ric b d * W b * W d) := by
  simp_rw [jfu R fO hlast]
  have hterm (e a b c d : I) :
      R a b c d * (Ric e a + k * (if e = a then 1 else 0)) * W b *
        (Ric e c + k * (if e = c then 1 else 0)) * W d =
      R a b c d * Ric e a * W b * Ric e c * W d +
        k * (if c = e then R a b e d * Ric e a * W b * W d else 0) +
        k * (if a = e then R e b c d * Ric e c * W b * W d else 0) +
        k ^ 2 * (if a = e then if c = e then R e b e d * W b * W d else 0 else 0) := by
    by_cases ha : a = e <;> by_cases hc : c = e <;>
      simp [ha, hc, Ne.symm, eq_comm] <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have mD : (∑ e, ∑ a, ∑ b, ∑ d, R a b e d * Ric e a * W b * W d) =
      ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric a c * W b * W d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    simp_rw [hsymm _ a]
  have htrace : (∑ e, ∑ b, ∑ d, R e b e d * W b * W d) =
      ∑ b, ∑ d, Ric b d * W b * W d := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_mul, ← Finset.sum_mul, m5]
  rw [mD, htrace]
  ring
lemma wAi
    (R : I → I → I → I → ℝ) (dP : I → I → I → I → ℝ)
    (Ric M : I → I → ℝ) (W : I → ℝ) (k : ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (m5 : ∀ b d, (∑ e, R e b e d) = Ric b d)
    (hsymm : ∀ a b, Ric a b = Ric b a)
    (bgF : ∀ e a b c, dP e a b c = -dP e b a c)
    (hdiv : ∀ b d, (∑ e, dP e e b d) =
      M b d - (∑ a, ∑ c, R a b c d * Ric a c) - k * Ric b d) :
    let V := fun e a b =>
      ((Ric e a + k * (if e = a then 1 else 0)) * W b -
        W a * (Ric e b + k * (if e = b then 1 else 0))) / 2
    2 * (∑ e, ∑ a, ∑ b, ∑ c, Ric e a * (dP e a b c + dP e a c b) * W b * W c) -
      4 * (∑ e, ∑ a, ∑ b, ∑ c, dP e a b c * V e a b * W c) +
      4 * k * (∑ b, ∑ d, M b d * W b * W d) -
      2 * k ^ 2 * (∑ b, ∑ d, Ric b d * W b * W d) +
      2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric e a * W b * Ric e c * W d) -
      2 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * V e a b * V e c d) = 0 := by
  dsimp only
  have hd := wAq dP Ric
    (fun b d => M b d - (∑ a, ∑ c, R a b c d * Ric a c) - k * Ric b d)
    W k bgF hdiv
  have hq := wAt R Ric W k fO hlast m5 hsymm
  have oR :
      (∑ e, ∑ a, ∑ b, ∑ c, Ric e a * (dP e a b c + dP e a c b) * W b * W c) =
        2 * (∑ e, ∑ a, ∑ b, ∑ c, dP e a b c * Ric e a * W b * W c) := by
    have hswap (e a : I) :
        (∑ b, ∑ c, Ric e a * dP e a c b * W b * W c) =
          ∑ b, ∑ c, Ric e a * dP e a b c * W b * W c := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring
    simp only [mul_add, add_mul, Finset.sum_add_distrib, hswap]
    simp only [mul_comm (Ric _ _) (dP _ _ _ _)]
    ring
  have kq :
      (∑ b, ∑ d, (∑ a, ∑ c, R a b c d * Ric a c) * W b * W d) =
        ∑ a, ∑ b, ∑ c, ∑ d, R a b c d * Ric a c * W b * W d := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc k, ← Finset.mul_sum] at hd
  rw [kq] at hd
  rw [oR, hd, hq]
  ring
lemma wAk
    (dR : I → I → I → I → I → ℝ) (Ric : I → I → ℝ)
    (P : I → I → I → ℝ) (U : I → I → ℝ) (W : I → ℝ) (k : ℝ)
    (fO : ∀ e a b c d, dR e a b c d = -dR e b a c d)
    (hpair : ∀ e a b c d, dR e a b c d = dR e c d a b)
    (hlast : ∀ e a b c d, dR e a b c d = -dR e a b d c)
    (hdiv : ∀ b c d, (∑ e, dR e e b c d) = P c d b) :
    let V := fun e a b =>
      ((Ric e a + k * (if e = a then 1 else 0)) * W b -
        W a * (Ric e b + k * (if e = b then 1 else 0))) / 2;
    -(4 * (∑ a, ∑ b, ∑ c, ∑ e, ∑ d, Ric e d * dR e a b c d * U a b * W c)) +
      4 * k * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) -
      4 * (∑ e, ∑ a, ∑ b, ∑ c, ∑ d, dR e a b c d * V e a b * U c d) = 0 := by
  dsimp only
  rw [wAr dR Ric P U W k fO hdiv]
  have hc := wAs dR Ric U W hpair hlast
  have horder : (∑ b, ∑ c, ∑ d, P c d b * W b * U c d) =
      ∑ a, ∑ b, ∑ c, P a b c * U a b * W c := by
    rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [horder]
  linarith only [hc]
end Poincare.bY.ad8
end
section
open scoped BigOperators
namespace Poincare.bY.ad8
variable {I : Type*} [DecidableEq I]
noncomputable def aNX (a b c d : I) : ℝ :=
  ((if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0)) / 2
lemma wyZ (a b c d : I) :
    aNX a b c d = -aNX b a c d := by
  simp only [aNX, and_comm]
  ring
lemma wy0 (a b c d : I) :
    aNX a b c d = -aNX a b d c := by
  dsimp only [aNX]
  ring
lemma wy1 (a b c d : I) :
    aNX a b c d = aNX c d a b := by
  simp only [aNX, eq_comm, and_comm]
lemma wy2 (a b c d : I) :
    aNX a b c d + aNX b c a d + aNX c a b d = 0 := by
  simp only [aNX, eq_comm, and_comm]
  ring
lemma gD8 (a b c d : I) :
    |aNX a b c d| ≤ 1 := by
  unfold aNX
  split_ifs <;> norm_num
variable [Fintype I]
lemma wy3 (U : I → I → ℝ)
    (hU : ∀ a b, U a b = -U b a) (a b : I) :
    (∑ c, ∑ d, aNX a b c d * U c d) = U a b := by
  simp only [aNX, sub_div, sub_mul, Finset.sum_sub_distrib]
  simp only [ite_and, ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero]
  rw [hU b a]
  ring
lemma ipw (U : I → I → ℝ)
    (hU : ∀ a b, U a b = -U b a) :
    (∑ a, ∑ b, ∑ c, ∑ d, aNX a b c d * U a b * U c d) =
      ∑ a, ∑ b, (U a b) ^ 2 := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = U a b * ∑ c, ∑ d, aNX a b c d * U c d := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by rw [wy3 U hU]; ring
private lemma lJo (A u v C : ℝ) (hC : 0 ≤ C) (hA : |A| ≤ C) :
    |A * u * v| ≤ C / 2 * (u ^ 2 + v ^ 2) := by
  have hprod := mul_le_mul_of_nonneg_right hA (abs_nonneg (u * v))
  have afR : |u * v| ≤ (u ^ 2 + v ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
  have h := mul_le_mul_of_nonneg_left afR hC
  rw [abs_mul, ← mul_assoc] at hprod
  rw [abs_mul] at h
  simpa only [abs_mul, mul_assoc] using hprod.trans (by nlinarith only [h])
private lemma pl5
    (r m i d α ψ KR KM : ℝ)
    (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (bbH : ψ ≤ 1)
    (hKR : 0 ≤ KR) (_hKM : 0 ≤ KM)
    (hr : |r| ≤ KR) (hm : |m| ≤ KM) (hi : |i| ≤ 1) (hd : |d| ≤ 1) :
    |(r + ψ * i) * (m + α * d) - r * m| ≤ (KR + 1) * α + KM * ψ := by
  have hiψ : |ψ * i| ≤ ψ := by
    rw [abs_mul, abs_of_nonneg hψ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hi hψ
  have hdα : |α * d| ≤ α := by
    rw [abs_mul, abs_of_nonneg hα]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd hα
  have h₁ : |r * (α * d)| ≤ KR * α := by
    rw [abs_mul]
    exact mul_le_mul hr hdα (abs_nonneg _) hKR
  have h₂ : |ψ * i * m| ≤ ψ * KM := by
    rw [abs_mul]
    exact mul_le_mul hiψ hm (abs_nonneg _) hψ
  have h₃ : |ψ * i * (α * d)| ≤ α := by
    rw [abs_mul]
    exact (mul_le_mul hiψ hdα (abs_nonneg _) hψ).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right bbH hα])
  calc
    _ = |r * (α * d) + ψ * i * m + ψ * i * (α * d)| := by congr 1; ring
    _ ≤ |r * (α * d)| + |ψ * i * m| + |ψ * i * (α * d)| :=
      by linarith only [abs_add_le (r * (α * d) + ψ * i * m) (ψ * i * (α * d)),
        abs_add_le (r * (α * d)) (ψ * i * m)]
    _ ≤ _ := by linarith only [h₁, h₂, h₃]
private lemma wy4
    (r s i j ψ K : ℝ) (hψ : 0 ≤ ψ) (bbH : ψ ≤ 1)
    (hK : 0 ≤ K) (hr : |r| ≤ K) (hs : |s| ≤ K)
    (hi : |i| ≤ 1) (hj : |j| ≤ 1) :
    |(r + ψ * i) * (s + ψ * j) - r * s| ≤ ψ * (2 * K + 1) := by
  have h := pl5 r s i j ψ ψ K K
    hψ hψ bbH hK hK hr hs hi hj
  nlinarith only [h]
lemma wy5
    (R : I → I → I → I → ℝ) (M : I → I → ℝ) (W : I → ℝ)
    (α ψ KR KM : ℝ) (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (bbH : ψ ≤ 1)
    (hKR : 0 ≤ KR) (hKM : 0 ≤ KM)
    (hR : ∀ a b c d, |R a b c d| ≤ KR) (hM : ∀ a b, |M a b| ≤ KM) :
    |(∑ a, ∑ c, ∑ b, ∑ d,
        (R a c b d + ψ * aNX a c b d) *
          (M c d + α * (if c = d then 1 else 0)) * W a * W b) -
      (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b)| ≤
      (Fintype.card I : ℝ) ^ 3 * ((KR + 1) * α + KM * ψ) * ∑ a, (W a) ^ 2 := by
  let C := (KR + 1) * α + KM * ψ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hentry (a c b d : I) :
      |((R a c b d + ψ * aNX a c b d) *
          (M c d + α * (if c = d then 1 else 0)) - R a c b d * M c d) * W a * W b| ≤
        C / 2 * ((W a) ^ 2 + (W b) ^ 2) := by
    apply lJo _ _ _ C hC
    exact pl5 _ _ _ _ α ψ KR KM hα hψ bbH hKR hKM
      (hR a c b d) (hM c d) (gD8 a c b d)
      (by split_ifs <;> norm_num)
  calc
    _ = |∑ a, ∑ c, ∑ b, ∑ d,
      ((R a c b d + ψ * aNX a c b d) *
        (M c d + α * (if c = d then 1 else 0)) - R a c b d * M c d) * W a * W b| := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ a, ∑ c, ∑ b, ∑ d,
      |((R a c b d + ψ * aNX a c b d) *
        (M c d + α * (if c = d then 1 else 0)) - R a c b d * M c d) * W a * W b| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro a _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro c _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro b _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : I, ∑ c : I, ∑ b : I, ∑ d : I,
      C / 2 * ((W a) ^ 2 + (W b) ^ 2) := by
      exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun c _ =>
        Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun d _ => hentry a c b d))))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [C]
      ring
private lemma lJp
    (i p u w ψ K : ℝ) (hψ : 0 ≤ ψ) (hK : 0 ≤ K)
    (hi : |i| ≤ 1) (hp : |p| ≤ K) :
    |ψ * i * p * u * w| ≤ ψ / 2 * (u ^ 2 + K ^ 2 * w ^ 2) := by
  have h := lJo i u (p * w) 1 (by norm_num) hi
  have hp₂ : p ^ 2 ≤ K ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).2 hp
  have hpw := mul_le_mul_of_nonneg_right hp₂ (sq_nonneg w)
  have hbound : |i * u * (p * w)| ≤ (u ^ 2 + K ^ 2 * w ^ 2) / 2 := by
    nlinarith only [h, hpw]
  calc
    _ = ψ * |i * u * (p * w)| := by
      simp only [abs_mul, abs_of_nonneg hψ]
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hbound hψ
      nlinarith only [hh]
lemma wy6
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (U : I → I → ℝ) (W : I → ℝ) (ψ K : ℝ)
    (hψ : 0 ≤ ψ) (hK : 0 ≤ K) (hP : ∀ a b c, |P a b c| ≤ K) :
    |(∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        ((R a d b e + ψ * aNX a d b e) * P d e c +
         (R a d c e + ψ * aNX a d c e) * P d b e +
         (R b d c e + ψ * aNX b d c e) * P a d e) * U a b * W c) -
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) * U a b * W c)| ≤
      3 / 2 * (Fintype.card I : ℝ) ^ 3 * ψ * (∑ a, ∑ b, (U a b) ^ 2) +
      3 / 2 * (Fintype.card I : ℝ) ^ 4 * ψ * K ^ 2 * ∑ a, (W a) ^ 2 := by
  let E := fun a b c d e =>
    (R a d b e + ψ * aNX a d b e) * P d e c +
    (R a d c e + ψ * aNX a d c e) * P d b e +
    (R b d c e + ψ * aNX b d c e) * P a d e -
    (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e)
  have he (a b c d e : I) :
      |E a b c d e * U a b * W c| ≤ 3 * ψ / 2 * ((U a b) ^ 2 + K ^ 2 * (W c) ^ 2) := by
    have h₁ := lJp _ _ (U a b) (W c) ψ K hψ hK
      (gD8 a d b e) (hP d e c)
    have h₂ := lJp _ _ (U a b) (W c) ψ K hψ hK
      (gD8 a d c e) (hP d b e)
    have h₃ := lJp _ _ (U a b) (W c) ψ K hψ hK
      (gD8 b d c e) (hP a d e)
    have hEq : E a b c d e * U a b * W c =
      ψ * aNX a d b e * P d e c * U a b * W c +
      ψ * aNX a d c e * P d b e * U a b * W c +
      ψ * aNX b d c e * P a d e * U a b * W c := by dsimp [E]; ring
    rw [hEq]
    exact (abs_add_le _ _).trans (by
      have hh := abs_add_le
        (ψ * aNX a d b e * P d e c * U a b * W c)
        (ψ * aNX a d c e * P d b e * U a b * W c)
      nlinarith only [hh, h₁, h₂, h₃])
  calc
    _ = |∑ a, ∑ b, ∑ c, ∑ d, ∑ e, E a b c d e * U a b * W c| := by
      simp only [E, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, |E a b c d e * U a b * W c| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro a _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro b _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro c _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro d _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I, ∑ e : I,
        3 * ψ / 2 * ((U a b) ^ 2 + K ^ 2 * (W c) ^ 2) := by
      exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
        Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun d _ =>
          Finset.sum_le_sum (fun e _ => he a b c d e)))))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
private lemma wy7
    (R : I → I → I → I → ℝ) (ψ K : ℝ)
    (hψ : 0 ≤ ψ) (bbH : ψ ≤ 1) (hK : 0 ≤ K)
    (hR : ∀ a b c d, |R a b c d| ≤ K) (a b c d : I) :
    |(∑ e, ∑ f, (R a e b f + ψ * aNX a e b f) *
        (R c e d f + ψ * aNX c e d f)) -
      (∑ e, ∑ f, R a e b f * R c e d f)| ≤
      (Fintype.card I : ℝ) ^ 2 * ψ * (2 * K + 1) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ e, ∑ f, |(R a e b f + ψ * aNX a e b f) *
        (R c e d f + ψ * aNX c e d f) - R a e b f * R c e d f| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun e _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _e : I, ∑ _f : I, ψ * (2 * K + 1) := by
      exact Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ =>
        wy4 _ _ _ _ ψ K hψ bbH hK
          (hR a e b f) (hR c e d f)
          (gD8 a e b f) (gD8 c e d f)))
    _ = _ := by simp; ring
lemma wy8
    (R : I → I → I → I → ℝ) (U : I → I → ℝ) (ψ K : ℝ)
    (hψ : 0 ≤ ψ) (bbH : ψ ≤ 1) (hK : 0 ≤ K)
    (hR : ∀ a b c d, |R a b c d| ≤ K) :
    let B := fun a b c d => ∑ e, ∑ f, R a e b f * R c e d f
    let Bhat := fun a b c d => ∑ e, ∑ f,
      (R a e b f + ψ * aNX a e b f) *
        (R c e d f + ψ * aNX c e d f)
    |(∑ a, ∑ b, ∑ c, ∑ d,
        (Bhat a b c d - Bhat a b d c - Bhat a d b c + Bhat a c b d) * U a b * U c d) -
      (∑ a, ∑ b, ∑ c, ∑ d,
        (B a b c d - B a b d c - B a d b c + B a c b d) * U a b * U c d)| ≤
      4 * (Fintype.card I : ℝ) ^ 4 * ψ * (2 * K + 1) * ∑ a, ∑ b, (U a b) ^ 2 := by
  dsimp only
  let B := fun a b c d => ∑ e, ∑ f, R a e b f * R c e d f
  let Bhat := fun a b c d => ∑ e, ∑ f,
    (R a e b f + ψ * aNX a e b f) *
      (R c e d f + ψ * aNX c e d f)
  let C := (Fintype.card I : ℝ) ^ 2 * ψ * (2 * K + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (a b c d : I) : |Bhat a b c d - B a b c d| ≤ C :=
    wy7 R ψ K hψ bbH hK hR a b c d
  have he (a b c d : I) :
      |(Bhat a b c d - Bhat a b d c - Bhat a d b c + Bhat a c b d) -
        (B a b c d - B a b d c - B a d b c + B a c b d)| ≤ 4 * C := by
    have h₁ := (abs_le.mp (hb a b c d))
    have h₂ := (abs_le.mp (hb a b d c))
    have h₃ := (abs_le.mp (hb a d b c))
    have h₄ := (abs_le.mp (hb a c b d))
    apply abs_le.mpr
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]
  change |(∑ a, ∑ b, ∑ c, ∑ d,
    (Bhat a b c d - Bhat a b d c - Bhat a d b c + Bhat a c b d) * U a b * U c d) -
    (∑ a, ∑ b, ∑ c, ∑ d,
    (B a b c d - B a b d c - B a d b c + B a c b d) * U a b * U c d)| ≤ _
  calc
    _ = |∑ a, ∑ b, ∑ c, ∑ d,
      ((Bhat a b c d - Bhat a b d c - Bhat a d b c + Bhat a c b d) -
        (B a b c d - B a b d c - B a d b c + B a c b d)) * U a b * U c d| := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d,
      |((Bhat a b c d - Bhat a b d c - Bhat a d b c + Bhat a c b d) -
        (B a b c d - B a b d c - B a d b c + B a c b d)) * U a b * U c d| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro a _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro b _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro c _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : I, ∑ b : I, ∑ c : I, ∑ d : I,
        (4 * C) / 2 * ((U a b) ^ 2 + (U c d) ^ 2) := by
      exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
        Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun d _ =>
          lJo _ _ _ (4 * C) (by positivity) (he a b c d)))))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [C]
      ring
noncomputable def fkR
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ) : ℝ :=
  let B := fun a b c d => ∑ e, ∑ f, R a e b f * R c e d f
  2 * (∑ a, ∑ c, ∑ b, ∑ d, R a c b d * M c d * W a * W b) -
    2 * (∑ a, ∑ c, ∑ d, ∑ b, P a c d * P b d c * W a * W b) +
    (∑ a, ∑ b, ∑ c, ∑ d, P c d a * P c d b * W a * W b) +
    4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
      (R a d b e * P d e c + R a d c e * P d b e + R b d c e * P a d e) *
        U a b * W c) +
    2 * (∑ a, ∑ b, ∑ c, ∑ d,
      (B a b c d - B a b d c - B a d b c + B a c b d) * U a b * U c d)
lemma wy9
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (α ψ KR KP KM : ℝ) (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (bbH : ψ ≤ 1)
    (hKR : 0 ≤ KR) (hKP : 0 ≤ KP) (hKM : 0 ≤ KM)
    (hR : ∀ a b c d, |R a b c d| ≤ KR)
    (hP : ∀ a b c, |P a b c| ≤ KP) (hM : ∀ a b, |M a b| ≤ KM) :
    |fkR
        (fun a b c d => R a b c d + ψ * aNX a b c d) P
        (fun a b => M a b + α * (if a = b then 1 else 0)) U W -
      fkR R P M U W| ≤
      2 * (Fintype.card I : ℝ) ^ 3 * (KR + 1) * α * (∑ a, (W a) ^ 2) +
      (2 * (Fintype.card I : ℝ) ^ 3 * KM + 6 * (Fintype.card I : ℝ) ^ 4 * KP ^ 2) *
        ψ * (∑ a, (W a) ^ 2) +
      (6 * (Fintype.card I : ℝ) ^ 3 + 8 * (Fintype.card I : ℝ) ^ 4 * (2 * KR + 1)) *
        ψ * (∑ a, ∑ b, (U a b) ^ 2) := by
  have h₁ := abs_le.mp (wy5 R M W α ψ KR KM
    hα hψ bbH hKR hKM hR hM)
  have h₂ := abs_le.mp (wy6 R P U W ψ KP hψ hKP hP)
  have h₃ := abs_le.mp (wy8 R U ψ KR hψ bbH hKR hR)
  dsimp only [fkR] at h₁ h₂ h₃ ⊢
  apply abs_le.mpr
  constructor <;> nlinarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
lemma wza
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ)
    (M U : I → I → ℝ) (W : I → ℝ)
    (α ψ KR KP KM : ℝ) (hα : 0 ≤ α) (hψ : 0 ≤ ψ) (bbH : ψ ≤ 1)
    (hKR : 0 ≤ KR) (hKP : 0 ≤ KP) (hKM : 0 ≤ KM)
    (hR : ∀ a b c d, |R a b c d| ≤ KR)
    (hPb : ∀ a b c, |P a b c| ≤ KP) (hM : ∀ a b, |M a b| ≤ KM)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (cuj : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hP : ∀ a b c, P a b c = -P b a c)
    (hU : ∀ a b, U a b = -U b a)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2 +
        ψ * aNX ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c)
      (fun a b => M a b + α * (if a = b then 1 else 0))).PosSemidef) :
    -(2 * (Fintype.card I : ℝ) ^ 3 * (KR + 1) * α * (∑ a, (W a) ^ 2) +
      (2 * (Fintype.card I : ℝ) ^ 3 * KM + 6 * (Fintype.card I : ℝ) ^ 4 * KP ^ 2) *
        ψ * (∑ a, (W a) ^ 2) +
      (6 * (Fintype.card I : ℝ) ^ 3 + 8 * (Fintype.card I : ℝ) ^ 4 * (2 * KR + 1)) *
        ψ * (∑ a, ∑ b, (U a b) ^ 2)) ≤ fkR R P M U W := by
  have hnonneg : 0 ≤ fkR
      (fun a b c d => R a b c d + ψ * aNX a b c d) P
      (fun a b => M a b + α * (if a = b then 1 else 0)) U W := by
    apply wzb _ _ _ _ _ _ _ _ _ hP hU hQ
    · intro a b c d
      rw [fO a b c d, wyZ a b c d]
      ring
    · intro a b c d
      rw [hlast a b c d, wy0 a b c d]
      ring
    · intro a b c d
      rw [hpair a b c d, wy1 a b c d]
    · intro a b c d
      have h₁ := cuj a b c d
      have h₂ := wy2 a b c d
      have h₃ := congrArg (fun z : ℝ => ψ * z) h₂
      nlinarith only [h₁, h₃]
  have he := abs_le.mp (wy9
    R P M U W α ψ KR KP KM hα hψ bbH hKR hKP hKM hR hPb hM)
  linarith only [hnonneg, he.2]
end Poincare.bY.ad8
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace Poincare.air
theorem wpx
    {X : Type*} [Je X]
    (R : X → ℝ) (hR : ∀ y, 0 ≤ R y) (hbounded : BddAbove (range R))
    (p x : X) (hd : 0 < dist p x) (hx : 0 < R x) :
    ∃ q : X, ∃ r : ℝ, q ∈ Metric.ball x (dist p x / 2) ∧
      0 < r ∧ R x ≤ R q ∧ dist p x / 2 ≤ dist p q ∧
      r * Real.sqrt (R q) = dist p x * Real.sqrt (R x) / 4 ∧
      Metric.ball q r ⊆ Metric.ball x (dist p x / 2) ∧
      ∀ y ∈ Metric.ball q r, R y ≤ 4 * R q := by
  let f : X → ℝ := fun y => Real.sqrt (R y)
  let L : ℝ := dist p x * f x / 4
  have hfx : 0 < f x := Real.sqrt_pos.mpr hx
  have hL : 0 < L := by dsimp [L]; positivity
  have hbound : BddAbove (f '' (univ : Set X)) := by
    obtain ⟨B, hB⟩ := hbounded
    refine ⟨Real.sqrt B, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact Real.sqrt_le_sqrt (hB (mem_range_self y))
  obtain ⟨q, _, _, evy, aby, adh⟩ :=
    Poincare.acI.ioC univ f (dist x)
      (fun _ => 0) hbound hL.le (mem_univ x) hfx
  have hfq : 0 < f q := hfx.trans_le evy
  let r : ℝ := L / f q
  have hr : 0 < r := div_pos hL hfq
  have aed : dist x q + 2 * r ≤ dist p x / 2 := by
    have hcancel : 2 * L / f x = dist p x / 2 := by
      dsimp [L]
      field_simp
      ring
    simpa only [dist_self, zero_add, hcancel, mul_div_assoc] using aby
  have hq : q ∈ Metric.ball x (dist p x / 2) := by
    rw [Metric.mem_ball, dist_comm]
    linarith
  refine ⟨q, r, hq, hr, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.sqrt_le_sqrt_iff (hR q)).mp evy
  · have htri := dist_triangle p q x
    have hqx := Metric.mem_ball.mp hq
    linarith
  · dsimp [r, L]
    rw [div_mul_cancel₀ _ hfq.ne']
  · intro y hy
    have hqy : dist q y < r := by simpa [dist_comm] using Metric.mem_ball.mp hy
    have htri := dist_triangle x q y
    rw [Metric.mem_ball, dist_comm]
    linarith
  · intro y hy
    have hqy : dist q y < r := by simpa [dist_comm] using Metric.mem_ball.mp hy
    have hfy : f y ≤ 2 * f q := adh y (mem_univ y) le_rfl (by
      have htri := dist_triangle x q y
      dsimp [r] at hqy
      linarith)
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg (R y)) hfy
    dsimp [f] at hsq
    nlinarith [Real.sq_sqrt (hR y), Real.sq_sqrt (hR q)]
theorem lHx
    {X : Type*} [Je X]
    (R : X → ℝ) (hR : ∀ y, 0 ≤ R y) (hbounded : BddAbove (range R))
    (p : X) (aFo : ¬ BddAbove (range (fun x => dist p x ^ 2 * R x))) :
    ∃ q : ℕ → X, ∃ r : ℕ → ℝ,
      (∀ i, 0 < R (q i) ∧ 0 < r i ∧
        ∀ y ∈ Metric.ball (q i) (r i), R y ≤ 4 * R (q i)) ∧
      Tendsto (fun i => dist p (q i)) atTop atTop ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun i => r i * Real.sqrt (R (q i))) atTop atTop ∧
      Tendsto (fun i => dist p (q i) * Real.sqrt (R (q i))) atTop atTop ∧
      Tendsto (fun i => r i / dist p (q i)) atTop (𝓝 0) ∧
      BddAbove (range (fun i => R (q i))) := by
  classical
  obtain ⟨B, hB⟩ := hbounded
  let C : ℝ := max B 1
  have hC : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCpos
  have wpy : 1 ≤ Real.sqrt C := by
    simpa using Real.sqrt_le_sqrt hC
  have hbound (x : X) : R x ≤ C := (hB (mem_range_self x)).trans (le_max_left _ _)
  have hchoose (i : ℕ) : ∃ q : X, ∃ r : ℝ,
      0 < R q ∧ 0 < r ∧
      (∀ y ∈ Metric.ball q r, R y ≤ 4 * R q) ∧
      (i : ℝ) ≤ dist p q ∧ (i : ℝ) ≤ r ∧ (i : ℝ) ≤ r * Real.sqrt (R q) ∧
      (i : ℝ) ≤ dist p q * Real.sqrt (R q) ∧ r / dist p q ≤ 1 / ((i : ℝ) + 1) := by
    have hi : 0 < (i : ℝ) + 1 := by positivity
    have hi1 : 1 ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    let A : ℝ := ((i : ℝ) + 1) ^ 2
    have hA : (i : ℝ) + 1 ≤ A := by dsimp [A]; nlinarith
    obtain ⟨v, ⟨x, rfl⟩, ePs⟩ := not_bddAbove_iff.mp aFo
      ((4 * A * Real.sqrt C) ^ 2)
    have jL3 : 0 < dist p x ^ 2 * R x := lt_of_le_of_lt (sq_nonneg _) ePs
    have hx : 0 < R x := pos_of_mul_pos_right jL3 (sq_nonneg _)
    have hd : 0 < dist p x := by
      by_contra hn
      have hz : dist p x = 0 := le_antisymm (not_lt.mp hn) dist_nonneg
      simp [hz] at jL3
    have evy : 4 * A * Real.sqrt C < dist p x * Real.sqrt (R x) := by
      apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
      simpa only [mul_pow, Real.sq_sqrt (hR x)] using ePs
    obtain ⟨q, r, _, hr, hRx, hdist, jg, _, adh⟩ :=
      wpx R hR ⟨B, hB⟩ p x hd hx
    have hRq : 0 < R q := hx.trans_le hRx
    have hsr : Real.sqrt (R q) ≤ Real.sqrt C := Real.sqrt_le_sqrt (hbound q)
    have hsx : Real.sqrt (R x) ≤ Real.sqrt C := Real.sqrt_le_sqrt (hbound x)
    have etV : A < r := by
      have hmul := mul_le_mul_of_nonneg_left hsr hr.le
      have abK : A * Real.sqrt C < r * Real.sqrt C := by
        linarith [jg]
      exact (mul_lt_mul_iff_left₀ hsC).mp abK
    have piG : 4 * A < dist p x := by
      have hmul := mul_le_mul_of_nonneg_left hsx hd.le
      exact (mul_lt_mul_iff_left₀ hsC).mp (evy.trans_le hmul)
    have ioQ : A ≤ r * Real.sqrt (R q) := by
      have hm := mul_le_mul_of_nonneg_left wpy (show 0 ≤ A by positivity)
      nlinarith [jg]
    have dBQ : r ≤ dist p q := by
      have ioR := Real.sqrt_le_sqrt hRx
      have hmul := mul_le_mul_of_nonneg_left ioR hd.le
      have evz : 0 < Real.sqrt (R q) := Real.sqrt_pos.mpr hRq
      nlinarith [jg]
    let s : ℝ := r / ((i : ℝ) + 1)
    have hs : 0 < s := div_pos hr hi
    have hsr : s ≤ r := (div_le_self hr.le hi1)
    have wpz : (i : ℝ) + 1 < s := by
      apply (lt_div_iff₀ hi).mpr
      dsimp [A] at etV
      nlinarith
    have piH : (i : ℝ) ≤ s * Real.sqrt (R q) := by
      have h := (div_le_div_of_nonneg_right ioQ hi.le)
      have wpA : A / ((i : ℝ) + 1) = (i : ℝ) + 1 := by
        dsimp [A]
        field_simp
      rw [wpA] at h
      calc
        (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
        _ ≤ r * Real.sqrt (R q) / ((i : ℝ) + 1) := h
        _ = s * Real.sqrt (R q) := by dsimp [s]; ring
    have ioS : 0 < dist p q := by linarith
    refine ⟨q, s, hRq, hs, ?_, by linarith, by linarith, piH, ?_, ?_⟩
    · intro y hy
      exact adh y (Metric.ball_subset_ball hsr hy)
    · exact piH.trans (mul_le_mul_of_nonneg_right (hsr.trans dBQ)
        (Real.sqrt_nonneg _))
    · apply (div_le_iff₀ ioS).mpr
      calc
        s ≤ dist p q / ((i : ℝ) + 1) := div_le_div_of_nonneg_right dBQ hi.le
        _ = (1 / ((i : ℝ) + 1)) * dist p q := by ring
  choose q r hpos hr adh hdist etV jg ioT hratio using hchoose
  refine ⟨q, r, fun i => ⟨hpos i, hr i, adh i⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono hdist tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono etV tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono jg tendsto_natCast_atTop_atTop
  · exact tendsto_atTop_mono ioT tendsto_natCast_atTop_atTop
  · apply squeeze_zero (fun i => div_nonneg (hr i).le dist_nonneg) hratio
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i => show (i : ℝ) ≤ (i : ℝ) + 1 by linarith) tendsto_natCast_atTop_atTop)
  · refine ⟨B, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hB (mem_range_self (q i))
end Poincare.air
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M] [T3Space M] [PreconnectedSpace M]
theorem lHx
    (g : RiemannianMetric n M) (R : M → ℝ) (hR : ∀ y, 0 ≤ R y)
    (hbounded : BddAbove (range R)) (p : M)
    (aFo : ¬ BddAbove (range (fun x => (g.edist p x).toReal ^ 2 * R x))) :
    ∃ q : ℕ → M, ∃ r : ℕ → ℝ,
      (∀ i, 0 < R (q i) ∧ 0 < r i ∧
        ∀ y ∈ g.ball (q i) (r i), R y ≤ 4 * R (q i)) ∧
      Tendsto (fun i => (g.edist p (q i)).toReal) atTop atTop ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun i => r i * Real.sqrt (R (q i))) atTop atTop ∧
      Tendsto (fun i => (g.edist p (q i)).toReal * Real.sqrt (R (q i))) atTop atTop ∧
      Tendsto (fun i => r i / (g.edist p (q i)).toReal) atTop (𝓝 0) ∧
      BddAbove (range (fun i => R (q i))) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Jg M := EMetricSpace.toMetricSpace (g.edist_ne_top)
  have hdist (a b : M) : dist a b = (g.edist a b).toReal := rfl
  have hball (z : M) (s : ℝ) : Metric.ball z s = g.ball z s := by
    ext y
    change dist y z < s ↔ g.edist z y < ENNReal.ofReal s
    rw [dist_comm]
    exact edist_lt_ofReal.symm
  simpa only [hball, hdist] using
    Poincare.air.lHx
      R hR hbounded p aFo
end PoincareMT.RiemannianMetric
end
section
open Set Filter Metric
open scoped Topology ContDiff
namespace Poincare.air
variable {X Y : Type*} [Qc X] [Qh ℝ X]
  [FiniteDimensional ℝ X] [Qc Y] [Qh ℝ Y]
  [FiniteDimensional ℝ Y]
omit [FiniteDimensional ℝ Y] in
private theorem piY
    {Ω : Set X} (hclosed : IsClosed Ω) (hconvex : Convex ℝ Ω)
    (hunique : Ji ℝ Ω) (f : ℕ → X → Y)
    (hf : ∀ j, Qf ℝ ∞ (f j) Ω)
    (hbound : ∀ K : Set X, Qr K → K ⊆ Ω → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ‖iteratedFDerivWithin ℝ m (f j) Ω x‖ ≤ B)
    (m : ℕ) :
    Equicontinuous (fun j (x : Ω) => iteratedFDerivWithin ℝ m (f j) Ω x) := by
  intro x
  let K := Ω ∩ closedBall (x : X) 1
  obtain ⟨B, hB, a34⟩ := hbound K
    ((isCompact_closedBall (x : X) 1).inter_left hclosed) inter_subset_left (m + 1)
  have zO (j : ℕ) (y : Ω) (hy : dist y x < 1) :
      ‖iteratedFDerivWithin ℝ m (f j) Ω (x : X) -
        iteratedFDerivWithin ℝ m (f j) Ω (y : X)‖ ≤ B * ‖(x : X) - y‖ := by
    apply (hconvex.inter (convex_closedBall (x : X) 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => ((hf j).differentiableOn_iteratedFDerivWithin
        (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl m)
        hunique z hz.1).hasFDerivWithinAt.mono inter_subset_left)
      (fun z hz => ?_) ⟨y.property, hy.le⟩ ⟨x.property, mem_closedBall_self zero_le_one⟩
    rw [norm_fderivWithin_iteratedFDerivWithin]
    exact a34 j z hz
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (B + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), ?_⟩
  intro y hy j
  have hy1 : dist y x < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyε : dist y x < ε / (B + 1) := lt_of_lt_of_le hy (min_le_right _ _)
  calc
    dist (iteratedFDerivWithin ℝ m (f j) Ω (x : X))
        (iteratedFDerivWithin ℝ m (f j) Ω (y : X)) ≤ B * dist y x := by
      simpa only [dist_eq_norm, Subtype.dist_eq, norm_sub_rev] using zO j y hy1
    _ ≤ (B + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < ε := by simpa only [mul_comm] using (lt_div_iff₀ (by linarith : 0 < B + 1)).mp hyε
private theorem wqs
    {Ω : Set X} (hclosed : IsClosed Ω) (hconvex : Convex ℝ Ω)
    (hunique : Ji ℝ Ω) (f : ℕ → X → Y)
    (hf : ∀ j, Qf ℝ ∞ (f j) Ω)
    (hbound : ∀ K : Set X, Qr K → K ⊆ Ω → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ‖iteratedFDerivWithin ℝ m (f j) Ω x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ g : (m : ℕ) → X → X [×m]→L[ℝ] Y,
        ∀ m, TendstoLocallyUniformlyOn
          (fun j => iteratedFDerivWithin ℝ m (f (σ j)) Ω) (g m) atTop Ω := by
  classical
  let J := fun m : ℕ => X [×m]→L[ℝ] Y
  let : Jf Ω := hclosed.locallyCompactSpace
  let : SigmaCompactSpace Ω := hclosed.sigmaCompactSpace
  have : ∀ m, FiniteDimensional ℝ (J m) := by
    intro m
    induction m with
    | zero => exact (continuousMultilinearCurryFin0 ℝ X Y).symm.toLinearEquiv.finiteDimensional
    | succ m ih => exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => X) Y).symm.toLinearEquiv.finiteDimensional
  let u : ∀ m, ℕ → C(Ω, J m) := fun m j =>
    ⟨fun x => iteratedFDerivWithin ℝ m (f j) Ω x,
      (piY hclosed hconvex hunique f hf hbound m).continuous j⟩
  have hc (m : ℕ) : Qr (closure (range (u m))) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun v : C(Ω, J m) => (v : Ω → J m))
      (𝔖 := {K | Qr K}) (fun _ h => h)
      (show Topology.IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
        C(Ω, J m) → UniformOnFun Ω (J m) {K | Qr K}) from
        ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, by
          rw [ContinuousMap.range_toUniformOnFunIsCompact]
          exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith⟩)
    · intro K hK
      have heq : Equicontinuous (fun v : range (u m) => (v.val : Ω → J m)) := by
        intro x V hV
        filter_upwards [piY hclosed hconvex hunique f hf hbound m x V hV]
          with y hy v
        obtain ⟨j, hj⟩ := v.property
        simpa only [← hj, u, ContinuousMap.coe_mk] using hy j
      exact heq.equicontinuousOn K
    · intro K hK x hx
      obtain ⟨B, hB, lHH⟩ := hbound {x.val} isCompact_singleton
        (singleton_subset_iff.mpr x.property) m
      refine ⟨closedBall (0 : J m) B, isCompact_closedBall _ _, ?_⟩
      rintro v ⟨j, rfl⟩
      simpa only [mem_closedBall, dist_zero_right, u, ContinuousMap.coe_mk] using
        lHH j x (mem_singleton _)
  have : ∀ m, FirstCountableTopology C(Ω, J m) := fun m => by
    have : Filter.IsCountablyGenerated (uniformity C(Ω, J m)) := inferInstance
    exact UniformSpace.firstCountableTopology C(Ω, J m)
  obtain ⟨a, ha, σ, hσ, hlim⟩ :=
    Poincare.lHI u
      (fun m => closure (range (u m))) hc
      (fun m => Eventually.of_forall fun j => subset_closure (mem_range_self j))
  let g : ∀ m, X → J m := fun m x => if hx : x ∈ Ω then a m ⟨x, hx⟩ else 0
  refine ⟨σ, hσ, g, fun m => ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have hg : g m ∘ Subtype.val = (a m : Ω → J m) := by
    funext x
    simp only [g, Function.comp_apply, dif_pos x.property]
  rw [hg]
  simpa only [u, Function.comp_apply, ContinuousMap.coe_mk] using
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (hlim m))
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem wqt
    {Ω : Set X} (hclosed : IsClosed Ω) (hconvex : Convex ℝ Ω)
    (hne : (interior Ω).Nonempty) (f : ℕ → X → Y)
    (hf : ∀ j, Qf ℝ ∞ (f j) Ω)
    (g : (m : ℕ) → X → X [×m]→L[ℝ] Y)
    (hg : ∀ m, TendstoLocallyUniformlyOn
      (fun j => iteratedFDerivWithin ℝ m (f j) Ω) (g m) atTop Ω) :
    ∃ F : X → Y, Qf ℝ ∞ F Ω ∧
      ∀ m, EqOn (iteratedFDerivWithin ℝ m F Ω) (g m) Ω := by
  have hunique := uniqueDiffOn_convex hconvex hne
  have hm (m : ℕ) : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)
  have hc (m : ℕ) : Qg (g m) Ω :=
    (hg m).continuousOn (Eventually.of_forall
      (fun j => (hf j).continuousOn_iteratedFDerivWithin (hm m) hunique)).frequently
  have hinterior (m : ℕ) (x : X) (hx : x ∈ interior Ω) :
      Jc (g m)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => X) Y
          (g (m + 1) x)) x := by
    apply Poincare.Analysis.Calculus.piZ
      (f := fun j => iteratedFDerivWithin ℝ m (f j) Ω)
      (g := g m) (g' := fun y => continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => X) Y (g (m + 1) y)) isOpen_interior
      ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => X) Y).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
          ((hg (m + 1)).mono interior_subset))
    · intro j y hy
      have hd := ((hf j).differentiableOn_iteratedFDerivWithin
        (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl m)
        hunique y (interior_subset hy)).hasFDerivWithinAt.hasFDerivAt
          (mem_interior_iff_mem_nhds.mp hy)
      simpa only [fderivWithin_iteratedFDerivWithin, Function.comp_apply] using hd
    · exact fun y hy => (hg m).tendsto_at (interior_subset hy)
    · exact hx
  have hclosure : closure (interior Ω) = Ω :=
    (hconvex.closure_interior_eq_closure_of_nonempty_interior hne).trans hclosed.closure_eq
  have hderiv (m : ℕ) (x : X) (hx : x ∈ Ω) :
      HasFDerivWithinAt (g m)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => X) Y
          (g (m + 1) x)) Ω x := by
    rw [← hclosure]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hinterior m y hy).differentiableAt.differentiableWithinAt)
      hconvex.interior isOpen_interior
      (fun y hy => (hc m y (hclosure ▸ hy)).mono interior_subset)
    have hl := ((continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => X) Y).continuous.continuousAt.comp_continuousWithinAt
        (hc (m + 1) x hx)).mono interior_subset
    exact hl.congr' (eventually_of_mem self_mem_nhdsWithin
      (fun y hy => (hinterior m y hy).fderiv.symm))
  let F : X → Y := fun x => continuousMultilinearCurryFin0 ℝ X Y (g 0 x)
  have heq (m : ℕ) : EqOn (iteratedFDerivWithin ℝ m F Ω) (g m) Ω := by
    induction m with
    | zero =>
      intro x hx
      simp [iteratedFDerivWithin_zero_eq_comp, F]
    | succ m ih =>
      intro x hx
      simp only [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply]
      rw [((hderiv m x hx).congr ih (ih hx)).fderivWithin (hunique x hx)]
      exact LinearIsometryEquiv.symm_apply_apply _ _
  have hdiff (m : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ m F Ω) Ω := by
    intro x hx
    exact ((hderiv m x hx).congr (heq m) (heq m hx)).differentiableWithinAt
  exact ⟨F, contDiffOn_of_continuousOn_differentiableOn
    (fun m _ => (hdiff m).continuousOn) (fun m _ => hdiff m), heq⟩
theorem lHJ
    {Ω : Set X} (hclosed : IsClosed Ω) (hconvex : Convex ℝ Ω)
    (hne : (interior Ω).Nonempty) (f : ℕ → X → Y)
    (hf : ∀ j, Qf ℝ ∞ (f j) Ω)
    (hbound : ∀ K : Set X, Qr K → K ⊆ Ω → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j x, x ∈ K → ‖iteratedFDerivWithin ℝ m (f j) Ω x‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ F : X → Y, Qf ℝ ∞ F Ω ∧
      ∀ m K, Qr K → K ⊆ Ω → Jj
        (fun j => iteratedFDerivWithin ℝ m (f (σ j)) Ω)
        (iteratedFDerivWithin ℝ m F Ω) atTop K := by
  obtain ⟨σ, hσ, g, hg⟩ := wqs hclosed hconvex
    (uniqueDiffOn_convex hconvex hne) f hf hbound
  obtain ⟨F, hF, heq⟩ := wqt hclosed hconvex hne
    (fun j => f (σ j)) (fun j => hf (σ j)) g hg
  refine ⟨σ, hσ, F, hF, fun m K hK hKΩ => ?_⟩
  have hconv := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((hg m).mono hKΩ)
  exact hconv.congr_right (fun x hx => (heq m (hKΩ hx)).symm)
end Poincare.air
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
open Splitting (bMq)
variable {X : Type*} [Jg X] {p : X}
def ai6 (γ : awm p) (t : ℝ) : X := γ.1 t.toNNReal
theorem b6D (γ : awm p) : ai6 γ 0 = p := by
  simpa only [ai6, Real.toNNReal_zero] using γ.2.1
theorem cm4 (γ : awm p)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (ai6 γ s) (ai6 γ t) = |s - t| := by
  rw [ai6, ai6, γ.2.2.dist_eq]
  change |(s.toNNReal : ℝ) - (t.toNNReal : ℝ)| = _
  rw [Real.coe_toNNReal s hs, Real.coe_toNNReal t ht]
def ap7 (p : X) : Prop :=
  ∀ γ η : awm p, ∀ a b : ℝ, 0 < a → 0 < b →
    ∀ s ∈ Icc (0 : ℝ) a, ∀ t ∈ Icc (0 : ℝ) b,
      s ^ 2 + t ^ 2 - 2 * s * t *
        bMq (ai6 γ) (ai6 η) a b ≤
          dist (ai6 γ s) (ai6 η t) ^ 2
def bMr (γ η : awm p) : ℝ :=
  limUnder atTop (fun L : ℝ => dist (ai6 γ L) (ai6 η L) / L)
theorem evG (mK : ap7 p)
    (γ η : awm p) :
    Tendsto (fun L : ℝ => dist (ai6 γ L) (ai6 η L) / L)
      atTop (𝓝 (bMr γ η)) := by
  obtain ⟨q, _, hq⟩ := lHV
    (ai6 γ) (ai6 η)
    ((b6D γ).trans (b6D η).symm)
    (fun s hs t ht => cm4 γ hs ht)
    (fun s hs t ht => cm4 η hs ht) (mK γ η)
  have h := (hq 1 1 zero_lt_one zero_lt_one).2
  simp only [one_mul] at h
  exact tendsto_nhds_limUnder ⟨_, h⟩
theorem wtd (mK : ap7 p)
    (γ : awm p) : bMr γ γ = 0 := by
  apply tendsto_nhds_unique (evG mK γ γ)
  simpa only [dist_self, zero_div] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
theorem wte (γ η : awm p) :
    bMr γ η = bMr η γ := by
  unfold bMr
  congr 1
  funext L
  rw [dist_comm]
theorem wtf (mK : ap7 p)
    (γ η ζ : awm p) :
    bMr γ ζ ≤ bMr γ η + bMr η ζ := by
  apply le_of_tendsto_of_tendsto
    (evG mK γ ζ)
    ((evG mK γ η).add
      (evG mK η ζ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hL.le
theorem wtg (mK : ap7 p)
    (γ η : awm p) :
    bMr γ η ≤ dist (γ.1 1) (η.1 1) := by
  apply le_of_tendsto (evG mK γ η)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have alq : 0 < L := zero_lt_one.trans_le hL
  have h := mK γ η L L alq alq 1 ⟨zero_le_one, hL⟩ 1 ⟨zero_le_one, hL⟩
  have heq : (1 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * 1 *
      bMq (ai6 γ) (ai6 η) L L =
      (dist (ai6 γ L) (ai6 η L) / L) ^ 2 := by
    unfold bMq
    field_simp
    ring
  rw [heq] at h
  simp only [ai6, Real.toNNReal_one] at h
  have hnonneg := div_nonneg (dist_nonneg (x := ai6 γ L)
    (y := ai6 η L)) alq.le
  dsimp only [ai6] at hnonneg ⊢
  nlinarith [dist_nonneg (x := γ.1 1) (y := η.1 1)]
@[instance_reducible] def ipi (mK : ap7 p) :
    Je (awm p) where
  dist := bMr
  dist_self := wtd mK
  dist_comm := wte
  dist_triangle := wtf mK
end Poincare.air.alU
end
end
section
open Set Filter
open scoped Topology
namespace Poincare.air.alU
open Splitting (bMq)
private theorem pjb
    {X : Type*} [Jg X] (ray : ℝ → X)
    (acX : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (ray s) (ray t) = |s - t|)
    (scale a : ℕ → ℝ) (jg : ∀ i, 0 < scale i) (ha : ∀ i, 0 ≤ a i)
    (x : ℕ → X) {r : ℝ} (hr : 0 < r)
    (hrad : Tendsto (fun i => scale i * a i) atTop (𝓝 r))
    (zL : Tendsto (fun i => scale i * dist (x i) (ray (a i))) atTop (𝓝 0)) :
    Tendsto (fun i => scale i * dist (x i) (ray (r / scale i))) atTop (𝓝 0) := by
  have wra : Tendsto (fun i => |scale i * a i - r|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hrad.sub_const r).abs
  apply squeeze_zero (fun i => mul_nonneg (jg i).le dist_nonneg) _
    (by simpa only [zero_add] using zL.add wra)
  intro i
  have adp := mul_le_mul_of_nonneg_left
    (dist_triangle (x i) (ray (a i)) (ray (r / scale i))) (jg i).le
  have ads : scale i * dist (ray (a i)) (ray (r / scale i)) = |scale i * a i - r| := by
    rw [acX (a i) (ha i) (r / scale i) (div_nonneg hr.le (jg i).le)]
    calc
      scale i * |a i - r / scale i| = |scale i * (a i - r / scale i)| := by
        rw [abs_mul, abs_of_pos (jg i)]
      _ = |scale i * a i - r| := by congr 1; field_simp [(jg i).ne']
  rw [mul_add, ads] at adp
  exact adp
private theorem pjc
    {X : Type*} [Jg X] (α β : ℝ → X)
    (hα : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (α s) (α t) = |s - t|)
    (hβ : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (β s) (β t) = |s - t|)
    (scale a b : ℕ → ℝ) (jg : ∀ i, 0 < scale i)
    (eSN : Tendsto scale atTop (𝓝 0)) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (x y : ℕ → X) {r s D : ℝ} (hr : 0 < r) (hs : 0 < s)
    (har : Tendsto (fun i => scale i * a i) atTop (𝓝 r))
    (hbs : Tendsto (fun i => scale i * b i) atTop (𝓝 s))
    (hx : Tendsto (fun i => scale i * dist (x i) (α (a i))) atTop (𝓝 0))
    (hy : Tendsto (fun i => scale i * dist (y i) (β (b i))) atTop (𝓝 0))
    (abE : Tendsto (fun L : ℝ => dist (α (r * L)) (β (s * L)) / L)
      atTop (𝓝 D)) :
    Tendsto (fun i => scale i * dist (x i) (y i)) atTop (𝓝 D) := by
  have hinv : Tendsto (fun i => (scale i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨eSN, Eventually.of_forall jg⟩)
  have nT : Tendsto (fun i => scale i * dist (α (r / scale i)) (β (s / scale i)))
      atTop (𝓝 D) := by
    convert! abE.comp hinv using 1
    funext i
    simp only [Function.comp_apply, div_eq_mul_inv, inv_inv]
    ring
  have hx' := pjb α hα scale a jg ha x hr har hx
  have hy' := pjb β hβ scale b jg hb y hs hbs hy
  apply nT.congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) _
    (by simpa only [zero_add] using hx'.add hy')
  intro i
  have hd := mul_le_mul_of_nonneg_left
    (dist_dist_dist_le (α (r / scale i)) (β (s / scale i)) (x i) (y i)) (jg i).le
  calc
    dist (scale i * dist (α (r / scale i)) (β (s / scale i)))
        (scale i * dist (x i) (y i)) =
        scale i * dist (dist (α (r / scale i)) (β (s / scale i))) (dist (x i) (y i)) := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (jg i), Real.dist_eq]
    _ ≤ scale i * (dist (α (r / scale i)) (x i) + dist (β (s / scale i)) (y i)) := hd
    _ = scale i * dist (x i) (α (r / scale i)) +
        scale i * dist (y i) (β (s / scale i)) := by
      rw [mul_add, dist_comm (α (r / scale i)) (x i), dist_comm (β (s / scale i)) (y i)]
theorem wrb
    {X : Type*} [Jg X] (α β : ℝ → X) (hzero : α 0 = β 0)
    (hα : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (α s) (α t) = |s - t|)
    (hβ : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (β s) (β t) = |s - t|)
    (mK : ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ u ∈ Icc (0 : ℝ) a, ∀ v ∈ Icc (0 : ℝ) b,
        u ^ 2 + v ^ 2 - 2 * u * v * bMq α β a b ≤
          dist (α u) (β v) ^ 2)
    (scale a b : ℕ → ℝ) (jg : ∀ i, 0 < scale i)
    (eSN : Tendsto scale atTop (𝓝 0)) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (x z : ℕ → X) {r s D : ℝ} (hr : 0 < r) (hs : 0 < s)
    (har : Tendsto (fun i => scale i * a i) atTop (𝓝 r))
    (hbs : Tendsto (fun i => scale i * b i) atTop (𝓝 s))
    (hx : Tendsto (fun i => scale i * dist (x i) (α (a i))) atTop (𝓝 0))
    (hz : Tendsto (fun i => scale i * dist (z i) (β (b i))) atTop (𝓝 0))
    (hxz : Tendsto (fun i => scale i * dist (x i) (z i)) atTop (𝓝 D)) :
    ∀ c : ℝ, 0 < c →
      Tendsto (fun i => (scale i * dist (x i) (β (c * b i))) ^ 2)
        atTop (𝓝 (c ^ 2 * s ^ 2 + r ^ 2 - c * (s ^ 2 + r ^ 2 - D ^ 2))) := by
  obtain ⟨q, hq, eaA⟩ := lHV
    α β hzero hα hβ mK
  have hbase := pjc α β hα hβ
    scale a b jg eSN ha hb x z hr hs har hbs hx hz (eaA r s hr hs).2
  have bHB : 0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * q := by
    have hh := mul_le_mul_of_nonneg_left hq.2 (by positivity : 0 ≤ 2 * r * s)
    nlinarith [sq_nonneg (r - s)]
  have hD : D ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * q := by
    rw [tendsto_nhds_unique hxz hbase, Real.sq_sqrt bHB]
  intro c hc
  have hb' : Tendsto (fun i => scale i * (c * b i)) atTop (𝓝 (c * s)) := by
    convert! hbs.const_mul c using 1
    funext i
    ring
  have hz' : Tendsto (fun i => scale i * dist (β (c * b i)) (β (c * b i))) atTop (𝓝 0) := by
    simp only [dist_self, mul_zero]
    exact tendsto_const_nhds
  have hnew := pjc α β hα hβ
    scale a (fun i => c * b i) jg eSN ha (fun i => mul_nonneg hc.le (hb i))
    x (fun i => β (c * b i)) hr (mul_pos hc hs) har hb' hx hz'
    (eaA r (c * s) hr (mul_pos hc hs)).2
  have hnonneg : 0 ≤ r ^ 2 + (c * s) ^ 2 - 2 * r * (c * s) * q := by
    have hh := mul_le_mul_of_nonneg_left hq.2 (by positivity : 0 ≤ 2 * r * (c * s))
    nlinarith [sq_nonneg (r - c * s)]
  have heq : (Real.sqrt (r ^ 2 + (c * s) ^ 2 - 2 * r * (c * s) * q)) ^ 2 =
      c ^ 2 * s ^ 2 + r ^ 2 - c * (s ^ 2 + r ^ 2 - D ^ 2) := by
    rw [Real.sq_sqrt hnonneg, hD]
    ring
  simpa only [heq] using hnew.pow 2
end Poincare.air.alU
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem cbs (D : aO g)
    (X Y Z : (x : M) → Qd (𝓡 n) x) {x : M}
    (hY : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) =
      g.inner x (D.connection Y x (X x)) (Z x) +
        g.inner x (Y x) (D.connection Z x (X x)) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact D.a7t.mvfderiv_inner_eq X hY hZ
theorem eRv (D : aO g)
    (X Y Z : (x : M) → Qd (𝓡 n) x) {x : M}
    (hX : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
    (hZ : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
    2 * g.inner x (D.connection Y x (X x)) (Z x) =
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) +
      g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
      g.inner x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
      g.inner x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x) := by
  rw [D.cbs X Y Z hY hZ, D.cbs Y Z X hZ hX,
    D.cbs Z X Y hX hY]
  rw [← (D.connection.torsion_eq_zero_iff.mp D.aTg) hX hY,
    ← (D.connection.torsion_eq_zero_iff.mp D.aTg) hX hZ,
    ← (D.connection.torsion_eq_zero_iff.mp D.aTg) hY hZ]
  simp only [map_sub, sub_apply]
  rw [g.symm x (D.connection Z x (Y x)) (X x),
    g.symm x (Z x) (D.connection X x (Y x)),
    g.symm x (D.connection X x (Z x)) (Y x)]
  ring
theorem jHR (D D' : aO g)
    (Y : (x : M) → Qd (𝓡 n) x) {x : M}
    (hY : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x) :
    D.connection Y x = D'.connection Y x := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  ext u
  apply ext_inner_right ℝ
  intro v
  change g.inner x (D.connection Y x u) v = g.inner x (D'.connection Y x u) v
  have hD := D.eRv (FiberBundle.extend (Qa ℝ (Fin n)) u) Y
    (FiberBundle.extend (Qa ℝ (Fin n)) v)
    (FiberBundle.mdifferentiableAt_extend ..) hY (FiberBundle.mdifferentiableAt_extend ..)
  have hD' := D'.eRv (FiberBundle.extend (Qa ℝ (Fin n)) u) Y
    (FiberBundle.extend (Qa ℝ (Fin n)) v)
    (FiberBundle.mdifferentiableAt_extend ..) hY (FiberBundle.mdifferentiableAt_extend ..)
  simp only [FiberBundle.extend_apply_self] at hD hD'
  linarith only [hD, hD']
end PoincareMT.aO
end
section
open scoped Bundle Topology
open Bundle Set
universe u v w
namespace PoincareMT.bY.Local
theorem vNs
    {B : Type u} [Qb B]
    {F : Type v} [Qc F] [Qh ℝ F]
    {E : B → Type w} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [Qb (TotalSpace F E)] [∀ x, Qb (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (a b : B) {K : Set B} (hK : Qr K)
    (hKa : K ⊆ (trivializationAt F E a).baseSet)
    (hKb : K ⊆ (trivializationAt F E b).baseSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : E x,
      ‖((trivializationAt F E a) (TotalSpace.mk' F x v)).2‖ ^ 2 ≤
        C * ‖((trivializationAt F E b) (TotalSpace.mk' F x v)).2‖ ^ 2 := by
  let ea := trivializationAt F E a
  let eb := trivializationAt F E b
  let P : B → F →L[ℝ] F := fun x => eb.coordChangeL ℝ ea x
  have hP : Qg P K :=
    (continuousOn_coordChange ℝ eb ea).mono (fun x hx => ⟨hKb hx, hKa hx⟩)
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hP
  refine ⟨(max D 0) ^ 2, sq_nonneg _, ?_⟩
  intro x hx v
  have heq : P x (eb (TotalSpace.mk' F x v)).2 = (ea (TotalSpace.mk' F x v)).2 := by
    change eb.coordChangeL ℝ ea x (eb (TotalSpace.mk' F x v)).2 =
      (ea (TotalSpace.mk' F x v)).2
    rw [Trivialization.coordChangeL_apply eb ea ⟨hKb hx, hKa hx⟩,
      eb.symm_apply_apply_mk (hKb hx) v]
  have hnorm : ‖(ea (TotalSpace.mk' F x v)).2‖ ≤
      max D 0 * ‖(eb (TotalSpace.mk' F x v)).2‖ := by
    rw [← heq]
    exact ((P x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hD x hx).trans (le_max_left _ _)) (norm_nonneg _))
  calc
    ‖(ea (TotalSpace.mk' F x v)).2‖ ^ 2 ≤
        (max D 0 * ‖(eb (TotalSpace.mk' F x v)).2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (max D 0) ^ 2 * ‖(eb (TotalSpace.mk' F x v)).2‖ ^ 2 := mul_pow _ _ _
end PoincareMT.bY.Local
end
section
open scoped ContDiff Topology
open MeasureTheory Set
namespace PoincareMT.bY.Local
theorem jGN
    {n : ℕ} {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hT : Qf ℝ 1 T U) (hTi : InjOn T U)
    {K : Set (Qa ℝ (Fin n))}
    (hK : Qr K) (hKU : K ⊆ U) :
    letI : Qs (Qa ℝ (Fin n)) := borel _
    letI : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Qa ℝ (Fin n) → ℝ,
      Qg g (T '' K) → (∀ y ∈ T '' K, 0 ≤ g y) →
      (∫ y in T '' K, g y) ≤ C * (∫ x in K, g (T x)) := by
  let : Qs (Qa ℝ (Fin n)) := borel _
  let : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
  have hdet : Qg (fun x => |(fderiv ℝ T x).det|) U :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hT.continuousOn_fderiv_of_isOpen hU le_rfl)).abs
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hdet.mono hKU)
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro g hg hg0
  have hTK : Qg T K := hT.continuousOn.mono hKU
  have hcomp : Qg (fun x => g (T x)) K :=
    hg.comp hTK (fun x hx => mem_image_of_mem T hx)
  have aqO : IntegrableOn (fun x => |(fderiv ℝ T x).det| * g (T x)) K :=
    ContinuousOn.integrableOn_compact hK ((hdet.mono hKU).mul hcomp)
  have j4 : IntegrableOn (fun x => max B 0 * g (T x)) K :=
    ContinuousOn.integrableOn_compact hK (continuousOn_const.mul hcomp)
  have hdiff : ∀ x ∈ K, HasFDerivWithinAt T (fderiv ℝ T x) K x := by
    intro x hx
    exact ((hT.differentiableOn (by decide)).differentiableAt
      (hU.mem_nhds (hKU hx))).hasFDerivAt.hasFDerivWithinAt
  have heq := integral_image_eq_integral_abs_det_fderiv_smul volume
    hK.isClosed.measurableSet hdiff (hTi.mono hKU) g
  simp only [smul_eq_mul] at heq
  change (∫ y in T '' K, g y) ≤ max B 0 * (∫ x in K, g (T x))
  rw [heq, ← integral_const_mul]
  apply setIntegral_mono_on aqO j4 hK.isClosed.measurableSet
  intro x hx
  have hbound : |(fderiv ℝ T x).det| ≤ max B 0 := by
    simpa only [Real.norm_eq_abs, abs_abs] using (hB x hx).trans (le_max_left B 0)
  exact mul_le_mul_of_nonneg_right hbound (hg0 _ (mem_image_of_mem T hx))
end PoincareMT.bY.Local
end
section
open Set
namespace PoincareMT.bY.Local
theorem o3l
    {a b C : ℝ} {E : ℝ → ℝ}
    (hE : Qg E (Icc a b))
    (hEd : ∀ t ∈ Ioo a b, Qw ℝ E t)
    (hE0 : E a = 0)
    (hEn : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hE' : ∀ t ∈ Ioo a b, deriv E t ≤ C * E t) :
    EqOn E (fun _ => 0) (Icc a b) := by
  let H : ℝ → ℝ := fun t => Real.exp (-C * (t - a)) * E t
  have hH : Qg H (Icc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul hE
  have hHd (t : ℝ) (ht : t ∈ Ioo a b) :
      Qn H (Real.exp (-C * (t - a)) * (deriv E t - C * E t)) t := by
    convert! (((hasDerivAt_id t).sub_const a).const_mul (-C)).exp.mul
      (hEd t ht).hasDerivAt using 1
    simp only [id_eq]
    ring
  have hanti : AntitoneOn H (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hH
    · intro t ht
      rw [interior_Icc] at ht
      exact (hHd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hHd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hE' t ht))
  intro t ht
  have hle := hanti (show a ∈ Icc a b from ⟨le_rfl, ht.1.trans ht.2⟩) ht ht.1
  have hHa : H a = 0 := by simp only [H, hE0, mul_zero]
  rw [hHa] at hle
  have hzero : Real.exp (-C * (t - a)) * E t = 0 :=
    le_antisymm hle (mul_nonneg (Real.exp_pos _).le (hEn t ht))
  exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt (Real.exp_pos _))
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Set
universe u v w
namespace PoincareMT.bY.Local
theorem bvS
    {n d : ℕ} {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
    {F : Type v} [Qc F] [Qh ℝ F]
    {E : M → Type w} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [Qb (TotalSpace F E)] [∀ x, Qb (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E (𝓡 n)]
    (q : F ≃L[ℝ] Qa ℝ (Fin d))
    {J : Set ℝ} (v : (t : ℝ) → (x : M) → E x)
    (hv : Qi (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun p : ℝ × M => TotalSpace.mk' F p.2 (v p.1 p.2)) (J ×ˢ Set.univ))
    (a : M)
    (hbase : (chartAt (Qa ℝ (Fin n)) a).source ⊆
      (trivializationAt F E a).baseSet) :
    Qf ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) =>
        q ((trivializationAt F E a) (TotalSpace.mk' F
          ((chartAt (Qa ℝ (Fin n)) a).symm p.2)
          (v p.1 ((chartAt (Qa ℝ (Fin n)) a).symm p.2)))).2)
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) a).target) := by
  let c := chartAt (Qa ℝ (Fin n)) a
  let e := trivializationAt F E a
  have hmaps :
      MapsTo (fun p : ℝ × M => TotalSpace.mk' F p.2 (v p.1 p.2))
        (J ×ˢ c.source) e.source := by
    intro p hp
    rw [e.mem_source]
    exact hbase (show p.2 ∈ c.source from hp.2)
  have aae := (e.contMDiffOn_iff hmaps).mp
    (hv.mono (Set.prod_mono subset_rfl (subset_univ _)))
  let G : ℝ × Qa ℝ (Fin n) → ℝ × M :=
    fun p => (p.1, c.symm p.2)
  have hG : Qi (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ G
      (J ×ˢ c.target) := by
    apply contMDiffOn_fst.prodMk
    exact (contMDiffOn_chart_symm (H := Qa ℝ (Fin n))
      (x := a)).comp contMDiffOn_snd (fun p hp => hp.2)
  have eMV : MapsTo G (J ×ˢ c.target) (J ×ˢ c.source) := by
    intro p hp
    exact ⟨hp.1, c.map_target hp.2⟩
  have hcomp := aae.2.comp hG eMV
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
  have hcomp' : Qf ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) =>
        (e (TotalSpace.mk' F (c.symm p.2)
          (v p.1 (c.symm p.2)))).2)
      (J ×ˢ c.target) := hcomp.contDiffOn
  exact q.contDiff.comp_contDiffOn hcomp'
end PoincareMT.bY.Local
end
section
open scoped ContDiff Topology
open MeasureTheory Set
namespace PoincareMT.bY.Local
theorem lyy
    {n : ℕ} {J : Set ℝ} (hJ : Qr J)
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V)
    {F : ℝ × Qa ℝ (Fin n) → ℝ}
    (hF : Qg F (J ×ˢ V))
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qq φ) (hφc : Qm φ)
    (hφV : tsupport φ ⊆ V) :
    letI : Qs (Qa ℝ (Fin n)) := borel _
    letI : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
    Qg (fun t : ℝ => ∫ x, (φ x * F (t, x)) ^ 2) J := by
  let : Qs (Qa ℝ (Fin n)) := borel _
  let : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
  let H : ℝ → Qa ℝ (Fin n) → ℝ := fun t x => (φ x * F (t, x)) ^ 2
  have hHV : Qg (fun p : ℝ × Qa ℝ (Fin n) => H p.1 p.2)
      (J ×ˢ V) := ((hφ.comp continuous_snd).continuousOn.mul hF).pow 2
  have hH : Qg (fun p : ℝ × Qa ℝ (Fin n) => H p.1 p.2)
      (J ×ˢ Set.univ) := by
    intro p hp
    by_cases hx : p.2 ∈ tsupport φ
    · apply (hHV p ⟨hp.1, hφV hx⟩).mono_of_mem_nhdsWithin
      have hv : {q : ℝ × Qa ℝ (Fin n) | q.2 ∈ V} ∈ 𝓝 p :=
        continuous_snd.continuousAt (hV.mem_nhds (hφV hx))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hv] with q hq hqV
      exact ⟨hq.1, hqV⟩
    · have heq : (fun q : ℝ × Qa ℝ (Fin n) => H q.1 q.2) =ᶠ[𝓝 p]
          (fun _ => 0) := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
          continuous_snd.continuousAt] with q hq
        change φ q.2 = 0 at hq
        simp [H, hq]
      exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt
  obtain ⟨C, hC⟩ := (hJ.prod hφc).exists_bound_of_continuousOn
    (hH.mono (Set.prod_mono_right (subset_univ _)))
  have hbound : Integrable ((tsupport φ).indicator (fun _ => max C 0)) :=
    (integrableOn_const (C := max C 0) hφc.measure_ne_top).integrable_indicator
      (isClosed_tsupport φ).measurableSet
  change Qg (fun t : ℝ => ∫ x, H t x) J
  apply continuousOn_of_dominated (bound := (tsupport φ).indicator (fun _ => max C 0))
  · intro t ht
    exact (hH.comp_continuous (.prodMk_right t) (fun x => ⟨ht, mem_univ x⟩)).aestronglyMeasurable
  · intro t ht
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
      exact (hC (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
    · simp [H, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  · exact hbound
  · filter_upwards with x
    exact hH.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, mem_univ x⟩)
theorem lyA
    {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V)
    {F : ℝ × Qa ℝ (Fin n) → ℝ}
    (hF : Qf ℝ 1 F (I ×ˢ V))
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qq φ) (hφc : Qm φ)
    (hφV : tsupport φ ⊆ V) {t : ℝ} (ht : t ∈ I) :
    letI : Qs (Qa ℝ (Fin n)) := borel _
    letI : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
    Qn (fun s : ℝ => ∫ x, (φ x * F (s, x)) ^ 2)
      (∫ x, 2 * φ x ^ 2 * F (t, x) * fderiv ℝ F (t, x) (1, 0)) t := by
  let : Qs (Qa ℝ (Fin n)) := borel _
  let : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
  let H : ℝ → Qa ℝ (Fin n) → ℝ := fun s x => (φ x * F (s, x)) ^ 2
  let D : ℝ → Qa ℝ (Fin n) → ℝ :=
    fun s x => 2 * φ x ^ 2 * F (s, x) * fderiv ℝ F (s, x) (1, 0)
  have hopen : IsOpen (I ×ˢ V) := hI.prod hV
  have amm : ∀ G : ℝ × Qa ℝ (Fin n) → ℝ,
      Qg G (I ×ˢ V) → (∀ p, p.2 ∉ tsupport φ → G p = 0) →
      Qg G (I ×ˢ Set.univ) := by
    intro G hG hzero p hp
    by_cases hx : p.2 ∈ tsupport φ
    · exact (hG.continuousAt (hopen.mem_nhds ⟨hp.1, hφV hx⟩)).continuousWithinAt
    · apply ContinuousAt.continuousWithinAt
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx)] with q hq
      exact hzero q hq
  have hH : Qg (fun p : ℝ × Qa ℝ (Fin n) => H p.1 p.2)
      (I ×ˢ Set.univ) := amm _
    (((hφ.comp continuous_snd).continuousOn.mul hF.continuousOn).pow 2)
    (fun p hp => by simp [H, image_eq_zero_of_notMem_tsupport hp])
  have hD : Qg (fun p : ℝ × Qa ℝ (Fin n) => D p.1 p.2)
      (I ×ˢ Set.univ) := amm _
    (((continuousOn_const.mul ((hφ.comp continuous_snd).continuousOn.pow 2)).mul
      hF.continuousOn).mul
      ((hF.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const))
    (fun p hp => by simp [D, image_eq_zero_of_notMem_tsupport hp])
  have sO : ∀ s ∈ I, Qq (H s) := fun s hs =>
    hH.comp_continuous (.prodMk_right s) (fun x => ⟨hs, mem_univ x⟩)
  have hcompact : Qm (H t) :=
    (hφc.mul_right (f' := fun x => F (t, x))).comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hdiff : ∀ s ∈ I, ∀ x, Qn (fun r => H r x) (D s x) s := by
    intro s hs x
    by_cases hx : x ∈ V
    · have hFd : Qw ℝ F (s, x) :=
        (hF.differentiableOn (by decide)).differentiableAt (hopen.mem_nhds ⟨hs, hx⟩)
      have hsF : Qn (fun r : ℝ => F (r, x))
          (fderiv ℝ F (s, x) (1, 0)) s := by
        simpa using! (hFd.hasFDerivAt.comp s
          ((hasDerivAt_id s).hasFDerivAt.prodMk (hasDerivAt_const s x).hasFDerivAt)).hasDerivAt
      convert! (hsF.const_mul (φ x)).pow 2 using 1
      ring
    · have hxφ : x ∉ tsupport φ := fun h => hx (hφV h)
      simpa [H, D, image_eq_zero_of_notMem_tsupport hxφ] using hasDerivAt_const s (0 : ℝ)
  obtain ⟨r, hr, hri⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds ht)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t r).prod hφc).exists_bound_of_continuousOn
    (hD.mono (Set.prod_mono hri (subset_univ _)))
  have hbound : Integrable ((tsupport φ).indicator (fun _ => max C 0)) :=
    (integrableOn_const (C := max C 0) hφc.measure_ne_top).integrable_indicator
      (isClosed_tsupport φ).measurableSet
  change Qn (fun s : ℝ => ∫ x, H s x) (∫ x, D t x) t
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := H) (F' := D) (bound := (tsupport φ).indicator (fun _ => max C 0))
    (Metric.closedBall_mem_nhds t hr) ?_ ?_ ?_ ?_ hbound ?_).2
  · filter_upwards [hI.mem_nhds ht] with s hs
    exact (sO s hs).aestronglyMeasurable
  · exact (sO t ht).integrable_of_hasCompactSupport hcompact
  · exact (hD.comp_continuous (.prodMk_right t) (fun x => ⟨ht, mem_univ x⟩)).aestronglyMeasurable
  · filter_upwards with x
    intro s hs
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
      exact (hC (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
    · simp [D, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  · filter_upwards with x
    intro s hs
    exact hdiff s (hri hs) x
theorem jGP
    {n : ℕ} {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V)
    {f φ : Qa ℝ (Fin n) → ℝ}
    (hf : Qg f V) (hφ : Qq φ)
    (hφc : Qm φ) (hφV : tsupport φ ⊆ V) :
    letI : Qs (Qa ℝ (Fin n)) := borel _
    letI : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
    (∫ x, (φ x * f x) ^ 2) = 0 ↔ ∀ x, φ x * f x = 0 := by
  let : Qs (Qa ℝ (Fin n)) := borel _
  let : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
  have aqO : Qq (fun x => φ x * f x) :=
    (hφ.continuousOn.mul hf).continuous_of_tsupport_subset hV
      (tsupport_mul_subset_left.trans hφV)
  have hcont : Qq (fun x => (φ x * f x) ^ 2) := aqO.pow 2
  have hcompact : Qm (fun x => (φ x * f x) ^ 2) :=
    (hφc.mul_right (f' := f)).comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  change (∫ x, (φ x * f x) ^ 2) = 0 ↔ ∀ x, φ x * f x = 0
  constructor
  · intro hzero
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (φ x * f x))
      (hcont.integrable_of_hasCompactSupport hcompact)).mp hzero
    have heq := Measure.eq_of_ae_eq hae hcont continuous_const
    intro x
    exact sq_eq_zero_iff.mp (congrFun heq x)
  · intro hzero
    simp only [hzero, zero_pow (by decide : 2 ≠ 0), integral_zero]
end PoincareMT.bY.Local
end
section
open scoped BigOperators
universe u
namespace PoincareMT.bY.Local
theorem lyB
    {F : Type u} [Qc F] [Qh ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ q : F ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ F)),
      ∃ C : ℝ, 0 < C ∧ ∀ v : F,
        (‖v‖ ^ 2 ≤ C * ∑ i, (q v i) ^ 2) ∧
        ((∑ i, (q v i) ^ 2) ≤ C * ‖v‖ ^ 2) := by
  let q : F ≃L[ℝ] Qa ℝ (Fin (Module.finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let A : ℝ := ‖q.toContinuousLinearMap‖
  let B : ℝ := ‖q.symm.toContinuousLinearMap‖
  let C : ℝ := 1 + A ^ 2 + B ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A ^ 2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg B]
  have hBC : B ^ 2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg A]
  refine ⟨q, C, hC, ?_⟩
  intro v
  rw [← EuclideanSpace.real_norm_sq_eq]
  have hq : ‖q v‖ ≤ A * ‖v‖ := q.toContinuousLinearMap.le_opNorm v
  have hqi : ‖v‖ ≤ B * ‖q v‖ := by
    have h := q.symm.toContinuousLinearMap.le_opNorm (q v)
    change ‖q.symm (q v)‖ ≤ B * ‖q v‖ at h
    rw [q.symm_apply_apply] at h
    exact h
  constructor
  · calc
      ‖v‖ ^ 2 ≤ (B * ‖q v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqi 2
      _ = B ^ 2 * ‖q v‖ ^ 2 := mul_pow _ _ _
      _ ≤ C * ‖q v‖ ^ 2 := mul_le_mul_of_nonneg_right hBC (sq_nonneg _)
  · calc
      ‖q v‖ ^ 2 ≤ (A * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
      _ = A ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ _
      _ ≤ C * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hAC (sq_nonneg _)
end PoincareMT.bY.Local
end
section
open scoped ContDiff Topology
open Set
namespace PoincareMT.bY.Local
theorem vNz
    {n : ℕ} (c : Qa ℝ (Fin n)) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ∃ φ : Qa ℝ (Fin n) → ℝ,
      Qu ℝ ∞ φ ∧ Qm φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn φ (fun _ => 1) (Metric.closedBall c r) ∧
      tsupport φ ⊆ Metric.closedBall c R := by
  have hR : 0 < R := hr.trans hrR
  have hd : 0 < R ^ 2 - r ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ hr.le hR.le).mpr hrR)
  let φ : Qa ℝ (Fin n) → ℝ :=
    fun x => Real.smoothTransition ((R ^ 2 - ‖x - c‖ ^ 2) / (R ^ 2 - r ^ 2))
  have hφ : Qu ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)
  have hsupp : tsupport φ ⊆ Metric.closedBall c R := by
    apply closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    by_contra hball
    have hnorm : R < ‖x - c‖ := by
      change ¬ dist x c ≤ R at hball
      rw [dist_eq_norm] at hball
      exact lt_of_not_ge hball
    apply hx
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((sq_le_sq₀ hR.le (norm_nonneg _)).mpr hnorm.le)) hd.le
  refine ⟨φ, hφ, (isCompact_closedBall c R).of_isClosed_subset
    (isClosed_tsupport φ) hsupp, ?_, ?_, hsupp⟩
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hd).mpr
    have hnorm : ‖x - c‖ ≤ r := by
      change dist x c ≤ r at hx
      rw [dist_eq_norm] at hx
      exact hx
    have hsq := (sq_le_sq₀ (norm_nonneg (x - c)) hr.le).mpr hnorm
    linarith
end PoincareMT.bY.Local
end
section
open scoped ContDiff Topology
open MeasureTheory Set
namespace PoincareMT.bY.Local
theorem jh8
    {n : ℕ} {P : Qa ℝ (Fin n) → ℝ}
    (hP : Qu ℝ 1 P) (hPc : Qm P)
    (v : Qa ℝ (Fin n)) :
    letI : Qs (Qa ℝ (Fin n)) := borel _
    letI : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
    (∫ x, fderiv ℝ P x v) = 0 := by
  let : Qs (Qa ℝ (Fin n)) := borel _
  let : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  let H : ℝ → Qa ℝ (Fin n) → ℝ := fun s x => P (x + s • v)
  let D : ℝ → Qa ℝ (Fin n) → ℝ :=
    fun s x => fderiv ℝ P (x + s • v) v
  let K : Set (Qa ℝ (Fin n)) :=
    (fun p : ℝ × Qa ℝ (Fin n) => p.2 - p.1 • v) ''
      (Icc (-1 : ℝ) 1 ×ˢ tsupport P)
  have hK : Qr K :=
    (isCompact_Icc.prod hPc).image (continuous_snd.sub (continuous_fst.smul continuous_const))
  have hH : Qq (fun p : ℝ × Qa ℝ (Fin n) => H p.1 p.2) :=
    hP.continuous.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hD : Qq (fun p : ℝ × Qa ℝ (Fin n) => D p.1 p.2) :=
    ((hP.continuous_fderiv (by decide)).comp
      (continuous_snd.add (continuous_fst.smul continuous_const))).clm_apply continuous_const
  have asP : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∉ K, D s x = 0 := by
    intro s hs x hx
    have hp : x + s • v ∉ tsupport P := by
      intro hp
      apply hx
      exact ⟨(s, x + s • v), ⟨hs, hp⟩, by simp⟩
    change fderiv ℝ P (x + s • v) v = 0
    rw [fderiv_of_notMem_tsupport ℝ hp]
    rfl
  have afm := (isCompact_Icc : Qr (Icc (-1 : ℝ) 1)).prod hK
  obtain ⟨C, hC⟩ := afm.exists_bound_of_continuousOn hD.continuousOn
  have hbound : Integrable (K.indicator (fun _ => max C 0)) :=
    (integrableOn_const (C := max C 0) hK.measure_ne_top).integrable_indicator hK.isClosed.measurableSet
  have hdiff : ∀ s x, Qn (fun r => H r x) (D s x) s := by
    intro s x
    simpa [H, D] using! ((hP.differentiable (by decide) (x + s • v)).hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.const_add x ((hasDerivAt_id s).smul_const v)))
  have hint : Qn (fun s : ℝ => ∫ x, H s x) (∫ x, D 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := H) (F' := D) (bound := K.indicator (fun _ => max C 0))
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      ?_ ?_ ?_ ?_ hbound ?_).2
    · exact Filter.Eventually.of_forall fun s =>
        (hH.comp (.prodMk_right s)).aestronglyMeasurable
    · simpa [H] using hP.continuous.integrable_of_hasCompactSupport hPc
    · exact (hD.comp (.prodMk_right 0)).aestronglyMeasurable
    · filter_upwards with x
      intro s hs
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact (hC (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
      · simp [indicator_of_notMem hx, asP s hs x hx]
    · filter_upwards with x
      intro s _
      exact hdiff s x
  have heq : (fun s : ℝ => ∫ x, H s x) = fun _ => ∫ x, P x := by
    funext s
    exact integral_add_right_eq_self P (s • v)
  rw [heq] at hint
  simpa [D] using hint.unique (hasDerivAt_const (0 : ℝ) (∫ x, P x))
theorem jGR
    {n : ℕ} {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f g φ : Qa ℝ (Fin n) → ℝ}
    (hf : Qf ℝ 1 f U) (hg : Qf ℝ 1 g U)
    (hφ : Qu ℝ 1 φ) (hφc : Qm φ)
    (hφU : tsupport φ ⊆ U) (v : Qa ℝ (Fin n)) :
    letI : Qs (Qa ℝ (Fin n)) := borel _
    letI : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
    (∫ x, φ x ^ 2 * f x * fderiv ℝ g x v) =
      -(∫ x, (φ x ^ 2 * fderiv ℝ f x v +
        2 * φ x * fderiv ℝ φ x v * f x) * g x) := by
  let : Qs (Qa ℝ (Fin n)) := borel _
  let : Qy (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  let P : Qa ℝ (Fin n) → ℝ := fun x => φ x ^ 2 * f x * g x
  let A : Qa ℝ (Fin n) → ℝ := fun x => φ x ^ 2 * f x * fderiv ℝ g x v
  let B : Qa ℝ (Fin n) → ℝ :=
    fun x => (φ x ^ 2 * fderiv ℝ f x v + 2 * φ x * fderiv ℝ φ x v * f x) * g x
  have hP : Qu ℝ 1 P := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (((hφ.contDiffAt.pow 2).mul (hf.contDiffAt (hU.mem_nhds hx))).mul
        (hg.contDiffAt (hU.mem_nhds hx)))
    · have hxφ : x ∉ tsupport φ := fun h => hx (hφU h)
      apply (show ContDiffAt ℝ 1 (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x from
        contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxφ] with y hy
      simp [P, hy]
  have hPc : Qm P :=
    ((hφc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)).mul_right (f' := f)).mul_right (f' := g)
  have amm : ∀ Q : Qa ℝ (Fin n) → ℝ, Qg Q U →
      (∀ x ∉ tsupport φ, Q x = 0) → Qq Q ∧ Qm Q := by
    intro Q hQ hzero
    constructor
    · apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ U
      · exact hQ.continuousAt (hU.mem_nhds hx)
      · have hxφ : x ∈ (tsupport φ)ᶜ := fun h => hx (hφU h)
        apply continuousAt_const.congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
        exact hzero y hy
    · apply hφc.mono'
      intro x hx
      by_contra hxφ
      exact hx (hzero x hxφ)
  have hA : Qq A ∧ Qm A := amm A
    (((hφ.continuous.continuousOn.pow 2).mul hf.continuousOn).mul
      ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const))
    (fun x hx => by simp [A, image_eq_zero_of_notMem_tsupport hx])
  have hB : Qq B ∧ Qm B := amm B
    ((((hφ.continuous.continuousOn.pow 2).mul
      ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).add
      (((continuousOn_const.mul hφ.continuous.continuousOn).mul
        (((hφ.continuous_fderiv (by decide)).clm_apply continuous_const).continuousOn)).mul
          hf.continuousOn)).mul hg.continuousOn)
    (fun x hx => by simp [B, image_eq_zero_of_notMem_tsupport hx])
  have oA : ∀ x, fderiv ℝ P x v = A x + B x := by
    intro x
    by_cases hx : x ∈ U
    · have hf' := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)).hasFDerivAt
      have hg' := ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)).hasFDerivAt
      have hφ' := (hφ.differentiable (by decide) x).hasFDerivAt
      have hprod := ((hφ'.pow 2).mul hf').mul hg'
      have heq : fderiv ℝ P x v =
          (φ x ^ 2 * f x) * fderiv ℝ g x v +
            g x * (φ x ^ 2 * fderiv ℝ f x v + f x * ((2 * φ x) * fderiv ℝ φ x v)) := by
        simpa only [P, Pi.mul_apply, add_apply, smul_apply,
          Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul] using!
          congrArg (fun L : Qa ℝ (Fin n) →L[ℝ] ℝ => L v) hprod.fderiv
      rw [heq]
      dsimp only [A, B]
      ring
    · have hxφ : x ∉ tsupport φ := fun h => hx (hφU h)
      have a35 : P =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxφ] with y hy
        simp [P, hy]
      simp [fderiv_of_notMem_tsupport ℝ (notMem_tsupport_iff_eventuallyEq.mpr a35),
        A, B, image_eq_zero_of_notMem_tsupport hxφ]
  have hzero := jh8 hP hPc v
  change (∫ x, fderiv ℝ P x v) = 0 at hzero
  simp_rw [oA] at hzero
  rw [integral_add (hA.1.integrable_of_hasCompactSupport hA.2)
    (hB.1.integrable_of_hasCompactSupport hB.2)] at hzero
  change (∫ x, A x) = -(∫ x, B x)
  linarith
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.lzn
variable {n : ℕ} {M : Type u}
  [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M]
local notation "I" => 𝓡 n
def lzr
    {f g : M → M}
    (hf : Qp I I ∞ f) (hg : Qp I I ∞ g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) :
    Jk I I M M ∞ where
  toEquiv :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg }
  contMDiff_toFun := hf
  contMDiff_invFun := hg
@[simp] theorem ae37
    {f g : M → M}
    (hf : Qp I I ∞ f) (hg : Qp I I ∞ g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) (x : M) :
    lzr hf hg hgf hfg x = f x := rfl
@[simp] theorem ae38
    {f g : M → M}
    (hf : Qp I I ∞ f) (hg : Qp I I ∞ g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) (x : M) :
    (lzr hf hg hgf hfg).symm x = g x := rfl
private theorem o4A
    {F : ℝ → M → M}
    (hF : Qp (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => F p.1 p.2)) (t : ℝ) :
    Qp I I ∞ (F t) := by
  intro x
  have hpair : Jb I (𝓘(ℝ, ℝ).prod I) ∞
      (fun y : M => ((t, y) : ℝ × M)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have hcomp := (hF (t, x)).comp x hpair
  simpa only [Function.comp_def] using hcomp
def fRe
    {Φ Ψ : ℝ → M → M}
    (hΦ : Qp (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Φ p.1 p.2))
    (hΨ : Qp (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Ψ p.1 p.2))
    (hΨΦ : ∀ (t : ℝ) (x : M), Ψ t (Φ t x) = x)
    (hΦΨ : ∀ (t : ℝ) (x : M), Φ t (Ψ t x) = x) :
    ℝ → Jk I I M M ∞ := fun t =>
  lzr (o4A hΦ t) (o4A hΨ t)
    (hΨΦ t) (hΦΨ t)
@[simp] theorem vRk
    {Φ Ψ : ℝ → M → M}
    (hΦ : Qp (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Φ p.1 p.2))
    (hΨ : Qp (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Ψ p.1 p.2))
    (hΨΦ : ∀ (t : ℝ) (x : M), Ψ t (Φ t x) = x)
    (hΦΨ : ∀ (t : ℝ) (x : M), Φ t (Ψ t x) = x)
    (t : ℝ) (x : M) :
    fRe hΦ hΨ hΨΦ hΦΨ t x = Φ t x := rfl
@[simp] theorem vRl
    {Φ Ψ : ℝ → M → M}
    (hΦ : Qp (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Φ p.1 p.2))
    (hΨ : Qp (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Ψ p.1 p.2))
    (hΨΦ : ∀ (t : ℝ) (x : M), Ψ t (Φ t x) = x)
    (hΦΨ : ∀ (t : ℝ) (x : M), Φ t (Ψ t x) = x)
    (t : ℝ) (x : M) :
    (fRe hΦ hΨ hΨΦ hΦΨ t).symm x = Ψ t x := rfl
end PoincareMT.lzn
end
end
section
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "FiberBilin" =>
  fun x : M => Qd (𝓡 n) x →L[ℝ] Qd (𝓡 n) x →L[ℝ] ℝ
noncomputable def cgQ (g : RiemannianMetric n M)
    (Φ : Jk (𝓡 n) (𝓡 n) M M ∞) (x : M) :
    Qd (𝓡 n) x →L[ℝ] Qd (𝓡 n) x →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := Φ.mfderivToContinuousLinearEquiv (by simp) x
  exact (((ContinuousLinearMap.precompL (𝕜 := ℝ) (Qd (𝓡 n) x)
    (g.inner (Φ x))) A.toContinuousLinearMap).comp A.toContinuousLinearMap).flip
theorem ikW (g : RiemannianMetric n M)
    (Φ : Jk (𝓡 n) (𝓡 n) M M ∞) (x : M)
    (v w : Qd (𝓡 n) x) :
    cgQ g Φ x v w = g.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) := by
  simp [cgQ, Diffeomorph.mfderivToContinuousLinearEquiv_coe]
noncomputable def aOU (g : RiemannianMetric n M)
    (Φ : Jk (𝓡 n) (𝓡 n) M M ∞)
    (hsmooth : Qp (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (E →L[ℝ] E →L[ℝ] ℝ) x (cgQ g Φ x))) :
    RiemannianMetric n M where
  inner := cgQ g Φ
  symm x v w := by
    rw [ikW, ikW, g.symm]
  pos x v hv := by
    letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let A := Φ.mfderivToContinuousLinearEquiv (by simp) x
    apply g.pos (Φ x) (A v)
    intro hz
    apply hv
    exact A.injective (by simpa using hz)
  isVonNBounded x := by
    letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let A := Φ.mfderivToContinuousLinearEquiv (by simp) x
    let vSy := A.symm.toContinuousLinearMap
    refine ((g.isVonNBounded (Φ x)).image vSy).subset ?_
    intro v hv
    refine ⟨A v, ?_, ?_⟩
    · change g.inner (Φ x) (A v) (A v) < 1
      exact hv
    · exact A.symm_apply_apply v
  contMDiff := hsmooth
theorem eRu (g : RiemannianMetric n M)
    (Φ : Jk (𝓡 n) (𝓡 n) M M ∞) (hsmooth : Qp (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (E →L[ℝ] E →L[ℝ] ℝ) x (cgQ g Φ x)))
    (x : M) (v w : Qd (𝓡 n) x) :
    (aOU g Φ hsmooth).inner x v w =
      g.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
        (mfderiv (𝓡 n) (𝓡 n) Φ x w) := by
  exact ikW g Φ x v w
theorem vSz (g : RiemannianMetric n M)
    (hsmooth : Qp (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (E →L[ℝ] E →L[ℝ] ℝ) x
          (cgQ g (Diffeomorph.refl (𝓡 n) M ∞) x))) :
    aOU g (Diffeomorph.refl (𝓡 n) M ∞) hsmooth = g := by
  have hinner : ∀ x (v w : Qd (𝓡 n) x),
      (aOU g (Diffeomorph.refl (𝓡 n) M ∞) hsmooth).inner x v w =
        g.inner x v w := by
    intro x v w
    rw [eRu]
    simp only [Diffeomorph.coe_refl, mfderiv_id,
      ContinuousLinearMap.id_apply, id_eq]
    change g.inner x v w = g.inner x v w
    rfl
  have hp := hinner
  cases h₁ : aOU g (Diffeomorph.refl (𝓡 n) M ∞) hsmooth
  cases h₂ : g
  rw [h₁, h₂] at hp
  simp only [Bundle.ContMDiffRiemannianMetric.mk.injEq]
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact hp x v w
end PoincareMT
end
end
section
set_option autoImplicit true
namespace Poincare.aPh
noncomputable section
local instance : Qc cvs := Matrix.normedAddCommGroup
local instance : Qh ℝ cvs := Matrix.normedSpace
variable {E : Type*} [Qc E] [Qt ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def bwo
    {E : Type*} [Qc E] [Qt ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  4 • (A * A) - (2 * LinearMap.trace ℝ E A) • A +
    ((LinearMap.trace ℝ E A) ^ 2 - LinearMap.trace ℝ E (A * A)) • 1
theorem toMatrix_endomorphismReaction (e : Qv (Fin 3) ℝ E)
    (A : E →ₗ[ℝ] E) :
    LinearMap.toMatrix e.toBasis e.toBasis (bwo A) =
      deb (LinearMap.toMatrix e.toBasis e.toBasis A) := by
  rw [qa1]
  simp [bwo, LinearMap.trace_eq_matrix_trace ℝ e.toBasis,
    LinearMap.toMatrix_mul, ← Nat.cast_smul_eq_nsmul ℝ]
omit [FiniteDimensional ℝ E] in
theorem p3g {a b : ℝ} {A : ℝ → E →ₗ[ℝ] E}
    (e : Qv (Fin 3) ℝ E)
    (hA : ∀ v : E, Qg (fun t => A t v) (Set.Icc a b)) :
    Qg (fun t => LinearMap.toMatrix e.toBasis e.toBasis (A t)) (Set.Icc a b) := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  simpa [LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply, e.repr_apply_apply] using
    continuousOn_const.inner (hA (e j))
omit [FiniteDimensional ℝ E] in
theorem p3h {A : ℝ → E →ₗ[ℝ] E} {D : E →ₗ[ℝ] E}
    (e : Qv (Fin 3) ℝ E) {t : ℝ}
    (hd : ∀ v : E, Qn (fun s => A s v) (D v) t) :
    Qn (fun s => LinearMap.toMatrix e.toBasis e.toBasis (A s))
      (LinearMap.toMatrix e.toBasis e.toBasis D) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa [LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply, e.repr_apply_apply] using
    (hasDerivAt_const t (e i)).inner ℝ (hd (e j))
end
end Poincare.aPh
end
section
set_option autoImplicit true
namespace Poincare.aPh
open scoped BigOperators
variable {E : Type*} [Qc E] [Qt ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem p3r
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (e : Qv (Fin 3) ℝ E) {d : Fin 3 → ℝ}
    (hd : ∀ i, A (e i) = d i • e i) (v : E) :
    inner ℝ v (A v) = ∑ i, d i * (inner ℝ (e i) v) ^ 2 := by
  have jU : ∀ i, e.repr (A v) i = d i * e.repr v i := by
    intro i
    rw [e.repr_apply_apply, e.repr_apply_apply, ← hA, hd, inner_smul_left]
    simp
  rw [← e.repr.inner_map_map v (A v), EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, jU, e.repr_apply_apply]
  apply Finset.sum_congr rfl
  intro i hi
  ring
omit [FiniteDimensional ℝ E] in
theorem mcg
    {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (e : Qv (Fin 3) ℝ E) {d : Fin 3 → ℝ}
    (hd : ∀ i, A (e i) = d i • e i) (horder : Antitone d)
    {v : E} (hv : ‖v‖ = 1) :
    d 2 ≤ inner ℝ v (A v) := by
  have hsq : ∑ i, (inner ℝ (e i) v) ^ 2 = 1 := by
    simpa [hv] using e.sum_sq_inner_right v
  rw [p3r hA e hd]
  calc
    d 2 = ∑ i, d 2 * (inner ℝ (e i) v) ^ 2 := by
      rw [← Finset.mul_sum, hsq, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (horder (by omega)) (sq_nonneg _)
theorem qa3
    (hn : Module.finrank ℝ E = 3) {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (e : Qv (Fin 3) ℝ E) {d : Fin 3 → ℝ}
    (hd : ∀ i, A (e i) = d i • e i) (horder : Antitone d) :
    hA.eigenvalues hn 2 = d 2 := by
  apply le_antisymm
  · have h := Poincare.nO5 hA hn (e.orthonormal.1 2)
    simpa [hd, inner_smul_right, e.orthonormal.1 2] using h
  · obtain ⟨v, hv, heq⟩ := Poincare.nO6 hA hn
    rw [← heq]
    exact mcg hA e hd horder hv
omit [FiniteDimensional ℝ E] in
theorem qa4
    {A : E →ₗ[ℝ] E} (e : Qv (Fin 3) ℝ E) {d : Fin 3 → ℝ}
    (hd : ∀ i, A (e i) = d i • e i) :
    LinearMap.trace ℝ E A = ∑ i, d i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, hd]
theorem qaM
    (hn : Module.finrank ℝ E = 3) {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (e : Qv (Fin 3) ℝ E) {d : Fin 3 → ℝ}
    (hd : ∀ i, A (e i) = d i • e i) (horder : Antitone d) (t : ℝ) :
    A ∈ region hn t ↔ (∑ i, d i, max (-d 2) 0) ∈ b2C t := by
  constructor
  · rintro ⟨h, hm⟩
    simpa only [qa4 e hd, qa3 hn h e hd horder] using hm
  · intro hm
    refine ⟨hA, ?_⟩
    simpa only [qa4 e hd, qa3 hn hA e hd horder] using hm
end Poincare.aPh
end
section
set_option autoImplicit true
namespace Poincare.aPh
open Set
open scoped _root_.Topology
private theorem yUS {lam mu nu : ℝ} :
    2 * (lam + mu + nu) ^ 2 / 3 ≤
      (lam ^ 2 + mu * nu) + (mu ^ 2 + lam * nu) + (nu ^ 2 + lam * mu) := by
  nlinarith [sq_nonneg (lam - mu), sq_nonneg (mu - nu), sq_nonneg (lam - nu)]
private theorem yUT
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {lam mu nu S : ℝ → ℝ}
    (fH0 : Qg S (Icc a b))
    (dlQ : ∀ t ∈ Icc a b, S t = lam t + mu t + nu t)
    (hderiv : ∀ t ∈ Ioo a b, Qn S
      ((lam t ^ 2 + mu t * nu t) + (mu t ^ 2 + lam t * nu t) +
        (nu t ^ 2 + lam t * mu t)) t)
    (oC : -3 / (1 + a) ≤ S a) :
    ∀ t ∈ Icc a b, -3 / (1 + t) ≤ S t := by
  have hZ := Poincare.jZK hab
    (f := fun t => (1 + t) * S t + 3)
    ((continuousOn_const.add continuousOn_id).mul fH0 |>.add continuousOn_const)
    (by have := (div_le_iff₀ (by linarith : 0 < 1 + a)).mp oC
        nlinarith)
    (by
      intro t ht hneg
      let dS := (lam t ^ 2 + mu t * nu t) + (mu t ^ 2 + lam t * nu t) +
        (nu t ^ 2 + lam t * mu t)
      have htime : 0 < 1 + t := by linarith [ht.1]
      have hSt : S t < 0 := by nlinarith
      have htrace : 2 * S t ^ 2 / 3 ≤ dS := by
        rw [dlQ t (Ioo_subset_Icc_self ht)]
        exact yUS
      refine ⟨1 * S t + (1 + t) * dS + 0, ?_, ?_⟩
      · simpa using (((hasDerivAt_id t).const_add 1).mul (hderiv t ht)).add_const 3
      · have abK := mul_le_mul_of_nonneg_left htrace htime.le
        have hprod := mul_pos (neg_pos.mpr hSt) (neg_pos.mpr hneg)
        nlinarith)
  intro t ht
  apply (div_le_iff₀ (by linarith [ht.1] : 0 < 1 + t)).mpr
  nlinarith [hZ t ht]
private theorem qaS {t s y : ℝ} (hy : 0 < y) :
    0 ≤ s / y - Real.log y - Real.log (1 + t) + 3 ↔ bhM t y ≤ s := by
  rw [bhM]
  constructor
  · intro h
    have := (le_div_iff₀ hy).mp
      (show Real.log y + Real.log (1 + t) - 3 ≤ s / y by linarith)
    nlinarith
  · intro h
    have := (le_div_iff₀ hy).mpr
      (show (Real.log y + Real.log (1 + t) - 3) * y ≤ s by nlinarith)
    linarith
theorem yUU
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {lam mu nu : ℝ → ℝ}
    (aq3 : Qg lam (Set.Icc a b))
    (hmu : Qg mu (Set.Icc a b))
    (hnu : Qg nu (Set.Icc a b))
    (hord : ∀ t ∈ Set.Icc a b, mu t ≤ lam t ∧ nu t ≤ mu t)
    (dVz : ∀ t ∈ Set.Ioo a b,
      Qn lam (lam t ^ 2 + mu t * nu t) t)
    (dVA : ∀ t ∈ Set.Ioo a b,
      Qn mu (mu t ^ 2 + lam t * nu t) t)
    (drl : ∀ t ∈ Set.Ioo a b,
      Qn nu (nu t ^ 2 + lam t * mu t) t)
    (oC : (lam a + mu a + nu a, max (-nu a) 0) ∈ b2C a) :
    ∀ t ∈ Set.Icc a b,
      (lam t + mu t + nu t, max (-nu t) 0) ∈ b2C t := by
  let S : ℝ → ℝ := fun t => lam t + mu t + nu t
  let X : ℝ → ℝ := fun t => -nu t
  let Y : ℝ → ℝ := fun t => max (cutoff t) (X t)
  let W : ℝ → ℝ := fun t => S t / Y t - Real.log (Y t) - Real.log (1 + t) + 3
  have htime : ∀ t ∈ Icc a b, 0 < 1 + t := by
    intro t ht
    linarith [ht.1]
  have hSc : Qg S (Icc a b) := (aq3.add hmu).add hnu
  have hXc : Qg X (Icc a b) := hnu.neg
  have hSd : ∀ t ∈ Ioo a b, Qn S
      ((lam t ^ 2 + mu t * nu t) + (mu t ^ 2 + lam t * nu t) +
        (nu t ^ 2 + lam t * mu t)) t :=
    fun t ht => ((dVz t ht).add (dVA t ht)).add (drl t ht)
  have htrace : ∀ t ∈ Icc a b, -3 / (1 + t) ≤ S t :=
    yUT ha hab hSc (fun _ _ => rfl) hSd oC.1
  have j1B : Qg cutoff (Icc a b) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => (htime t ht).ne')
  have hYc : Qg Y (Icc a b) := j1B.sup hXc
  have fpO : ∀ t ∈ Icc a b, 0 < Y t := fun t ht =>
    (ed3 (ha.trans ht.1)).trans_le (le_max_left _ _)
  have hWc : Qg W (Icc a b) :=
    (((hSc.div hYc (fun t ht => (fpO t ht).ne')).sub
      (hYc.log (fun t ht => (fpO t ht).ne'))).sub
      ((continuousOn_const.add continuousOn_id).log
        (fun t ht => (htime t ht).ne'))).add continuousOn_const
  have qaT : ∀ t ∈ Icc a b,
      0 ≤ W t ↔ (S t, max (X t) 0) ∈ b2C t := by
    intro t ht
    rw [eyW (ha.trans ht.1)]
    have hmax : max (cutoff t) (max (X t) 0) = Y t := by
      rw [← max_assoc, max_eq_left (fpO t ht).le]
    simpa only [W, cT1, hmax] using
      qaS (s := S t) (t := t) (fpO t ht)
  have hWa : 0 ≤ W a := (qaT a ⟨le_rfl, hab⟩).mpr oC
  have fJk := Poincare.jZK hab hWc hWa (by
    intro t ht hneg
    have aTf := Ioo_subset_Icc_self ht
    have ht0 : 0 ≤ t := ha.trans aTf.1
    have qaU : cutoff t < X t := by
      by_contra h
      have eur : Y t = cutoff t := max_eq_left (le_of_not_gt h)
      have hbar : bhM t (Y t) ≤ S t := by
        rw [eur, (gKi ht0).2.1]
        exact htrace t aTf
      exact (not_le_of_gt hneg)
        ((qaS (fpO t aTf)).mpr hbar)
    have eur : Y t = -nu t := max_eq_right qaU.le
    have hlocal : Y =ᶠ[𝓝 t] X := by
      have hlt := (j1B.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually_lt
        (hXc.continuousAt (Icc_mem_nhds ht.1 ht.2)) qaU
      filter_upwards [hlt] with s hs using max_eq_right hs.le
    have hYd : Qn Y (-(nu t ^ 2 + lam t * mu t)) t :=
      (drl t ht).neg.congr_of_eventuallyEq hlocal
    have hD := ((hSd t ht).div hYd (fpO t aTf).ne').sub
      (hYd.log (fpO t aTf).ne')
    have fnP : Qn (fun s : ℝ => Real.log (1 + s))
        (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log (htime t aTf).ne'
    have hbar := yT5 (hord t aTf).1 (hord t aTf).2
      eur (show S t = lam t + mu t + nu t from rfl) (hSd t ht) hYd
      (by rw [eur]; ring) (by rw [eur]; ring) (fpO t aTf)
    have fO : 1 / (1 + t) < Y t :=
      (gKi ht0).1.trans_le (le_max_left _ _)
    change Y t ≤ deriv (S / Y - fun s => Real.log (Y s)) t at hbar
    rw [hD.deriv] at hbar
    exact ⟨_, (hD.sub fnP).add_const 3, by linarith⟩)
  intro t ht
  exact (qaT t ht).mp (fJk t ht)
end Poincare.aPh
end
section
set_option autoImplicit true
namespace Poincare.aPh
open Set
variable {E : Type*} [Qc E] [Qt ℝ E]
  [FiniteDimensional ℝ E]
theorem iDX (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) (A : E →ₗ[ℝ] E) :
    A ∈ region hn t ↔ A.IsSymmetric ∧
      ∀ v : E, ‖v‖ = 1 →
        (LinearMap.trace ℝ E A, max (-inner ℝ v (A v)) 0) ∈ b2C t := by
  constructor
  · rintro ⟨hA, hmem⟩
    refine ⟨hA, fun v hv => qaJ ht hmem ?_⟩
    exact max_le_max (neg_le_neg (mhs hA hn hv)) le_rfl
  · rintro ⟨hA, hmem⟩
    refine ⟨hA, ?_⟩
    have h := hmem (hA.eigenvectorBasis hn 2) ((hA.eigenvectorBasis hn).orthonormal.1 2)
    simpa [hA.apply_eigenvectorBasis hn, inner_smul_right,
      (hA.eigenvectorBasis hn).orthonormal.1 2] using h
theorem yUV (hn : Module.finrank ℝ E = 3) {t : ℝ} (ht : 0 ≤ t) :
    (0 : E →ₗ[ℝ] E) ∈ region hn t := by
  refine ⟨LinearMap.IsSymmetric.zero, ?_⟩
  let hzero : (0 : E →ₗ[ℝ] E).IsSymmetric := LinearMap.IsSymmetric.zero
  have dnI : hzero.eigenvalues hn 2 = 0 := by
    have hev := hzero.hasEigenvalue_eigenvalues hn 2
    rw [Module.End.hasEigenvalue_iff] at hev
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hev
    rw [Module.End.eigenspace_def, LinearMap.mem_ker] at hv
    have hv' : hzero.eigenvalues hn 2 = 0 ∨ v = 0 := by
      simpa [hzero] using hv
    exact hv'.resolve_right hv0
  change ((LinearMap.trace ℝ E) 0, max (-hzero.eigenvalues hn 2) 0) ∈ b2C t
  rw [show (LinearMap.trace ℝ E) 0 = 0 by simp, dnI]
  rw [eyW ht]
  rw [show max (-0 : ℝ) 0 = 0 by norm_num]
  rw [cT1, max_eq_left (ed3 ht).le,
    fpN ht]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
theorem yUW {t X : ℝ} (ht : 0 ≤ t) :
    cT1 0 ((1 + t) * X) = (1 + t) * cT1 t X := by
  have hc : 0 < 1 + t := by linarith
  have j8 : cutoff 0 = (1 + t) * cutoff t := by
    simp [cutoff]
    field_simp
  rw [cT1, cT1, j8]
  have hmax : max ((1 + t) * cutoff t) ((1 + t) * X) =
      (1 + t) * max (cutoff t) X := by
    apply le_antisymm
    · apply max_le
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hc)
      · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hc)
    · rcases le_total (cutoff t) X with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
  rw [hmax]
  have hpos : 0 < max (cutoff t) X := (ed3 ht).trans_le (le_max_left _ _)
  have abK : bhM 0 ((1 + t) * max (cutoff t) X) =
      (1 + t) * bhM t (max (cutoff t) X) := by
    have h := mhm ht
      (show 0 < (1 + t) * max (cutoff t) X by positivity)
      (x := (1 + t) * max (cutoff t) X)
    field_simp at h ⊢
    simpa [mul_assoc, mul_left_comm, mul_comm] using h.symm
  rw [abK]
theorem yUX {t S X : ℝ} (ht : 0 ≤ t) :
    (S, X) ∈ b2C t ↔
      ((1 + t) * S, (1 + t) * X) ∈ b2C 0 := by
  rw [eyW ht, eyW (by norm_num)]
  rw [yUW ht]
  constructor <;> intro h <;> nlinarith [show 0 < 1 + t by linarith]
theorem yUY :
    Qg (fun p : ℝ × ℝ => cT1 p.1 p.2)
      {p | 0 ≤ p.1} := by
  have hden : ∀ p : ℝ × ℝ, p ∈ {p | 0 ≤ p.1} → 1 + p.1 ≠ 0 := by
    intro p hp
    dsimp at hp
    linarith
  have j8 : Qg (fun p : ℝ × ℝ => cutoff p.1) {p | 0 ≤ p.1} :=
    continuousOn_const.div (continuousOn_const.add continuousOn_fst) hden
  have hmax : Qg (fun p : ℝ × ℝ => max (cutoff p.1) p.2) {p | 0 ≤ p.1} :=
    fun p hp => (j8 p hp).max (continuousOn_snd p hp)
  have hlog := (continuousOn_const.add continuousOn_fst).log hden
  convert (Real.continuous_mul_log.comp_continuousOn hmax).add
    (hmax.mul (hlog.sub (continuousOn_const (c := (3 : ℝ))))) using 1
  ext p
  dsimp [cT1, bhM]
  ring
theorem yUZ {t : ℝ} (ht : 0 ≤ t) :
    Qq (cT1 t) := by
  exact yUY.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ht)
theorem yU0 :
    Qq (fun A : E →L[ℝ] E => LinearMap.trace ℝ E A.toLinearMap) := by
  exact ((LinearMap.trace ℝ E).comp
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).symm.toLinearMap
    ).continuous_of_finiteDimensional
omit [FiniteDimensional ℝ E] in
theorem p3q :
    IsClosed {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric} := by
  simp only [LinearMap.IsSymmetric, ContinuousLinearMap.coe_coe, Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun w =>
    isClosed_eq ((ContinuousLinearMap.apply ℝ E v).continuous.inner
      (continuous_const : Qq (fun _ : E →L[ℝ] E => w)))
      ((continuous_const : Qq (fun _ : E →L[ℝ] E => v)).inner
        (ContinuousLinearMap.apply ℝ E w).continuous)
def cT2 (hn : Module.finrank ℝ E = 3) (t : ℝ) :
    Set (E →L[ℝ] E) := {A | A.toLinearMap ∈ region hn t}
@[simp] theorem qaV (hn : Module.finrank ℝ E = 3)
    (t : ℝ) (A : E →L[ℝ] E) :
    A ∈ cT2 hn t ↔ A.toLinearMap ∈ region hn t := Iff.rfl
@[simp] theorem toContinuousLinearMap_mem_continuousRegion
    (hn : Module.finrank ℝ E = 3) (t : ℝ) (A : E →ₗ[ℝ] E) :
    A.toContinuousLinearMap ∈ cT2 hn t ↔ A ∈ region hn t := Iff.rfl
theorem yUF (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) : (cT2 hn t).Nonempty :=
  ⟨0, yUV hn ht⟩
theorem yUD (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) : IsClosed (cT2 hn t) := by
  have heq : cT2 hn t =
      {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric ∧
        ∀ v : E, ‖v‖ = 1 →
          cT1 t (max (-inner ℝ v (A v)) 0) ≤ LinearMap.trace ℝ E A.toLinearMap} := by
    ext A
    simp only [qaV, iDX hn ht,
      mem_ofPred_eq, eyW ht, ContinuousLinearMap.coe_coe]
  rw [heq, ofPred_and]
  simp only [ofPred_forall]
  refine p3q.inter
    (isClosed_iInter fun v => isClosed_iInter fun _ => ?_)
  exact isClosed_le ((yUZ ht).comp
    ((continuous_const.inner (ContinuousLinearMap.apply ℝ E v).continuous).neg.max
      continuous_const)) yU0
theorem yUG
    {F : Type*} [Qc F] [Qt ℝ F]
    [FiniteDimensional ℝ F] (hn : Module.finrank ℝ E = 3)
    (hm : Module.finrank ℝ F = 3) (e : E ≃ₗᵢ[ℝ] F)
    {t : ℝ} (ht : 0 ≤ t) (A : E →ₗ[ℝ] E) :
    e.toLinearEquiv.conj A ∈ region hm t ↔ A ∈ region hn t := by
  rw [iDX hm ht, iDX hn ht]
  have hsymm : (e.toLinearEquiv.conj A).IsSymmetric ↔ A.IsSymmetric :=
    LinearMap.isSymmetric_linearIsometryEquiv_conj_iff A e
  rw [hsymm, LinearMap.trace_conj']
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h v hv
    simpa [LinearEquiv.conj_apply] using h (e v) (by simpa using hv)
  · intro h v hv
    simpa [LinearEquiv.conj_apply, LinearIsometryEquiv.inner_map_eq_flip] using
      h (e.symm v) (by simpa using hv)
theorem j1A (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) (A : E →ₗ[ℝ] E) :
    A ∈ region hn t ↔ (1 + t) • A ∈ region hn 0 := by
  have hc : 0 < 1 + t := by linarith
  have hsymm : ((1 + t) • A).IsSymmetric ↔ A.IsSymmetric := by
    constructor
    · intro h v w
      have h' := h v w
      simpa only [LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, mul_eq_mul_left_iff, hc.ne', or_false] using h'
    · exact fun h => h.smul (by simp)
  rw [iDX hn ht, iDX hn (by norm_num), hsymm]
  refine and_congr_right fun _ => forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [yUX ht]
  simp only [map_smul, smul_eq_mul, LinearMap.smul_apply, inner_smul_right,
    ← mul_neg, mul_max_of_nonneg _ _ hc.le, mul_zero]
theorem yUE (hn : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : 0 ≤ t) : Convex ℝ (cT2 hn t) := by
  intro A hA B hB a b ha hb hab
  exact yUm hn ht hA hB ha hb hab
end Poincare.aPh
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter Metric
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem uZd (p : M) (c : Qa ℝ (Fin n)) (r : ℝ) :
    Qi (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ r ^ 2 - ‖extChartAt (𝓡 n) p x - c‖ ^ 2)
      (extChartAt (𝓡 n) p).source := by
  have he : Qi (𝓡 n) 𝓘(ℝ, Qa ℝ (Fin n)) ∞
      (extChartAt (𝓡 n) p) (extChartAt (𝓡 n) p).source := by
    simpa only [extChartAt_source] using
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := p) (n := ∞))
  have hφ : Qu ℝ ∞ (fun z : Qa ℝ (Fin n) ↦ r ^ 2 - ‖z - c‖ ^ 2) :=
    contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  exact hφ.contMDiff.comp_contMDiffOn he
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ljA (p : M) (c : Qa ℝ (Fin n)) (r : ℝ)
    {x : M} (hx : x ∈ (extChartAt (𝓡 n) p).source)
    (hne : extChartAt (𝓡 n) p x ≠ c) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y ↦ r ^ 2 - ‖extChartAt (𝓡 n) p y - c‖ ^ 2) x ≠ 0 := by
  let E := Qa ℝ (Fin n)
  let e := extChartAt (𝓡 n) p
  let φ : E → ℝ := fun z ↦ r ^ 2 - ‖z - c‖ ^ 2
  let L : Qd (𝓡 n) x →L[ℝ] E := mfderiv (𝓡 n) 𝓘(ℝ, E) e x
  let z : E := e x - c
  let v := L.inverse z
  have hL : L.IsInvertible := isInvertible_mfderiv_extChartAt hx
  have hv : L v = z := hL.self_apply_inverse z
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have he : Qk (𝓡 n) 𝓘(ℝ, E) e x :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hx)
  have hφ : Qu ℝ ∞ φ :=
    contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hc : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ φ (e y)) x =
      (fderiv ℝ φ (e x)).comp L := by
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (φ ∘ e) x = _
    rw [mfderiv_comp x ((hφ.differentiable (by simp)) (e x)).mdifferentiableAt he,
      mfderiv_eq_fderiv]
  have hs := ((hasFDerivAt_id (e x)).sub_const c).norm_sq
  have hφd : Jc φ (0 - 2 • (innerSL ℝ) z) (e x) := by
    simpa only [φ, z, Pi.sub_apply, id_eq, ContinuousLinearMap.comp_id] using!
      (hasFDerivAt_const (r ^ 2) (e x)).sub hs
  have hvalue : fderiv ℝ φ (e x) z = -2 * ‖z‖ ^ 2 := by
    rw [hφd.fderiv]
    simp only [sub_apply, zero_apply, two_smul, add_apply, innerSL_apply_apply]
    rw [real_inner_self_eq_norm_sq]
    ring
  intro hzero
  have h := congrArg (fun K : Qd (𝓡 n) x →L[ℝ] ℝ ↦ K v) hzero
  change (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ φ (e y)) x) v = 0 at h
  rw [hc] at h
  change fderiv ℝ φ (e x) (L v) = 0 at h
  rw [hv, hvalue] at h
  have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  linarith
theorem uZe [T2Space M]
    (p : M) (c : Qa ℝ (Fin n)) {R : ℝ} (_hR : 0 < R)
    (hball : closedBall c R ⊆ (extChartAt (𝓡 n) p).target) :
    let e := extChartAt (𝓡 n) p
    let C := e.symm '' closedBall c R
    Qr C ∧ C ⊆ e.source ∧
      (∀ x ∈ e.source, x ∈ C ↔ ‖e x - c‖ ≤ R) ∧
      (∀ x ∈ e.source, ‖e x - c‖ < R → x ∈ interior C) := by
  let e := extChartAt (𝓡 n) p
  let C := e.symm '' closedBall c R
  have hC : Qr C := (isCompact_closedBall c R).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hball)
  have hCs : C ⊆ e.source := by
    rintro x ⟨z, hz, rfl⟩
    exact e.map_target (hball hz)
  have hmem (x : M) (hx : x ∈ e.source) : x ∈ C ↔ ‖e x - c‖ ≤ R := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [e.right_inv (hball hz)]
      exact mem_closedBall_iff_norm.mp hz
    · intro hnorm
      exact ⟨e x, mem_closedBall_iff_norm.mpr hnorm, e.left_inv hx⟩
  refine ⟨hC, hCs, hmem, ?_⟩
  intro x hx hnorm
  have hO : IsOpen (e.source ∩ e ⁻¹' ball c R) :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  have hOC : e.source ∩ e ⁻¹' ball c R ⊆ C := by
    intro y hy
    exact (hmem y hy.1).2 (mem_ball_iff_norm.mp hy.2).le
  exact mem_interior.mpr ⟨e.source ∩ e ⁻¹' ball c R, hOC, hO,
    hx, mem_ball_iff_norm.mpr hnorm⟩
end PoincareMT.aaH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace PoincareMT.acL
theorem yZi {a b : ℝ} {m : ℕ} (hm : 0 < m)
    (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = a) (htb : t (Fin.last m) = b) {s : ℝ} (hs : s ∈ Icc a b) :
    ∃ i : Fin m, s ∈ Icc (t i.castSucc) (t i.succ) := by
  have hcover : ∀ k (hk : k ≤ m), ∀ s ∈ Icc a (t ⟨k, Nat.lt_succ_of_le hk⟩),
      ∃ i : Fin m, s ∈ Icc (t i.castSucc) (t i.succ) := by
    intro k
    induction k with
    | zero =>
      intro hk s hs
      have hzero : t (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = a := hta
      have hsa : s = a := le_antisymm (hzero ▸ hs.2) hs.1
      let i : Fin m := ⟨0, hm⟩
      refine ⟨i, ?_, ?_⟩
      · change t 0 ≤ s
        rw [hta, hsa]
      · rw [hsa]
        exact hta ▸ ht (Fin.zero_le i.succ)
    | succ k ih =>
      intro hk s hs
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      by_cases hsc : s ≤ t ⟨k, Nat.lt_succ_of_le hk'⟩
      · exact ih hk' s ⟨hs.1, hsc⟩
      · let i : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
        exact ⟨i, (lt_of_not_ge hsc).le, hs.2⟩
  apply hcover m le_rfl s
  change s ∈ Icc a (t (Fin.last m))
  simpa only [htb] using hs
set_option maxHeartbeats 1000000 in
theorem lwb {X : Type*}
    (Sol : ℝ → ℝ → (ℝ → X) → Prop) (doB : ijb Sol)
    {a b : ℝ} {m : ℕ} (hm : 0 < m)
    (t : Fin (m + 1) → ℝ) (l r : Fin m → ℝ)
    (ht : Monotone t) (hta : t 0 = a) (htb : t (Fin.last m) = b)
    (aiE : ∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧
      l i ≤ t i.castSucc ∧ t i.succ ≤ r i)
    (hunique : ∀ i {f g : ℝ → X}, Sol (l i) (r i) f → Sol (l i) (r i) g →
      ∀ s ∈ Icc (l i) (r i), f s = g s → EqOn f g (Icc (l i) (r i)))
    {f g : ℝ → X} (hf : Sol a b f) (hg : Sol a b g) (oC : f a = g a) :
    EqOn f g (Icc a b) := by
  have hstep : ∀ k (hk : k < m), EqOn f g (Icc (l ⟨k, hk⟩) (r ⟨k, hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      let i : Fin m := ⟨0, hk⟩
      obtain ⟨hal, hlr, hrb, hlt, htr⟩ := aiE i
      apply hunique i (doB.restrict hal hlr hrb hf) (doB.restrict hal hlr hrb hg)
        (t i.castSucc) ⟨hlt, (ht (show i.castSucc ≤ i.succ from Nat.le_succ i.val)).trans htr⟩
      change f (t 0) = g (t 0)
      rw [hta]
      exact oC
    | succ k ih =>
      intro hk
      have hk' : k < m := (Nat.lt_succ_self k).trans hk
      let i : Fin m := ⟨k + 1, hk⟩
      let j : Fin m := ⟨k, hk'⟩
      obtain ⟨hal, hlr, hrb, hlt, htr⟩ := aiE i
      obtain ⟨hjal, hjlr, hjrb, hjlt, yZj⟩ := aiE j
      apply hunique i (doB.restrict hal hlr hrb hf) (doB.restrict hal hlr hrb hg)
        (t i.castSucc) ⟨hlt, (ht (show i.castSucc ≤ i.succ from Nat.le_succ i.val)).trans htr⟩
      change f (t j.succ) = g (t j.succ)
      exact ih hk' ⟨hjlt.trans (ht (show j.castSucc ≤ j.succ from Nat.le_succ j.val)), yZj⟩
  intro s hs
  obtain ⟨i, hi⟩ := yZi hm t ht hta htb hs
  obtain ⟨hal, hlr, hrb, hlt, htr⟩ := aiE i
  exact hstep i.val i.isLt ⟨hlt.trans hi.1, hi.2.trans htr⟩
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace PoincareMT.acL
theorem f0h {X ι : Type*}
    [Jg X] [Jf X] (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    {A B s : ℝ} (hs : s ∈ Ioo A B) (γ : ℝ → X) (hγ : Qq γ) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (c : Fin m → ι) (K : Fin m → Set X)
      (j : Fin m), Monotone t ∧ t 0 = A ∧ t (Fin.last m) = B ∧
      (∀ i, Qr (K i) ∧
        γ '' Icc (t i.castSucc) (t i.succ) ⊆ interior (K i) ∧ K i ⊆ U (c i)) ∧
      A < t j.castSucc ∧ t j.castSucc < s ∧ s < t j.succ ∧ t j.succ < B := by
  classical
  let R : Set (ℝ × ℝ) := {z | z.1 ≤ z.2 ∧ ∃ i K, Qr K ∧
    γ '' Icc z.1 z.2 ⊆ interior K ∧ K ⊆ U i}
  have partition (a b : ℝ) (hab : a ≤ b) :
      ∃ p : RelSeries R, p.head = a ∧ p.last = b := by
    have hlim : Jj (fun _ : ℕ ↦ γ) γ atTop (Icc a b) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact Eventually.of_forall (fun _ _ _ ↦ by simpa only [dist_self] using hε)
    obtain ⟨m, t, c, K, _, ht, hta, htb, hK, _⟩ :=
      foY U hU hcover hab γ hγ (fun _ ↦ γ) hlim
    let p : RelSeries R := ⟨m, t, fun i ↦ ⟨ht (Fin.castSucc_le_succ i),
      c i, K i, hK i⟩⟩
    exact ⟨p, hta, htb⟩
  obtain ⟨i, hi⟩ := hcover (γ s)
  obtain ⟨K, hK, hγK, hKU⟩ := exists_compact_between isCompact_singleton (hU i)
    (singleton_subset_iff.mpr hi)
  have hS : Ioo A B ∩ γ ⁻¹' interior K ∈ 𝓝 s :=
    (isOpen_Ioo.inter (isOpen_interior.preimage hγ)).mem_nhds
      ⟨hs, hγK (mem_singleton _)⟩
  obtain ⟨a, b, _, iEE, f1B⟩ := exists_Icc_mem_subset_of_mem_nhds hS
  have hsab : s ∈ Ioo a b := by
    simpa only [interior_Icc] using (mem_interior_iff_mem_nhds.mpr iEE)
  have hab : a < b := hsab.1.trans hsab.2
  have hAa : A < a := (f1B ⟨le_rfl, hab.le⟩).1.1
  have hbB : b < B := (f1B ⟨hab.le, le_rfl⟩).1.2
  have miW : γ '' Icc a b ⊆ interior K := by
    rintro _ ⟨z, hz, rfl⟩
    exact (f1B hz).2
  obtain ⟨p, hpA, hpa⟩ := partition A a hAa.le
  obtain ⟨q, hqb, hqB⟩ := partition b B hbB.le
  have hstep : (p.last, b) ∈ R := by
    change p.last ≤ b ∧ ∃ c C, Qr C ∧
      γ '' Icc p.last b ⊆ interior C ∧ C ⊆ U c
    rw [hpa]
    exact ⟨hab.le, i, K, hK, miW, hKU⟩
  let p' := p.snoc b hstep
  have eN4 : p'.last = q.head := by
    rw [show p'.last = b from RelSeries.last_snoc p b hstep, hqb]
  let r := p'.smash q eN4
  let j : Fin r.length := (Fin.last p.length).castAdd q.length
  have hja : r j.castSucc = a := by
    rw [show r j.castSucc = p' (Fin.last p.length).castSucc from
      RelSeries.smash_castAdd eN4 (Fin.last p.length)]
    exact (RelSeries.snoc_castSucc p b hstep (Fin.last p.length)).trans hpa
  have hjb : r j.succ = b := by
    rw [show r j.succ = p' (Fin.last p.length).succ from
      RelSeries.smash_succ_castAdd eN4 (Fin.last p.length)]
    simpa [p', RelSeries.last] using (RelSeries.last_snoc p b hstep)
  choose c C hC using fun i : Fin r.length ↦ (r.step i).2
  refine ⟨r.length, r, c, C, j, ?_, ?_, ?_, hC, ?_⟩
  · exact Fin.monotone_iff_le_succ.mpr (fun i ↦ (r.step i).1)
  · change r.head = A
    simpa only [r, RelSeries.head_smash, p', RelSeries.head_snoc] using hpA
  · change r.last = B
    simpa only [r, RelSeries.last_smash] using hqB
  · simpa only [hja, hjb] using And.intro hAa (And.intro hsab.1 (And.intro hsab.2 hbB))
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff ENNReal
namespace PoincareMT.acL
variable {E : Type*} [Qc E] [Qh ℝ E] [Jd E]
theorem yX5 {a b : ℝ} (w : axc E a b)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ q : ℝ → E, Qu ℝ ∞ q ∧ Qm q ∧
      tsupport q ⊆ Ioo a b ∧ MemLp q 2 (volume.restrict (Icc a b)) ∧
      eLpNorm ((w : ℝ → E) - q) 2 (volume.restrict (Icc a b)) ≤ ε := by
  let U := Ioo a b
  let μ := volume.restrict (Icc a b)
  let ν : Measure U := volume.comap (Subtype.val : U → ℝ)
  letI : Jf U := isOpen_Ioo.locallyCompactSpace
  letI : ν.Regular := Measure.Regular.comap' volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have he : MeasurableEmbedding (Subtype.val : U → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  have hmap : ν.map (Subtype.val : U → ℝ) = μ := by
    dsimp only [ν, μ, U]
    rw [map_comap_subtype_coe measurableSet_Ioo, restrict_Ioo_eq_restrict_Icc]
  have hw : MemLp (fun x : U ↦ w x) 2 ν := by
    apply he.memLp_map_measure_iff.mp
    rw [hmap]
    exact Lp.memLp w
  have kF : ε / 2 ≠ 0 := by simpa using hε
  obtain ⟨g, fpU, mi3, bK4, hgLp⟩ :=
    hw.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) kF
  let H : ℝ → E := (Subtype.val : U → ℝ).extend g 0
  have biK : Qq H :=
    HasCompactSupport.continuous_extend_zero isOpen_Ioo bK4 fpU
  have cZe : Qm H := fpU.extend_zero continuous_subtype_val
  have mi4 : tsupport H ⊆ Ioo a b :=
    (fpU.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  have mi5 : eLpNorm ((w : ℝ → E) - H) 2 μ ≤ ε / 2 := by
    rw [← hmap, he.eLpNorm_map_measure]
    convert mi3 using 1
    congr 1
    funext x
    simp only [H, Function.comp_def, Pi.sub_apply,
      Subtype.val_injective.extend_apply]
  have hfinite : μ univ ^ (1 / (2 : ℝ≥0∞).toReal) ≠ (⊤ : ℝ≥0∞) := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    exact measure_ne_top _ _
  obtain ⟨δ, hδ, cO8⟩ := ENNReal.exists_nnreal_pos_mul_lt hfinite kF
  obtain ⟨q, hq, eIH, iEF⟩ := biK.exists_contDiff_approx ⊤
    (ε := fun _ ↦ (δ : ℝ)) continuous_const (fun _ ↦ hδ)
  have iEG : Qm q := cZe.mono iEF
  have bVQ : MemLp q 2 μ := hq.continuous.memLp_of_hasCompactSupport iEG
  have hsmooth : eLpNorm (H - q) 2 μ ≤ ε / 2 := by
    apply le_trans (eLpNorm_sub_le_of_dist_bdd μ (by norm_num) MeasurableSet.univ
      (show (0 : ℝ) ≤ δ from δ.coe_nonneg)
      (fun x ↦ by simpa only [dist_comm] using (eIH x).le)
      (subset_univ _) (subset_univ _))
    simpa only [ENNReal.ofReal_coe_nnreal] using cO8.le
  refine ⟨q, hq, iEG, (closure_mono iEF).trans mi4, bVQ, ?_⟩
  have hsum : (w : ℝ → E) - q = ((w : ℝ → E) - H) + (H - q) := by
    abel
  rw [hsum]
  apply (eLpNorm_add_le ((Lp.memLp w).aestronglyMeasurable.sub
      biK.aestronglyMeasurable) (biK.aestronglyMeasurable.sub
      hq.continuous.aestronglyMeasurable) (by norm_num)).trans
  simpa only [ENNReal.add_halves] using add_le_add mi5 hsmooth
theorem yX6 {a b : ℝ} (w : axc E a b) :
    ∃ (q : ℕ → ℝ → E) (bVQ : ∀ k, MemLp (q k) 2 (volume.restrict (Icc a b))),
      (∀ k, Qu ℝ ∞ (q k) ∧ Qm (q k) ∧ tsupport (q k) ⊆ Ioo a b) ∧
      Tendsto (fun k ↦ (bVQ k).toLp (q k)) atTop (𝓝 w) := by
  have he (k : ℕ) : 0 < (1 / ((k : ℝ) + 1)) := by positivity
  choose q hq hqc hqs bVQ yJ using fun k : ℕ ↦
    yX5 w (ENNReal.ofReal_ne_zero_iff.mpr (he k))
  refine ⟨q, bVQ, fun k ↦ ⟨hq k, hqc k, hqs k⟩, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have cQ : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  filter_upwards [cQ] with k hk
  apply lt_of_le_of_lt _ hk
  rw [dist_comm, Lp.dist_def]
  have heq : eLpNorm ((w : ℝ → E) - ((bVQ k).toLp (q k) : ℝ → E)) 2
      (volume.restrict (Icc a b)) =
      eLpNorm ((w : ℝ → E) - q k) 2 (volume.restrict (Icc a b)) := by
    apply eLpNorm_congr_ae
    exact Filter.EventuallyEq.sub Filter.EventuallyEq.rfl (bVQ k).coeFn_toLp
  rw [heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (yJ k)).trans_eq
    (ENNReal.toReal_ofReal (he k).le)
noncomputable def iEH {a b : ℝ} : axc E a b →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).lpPairing (volume.restrict (Icc a b)) 2 2
    (Lp.const 2 (volume.restrict (Icc a b)) (1 : ℝ))
theorem qci {a b : ℝ} (hab : a ≤ b) (w : axc E a b) :
    iEH w = ∫ s in a..b, w s := by
  rw [iEH, ContinuousLinearMap.lpPairing_eq_integral,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞))
    (μ := volume.restrict (Icc a b)) (c := (1 : ℝ))] with s hs
  simp only [ContinuousLinearMap.lsmul_apply, hs, Function.const_apply, one_smul]
theorem j2c {a b : ℝ} (hab : a < b) :
    ∃ β : ℝ → ℝ, Qu ℝ ∞ β ∧ Qm β ∧
      tsupport β ⊆ Ioo a b ∧ (∫ s in a..b, β s) = 1 := by
  let c : ℝ := (a + b) / 2
  let f : ContDiffBump c := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hsupp : tsupport (f.normed volume) ⊆ Ioo a b := by
    rw [f.tsupport_normed_eq]
    intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
    change -((b - a) / 4) ≤ s - (a + b) / 2 ∧
      s - (a + b) / 2 ≤ (b - a) / 4 at hs
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, hsupp, ?_⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    ((subset_tsupport _).trans (hsupp.trans Ioo_subset_Ioc_self))]
  exact f.integral_normed
theorem yX7 {a b : ℝ} (hab : a < b)
    (w : axc E a b) :
    ∃ (d : ℕ → ℝ → E) (a6q : ∀ k, MemLp (d k) 2 (volume.restrict (Icc a b))),
      (∀ k, Qu ℝ ∞ (d k) ∧ Qm (d k) ∧ tsupport (d k) ⊆ Ioo a b ∧
        (∫ s in a..b, d k s) = ∫ s in a..b, w s) ∧
      Tendsto (fun k ↦ (a6q k).toLp (d k)) atTop (𝓝 w) := by
  classical
  obtain ⟨q, bVQ, hq, hlim⟩ := yX6 w
  obtain ⟨β, hβ, hβc, hβs, iEI⟩ := j2c hab
  let μ := volume.restrict (Icc a b)
  have eXn : MemLp β 2 μ := hβ.continuous.memLp_of_hasCompactSupport hβc
  let v : ℕ → axc E a b := fun k ↦ (bVQ k).toLp (q k)
  let Δ : ℕ → E := fun k ↦ iEH (w - v k)
  let d : ℕ → ℝ → E := fun k s ↦ q k s + β s • Δ k
  let L : E →L[ℝ] axc E a b :=
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip.compLpL₂ 2 μ).flip (eXn.toLp β)
  have hL (z : E) : (L z : ℝ → E) =ᵐ[μ] fun s ↦ β s • z := by
    change (((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip z).compLp (eXn.toLp β) : ℝ → E)
      =ᵐ[μ] fun s ↦ β s • z
    filter_upwards [((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip z).coeFn_compLp
      (eXn.toLp β), eXn.coeFn_toLp] with s hL hs
    rw [hL, hs]
    rfl
  have hd (k : ℕ) : Qu ℝ ∞ (d k) :=
    (hq k).1.add (hβ.smul contDiff_const)
  have hdc (k : ℕ) : Qm (d k) :=
    (hq k).2.1.add (hβc.smul_right (f' := fun _ ↦ Δ k))
  have hds (k : ℕ) : tsupport (d k) ⊆ Ioo a b := by
    apply (tsupport_add (q k) (fun s ↦ β s • Δ k)).trans
    exact union_subset (hq k).2.2 ((tsupport_smul_subset_left β (fun _ ↦ Δ k)).trans hβs)
  have a6q (k : ℕ) : MemLp (d k) 2 μ :=
    (hd k).continuous.memLp_of_hasCompactSupport (hdc k)
  have b4M (k : ℕ) : (a6q k).toLp (d k) = v k + L (Δ k) := by
    apply Lp.ext
    filter_upwards [(a6q k).coeFn_toLp, Lp.coeFn_add (v k) (L (Δ k)),
      (bVQ k).coeFn_toLp, hL (Δ k)] with s hd' hsum hq' hL'
    rw [hd', hsum]
    dsimp only [Pi.add_apply, v]
    rw [hq', hL']
  have hΔ (k : ℕ) : Δ k = (∫ s in a..b, w s) - (∫ s in a..b, q k s) := by
    change iEH (w - v k) = _
    rw [map_sub, qci hab.le, qci hab.le]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hab.le]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (bVQ k).coeFn_toLp
  refine ⟨d, a6q, ?_, ?_⟩
  · intro k
    refine ⟨hd k, hdc k, hds k, ?_⟩
    change (∫ s in a..b, q k s + β s • Δ k) = _
    rw [intervalIntegral.integral_add (f := q k) (g := fun s ↦ β s • Δ k)
        ((hq k).1.continuous.intervalIntegrable a b)
        ((hβ.continuous.smul (continuous_const (y := Δ k))).intervalIntegrable a b),
      intervalIntegral.integral_smul_const, iEI, one_smul, hΔ]
    abel
  · have mi6 : Tendsto Δ atTop (𝓝 (0 : E)) := by
      simpa only [Δ, v, Function.comp_def, sub_self, map_zero] using
        iEH.continuous.tendsto (w - w) |>.comp
        (tendsto_const_nhds.sub hlim)
    have mi7 := L.continuous.tendsto 0 |>.comp mi6
    simpa only [b4M, v, Function.comp_def, map_zero, add_zero] using hlim.add mi7
theorem yX8 {a b : ℝ}
    (v : ℕ → axc E a b) (w : axc E a b)
    (hlim : Tendsto v atTop (𝓝 w)) :
    Jj (fun k t ↦ ∫ s in a..t, v k s)
      (fun t ↦ ∫ s in a..t, w s) atTop (Icc a b) := by
  let μ := volume.restrict (Icc a b)
  let B : axc ℝ a b →L[ℝ] axc E a b →L[ℝ] E :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).lpPairing μ 2 2
  let c : axc ℝ a b := Lp.const 2 μ (1 : ℝ)
  let e (t : ℝ) : axc ℝ a b :=
    indicatorConstLp 2 (s := Icc a t) measurableSet_Icc (measure_ne_top _ _) (1 : ℝ)
  have he (t : ℝ) : ‖e t‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := μ)
      (s := Icc a t) (hs := measurableSet_Icc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
      Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))] with s hs hc
    rw [hs, hc]
    by_cases hst : s ∈ Icc a t <;> simp [hst]
  have hBe (t : ℝ) (ht : t ∈ Icc a b) (z : axc E a b) :
      B (e t) z = ∫ s in a..t, z s := by
    rw [show B (e t) z = ∫ s, (e t s) • z s ∂μ from
      ContinuousLinearMap.lpPairing_eq_integral
        (B := ContinuousLinearMap.lsmul ℝ ℝ (E := E)) _ _]
    calc
      _ = ∫ s, (Icc a t).indicator (fun s ↦ z s) s ∂μ := by
        apply integral_congr_ae
        filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := μ)
          (s := Icc a t) (hs := measurableSet_Icc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
          with s hs
        rw [hs]
        by_cases hst : s ∈ Icc a t <;> simp [hst]
      _ = ∫ s in a..t, z s := by
        rw [integral_indicator measurableSet_Icc]
        change (∫ s in Icc a t, z s ∂volume.restrict (Icc a b)) = _
        rw [Measure.restrict_restrict_of_subset (Icc_subset_Icc_right ht.2),
          integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]
  have zL : Tendsto (fun k ↦ (‖B‖ * ‖c‖) * ‖v k - w‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := ‖B‖ * ‖c‖)).mul
        (hlim.sub (tendsto_const_nhds (x := w))).norm
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [zL.eventually (gt_mem_nhds hε)] with k hk t ht
  rw [dist_eq_norm, ← hBe t ht, ← hBe t ht, ← map_sub]
  have hbound := (B (e t)).le_opNorm (w - v k)
  apply lt_of_le_of_lt _ hk
  calc
    ‖B (e t) (w - v k)‖ ≤ ‖B (e t)‖ * ‖w - v k‖ := hbound
    _ ≤ (‖B‖ * ‖c‖) * ‖v k - w‖ := by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right
        ((B.le_opNorm (e t)).trans (mul_le_mul_of_nonneg_left (he t) (norm_nonneg B)))
        (norm_nonneg _)
theorem gMn {d f : ℝ → E}
    (hf : ∀ s, Qn f (d s) s) {t : ℝ} (ht : t ∉ tsupport d) :
    f =ᶠ[𝓝 t] fun _ ↦ f t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport d).isOpen_compl.mem_nhds ht)
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  apply Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
    (fun r _ ↦ (hf r).differentiableAt.differentiableWithinAt) _ hs (Metric.mem_ball_self hε)
  intro r hr
  rw [(hf r).deriv]
  exact image_eq_zero_of_notMem_tsupport (hball hr)
theorem j2d {a b : ℝ} {d f : ℝ → E}
    (hd : Qq d) (hf : ∀ s, Qn f (d s) s)
    (hsupport : tsupport d ⊆ Ioo a b) {s : ℝ} (hs : s ≤ a) : f s = f a := by
  have hint : (∫ r in a..s, d r) = 0 := by
    calc
      _ = ∫ r in a..s, (0 : E) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_ge hs] at hr
        exact image_eq_zero_of_notMem_tsupport
          (fun h ↦ (not_lt_of_ge hr.2) (hsupport h).1)
      _ = 0 := intervalIntegral.integral_zero
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hf r) (hd.intervalIntegrable a s)] at hint
  exact sub_eq_zero.mp hint
theorem j2e {a b : ℝ} {d f : ℝ → E}
    (hd : Qq d) (hf : ∀ s, Qn f (d s) s)
    (hsupport : tsupport d ⊆ Ioo a b) {s : ℝ} (hs : b ≤ s) : f s = f b := by
  have hint : (∫ r in b..s, d r) = 0 := by
    calc
      _ = ∫ r in b..s, (0 : E) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hs] at hr
        exact image_eq_zero_of_notMem_tsupport
          (fun h ↦ (not_lt_of_ge hr.1) (hsupport h).2)
      _ = 0 := intervalIntegral.integral_zero
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hf r) (hd.intervalIntegrable b s)] at hint
  exact sub_eq_zero.mp hint
theorem yX9 {a b : ℝ} (hab : a < b)
    (u : ℝ → E) (w : axc E a b)
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r) :
    ∃ (f d : ℕ → ℝ → E) (a6q : ∀ k, MemLp (d k) 2 (volume.restrict (Icc a b))),
      (∀ k, Qu ℝ ∞ (f k) ∧ f k a = u a ∧ f k b = u b ∧
        (∀ s, Qn (f k) (d k s) s) ∧
        (f k =ᶠ[𝓝 a] fun _ ↦ u a) ∧ (f k =ᶠ[𝓝 b] fun _ ↦ u b) ∧
        (∀ s, s ≤ a → f k s = u a) ∧ (∀ s, b ≤ s → f k s = u b)) ∧
      Jj f u atTop (Icc a b) ∧
      Tendsto (fun k ↦ (a6q k).toLp (d k)) atTop (𝓝 w) := by
  classical
  obtain ⟨d, a6q, hd, hlim⟩ := yX7 hab w
  choose f hf hfa hfb hfderiv using fun k ↦
    j2f hab (u a) (u b) (d k) (hd k).1
  have bn1 (k : ℕ) : u b - u a - ∫ r in a..b, d k r = 0 := by
    rw [(hd k).2.2.2, anz b ⟨hab.le, le_rfl⟩]
    abel
  have hderiv (k : ℕ) (s : ℝ) : Qn (f k) (d k s) s := by
    simpa only [bn1, smul_zero, add_zero] using hfderiv k s
  have hrep (k : ℕ) (t : ℝ) : f k t = u a + ∫ s in a..t, d k s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv k s) ((hd k).1.continuous.intervalIntegrable a t), hfa]
    abel
  refine ⟨f, d, a6q, ?_, ?_, hlim⟩
  · intro k
    refine ⟨hf k, hfa k, hfb k, hderiv k, ?_, ?_, ?_, ?_⟩
    · simpa only [hfa] using gMn (hderiv k)
        (fun h ↦ (lt_irrefl a) ((hd k).2.2.1 h).1)
    · simpa only [hfb] using gMn (hderiv k)
        (fun h ↦ (lt_irrefl b) ((hd k).2.2.1 h).2)
    · intro s hs
      exact (j2d (hd k).1.continuous (hderiv k)
        (hd k).2.2.1 hs).trans (hfa k)
    · intro s hs
      exact (j2e (hd k).1.continuous (hderiv k)
        (hd k).2.2.1 hs).trans (hfb k)
  · have hL := yX8 (fun k ↦ (a6q k).toLp (d k)) w hlim
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hL ε hε] with k hk t ht
    rw [hrep, anz t ht, dist_add_left]
    have heq : (∫ s in a..t, ((a6q k).toLp (d k)) s) = ∫ s in a..t, d k s := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1]
      exact ae_mono (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) (a6q k).coeFn_toLp
    simpa only [heq] using hk t ht
end PoincareMT.acL
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.aun
  (fic)
end PoincareMT.acL
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace PoincareMT.xT
variable {E : Type*} [Qc E] [Qh ℝ E]
theorem lwA
    (a ξ : ℝ → E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (S : E → ℝ)
    (ha : Qo ℝ ∞ a 0) (hξ : Qo ℝ ∞ ξ 0)
    (hG : Qo ℝ ∞ G (a 0)) (hS : Qo ℝ ∞ S (a 0))
    (hpos : ∀ v : E, v ≠ 0 → 0 < G (a 0) v v)
    (ha0 : deriv a 0 = 0)
    (hR0 : deriv (fun r ↦ G (a r) (ξ r) + fderiv ℝ S (a r)) 0 = 0) :
    deriv ξ 0 = 0 := by
  have haD := (ha.differentiableAt (by simp)).hasDerivAt
  have hξD := (hξ.differentiableAt (by simp)).hasDerivAt
  have hGa : Qn (fun r ↦ G (a r)) 0 0 := by
    simpa only [Function.comp_def, ha0, map_zero] using
      (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) haD
  have hDS : Qw ℝ (fderiv ℝ S) (a 0) :=
    (hS.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hSa : Qn (fun r ↦ fderiv ℝ S (a r)) 0 0 := by
    simpa only [Function.comp_def, ha0, map_zero] using
      hDS.hasFDerivAt.comp_hasDerivAt (0 : ℝ) haD
  have hRP : Qn (fun r ↦ G (a r) (ξ r) + fderiv ℝ S (a r))
      (G (a 0) (deriv ξ 0)) 0 := by
    convert! (hGa.clm_apply hξD).add hSa using 1 <;>
      simp only [ContinuousLinearMap.zero_apply, zero_add, add_zero, Pi.add_def]
  have hzero : G (a 0) (deriv ξ 0) = 0 := hRP.deriv.symm.trans hR0
  by_contra hne
  have hdiag : G (a 0) (deriv ξ 0) (deriv ξ 0) = 0 :=
    congrArg (fun L : E →L[ℝ] ℝ ↦ L (deriv ξ 0)) hzero
  exact (hpos (deriv ξ 0) hne).ne' hdiag
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
theorem lt0 (f g : ℝ → ℝ) (c x : ℝ)
    (hf : Qo ℝ ∞ f x) (hg : Qo ℝ ∞ g x)
    (hmin : IsLocalMin (fun t ↦ f t - c * g t) x) :
    c * deriv (deriv g) x ≤ deriv (deriv f) x := by
  have hfn : ∀ᶠ t in 𝓝 x, Qw ℝ f t :=
    ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun t ht ↦ ht.differentiableAt (by simp))
  have hgn : ∀ᶠ t in 𝓝 x, Qw ℝ g t :=
    ((hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun t ht ↦ ht.differentiableAt (by simp))
  have fO : deriv (fun t ↦ f t - c * g t) =ᶠ[𝓝 x]
      (fun t ↦ deriv f t - c * deriv g t) := by
    filter_upwards [hfn, hgn] with t hft hgt
    exact (hft.hasDerivAt.sub (hgt.hasDerivAt.const_mul c)).deriv
  have hdf := ((hf.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hdg := ((hg.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have kJ : deriv (fun t ↦ deriv f t - c * deriv g t) x =
      deriv (deriv f) x - c * deriv (deriv g) x := (hdf.sub (hdg.const_mul c)).deriv
  have hpos := gGi (fun t ↦ f t - c * g t) x
    (hf.continuousAt.sub (continuousAt_const.mul hg.continuousAt)) hmin
  rw [fO.deriv_eq, kJ] at hpos
  exact sub_nonneg.mp hpos
end PoincareMT.xT
end
section
open scoped ContDiff Topology intervalIntegral
open Set Filter
namespace PoincareMT.xT
variable {E : Type} [Qc E] [Qh ℝ E]
  [FiniteDimensional ℝ E]
theorem qgk (f : E × ℝ → ℝ)
    (U : Set (E × ℝ)) (hU : IsOpen U) (hf : Qf ℝ ∞ f U)
    (z0 : E × ℝ) (ahG : ∀ r ∈ Set.Icc (0 : ℝ) 1, (z0.1, z0.2 * r) ∈ U) :
    Qo ℝ ∞ (fun z : E × ℝ ↦ ∫ s in 0..z.2, f (z.1, s)) z0 := by
  let K : Set (E × ℝ) := (fun r : ℝ ↦ (z0.1, z0.2 * r)) '' Set.Icc 0 1
  have hK : Qr K := isCompact_Icc.image
    (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hKU : K ⊆ U := by
    rintro _ ⟨r, hr, rfl⟩
    exact ahG r hr
  obtain ⟨g, V, hg, hV, hKV, _, hgf⟩ :=
    y8X U K hU hK hKU f hf
  have iJ : ∀ᶠ z : E × ℝ in 𝓝 z0,
      ∀ r ∈ Set.Icc (0 : ℝ) 1, (z.1, z.2 * r) ∈ V := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hcont : Qq (fun w : (E × ℝ) × ℝ ↦ (w.1.1, w.1.2 * w.2)) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.mul continuous_snd)
    exact hcont.continuousAt.preimage_mem_nhds
      (hV.mem_nhds (hKV ⟨r, hr, rfl⟩))
  have heq : (fun z : E × ℝ ↦ ∫ s in 0..z.2, f (z.1, s)) =ᶠ[𝓝 z0]
      (fun z : E × ℝ ↦ ∫ s in 0..z.2, g (z.1, s)) := by
    filter_upwards [iJ] with z hz
    rw [mlH (fun s ↦ f (z.1, s)) z.2,
      mlH (fun s ↦ g (z.1, s)) z.2]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [Set.uIcc_of_le zero_le_one] using hr
    exact (hgf (hz r hr')).symm
  exact (y8F g hg).contDiffAt.congr_of_eventuallyEq heq
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E V : Type*} [Qc E] [Qh ℝ E]
  [Qc V] [Qh ℝ V]
theorem y8O (f : E × ℝ → V) (x : E) (t : ℝ)
    (hf : Qw ℝ f (x, t)) :
    fderiv ℝ (fun y ↦ f (y, t)) x =
      (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have h := hf.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  convert h.fderiv using 1 <;> ext W <;> rfl
theorem qgd (f : E × ℝ → V) (U : Set (E × ℝ))
    (hU : IsOpen U) (hf : Qf ℝ ∞ f U) :
    Qf ℝ ∞ (fun z : E × ℝ ↦ fderiv ℝ (fun y ↦ f (y, z.2)) z.1) U := by
  have hD := (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inl ℝ E ℝ))
  apply hD.congr
  intro z hz
  exact y8O f z.1 z.2
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
theorem y8P (f : E × ℝ → V) (U : Set (E × ℝ))
    (hU : IsOpen U) (hf : Qf ℝ ∞ f U) :
    Qf ℝ ∞ (fun z : E × ℝ ↦ deriv (fun t ↦ f (z.1, t)) z.2) U := by
  have hD := (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((0, 1) : E × ℝ)))
  apply hD.congr
  intro z hz
  exact (((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
theorem y8Q (f : E × ℝ → V) (q : V)
    (hzero : ∀ x, f (x, 0) = q) (x : E) :
    fderiv ℝ (fun y ↦ f (y, 0)) x = 0 := by
  have heq : (fun y ↦ f (y, 0)) = fun _ ↦ q := funext hzero
  rw [heq]
  exact (hasFDerivAt_const (𝕜 := ℝ) q x).fderiv
set_option backward.isDefEq.respectTransparency false in
theorem y8R (f : E × ℝ → V) (U : Set (E × ℝ))
    (hU : IsOpen U) (hf : Qf ℝ ∞ f U)
    (hzero : ∀ x, (x, (0 : ℝ)) ∈ U) (L : E →L[ℝ] V)
    (nQ : ∀ x, Qn (fun t ↦ f (x, t)) (L x) 0) (x : E) :
    Qn (fun t ↦ fderiv ℝ (fun y ↦ f (y, t)) x) L 0 := by
  let B : E × ℝ → E →L[ℝ] V := fun z ↦ fderiv ℝ (fun y ↦ f (y, z.2)) z.1
  let G : ℝ × E → V := fun z ↦ f (z.2, z.1)
  have hB := qgd f U hU hf
  have hBa := hB.contDiffAt (hU.mem_nhds (hzero x))
  have hBt : Qw ℝ (fun t ↦ B (x, t)) 0 :=
    (hBa.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hGa (y : E) : Qo ℝ ∞ G (0, y) :=
    (hf.contDiffAt (hU.mem_nhds (hzero y))).comp (0, y)
      (contDiffAt_snd.prodMk contDiffAt_fst)
  have hVeq : (fun y ↦ fderiv ℝ G (0, y) (1, 0)) = fun y ↦ L y := by
    funext y
    have hd : Qn (fun t ↦ G (t, y)) (fderiv ℝ G (0, y) (1, 0)) 0 := by
      simpa only [Function.comp_def, id_eq] using
        ((hGa y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 y))
    exact hd.unique (nQ y)
  have akj : deriv (fun t ↦ B (x, t)) 0 = L := by
    ext W
    have htime := j29 G 0 x W (hGa x)
    rw [hVeq, L.fderiv] at htime
    have hagree : (fun t ↦ B (x, t) W) =ᶠ[𝓝 (0 : ℝ)]
        (fun t ↦ fderiv ℝ G (t, x) (0, W)) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hzero x))] with t ht
      have hGt : Qw ℝ G (t, x) :=
        ((hf.contDiffAt (hU.mem_nhds ht)).comp (t, x)
          (contDiffAt_snd.prodMk contDiffAt_fst)).differentiableAt (by simp)
      change fderiv ℝ (fun y ↦ G (t, y)) x W = _
      rw [b4S G t x hGt]
      rfl
    have adD := htime.congr_of_eventuallyEq hagree
    have hvalue := hBt.hasDerivAt.clm_apply (hasDerivAt_const 0 W)
    simpa only [map_zero, add_zero] using hvalue.unique adD
  exact hBt.hasDerivAt.congr_deriv akj
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M] {g : RiemannianMetric n M}
theorem y7h (D : aO g) {ι : Type*} (S : Finset ι)
    (σ : ι → (q : M) → Qd (𝓡 n) q) (q : M)
    (hσ : ∀ i ∈ S, Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (σ i)) q)
    (X : Qd (𝓡 n) q) :
    D.connection (fun x ↦ ∑ i ∈ S, σ i x) q X = ∑ i ∈ S, D.connection (σ i) q X := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact congrArg (fun f : (x : M) → Qd (𝓡 n) x →L[ℝ]
        Qd (𝓡 n) x ↦ f q X) D.connection.zero
  | insert a S ha ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hσ
      simp only [Finset.sum_insert ha]
      change D.connection (σ a + (fun x ↦ ∑ i ∈ S, σ i x)) q X = _
      rw [D.connection.isCovariantDerivativeOnUniv.add hσ.1
        (MDifferentiableAt.sum_section hσ.2)]
      simp only [add_apply]
      rw [ih hσ.2]
theorem mlc (D : aO g) {ι : Type*} [Fintype ι]
    (σ : (q : M) → Qd (𝓡 n) q)
    (frame : ι → (q : M) → Qd (𝓡 n) q) (c : ι → M → ℝ)
    (q : M) (X : Qd (𝓡 n) q)
    (hσ : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% σ) q)
    (hframe : ∀ i, Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (frame i)) q)
    (hc : ∀ i, Qk (𝓡 n) (𝓘(ℝ, ℝ)) (c i) q)
    (heq : σ =ᶠ[𝓝 q] (fun x ↦ ∑ i, c i x • frame i x)) :
    D.connection σ q X =
      ∑ i, (c i q • D.connection (frame i) q X +
        mvfderiv (𝓡 n) (c i) q X • frame i q) := by
  have hterm (i : ι) := (hc i).smul_section (hframe i)
  have hcongr := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hσ (MDifferentiableAt.sum_section (fun i _ ↦ hterm i)) (by simp) heq
  rw [hcongr, y7h D Finset.univ _ q (fun i _ ↦ hterm i)]
  apply Finset.sum_congr rfl
  intro i _
  change D.connection ((c i) • frame i) q X = _
  rw [D.connection.isCovariantDerivativeOnUniv.leibniz (hframe i) (hc i)]
  rfl
theorem y7f (D : aO g) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n))) (p q : M)
    (hq : q ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) p).baseSet)
    (σ : (x : M) → Qd (𝓡 n) x)
    (hσ : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% σ) q)
    (X : Qd (𝓡 n) q) :
    let e := trivializationAt (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) p
    D.connection σ q X = ∑ i,
      ((e.localFrameCoeff (𝓡 n) b i q (σ q)) • D.connection (e.localFrame b i) q X +
        mvfderiv (𝓡 n) (fun x ↦ e.localFrameCoeff (𝓡 n) b i x (σ x)) q X •
          e.localFrame b i q) := by
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qd (𝓡 n) : M → Type _) p
  apply mlc D σ (e.localFrame b)
    (fun i x ↦ e.localFrameCoeff (𝓡 n) b i x (σ x)) q X hσ
  · intro i
    exact (contMDiffAt_localFrame_of_mem 1 e b i hq).mdifferentiableAt (by simp)
  · intro i
    exact mdifferentiableAt_localFrameCoeff b hq hσ i
  · exact e.eventually_eq_localFrame_sum_coeff_smul b hq
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M]
theorem qex {g : RiemannianMetric n M} (D : aO g)
    (x : M) (X Y Z : (y : M) → Qd (𝓡 n) y)
    (hX : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% X) x)
    (hY : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Y) x)
    (hZ : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% Z) x) :
    2 * g.inner x (D.connection Y x (X x)) (Z x) =
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Z y)) x (Y x) -
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) +
      g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
      g.inner x (VectorField.mlieBracket (𝓡 n) Y Z x) (X x) -
      g.inner x (VectorField.mlieBracket (𝓡 n) X Z x) (Y x) := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hA : mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) =
      g.inner x (D.connection Y x (X x)) (Z x) +
        g.inner x (Y x) (D.connection Z x (X x)) :=
    D.a7t.mvfderiv_inner_eq X hY hZ
  have hB : mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Z y)) x (Y x) =
      g.inner x (D.connection X x (Y x)) (Z x) +
        g.inner x (X x) (D.connection Z x (Y x)) :=
    D.a7t.mvfderiv_inner_eq Y hX hZ
  have hC : mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) =
      g.inner x (D.connection X x (Z x)) (Y x) +
        g.inner x (X x) (D.connection Y x (Z x)) :=
    D.a7t.mvfderiv_inner_eq Z hX hY
  have hXY := congrArg (fun v ↦ g.inner x v (Z x))
    (D.connection.torsion_eq_zero_iff.mp D.aTg hX hY)
  have hYZ := congrArg (fun v ↦ g.inner x v (X x))
    (D.connection.torsion_eq_zero_iff.mp D.aTg hY hZ)
  have hXZ := congrArg (fun v ↦ g.inner x v (Y x))
    (D.connection.torsion_eq_zero_iff.mp D.aTg hX hZ)
  simp only [map_sub, ContinuousLinearMap.sub_apply] at hXY hYZ hXZ
  rw [g.symm x (Y x) (D.connection Z x (X x))] at hA
  rw [g.symm x (X x) (D.connection Z x (Y x))] at hB
  rw [g.symm x (X x) (D.connection Y x (Z x))] at hC
  linarith
end PoincareMT.xT
end
section
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Topology
open Filter
universe u v
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  {E : Type v} [Qc E] [Qh ℝ E]
local notation "C" => EuclideanSpace ℝ (Fin n)
theorem qeY (f : E × ℝ → M) (U : Set (E × ℝ))
    (hU : IsOpen U) (hf : Qi (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U)
    (x0 : E) (L c : ℝ) (hc : c ∈ Set.Ioo 0 L)
    (ahG : ∀ s ∈ Set.Icc 0 L, (x0, s) ∈ U) :
    let e := chartAt C (f (x0, c))
    ∃ (Φ : (E × C) × ℝ → M) (Ω : Set ((E × C) × ℝ)) (N : Set (E × C)),
      IsOpen Ω ∧ IsOpen N ∧ (x0, e (f (x0, c))) ∈ N ∧
      N ×ˢ Set.Icc 0 L ⊆ Ω ∧ Qi (𝓘(ℝ, (E × C) × ℝ)) (𝓡 n) ∞ Φ Ω ∧
      (∀ z ∈ N, z.2 ∈ e.target ∧ ∀ s ∈ Set.Icc 0 L, (z.1, s) ∈ U) ∧
      (∀ x y, Φ ((x, y), 0) = f (x, 0)) ∧
      (∀ x y, Φ ((x, y), L) = f (x, L)) ∧
      (∀ x y, Φ ((x, y), c) = e.symm y) ∧
      ∀ z ∈ N, ∀ s ∈ Set.Icc 0 L, Φ ((z.1, e (f (z.1, c))), s) = f (z.1, s) := by
  classical
  let e := chartAt C (f (x0, c))
  let a : E → C := fun x ↦ e (f (x, c))
  let D := U ∩ f ⁻¹' e.source
  have hD : IsOpen D := hf.continuousOn.isOpen_inter_preimage hU e.open_source
  have hxc : (x0, c) ∈ D :=
    ⟨ahG c (Set.Ioo_subset_Icc_self hc), mem_chart_source C (f (x0, c))⟩
  obtain ⟨V0, W0, hV0, f19, hW0, jqS, agg⟩ :=
    mem_nhds_prod_iff'.mp (hD.mem_nhds hxc)
  obtain ⟨r, hr, aQe⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hW0.inter isOpen_Ioo).mem_nhds (show c ∈ W0 ∩ Set.Ioo 0 L from ⟨jqS, hc⟩))
  have hrI : Set.Icc (c - r) (c + r) ⊆ W0 ∩ Set.Ioo 0 L := by
    simpa only [Real.closedBall_eq_Icc] using aQe
  have hrc : r < c := by
    have h := (hrI (show c - r ∈ Set.Icc (c - r) (c + r) from ⟨le_rfl, by linarith⟩)).2.1
    linarith
  have hcr : c + r < L :=
    (hrI (show c + r ∈ Set.Icc (c - r) (c + r) from ⟨by linarith, le_rfl⟩)).2.2
  have iJ : ∀ᶠ x in 𝓝 x0, ∀ s ∈ Set.Icc 0 L, (x, s) ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact hU.mem_nhds (ahG s hs)
  obtain ⟨V1, y9S, hV1, mlS⟩ := mem_nhds_iff.mp iJ
  let V := V0 ∩ V1
  have hV : IsOpen V := hV0.inter hV1
  have hxV : x0 ∈ V := ⟨f19, mlS⟩
  have kL (x : E) (hx : x ∈ V) (s : ℝ) (hs : s ∈ Set.Icc 0 L) : (x, s) ∈ U :=
    y9S hx.2 s hs
  have sW (x : E) (hx : x ∈ V) (s : ℝ) (hs : s ∈ Set.Icc (c - r) (c + r)) :
      (x, s) ∈ U ∧ f (x, s) ∈ e.source := agg ⟨hx.1, (hrI hs).1⟩
  have hcI : c ∈ Set.Icc (c - r) (c + r) := ⟨by linarith, by linarith⟩
  have hdis : Disjoint (Set.Ioo (c - r / 2) (c + r / 2))ᶜ ({c} : Set ℝ) := by
    apply Set.disjoint_left.mpr
    intro s hs heq
    rcases Set.mem_singleton_iff.mp heq with rfl
    exact hs ⟨by linarith, by linarith⟩
  obtain ⟨χ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, ℝ)) isOpen_Ioo.isClosed_compl isClosed_singleton hdis (n := ⊤)
  have bsI (s : ℝ) (hs : s ∉ Set.Ioo (c - r / 2) (c + r / 2)) : χ s = 0 := by
    have h : ∀ᶠ t in 𝓝 s, χ t = 0 :=
      (nhds_le_nhdsSet (show s ∈ (Set.Ioo (c - r / 2) (c + r / 2))ᶜ from hs)) hzero
    exact h.self_of_nhds
  have awy : χ c = 1 := by
    have h : ∀ᶠ t in 𝓝 c, χ t = 1 :=
      (nhds_le_nhdsSet (show c ∈ ({c} : Set ℝ) from Set.mem_singleton c)) hone
    exact h.self_of_nhds
  let k : (E × C) × ℝ → C := fun z ↦ e (f (z.1.1, z.2)) + χ z.2 • (z.1.2 - a z.1.1)
  let Φ : (E × C) × ℝ → M := fun z ↦
    if z.2 ∈ Set.Ioo (c - r) (c + r) then e.symm (k z) else f (z.1.1, z.2)
  let B : Set ((E × C) × ℝ) := (V ×ˢ Set.univ) ×ˢ Set.Ioo (c - r) (c + r)
  have hB : IsOpen B := (hV.prod isOpen_univ).prod isOpen_Ioo
  have hbase : Qi (𝓘(ℝ, (E × C) × ℝ)) (𝓡 n) ∞
      (fun z ↦ f (z.1.1, z.2)) B :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd).contMDiff.contMDiffOn
      (fun z hz ↦ (sW z.1.1 hz.1.1 z.2 (Set.Ioo_subset_Icc_self hz.2)).1)
  have jU : Qf ℝ ∞ (fun z : (E × C) × ℝ ↦ e (f (z.1.1, z.2))) B :=
    (contMDiffOn_chart.comp hbase
      (fun z hz ↦ (sW z.1.1 hz.1.1 z.2 (Set.Ioo_subset_Icc_self hz.2)).2)).contDiffOn
  have hac : Qf ℝ ∞ (fun z : (E × C) × ℝ ↦ a z.1.1) B := by
    have hfc : Qi (𝓘(ℝ, (E × C) × ℝ)) (𝓡 n) ∞
        (fun z ↦ f (z.1.1, c)) B :=
      hf.comp (contDiff_fst.fst.prodMk contDiff_const).contMDiff.contMDiffOn
        (fun z hz ↦ (sW z.1.1 hz.1.1 c hcI).1)
    exact (contMDiffOn_chart.comp hfc (fun z hz ↦ (sW z.1.1 hz.1.1 c hcI).2)).contDiffOn
  have hχ : Qu ℝ ∞ (fun z : (E × C) × ℝ ↦ χ z.2) :=
    χ.contMDiff.contDiff.comp contDiff_snd
  have hk : Qf ℝ ∞ k B :=
    jU.add (hχ.contDiffOn.smul (contDiff_fst.snd.contDiffOn.sub hac))
  let W := B ∩ k ⁻¹' e.target
  have hW : IsOpen W := hk.continuousOn.isOpen_inter_preimage hB e.open_target
  let A : Set ((E × C) × ℝ) := (Prod.fst ⁻¹' (V ×ˢ Set.univ)) ∩
    (fun z : (E × C) × ℝ ↦ (z.1.1, z.2)) ⁻¹' U
  have hA : IsOpen A := ((hV.prod isOpen_univ).preimage continuous_fst).inter
    (hU.preimage (continuous_fst.fst.prodMk continuous_snd))
  let O := A ∩ (Prod.snd ⁻¹' Set.Icc (c - r / 2) (c + r / 2))ᶜ
  have hO : IsOpen O := hA.inter (isClosed_Icc.preimage continuous_snd).isOpen_compl
  have hfO : Qi (𝓘(ℝ, (E × C) × ℝ)) (𝓡 n) ∞ Φ O := by
    have mlT : Qi (𝓘(ℝ, (E × C) × ℝ)) (𝓡 n) ∞
        (fun z ↦ f (z.1.1, z.2)) O :=
      hf.comp (contDiff_fst.fst.prodMk contDiff_snd).contMDiff.contMDiffOn (fun z hz ↦ hz.1.2)
    apply mlT.congr
    intro z hz
    change Φ z = f (z.1.1, z.2)
    by_cases hs : z.2 ∈ Set.Ioo (c - r) (c + r)
    · have hzχ : χ z.2 = 0 := bsI z.2 (fun ht ↦ hz.2 (Set.Ioo_subset_Icc_self ht))
      simp only [Φ, if_pos hs, k, hzχ, zero_smul, add_zero]
      exact e.left_inv (sW z.1.1 hz.1.1.1 z.2 (Set.Ioo_subset_Icc_self hs)).2
    · simp only [Φ, if_neg hs]
  have hfW : Qi (𝓘(ℝ, (E × C) × ℝ)) (𝓡 n) ∞ Φ W := by
    have hcomp := (contMDiffOn_chart_symm (I := 𝓡 n) (x := f (x0, c))).comp
      (hk.mono Set.inter_subset_left).contMDiffOn (fun z hz ↦ hz.2)
    apply hcomp.congr
    intro z hz
    simp only [Φ, if_pos hz.1.2, Function.comp_apply]
    rfl
  let Ω := O ∪ W
  have hΩ : IsOpen Ω := hO.union hW
  have hΦ : Qi (𝓘(ℝ, (E × C) × ℝ)) (𝓡 n) ∞ Φ Ω :=
    hfO.union_of_isOpen hfW hO hW
  have hcenter (s : ℝ) (hs : s ∈ Set.Icc 0 L) : ((x0, a x0), s) ∈ Ω := by
    by_cases hsb : s ∈ Set.Ioo (c - r) (c + r)
    · refine Or.inr ⟨⟨⟨hxV, Set.mem_univ _⟩, hsb⟩, ?_⟩
      change k ((x0, a x0), s) ∈ e.target
      simpa only [k, sub_self, smul_zero, add_zero] using
        e.map_source (sW x0 hxV s (Set.Ioo_subset_Icc_self hsb)).2
    · refine Or.inl ⟨⟨⟨hxV, Set.mem_univ _⟩, ahG s hs⟩, ?_⟩
      intro hsi
      apply hsb
      change s ∈ Set.Icc (c - r / 2) (c + r / 2) at hsi
      exact ⟨by linarith [hsi.1], by linarith [hsi.2]⟩
  have y9T : ∀ᶠ z : E × C in 𝓝 (x0, a x0), ∀ s ∈ Set.Icc 0 L, (z, s) ∈ Ω := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact hΩ.mem_nhds (hcenter s hs)
  obtain ⟨N0, bqs, hN0, y9U⟩ := mem_nhds_iff.mp y9T
  let N := N0 ∩ (V ×ˢ e.target)
  have mbK : a x0 ∈ e.target := e.map_source (mem_chart_source C (f (x0, c)))
  refine ⟨Φ, Ω, N, hΩ, hN0.inter (hV.prod e.open_target), ⟨y9U, hxV, mbK⟩,
    ?_, hΦ, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact bqs hz.1.1 z.2 hz.2
  · intro z hz
    exact ⟨hz.2.2, fun s hs ↦ kL z.1 hz.2.1 s hs⟩
  · intro x y
    have h0 : (0 : ℝ) ∉ Set.Ioo (c - r) (c + r) := by
      intro h
      linarith [h.1]
    simp only [Φ, if_neg h0]
  · intro x y
    have hL : L ∉ Set.Ioo (c - r) (c + r) := by
      intro h
      linarith [h.2]
    simp only [Φ, if_neg hL]
  · intro x y
    have hcc : c ∈ Set.Ioo (c - r) (c + r) := ⟨by linarith, by linarith⟩
    simp only [Φ, if_pos hcc, k, awy, one_smul, a, add_sub_cancel]
    rfl
  · intro z hz s _
    change Φ ((z.1, a z.1), s) = f (z.1, s)
    by_cases hsb : s ∈ Set.Ioo (c - r) (c + r)
    · simp only [Φ, if_pos hsb, k, sub_self, smul_zero, add_zero]
      exact e.left_inv (sW z.1 hz.2.1 s (Set.Ioo_subset_Icc_self hsb)).2
    · simp only [Φ, if_neg hsb]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Topology
open Set Filter
universe u v
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M]
  {P : Type v} [Qc P] [Qh ℝ P]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1200000 in
theorem y70
    (γ : P × ℝ → M) (D : Set (P × ℝ)) (hD : IsOpen D)
    (hγ : Qi (𝓘(ℝ, P × ℝ)) (𝓡 n) ∞ γ D)
    (a0 : P) (hI : ∀ r ∈ Set.Icc (0 : ℝ) 1, (a0, r) ∈ D) :
    let e := chartAt E (γ (a0, 1))
    ∃ (f : (P × E) × ℝ → M) (Ω : Set ((P × E) × ℝ))
        (V : Set (P × E)) (W : Set P),
      IsOpen Ω ∧ IsOpen V ∧ IsOpen W ∧ a0 ∈ W ∧
      (a0, e (γ (a0, 1))) ∈ V ∧ V ⊆ W ×ˢ e.target ∧
      V ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω ∧
      Qi (𝓘(ℝ, (P × E) × ℝ)) (𝓡 n) ∞ f Ω ∧
      (∀ a y, f ((a, y), 0) = γ (a, 0)) ∧
      (∀ a y, f ((a, y), 1) = e.symm y) ∧
      W ×ˢ Set.Icc (0 : ℝ) 1 ⊆ D ∧
      (∀ a ∈ W, (a, e (γ (a, 1))) ∈ V) ∧
      ∀ a ∈ W, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        f ((a, e (γ (a, 1))), r) = γ (a, r) := by
  classical
  let e := chartAt E (γ (a0, 1))
  let y0 : E := e (γ (a0, 1))
  let D0 := D ∩ γ ⁻¹' e.source
  have hD0 : IsOpen D0 := hγ.continuousOn.isOpen_inter_preimage hD e.open_source
  have ha1 : (a0, (1 : ℝ)) ∈ D0 :=
    ⟨hI 1 ⟨zero_le_one, le_rfl⟩, mem_chart_source E (γ (a0, 1))⟩
  have h1 : (1 : ℝ) ∈ (fun r : ℝ ↦ (a0, r)) ⁻¹' D0 := ha1
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hD0.preimage (continuous_const.prodMk continuous_id)).mem_nhds h1)
  obtain ⟨d, hld, hd1⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) hlu.1)
  have hd0 : 0 < d := (le_max_left 0 l).trans_lt hld
  have mlR : l < d := (le_max_right 0 l).trans_lt hld
  have htail : ∀ r ∈ Set.Icc d 1, (a0, r) ∈ D0 :=
    fun r hr ↦ hsub ⟨mlR.trans_le hr.1, hr.2.trans_lt hlu.2⟩
  have hdisjoint : Disjoint (Set.Iic d) ({1} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro r hr hr1
    exact (not_le_of_gt hd1) ((Set.mem_singleton_iff.mp hr1) ▸ hr)
  obtain ⟨χ, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, ℝ))
      isClosed_Iic isClosed_singleton hdisjoint (n := ⊤)
  have bsI (r : ℝ) (hr : r ≤ d) : χ r = 0 := by
    have h : ∀ᶠ t in 𝓝 r, χ t = 0 :=
      (nhds_le_nhdsSet (show r ∈ Set.Iic d from hr)) hzero
    exact h.self_of_nhds
  have awy : χ (1 : ℝ) = 1 := by
    have h : ∀ᶠ t in 𝓝 (1 : ℝ), χ t = 1 :=
      (nhds_le_nhdsSet (Set.mem_singleton 1)) hone
    exact h.self_of_nhds
  let k : (P × E) × ℝ → E := fun z ↦
    e (γ (z.1.1, z.2)) + χ z.2 • (z.1.2 - e (γ (z.1.1, 1)))
  let f : (P × E) × ℝ → M := fun z ↦
    if d < z.2 then e.symm (k z) else γ (z.1.1, z.2)
  let Ω0 : Set ((P × E) × ℝ) :=
    (fun z ↦ (z.1.1, z.2)) ⁻¹' D0 ∩ (fun z ↦ (z.1.1, (1 : ℝ))) ⁻¹' D0
  let Ω1 := Ω0 ∩ k ⁻¹' e.target
  let L : Set ((P × E) × ℝ) :=
    (fun z ↦ (z.1.1, z.2)) ⁻¹' D ∩ Prod.snd ⁻¹' Set.Iio d
  let Ω := L ∪ Ω1
  have hΩ0 : IsOpen Ω0 :=
    (hD0.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (hD0.preimage (continuous_fst.fst.prodMk continuous_const))
  have hbase : Qi (𝓘(ℝ, (P × E) × ℝ)) (𝓡 n) ∞
      (fun z ↦ γ (z.1.1, z.2)) Ω0 :=
    hγ.comp (contDiff_fst.fst.prodMk contDiff_snd).contMDiff.contMDiffOn
      (fun z hz ↦ hz.1.1)
  have j6 : Qi (𝓘(ℝ, (P × E) × ℝ)) (𝓡 n) ∞
      (fun z ↦ γ (z.1.1, 1)) Ω0 :=
    hγ.comp (contDiff_fst.fst.prodMk contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ hz.2.1)
  have jU : Qf ℝ ∞ (fun z : (P × E) × ℝ ↦ e (γ (z.1.1, z.2))) Ω0 :=
    (contMDiffOn_chart.comp hbase (fun z hz ↦ hz.1.2)).contDiffOn
  have hP3 : Qf ℝ ∞ (fun z : (P × E) × ℝ ↦ e (γ (z.1.1, 1))) Ω0 :=
    (contMDiffOn_chart.comp j6 (fun z hz ↦ hz.2.2)).contDiffOn
  have hχ : Qu ℝ ∞ (fun z : (P × E) × ℝ ↦ χ z.2) :=
    χ.contMDiff.contDiff.comp contDiff_snd
  have hk : Qf ℝ ∞ k Ω0 :=
    jU.add (hχ.contDiffOn.smul (contDiff_fst.snd.contDiffOn.sub hP3))
  have hΩ1 : IsOpen Ω1 := hk.continuousOn.isOpen_inter_preimage hΩ0 e.open_target
  have hL : IsOpen L := (hD.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
    (isOpen_Iio.preimage continuous_snd)
  have hfL : Qi (𝓘(ℝ, (P × E) × ℝ)) (𝓡 n) ∞ f L := by
    apply (hγ.comp (contDiff_fst.fst.prodMk contDiff_snd).contMDiff.contMDiffOn
      (fun z hz ↦ hz.1)).congr
    intro z hz
    have b93 : z.2 < d := hz.2
    simp only [f, if_neg (not_lt.mpr b93.le), Function.comp_apply]
  have hf1 : Qi (𝓘(ℝ, (P × E) × ℝ)) (𝓡 n) ∞ f Ω1 := by
    have hcomp := (contMDiffOn_chart_symm (I := 𝓡 n) (x := γ (a0, 1))).comp
      (hk.mono Set.inter_subset_left).contMDiffOn (fun z hz ↦ hz.2)
    apply hcomp.congr
    intro z hz
    change f z = e.symm (k z)
    by_cases hr : d < z.2
    · simp only [f, if_pos hr]
    · simp only [f, if_neg hr, k, bsI z.2 (le_of_not_gt hr), zero_smul, add_zero]
      exact (e.left_inv hz.1.1.2).symm
  have hΩ : IsOpen Ω := hL.union hΩ1
  have hf : Qi (𝓘(ℝ, (P × E) × ℝ)) (𝓡 n) ∞ f Ω :=
    hfL.union_of_isOpen hf1 hL hΩ1
  have ahG : ∀ r ∈ Set.Icc (0 : ℝ) 1, ((a0, y0), r) ∈ Ω := by
    intro r hr
    by_cases hrd : r < d
    · exact Or.inl ⟨hI r hr, hrd⟩
    · apply Or.inr
      have hr0 := htail r ⟨le_of_not_gt hrd, hr.2⟩
      refine ⟨⟨hr0, ha1⟩, ?_⟩
      change k ((a0, y0), r) ∈ e.target
      simpa only [k, y0, sub_self, smul_zero, add_zero] using e.map_source hr0.2
  have iJ : ∀ᶠ z : P × E in 𝓝 (a0, y0),
      ∀ r ∈ Set.Icc (0 : ℝ) 1, (z, r) ∈ Ω := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    exact hΩ.mem_nhds (ahG r hr)
  obtain ⟨V0, asj, hV0, eOY⟩ := mem_nhds_iff.mp iJ
  have oL : ∀ᶠ a in 𝓝 a0, ∀ r ∈ Set.Icc (0 : ℝ) 1, (a, r) ∈ D := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    exact hD.mem_nhds (hI r hr)
  have y9H : ∀ᶠ a in 𝓝 a0, ∀ r ∈ Set.Icc d 1, (a, r) ∈ D0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    exact hD0.mem_nhds (htail r hr)
  have y9I : Jb (𝓘(ℝ, P)) (𝓡 n) ∞ (fun a ↦ γ (a, 1)) a0 :=
    (hγ.contMDiffAt (hD.mem_nhds ha1.1)).comp a0
      (contMDiffAt_id.prodMk_space contMDiffAt_const)
  have r7 : ContinuousAt (fun a : P ↦ (a, e (γ (a, 1)))) a0 :=
    continuousAt_id.prodMk ((contMDiffOn_chart.contMDiffAt
      (e.open_source.mem_nhds ha1.2)).comp a0 y9I).continuousAt
  have y9J : ∀ᶠ a in 𝓝 a0, (a, e (γ (a, 1))) ∈ V0 :=
    r7.preimage_mem_nhds (hV0.mem_nhds eOY)
  obtain ⟨W, hWsub, hW, haW⟩ :=
    mem_nhds_iff.mp (oL.and (y9H.and y9J))
  let V := V0 ∩ (W ×ˢ e.target)
  have hV : IsOpen V := hV0.inter (hW.prod e.open_target)
  have hzV : (a0, y0) ∈ V := ⟨eOY, haW, e.map_source ha1.2⟩
  refine ⟨f, Ω, V, W, hΩ, hV, hW, haW, hzV, Set.inter_subset_right,
    (fun z hz ↦ asj hz.1.1 z.2 hz.2), hf, ?_, ?_, ?_, ?_, ?_⟩
  · intro a y
    simp only [f, if_neg (not_lt.mpr hd0.le)]
  · intro a y
    change f ((a, y), 1) = e.symm y
    simp only [f, if_pos hd1, k, awy, one_smul, add_sub_cancel]
  · intro z hz
    exact (hWsub hz.1).1 z.2 hz.2
  · intro a ha
    exact ⟨(hWsub ha).2.2, ha, e.map_source ((hWsub ha).2.1 1 ⟨hd1.le, le_rfl⟩).2⟩
  · intro a ha r hr
    change f ((a, e (γ (a, 1))), r) = γ (a, r)
    by_cases hrd : d < r
    · simp only [f, if_pos hrd, k, sub_self, smul_zero, add_zero]
      exact e.left_inv ((hWsub ha).2.1 r ⟨hrd.le, hr.2⟩).2
    · simp only [f, if_neg hrd]
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PoincareMT.aaE.Variation.Geometry
variable {E : Type*} [Qc E] [Qh ℝ E]
local instance afrU : Qc (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrV : Qh ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance afrW :
    Qc (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance afrX :
    Qh ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
theorem qbN (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q : ℝ × ℝ → E) {W Z : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : W =ᶠ[𝓝 p] Z) :
    a71 Γ q W p = a71 Γ q Z p := by
  simp only [a71, apJ, h.fderiv_eq, h.eq_of_nhds]
theorem j1j {Ω : Set (ℝ × ℝ)} {U : Set (ℝ × E)}
    (hΩ : IsOpen Ω) (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (hΓ : Qf ℝ ∞ Γ U)
    (hq : Qf ℝ ∞ q Ω) (hW : Qf ℝ ∞ W Ω)
    (hmap : MapsTo (fun p ↦ (p.1, q p)) Ω U) :
    Qf ℝ ∞ (a71 Γ q W) Ω :=
  (b5a hΩ W hW).add
    (((hΓ.comp (contDiffOn_fst.prodMk hq) hmap).clm_apply
      (b5a hΩ q hq)).clm_apply hW)
theorem qax {Ω : Set (ℝ × ℝ)} {U : Set (ℝ × E)}
    (hΩ : IsOpen Ω) (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ × ℝ → E) (hΓ : Qf ℝ ∞ Γ U)
    (hq : Qf ℝ ∞ q Ω) (hW : Qf ℝ ∞ W Ω)
    (hmap : MapsTo (fun p ↦ (p.1, q p)) Ω U) :
    Qf ℝ ∞ (bcu Γ q W) Ω :=
  (b48 hΩ W hW).add
    (((hΓ.comp (contDiffOn_fst.prodMk hq) hmap).clm_apply
      (b48 hΩ q hq)).clm_apply hW)
set_option maxHeartbeats 1000000 in
theorem qbO {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (Γ : ℝ × E → E →L[ℝ] E →L[ℝ] E)
    (q : ℝ × ℝ → E) (hq : Qf ℝ ∞ q Ω)
    (hsym : ∀ p ∈ Ω, ∀ v w : E, Γ (p.1, q p) v w = Γ (p.1, q p) w v)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (hΓ : Qw ℝ Γ (p.1, q p)) :
    a71 Γ q (a71 Γ q (aue q)) p =
      bcu Γ q (a71 Γ q (apJ q)) p +
      (fderiv ℝ Γ (p.1, q p) (0, apJ q p)
          (aue q p) (apJ q p) -
        fderiv ℝ Γ (p.1, q p) (0, aue q p)
          (apJ q p) (apJ q p) +
        Γ (p.1, q p) (apJ q p)
          (Γ (p.1, q p) (aue q p) (apJ q p)) -
        Γ (p.1, q p) (aue q p)
          (Γ (p.1, q p) (apJ q p) (apJ q p))) -
      fderiv ℝ Γ (p.1, q p) (1, 0) (apJ q p) (apJ q p) := by
  have hqp := (hq p hp).contDiffAt (hΩ.mem_nhds hp)
  have hY := ((b5a hΩ q hq) p hp).contDiffAt (hΩ.mem_nhds hp)
  have bl7 : a71 Γ q (aue q) =ᶠ[𝓝 p]
      bcu Γ q (apJ q) := by
    filter_upwards [hΩ.mem_nhds hp] with r hr
    exact miv Γ q ((hq r hr).contDiffAt (hΩ.mem_nhds hr))
      (hsym r hr)
  rw [qbN Γ q bl7]
  have h := mhc Γ q (apJ q) hqp hY hΓ
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel
end PoincareMT.aaE.Variation.Geometry
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace PoincareMT.aaE.Variation.Geometry
variable {E : Type*} [Qc E] [Qh ℝ E]
local instance afss : Qc (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afst : Qh ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afsu : Qc (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsv : Qh ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afsw : Qc (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsx : Qh ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
local instance afsy : Qc (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afsz : Qh ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
def cKB (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (q W : ℝ → E) (r : ℝ) : E := deriv W r + Γ (q r) (deriv q r) (W r)
theorem qbP {I : Set ℝ} {U : Set E}
    (hI : IsOpen I) (Γ : E → E →L[ℝ] E →L[ℝ] E) (q W : ℝ → E)
    (hΓ : Qf ℝ ∞ Γ U) (hq : Qf ℝ ∞ q I)
    (hW : Qf ℝ ∞ W I) (hmap : MapsTo q I U) :
    Qf ℝ ∞ (cKB Γ q W) I :=
  (hW.deriv_of_isOpen hI (m := ∞) (by simp)).add
    (((hΓ.comp hq hmap).clm_apply (hq.deriv_of_isOpen hI (m := ∞) (by simp))).clm_apply hW)
theorem qbQ
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (P : E → ℝ)
    (Γ : E →L[ℝ] E →L[ℝ] E)
    (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (DP : E →L[ℝ] ℝ)
    {q A : ℝ → E} {u : ℝ} {y a : E}
    (hG : Jc G DG (q u)) (hP : Jc P DP (q u))
    (hq : Qn q y u) (hA : Qn A a u)
    (hsym : ∀ v w : E, G (q u) v w = G (q u) w v)
    (lV : DG y (A u) (A u) =
      G (q u) (Γ y (A u)) (A u) + G (q u) (A u) (Γ y (A u))) :
    Qn (fun r ↦ G (q r) (A r) (A r) / 2 + P (q r))
      (G (q u) (a + Γ y (A u)) (A u) + DP y) u := by
  have h := j1T G P DG DP hG hP hq hA hsym
  have hc := lV
  rw [hsym (A u) (Γ y (A u))] at hc
  convert h using 1 <;> try rfl
  simp only [map_add, add_apply]
  rw [hsym (A u) a]
  linarith
set_option maxHeartbeats 1600000 in
theorem qbR {I : Set ℝ} {U : Set E}
    (hI : IsOpen I) (hU : IsOpen U)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (P : E → ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (q A : ℝ → E)
    (hG : Qf ℝ ∞ G U) (hP : Qf ℝ ∞ P U)
    (hΓ : Qf ℝ ∞ Γ U) (hq : Qf ℝ ∞ q I)
    (hA : Qf ℝ ∞ A I) (hmap : MapsTo q I U)
    (hsym : ∀ x ∈ U, ∀ v w : E, G x v w = G x w v)
    (lV : ∀ x ∈ U, ∀ y v w : E,
      fderiv ℝ G x y v w = G x (Γ x y v) w + G x v (Γ x y w))
    {u : ℝ} (hu : u ∈ I) :
    Qn (fun r ↦ deriv (fun v ↦ G (q v) (A v) (A v) / 2 + P (q v)) r)
      (G (q u) (cKB Γ q
          (cKB Γ q A) u) (A u) +
        G (q u) (cKB Γ q A u)
          (cKB Γ q A u) +
        fderiv ℝ (fderiv ℝ P) (q u) (deriv q u) (deriv q u) -
        fderiv ℝ P (q u) (Γ (q u) (deriv q u) (deriv q u)) +
        fderiv ℝ P (q u) (cKB Γ q (deriv q) u)) u := by
  let L := fun r ↦ G (q r) (A r) (A r) / 2 + P (q r)
  let B := cKB Γ q A
  let Y := deriv q
  have hB : Qf ℝ ∞ B I :=
    qbP hI Γ q A hΓ hq hA hmap
  have hY : ContDiffOn ℝ ∞ Y I := hq.deriv_of_isOpen hI (m := ∞) (by simp)
  have fO (r : ℝ) (hr : r ∈ I) :
      deriv L r = G (q r) (B r) (A r) + fderiv ℝ P (q r) (Y r) := by
    have hGr := ((hG (q r) (hmap hr)).contDiffAt (hU.mem_nhds (hmap hr))).differentiableAt
      (by simp)
    have hPr := ((hP (q r) (hmap hr)).contDiffAt (hU.mem_nhds (hmap hr))).differentiableAt
      (by simp)
    have hqr := ((hq r hr).contDiffAt (hI.mem_nhds hr)).differentiableAt (by simp)
    have hAr := ((hA r hr).contDiffAt (hI.mem_nhds hr)).differentiableAt (by simp)
    exact (qbQ G P (Γ (q r)) _ _
      hGr.hasFDerivAt hPr.hasFDerivAt hqr.hasDerivAt hAr.hasDerivAt
      (hsym (q r) (hmap hr)) (lV (q r) (hmap hr) _ _ _)).deriv
  have hqu := ((hq u hu).contDiffAt (hI.mem_nhds hu)).differentiableAt (by simp)
  have hAu := ((hA u hu).contDiffAt (hI.mem_nhds hu)).differentiableAt (by simp)
  have hBu := ((hB u hu).contDiffAt (hI.mem_nhds hu)).differentiableAt (by simp)
  have hYu := ((hY u hu).contDiffAt (hI.mem_nhds hu)).differentiableAt (by simp)
  have hGu := ((hG (q u) (hmap hu)).contDiffAt (hU.mem_nhds (hmap hu))).differentiableAt
    (by simp)
  have hPu := (hP (q u) (hmap hu)).contDiffAt (hU.mem_nhds (hmap hu))
  have hpair := qbY G (Γ (q u)) _ hGu.hasFDerivAt
    hqu.hasDerivAt hBu.hasDerivAt hAu.hasDerivAt (lV (q u) (hmap hu) _ _ _)
  change Qn (fun r ↦ G (q r) (B r) (A r))
    (G (q u) (cKB Γ q B u) (A u) + G (q u) (B u) (B u)) u
    at hpair
  have hP₂ := ((hPu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have aQh := (hP₂.comp_hasDerivAt u hqu.hasDerivAt).clm_apply hYu.hasDerivAt
  have hsum := hpair.add aQh
  have adD := hsum.congr_of_eventuallyEq (show
      (fun r ↦ deriv L r) =ᶠ[𝓝 u]
        (fun r ↦ G (q r) (B r) (A r) + fderiv ℝ P (q r) (Y r)) from by
    filter_upwards [hI.mem_nhds hu] with r hr
    exact fO r hr)
  convert adD using 1 <;> try rfl
  dsimp only [cKB, B, Y, Function.comp_def]
  simp only [map_add, add_apply]
  ring
end PoincareMT.aaE.Variation.Geometry
end
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff ENNReal
namespace PoincareMT.aaE.aun
variable {E : Type*} [Qc E] [Qh ℝ E] [Jd E]
omit [Jd E] in
theorem zb6 {a b : ℝ} (w : aKq E a b)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ q : ℝ → E, Qu ℝ ∞ q ∧ Qm q ∧
      tsupport q ⊆ Ioo a b ∧ MemLp q 2 (volume.restrict (Icc a b)) ∧
      eLpNorm ((w : ℝ → E) - q) 2 (volume.restrict (Icc a b)) ≤ ε := by
  let U := Ioo a b
  let μ := volume.restrict (Icc a b)
  let ν : Measure U := volume.comap (Subtype.val : U → ℝ)
  let : Jf U := isOpen_Ioo.locallyCompactSpace
  let : ν.Regular := Measure.Regular.comap' volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  have he : MeasurableEmbedding (Subtype.val : U → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  have hmap : ν.map (Subtype.val : U → ℝ) = μ := by
    dsimp only [ν, μ, U]
    rw [map_comap_subtype_coe measurableSet_Ioo, restrict_Ioo_eq_restrict_Icc]
  have hw : MemLp (fun x : U ↦ w x) 2 ν := by
    apply he.memLp_map_measure_iff.mp
    rw [hmap]
    exact Lp.memLp w
  have kF : ε / 2 ≠ 0 := by simpa using hε
  obtain ⟨g, fpU, mi3, bK4, hgLp⟩ :=
    hw.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) kF
  let H : ℝ → E := (Subtype.val : U → ℝ).extend g 0
  have biK : Qq H :=
    HasCompactSupport.continuous_extend_zero isOpen_Ioo bK4 fpU
  have cZe : Qm H := fpU.extend_zero continuous_subtype_val
  have mi4 : tsupport H ⊆ Ioo a b :=
    (fpU.tsupport_extend_zero_subset continuous_subtype_val).trans
      (Subtype.coe_image_subset _ _)
  have mi5 : eLpNorm ((w : ℝ → E) - H) 2 μ ≤ ε / 2 := by
    rw [← hmap, he.eLpNorm_map_measure]
    convert mi3 using 1
    congr 1
    funext x
    simp only [H, Function.comp_def, Pi.sub_apply,
      Subtype.val_injective.extend_apply]
  have hfinite : μ univ ^ (1 / (2 : ℝ≥0∞).toReal) ≠ (⊤ : ℝ≥0∞) := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    exact measure_ne_top _ _
  obtain ⟨δ, hδ, cO8⟩ := ENNReal.exists_nnreal_pos_mul_lt hfinite kF
  obtain ⟨q, hq, eIH, iEF⟩ := biK.exists_contDiff_approx ⊤
    (ε := fun _ ↦ (δ : ℝ)) continuous_const (fun _ ↦ hδ)
  have iEG : Qm q := cZe.mono iEF
  have bVQ : MemLp q 2 μ := hq.continuous.memLp_of_hasCompactSupport iEG
  have hsmooth : eLpNorm (H - q) 2 μ ≤ ε / 2 := by
    apply le_trans (eLpNorm_sub_le_of_dist_bdd μ (by norm_num) MeasurableSet.univ
      (show (0 : ℝ) ≤ δ from δ.coe_nonneg)
      (fun x ↦ by simpa only [dist_comm] using (eIH x).le)
      (subset_univ _) (subset_univ _))
    simpa only [ENNReal.ofReal_coe_nnreal] using cO8.le
  refine ⟨q, hq, iEG, (closure_mono iEF).trans mi4, bVQ, ?_⟩
  have hsum : (w : ℝ → E) - q = ((w : ℝ → E) - H) + (H - q) := by
    abel
  rw [hsum]
  apply (eLpNorm_add_le ((Lp.memLp w).aestronglyMeasurable.sub
      biK.aestronglyMeasurable) (biK.aestronglyMeasurable.sub
      hq.continuous.aestronglyMeasurable) (by norm_num)).trans
  simpa only [ENNReal.add_halves] using add_le_add mi5 hsmooth
omit [Jd E] in
theorem zb7 {a b : ℝ} (w : aKq E a b) :
    ∃ (q : ℕ → ℝ → E) (bVQ : ∀ k, MemLp (q k) 2 (volume.restrict (Icc a b))),
      (∀ k, Qu ℝ ∞ (q k) ∧ Qm (q k) ∧ tsupport (q k) ⊆ Ioo a b) ∧
      Tendsto (fun k ↦ (bVQ k).toLp (q k)) atTop (𝓝 w) := by
  have he (k : ℕ) : 0 < (1 / ((k : ℝ) + 1)) := by positivity
  choose q hq hqc hqs bVQ yJ using fun k : ℕ ↦
    zb6 w (ENNReal.ofReal_ne_zero_iff.mpr (he k))
  refine ⟨q, bVQ, fun k ↦ ⟨hq k, hqc k, hqs k⟩, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have cQ : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
  filter_upwards [cQ] with k hk
  apply lt_of_le_of_lt _ hk
  rw [dist_comm, Lp.dist_def]
  have heq : eLpNorm ((w : ℝ → E) - ((bVQ k).toLp (q k) : ℝ → E)) 2
      (volume.restrict (Icc a b)) =
      eLpNorm ((w : ℝ → E) - q k) 2 (volume.restrict (Icc a b)) := by
    apply eLpNorm_congr_ae
    exact Filter.EventuallyEq.sub Filter.EventuallyEq.rfl (bVQ k).coeFn_toLp
  rw [heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (yJ k)).trans_eq
    (ENNReal.toReal_ofReal (he k).le)
noncomputable def iFM {a b : ℝ} : aKq E a b →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).lpPairing (volume.restrict (Icc a b)) 2 2
    (Lp.const 2 (volume.restrict (Icc a b)) (1 : ℝ))
theorem qhf {a b : ℝ} (hab : a ≤ b) (w : aKq E a b) :
    iFM w = ∫ s in a..b, w s := by
  rw [iFM, ContinuousLinearMap.lpPairing_eq_integral,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞))
    (μ := volume.restrict (Icc a b)) (c := (1 : ℝ))] with s hs
  simp only [ContinuousLinearMap.lsmul_apply, hs, Function.const_apply, one_smul]
theorem j2c {a b : ℝ} (hab : a < b) :
    ∃ β : ℝ → ℝ, Qu ℝ ∞ β ∧ Qm β ∧
      tsupport β ⊆ Ioo a b ∧ (∫ s in a..b, β s) = 1 := by
  let c : ℝ := (a + b) / 2
  let f : ContDiffBump c := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hsupp : tsupport (f.normed volume) ⊆ Ioo a b := by
    rw [f.tsupport_normed_eq]
    intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
    change -((b - a) / 4) ≤ s - (a + b) / 2 ∧
      s - (a + b) / 2 ≤ (b - a) / 4 at hs
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, hsupp, ?_⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset
    ((subset_tsupport _).trans (hsupp.trans Ioo_subset_Ioc_self))]
  exact f.integral_normed
theorem zb8 {a b : ℝ} (hab : a < b)
    (w : aKq E a b) :
    ∃ (d : ℕ → ℝ → E) (a6q : ∀ k, MemLp (d k) 2 (volume.restrict (Icc a b))),
      (∀ k, Qu ℝ ∞ (d k) ∧ Qm (d k) ∧ tsupport (d k) ⊆ Ioo a b ∧
        (∫ s in a..b, d k s) = ∫ s in a..b, w s) ∧
      Tendsto (fun k ↦ (a6q k).toLp (d k)) atTop (𝓝 w) := by
  classical
  obtain ⟨q, bVQ, hq, hlim⟩ := zb7 w
  obtain ⟨β, hβ, hβc, hβs, iEI⟩ := j2c hab
  let μ := volume.restrict (Icc a b)
  have eXn : MemLp β 2 μ := hβ.continuous.memLp_of_hasCompactSupport hβc
  let v : ℕ → aKq E a b := fun k ↦ (bVQ k).toLp (q k)
  let Δ : ℕ → E := fun k ↦ iFM (w - v k)
  let d : ℕ → ℝ → E := fun k s ↦ q k s + β s • Δ k
  let L : E →L[ℝ] aKq E a b :=
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip.compLpL₂ 2 μ).flip (eXn.toLp β)
  have hL (z : E) : (L z : ℝ → E) =ᵐ[μ] fun s ↦ β s • z := by
    change (((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip z).compLp (eXn.toLp β) : ℝ → E)
      =ᵐ[μ] fun s ↦ β s • z
    filter_upwards [((ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip z).coeFn_compLp
      (eXn.toLp β), eXn.coeFn_toLp] with s hL hs
    rw [hL, hs]
    rfl
  have hd (k : ℕ) : Qu ℝ ∞ (d k) :=
    (hq k).1.add (hβ.smul contDiff_const)
  have hdc (k : ℕ) : Qm (d k) :=
    (hq k).2.1.add (hβc.smul_right (f' := fun _ ↦ Δ k))
  have hds (k : ℕ) : tsupport (d k) ⊆ Ioo a b := by
    apply (tsupport_add (q k) (fun s ↦ β s • Δ k)).trans
    exact union_subset (hq k).2.2 ((tsupport_smul_subset_left β (fun _ ↦ Δ k)).trans hβs)
  have a6q (k : ℕ) : MemLp (d k) 2 μ :=
    (hd k).continuous.memLp_of_hasCompactSupport (hdc k)
  have b4M (k : ℕ) : (a6q k).toLp (d k) = v k + L (Δ k) := by
    apply Lp.ext
    filter_upwards [(a6q k).coeFn_toLp, Lp.coeFn_add (v k) (L (Δ k)),
      (bVQ k).coeFn_toLp, hL (Δ k)] with s hd' hsum hq' hL'
    rw [hd', hsum]
    dsimp only [Pi.add_apply, v]
    rw [hq', hL']
  have hΔ (k : ℕ) : Δ k = (∫ s in a..b, w s) - (∫ s in a..b, q k s) := by
    change iFM (w - v k) = _
    rw [map_sub, qhf hab.le, qhf hab.le]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hab.le]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (bVQ k).coeFn_toLp
  refine ⟨d, a6q, ?_, ?_⟩
  · intro k
    refine ⟨hd k, hdc k, hds k, ?_⟩
    change (∫ s in a..b, q k s + β s • Δ k) = _
    rw [intervalIntegral.integral_add (f := q k) (g := fun s ↦ β s • Δ k)
        ((hq k).1.continuous.intervalIntegrable a b)
        ((hβ.continuous.smul (continuous_const (y := Δ k))).intervalIntegrable a b),
      intervalIntegral.integral_smul_const, iEI, one_smul, hΔ]
    abel
  · have mi6 : Tendsto Δ atTop (𝓝 (0 : E)) := by
      simpa only [Δ, v, Function.comp_def, sub_self, map_zero] using
        iFM.continuous.tendsto (w - w) |>.comp
        (tendsto_const_nhds.sub hlim)
    have mi7 := L.continuous.tendsto 0 |>.comp mi6
    simpa only [b4M, v, Function.comp_def, map_zero, add_zero] using hlim.add mi7
theorem zb9 {a b : ℝ}
    (v : ℕ → aKq E a b) (w : aKq E a b)
    (hlim : Tendsto v atTop (𝓝 w)) :
    Jj (fun k t ↦ ∫ s in a..t, v k s)
      (fun t ↦ ∫ s in a..t, w s) atTop (Icc a b) := by
  let μ := volume.restrict (Icc a b)
  let B : aKq ℝ a b →L[ℝ] aKq E a b →L[ℝ] E :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).lpPairing μ 2 2
  let c : aKq ℝ a b := Lp.const 2 μ (1 : ℝ)
  let e (t : ℝ) : aKq ℝ a b :=
    indicatorConstLp 2 (s := Icc a t) measurableSet_Icc (measure_ne_top _ _) (1 : ℝ)
  have he (t : ℝ) : ‖e t‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := μ)
      (s := Icc a t) (hs := measurableSet_Icc) (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
      Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))] with s hs hc
    rw [hs, hc]
    by_cases hst : s ∈ Icc a t <;> simp [hst]
  have hBe (t : ℝ) (ht : t ∈ Icc a b) (z : aKq E a b) :
      B (e t) z = ∫ s in a..t, z s := by
    rw [show B (e t) z = ∫ s, (e t s) • z s ∂μ from
      ContinuousLinearMap.lpPairing_eq_integral
        (B := ContinuousLinearMap.lsmul ℝ ℝ (E := E)) _ _]
    calc
      _ = ∫ s, (Icc a t).indicator (fun s ↦ z s) s ∂μ := by
        apply integral_congr_ae
        filter_upwards [indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := μ)
          (s := Icc a t) (hs := measurableSet_Icc) (hμs := measure_ne_top _ _) (c := (1 : ℝ))]
          with s hs
        rw [hs]
        by_cases hst : s ∈ Icc a t <;> simp [hst]
      _ = ∫ s in a..t, z s := by
        rw [integral_indicator measurableSet_Icc]
        change (∫ s in Icc a t, z s ∂volume.restrict (Icc a b)) = _
        rw [Measure.restrict_restrict_of_subset (Icc_subset_Icc_right ht.2),
          integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]
  have zL : Tendsto (fun k ↦ (‖B‖ * ‖c‖) * ‖v k - w‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (tendsto_const_nhds (x := ‖B‖ * ‖c‖)).mul
        (hlim.sub (tendsto_const_nhds (x := w))).norm
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [zL.eventually (gt_mem_nhds hε)] with k hk t ht
  rw [dist_eq_norm, ← hBe t ht, ← hBe t ht, ← map_sub]
  have hbound := (B (e t)).le_opNorm (w - v k)
  apply lt_of_le_of_lt _ hk
  calc
    ‖B (e t) (w - v k)‖ ≤ ‖B (e t)‖ * ‖w - v k‖ := hbound
    _ ≤ (‖B‖ * ‖c‖) * ‖v k - w‖ := by
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right
        ((B.le_opNorm (e t)).trans (mul_le_mul_of_nonneg_left (he t) (norm_nonneg B)))
        (norm_nonneg _)
omit [Jd E] in
theorem gMn {d f : ℝ → E}
    (hf : ∀ s, Qn f (d s) s) {t : ℝ} (ht : t ∉ tsupport d) :
    f =ᶠ[𝓝 t] fun _ ↦ f t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport d).isOpen_compl.mem_nhds ht)
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  apply Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected
    (fun r _ ↦ (hf r).differentiableAt.differentiableWithinAt) _ hs (Metric.mem_ball_self hε)
  intro r hr
  rw [(hf r).deriv]
  exact image_eq_zero_of_notMem_tsupport (hball hr)
theorem j2d {a b : ℝ} {d f : ℝ → E}
    (hd : Qq d) (hf : ∀ s, Qn f (d s) s)
    (hsupport : tsupport d ⊆ Ioo a b) {s : ℝ} (hs : s ≤ a) : f s = f a := by
  have hint : (∫ r in a..s, d r) = 0 := by
    calc
      _ = ∫ r in a..s, (0 : E) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_ge hs] at hr
        exact image_eq_zero_of_notMem_tsupport
          (fun h ↦ (not_lt_of_ge hr.2) (hsupport h).1)
      _ = 0 := intervalIntegral.integral_zero
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hf r) (hd.intervalIntegrable a s)] at hint
  exact sub_eq_zero.mp hint
theorem j2e {a b : ℝ} {d f : ℝ → E}
    (hd : Qq d) (hf : ∀ s, Qn f (d s) s)
    (hsupport : tsupport d ⊆ Ioo a b) {s : ℝ} (hs : b ≤ s) : f s = f b := by
  have hint : (∫ r in b..s, d r) = 0 := by
    calc
      _ = ∫ r in b..s, (0 : E) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hs] at hr
        exact image_eq_zero_of_notMem_tsupport
          (fun h ↦ (not_lt_of_ge hr.1) (hsupport h).2)
      _ = 0 := intervalIntegral.integral_zero
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hf r) (hd.intervalIntegrable b s)] at hint
  exact sub_eq_zero.mp hint
theorem zb3 {a b : ℝ} (hab : a < b)
    (u : ℝ → E) (w : aKq E a b)
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r) :
    ∃ (f d : ℕ → ℝ → E) (a6q : ∀ k, MemLp (d k) 2 (volume.restrict (Icc a b))),
      (∀ k, Qu ℝ ∞ (f k) ∧ f k a = u a ∧ f k b = u b ∧
        (∀ s, Qn (f k) (d k s) s) ∧
        (f k =ᶠ[𝓝 a] fun _ ↦ u a) ∧ (f k =ᶠ[𝓝 b] fun _ ↦ u b) ∧
        (∀ s, s ≤ a → f k s = u a) ∧ (∀ s, b ≤ s → f k s = u b)) ∧
      Jj f u atTop (Icc a b) ∧
      Tendsto (fun k ↦ (a6q k).toLp (d k)) atTop (𝓝 w) := by
  classical
  obtain ⟨d, a6q, hd, hlim⟩ := zb8 hab w
  choose f hf hfa hfb hfderiv using fun k ↦
    j2f hab (u a) (u b) (d k) (hd k).1
  have bn1 (k : ℕ) : u b - u a - ∫ r in a..b, d k r = 0 := by
    rw [(hd k).2.2.2, anz b ⟨hab.le, le_rfl⟩]
    abel
  have hderiv (k : ℕ) (s : ℝ) : Qn (f k) (d k s) s := by
    simpa only [bn1, smul_zero, add_zero] using hfderiv k s
  have hrep (k : ℕ) (t : ℝ) : f k t = u a + ∫ s in a..t, d k s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv k s) ((hd k).1.continuous.intervalIntegrable a t), hfa]
    abel
  refine ⟨f, d, a6q, ?_, ?_, hlim⟩
  · intro k
    refine ⟨hf k, hfa k, hfb k, hderiv k, ?_, ?_, ?_, ?_⟩
    · simpa only [hfa] using gMn (hderiv k)
        (fun h ↦ (lt_irrefl a) ((hd k).2.2.1 h).1)
    · simpa only [hfb] using gMn (hderiv k)
        (fun h ↦ (lt_irrefl b) ((hd k).2.2.1 h).2)
    · intro s hs
      exact (j2d (hd k).1.continuous (hderiv k)
        (hd k).2.2.1 hs).trans (hfa k)
    · intro s hs
      exact (j2e (hd k).1.continuous (hderiv k)
        (hd k).2.2.1 hs).trans (hfb k)
  · have hL := zb9 (fun k ↦ (a6q k).toLp (d k)) w hlim
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hL ε hε] with k hk t ht
    rw [hrep, anz t ht, dist_add_left]
    have heq : (∫ s in a..t, ((a6q k).toLp (d k)) s) = ∫ s in a..t, d k s := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le ht.1]
      exact ae_mono (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) (a6q k).coeFn_toLp
    simpa only [heq] using hk t ht
end PoincareMT.aaE.aun
end
section
open scoped ContDiff Topology
open Set
namespace PoincareMT.xT
variable {E : Type*} [Qc E] [Qh ℝ E]
  [FiniteDimensional ℝ E]
theorem y7p (f : C(E, E)) (hf : Qu ℝ ∞ f) (x0 : E) :
    ∃ (sigma : E × ℝ → C(Set.Icc (-1 : ℝ) 1, E))
      (U : Set (E × ℝ)) (W : Set ((E × ℝ) × C(Set.Icc (-1 : ℝ) 1, E))),
      IsOpen U ∧ (x0, 0) ∈ U ∧ IsOpen W ∧ ((x0, 0), ContinuousMap.const _ x0) ∈ W ∧
      sigma (x0, 0) = ContinuousMap.const _ x0 ∧ Qf ℝ ∞ sigma U ∧
      (∀ p ∈ U, (p, sigma p) ∈ W ∧
        sigma p = ContinuousMap.const _ p.1 + p.2 • dVX (f.comp (sigma p))) ∧
      ∀ z ∈ W,
        (z.2 = ContinuousMap.const _ z.1.1 + z.1.2 • dVX (f.comp z.2)) ↔
          sigma z.1 = z.2 := by
  have hi : ((fderiv ℝ (ey9 f)
      ((x0, 0), ContinuousMap.const _ x0)).comp
      (ContinuousLinearMap.inr ℝ (E × ℝ) C(Set.Icc (-1 : ℝ) 1, E))).IsInvertible := by
    rw [y7q f hf x0]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  obtain ⟨sigma, U, W, hU, hxU, hW, hxW, oO, hsmooth, heq, huniq⟩ :=
    lwh (ey9 f) (qfL f hf)
      ((x0, 0), ContinuousMap.const _ x0) hi
  refine ⟨sigma, U, W, hU, hxU, hW, hxW, oO, hsmooth, ?_, ?_⟩
  · intro p hp
    refine ⟨(heq p hp).1, ?_⟩
    have h := (heq p hp).2
    rw [qfM] at h
    exact sub_eq_zero.mp (by simpa only [ey9, sub_sub] using h)
  · intro z hz
    have h := huniq z hz
    rw [qfM] at h
    simpa only [ey9, sub_sub, sub_eq_zero] using h
end PoincareMT.xT
end
section
open scoped BigOperators RealInnerProductSpace
namespace PoincareMT.xT
variable {E : Type*} [Qc E] [Qt ℝ E]
  [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem fiu (B : E →L[ℝ] E →L[ℝ] ℝ)
    (e : Qv ι ℝ E) (f : Qv κ ℝ E) :
    (∑ i, B (e i) (e i)) = ∑ j, B (f j) (f j) :=
  (iFN B e).symm.trans (iFN B f)
theorem zce (L : E →L[ℝ] E) (e : Qv ι ℝ E) :
    (∑ i, ⟪L (e i), L (e i)⟫) = dGp (L.adjoint * L) := by
  rw [mme, LinearMap.trace_eq_sum_inner _ e]
  apply Finset.sum_congr rfl
  intro i _
  exact (L.adjoint_inner_right (e i) (L (e i))).symm
theorem qhj (B : E →L[ℝ] E →L[ℝ] ℝ)
    (e : Qv ι ℝ E) (x : E) :
    (∑ j, (B x (e j)) ^ 2) = ⟪bf8 B x, bf8 B x⟫ := by
  simpa only [eXM, real_inner_self_eq_norm_sq] using
    e.sum_sq_inner_left (bf8 B x)
theorem qhk (B : E →L[ℝ] E →L[ℝ] ℝ)
    (e : Qv ι ℝ E) :
    (∑ i, ∑ j, (B (e i) (e j)) ^ 2) =
      dGp ((bf8 B).adjoint * bf8 B) := by
  simp_rw [qhj B e]
  exact zce (bf8 B) e
theorem lut (B : E →L[ℝ] E →L[ℝ] ℝ)
    (e : Qv ι ℝ E) (f : Qv κ ℝ E) :
    (∑ i, ∑ j, (B (e i) (e j)) ^ 2) = ∑ i, ∑ j, (B (f i) (f j)) ^ 2 :=
  (qhk B e).trans (qhk B f).symm
end PoincareMT.xT
end
section
open scoped ContDiff
namespace PoincareMT.xT
variable {E : Type*} [Qc E] [Qt ℝ E]
  [FiniteDimensional ℝ E]
theorem iFt (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (v w u : E) :
    deL G z v w u = (1 / 2 : ℝ) *
      (fderiv ℝ G z (0, v) w u + fderiv ℝ G z (0, w) v u - fderiv ℝ G z (0, u) v w) := rfl
theorem zcD (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (v v' w : E) :
    a9u G z (v + v') w =
      a9u G z v w + a9u G z v' w := by
  have hp : ((0, v + v') : ℝ × E) = (0, v) + (0, v') := by simp
  have hc : deL G z (v + v') w =
      deL G z v w + deL G z v' w := by
    ext u
    simp only [ContinuousLinearMap.add_apply, iFt,
      hp, map_add]
    ring
  simp only [a9u, hc, map_add]
theorem zcE (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (a : ℝ) (v w : E) :
    a9u G z (a • v) w = a • a9u G z v w := by
  have hp : ((0, a • v) : ℝ × E) = a • (0, v) := by simp
  have hc : deL G z (a • v) w =
      a • deL G z v w := by
    ext u
    simp only [ContinuousLinearMap.smul_apply, iFt,
      hp, map_smul, smul_eq_mul]
    ring
  simp only [a9u, hc, map_smul]
theorem zcF (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (v w w' : E) :
    a9u G z v (w + w') =
      a9u G z v w + a9u G z v w' := by
  have hp : ((0, w + w') : ℝ × E) = (0, w) + (0, w') := by simp
  have hc : deL G z v (w + w') =
      deL G z v w + deL G z v w' := by
    ext u
    simp only [ContinuousLinearMap.add_apply, iFt,
      hp, map_add]
    ring
  simp only [a9u, hc, map_add]
theorem qe9 (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (a : ℝ) (v w : E) :
    a9u G z v (a • w) = a • a9u G z v w := by
  have hp : ((0, a • w) : ℝ × E) = a • (0, w) := by simp
  have hc : deL G z v (a • w) =
      a • deL G z v w := by
    ext u
    simp only [ContinuousLinearMap.smul_apply, iFt,
      hp, map_smul, smul_eq_mul]
    ring
  simp only [a9u, hc, map_smul]
noncomputable def a36 (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) : E →L[ℝ] E →L[ℝ] E :=
  let L : E →ₗ[ℝ] E →ₗ[ℝ] E := LinearMap.mk₂ ℝ (a9u G z)
    (zcD G z)
    (zcE G z)
    (zcF G z)
    (fun a v w ↦ qe9 G z a v w)
  ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).toLinearMap.comp
    L).toContinuousLinearMap
theorem eQP (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (z : ℝ × E) (v w : E) :
    a36 G z v w = a9u G z v w := rfl
theorem dCx (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set (ℝ × E)) (hU : IsOpen U) (hG : Qf ℝ ∞ G U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v) :
    Qf ℝ ∞ (a36 G) U := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  exact (mla G U hU hG hpos).comp
    (contDiffOn_id.prodMk (contDiffOn_const (c := (v, w)))) (fun z hz ↦ hz)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff RealInnerProductSpace
namespace PoincareMT.xT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M]
theorem gMO
    {V W : Type*} [Qc V] [Qh ℝ V]
    [Qc W] [Qh ℝ W]
    (L : V →L[ℝ] W) (f : M → V) (p : M)
    (hf : Qk (𝓡 n) (𝓘(ℝ, V)) f p) (X : Qd (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ L (f q)) p X = L (mvfderiv (𝓡 n) f p X) := by
  have h := L.hasMFDerivAt.comp p hf.hasMFDerivAt
  convert! congrArg (fun A : TangentSpace (𝓡 n) p →L[ℝ] W ↦ A X) h.mfderiv using 1
variable {E : Type*} [Qc E] [Qh ℝ E]
  [FiniteDimensional ℝ E]
theorem zch
    (A B : M → E →L[ℝ] E) (p : M) (X : Qd (𝓡 n) p)
    (hA : Qk (𝓡 n) (𝓘(ℝ, E →L[ℝ] E)) A p)
    (hB : Qk (𝓡 n) (𝓘(ℝ, E →L[ℝ] E)) B p)
    (hunit : IsUnit (A p)) (P Q C : E →L[ℝ] E)
    (hA' : mvfderiv (𝓡 n) A p X = A p * P + Q * A p)
    (hB' : mvfderiv (𝓡 n) B p X = B p * P + Q * B p + C) :
    mvfderiv (𝓡 n) (fun q ↦ dGp (Ring.inverse (A q) * B q)) p X =
      dGp (Ring.inverse (A p) * C) := by
  obtain ⟨a, ha⟩ := hunit
  have hinv : HasMFDerivAt (𝓡 n) (𝓘(ℝ, E →L[ℝ] E))
      (fun q ↦ Ring.inverse (A q)) p
      ((-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) ↑a⁻¹ ↑a⁻¹).comp
        (mvfderiv (𝓡 n) A p)) := by
    have hout := hasFDerivAt_ringInverse (𝕜 := ℝ) a
    rw [ha] at hout
    convert! hout.hasMFDerivAt.comp p hA.hasMFDerivAt using 1
  have hprod := hinv.mul' hB.hasMFDerivAt
  have htrace := (dGp (E := E)).hasMFDerivAt.comp p hprod
  have hder : mvfderiv (𝓡 n)
      (fun q ↦ dGp (Ring.inverse (A q) * B q)) p X =
      dGp (Ring.inverse (A p) * mvfderiv (𝓡 n) B p X +
        (-((↑a⁻¹ : E →L[ℝ] E) * mvfderiv (𝓡 n) A p X * (↑a⁻¹ : E →L[ℝ] E))) * B p) := by
    convert! congrArg (fun L : TangentSpace (𝓡 n) p →L[ℝ] ℝ ↦ L X) htrace.mfderiv using 1
  have qhn : Ring.inverse (A p) = (↑a⁻¹ : E →L[ℝ] E) := by
    rw [← ha, Ring.inverse_unit]
  have cOt : Ring.inverse (A p) * mvfderiv (𝓡 n) B p X +
      (-((↑a⁻¹ : E →L[ℝ] E) * mvfderiv (𝓡 n) A p X * (↑a⁻¹ : E →L[ℝ] E))) * B p =
      (↑a⁻¹ : E →L[ℝ] E) * C + ((↑a⁻¹ : E →L[ℝ] E) * B p) * P -
        P * ((↑a⁻¹ : E →L[ℝ] E) * B p) := by
    rw [hA', hB', qhn, ← ha]
    noncomm_ring [a.inv_mul, a.mul_inv]
    simp only [← mul_assoc, a.inv_mul, one_mul]
  rw [hder, cOt, map_sub, map_add, zci P,
    add_sub_cancel_right, qhn]
section InnerProduct
variable {V : Type*} [Qc V] [Qt ℝ V]
  [FiniteDimensional ℝ V]
theorem zcj (G B : V →L[ℝ] V →L[ℝ] ℝ)
    (hunit : IsUnit (bf8 G)) :
    Qo ℝ ∞ (fun z : (V →L[ℝ] V →L[ℝ] ℝ) × (V →L[ℝ] V →L[ℝ] ℝ) ↦
      dGq z.1 z.2) (G, B) := by
  have hG : Qo ℝ ∞ (fun z : (V →L[ℝ] V →L[ℝ] ℝ) ×
      (V →L[ℝ] V →L[ℝ] ℝ) ↦ bf8 z.1) (G, B) := by
    exact ((bf8 (E := V)).contDiff.comp contDiff_fst).contDiffAt
  have hB : Qo ℝ ∞ (fun z : (V →L[ℝ] V →L[ℝ] ℝ) ×
      (V →L[ℝ] V →L[ℝ] ℝ) ↦ bf8 z.2) (G, B) := by
    exact ((bf8 (E := V)).contDiff.comp contDiff_snd).contDiffAt
  obtain ⟨a, ha⟩ := hunit
  have hinv := contDiffAt_ringInverse (n := ∞) ℝ a
  rw [ha] at hinv
  exact dGp.contDiff.contDiffAt.comp (G, B) ((hinv.comp (G, B) hG).mul hB)
theorem qho
    (G B : M → V →L[ℝ] V →L[ℝ] ℝ) (p : M) (X : Qd (𝓡 n) p)
    (hG : Qk (𝓡 n) (𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) G p)
    (hB : Qk (𝓡 n) (𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) B p)
    (hunit : IsUnit (bf8 (G p))) (P : V →L[ℝ] V)
    (C : V →L[ℝ] V →L[ℝ] ℝ)
    (hG' : ∀ v w, mvfderiv (𝓡 n) G p X v w = G p (P v) w + G p v (P w))
    (hB' : ∀ v w, mvfderiv (𝓡 n) B p X v w = B p (P v) w + B p v (P w) + C v w) :
    mvfderiv (𝓡 n) (fun q ↦ dGq (G q) (B q)) p X =
      dGq (G p) C := by
  have hGO := (bf8 (E := V)).mdifferentiableAt.comp p hG
  have hBO := (bf8 (E := V)).mdifferentiableAt.comp p hB
  apply zch _ _ p X hGO hBO hunit P P.adjoint (bf8 C)
  · change mvfderiv (𝓡 n) (fun q ↦ bf8 (G q)) p X = _
    rw [gMO bf8 G p hG X]
    ext v
    apply ext_inner_right ℝ
    intro w
    simpa only [Function.comp_apply, add_apply, mul_apply_eq_comp, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, eXM] using hG' v w
  · change mvfderiv (𝓡 n) (fun q ↦ bf8 (B q)) p X = _
    rw [gMO bf8 B p hB X]
    ext v
    apply ext_inner_right ℝ
    intro w
    simpa only [Function.comp_apply, add_apply, mul_apply_eq_comp, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left, eXM] using hB' v w
end InnerProduct
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qc E] [Qh ℝ E]
theorem lv7 (f : ℝ × ℝ → E) (B : ℝ × (E × E) → E × E)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hf : Qf ℝ ∞ f U)
    (s : ℝ) (hs : (s, 0) ∈ U)
    (hB : Qw ℝ B (s, cmB f (s, 0)))
    (azn : ∀ᶠ u in 𝓝 (0 : ℝ), Qn (fun r ↦ cmB f (r, u))
      (B (s, cmB f (s, u))) s) :
    let Y : ℝ → E := fun r ↦ deriv (fun u ↦ f (r, u)) 0
    Qn (fun r ↦ (Y r, deriv Y r))
      (fderiv ℝ B (s, cmB f (s, 0)) (0, (Y s, deriv Y s))) s := by
  let Y : ℝ → E := fun r ↦ deriv (fun u ↦ f (r, u)) 0
  have hlin := qe0 (cmB f) B s
    ((qe5 f U hU hf).contDiffAt (hU.mem_nhds hs)) hB azn
  have heq : (fun r ↦ deriv (fun u ↦ cmB f (r, u)) 0) =ᶠ[𝓝 s]
      (fun r ↦ (Y r, deriv Y r)) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hs)] with r hr
    exact y5O f U hU hf r hr
  rw [heq.eq_of_nhds] at hlin
  exact hlin.congr_of_eventuallyEq heq.symm
end PoincareMT.xT
end
section
open Set MeasureTheory
open scoped ContDiff
namespace PoincareMT.abG
variable {E : Type*} [Qc E] [Qt ℝ E]
  [FiniteDimensional ℝ E] [Qs E] [Qy E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
omit [FiniteDimensional ℝ E] [Qs E] [Qy E] in
theorem y1N (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hi : B.IsInvertible) (hs : ∀ v w, B v w = B w v) (d e : E →L[ℝ] ℝ) :
    d (B.inverse e) = e (B.inverse d) := by
  have hd := congrArg (fun a : E →L[ℝ] ℝ ↦ a (B.inverse e)) (hi.self_apply_inverse d)
  have he := congrArg (fun a : E →L[ℝ] ℝ ↦ a (B.inverse d)) (hi.self_apply_inverse e)
  exact hd.symm.trans ((hs _ _).trans he)
theorem y1O {ι : Type*} [Fintype ι] (b : Qv ι ℝ E)
    {U : Set E} (hU : IsOpen U) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ u ψ : E → ℝ}
    (hB : Qf ℝ 1 B U) (hρ : Qf ℝ 1 ρ U)
    (hi : ∀ x ∈ U, (B x).IsInvertible) (hBs : ∀ x ∈ U, ∀ v w, B x v w = B x w v)
    (hu : Qf ℝ 2 u U) (hψ : Qu ℝ 2 ψ)
    (hc : Qm ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x ↦ u x * LinearMap.trace ℝ E
      (fderiv ℝ (bko B ρ ψ) x).toLinearMap) μ ∧
    Integrable (fun x ↦ ψ x * LinearMap.trace ℝ E
      (fderiv ℝ (bko B ρ u) x).toLinearMap) μ ∧
    (∫ x, u x * LinearMap.trace ℝ E
      (fderiv ℝ (bko B ρ ψ) x).toLinearMap ∂μ) =
    ∫ x, ψ x * LinearMap.trace ℝ E
      (fderiv ℝ (bko B ρ u) x).toLinearMap ∂μ := by
  have hVu : Qf ℝ 1 (bko B ρ u) U := by
    intro x hx
    exact (mjL (hB.contDiffAt (hU.mem_nhds hx))
      (hρ.contDiffAt (hU.mem_nhds hx)) (hu.contDiffAt (hU.mem_nhds hx))
      (hi x hx)).contDiffWithinAt
  have hVψ := qdC hU hB hρ hψ.contDiffOn hi hs
  have hleft := y1K (μ := μ) b hU
    (hu.of_le (by norm_num)) hVψ (y1Q B ρ hc)
    ((gMw B ρ ψ).trans hs)
  have hright := y1M (μ := μ) b hU
    (hψ.of_le (by norm_num)) hVu hc hs
  refine ⟨hleft.1, hright.1, hleft.2.2.trans ?_⟩
  rw [hright.2.2]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ by
    by_cases hx : x ∈ U
    · simp only [bko, map_smul, smul_eq_mul]
      rw [y1N (B x) (hi x hx) (hBs x hx)]
    · have hxs : x ∉ tsupport ψ := fun h ↦ hx (hs h)
      simp only [bko, fderiv_of_notMem_tsupport ℝ hxs, map_zero,
        smul_zero, zero_apply])
end PoincareMT.abG
end
section
open MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology
namespace PoincareMT.abG
variable {E : Type*} [Qc E] [Qh ℝ E]
  [FiniteDimensional ℝ E] [Qs E] [Qy E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
theorem y1V {κ : ℕ → ContDiffBump (0 : E)}
    (hκ : Tendsto (fun j ↦ (κ j).rOut) atTop (𝓝 0)) {f : E → ℝ} {x : E}
    (hf : Qo ℝ 2 f x) :
    Tendsto (fun j ↦ fderiv ℝ ((κ j).normed μ ⋆[lsmul ℝ ℝ, μ] f) x)
      atTop (𝓝 (fderiv ℝ f x)) ∧
    Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ ((κ j).normed μ ⋆[lsmul ℝ ℝ, μ] f)) x)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ f) x)) := by
  obtain ⟨g, hg, hgc, hfg⟩ := y1W hf
  have hj := y1X (μ := μ) hκ hgc hg x
  have he := y1Y (μ := μ) hκ hfg
  rw [hfg.fderiv_eq, hfg.fderiv.fderiv_eq]
  constructor
  · apply hj.2.1.congr'
    exact he.mono (fun j hj ↦ hj.fderiv_eq.symm)
  · apply hj.2.2.congr'
    exact he.mono (fun j hj ↦ hj.fderiv.fderiv_eq.symm)
end PoincareMT.abG
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {X Y : Type*} [Qc X] [Qh ℝ X]
  [Qc Y] [Qt ℝ Y]
noncomputable def dGj (E : X × ℝ → Y)
    (B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ) (z : X × ℝ) : Y →L[ℝ] ℝ :=
  (2 * Real.sqrt z.2) • B (E z, z.2) (fderiv ℝ E z (0, 1))
noncomputable def drF (E : X × ℝ → Y)
    (B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ) (Z : X) (t : ℝ) :
    ℝ × Y × (Y →L[ℝ] ℝ) :=
  (t, E (Z, t), dGj E B (Z, t))
theorem y2W {E : X × ℝ → Y}
    {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ} {z : X × ℝ}
    (hE : Qo ℝ ∞ E z) (hB : Qo ℝ ∞ B (E z, z.2))
    (ht : 0 < z.2) : Qo ℝ ∞ (dGj E B) z := by
  exact (contDiffAt_const.mul (contDiffAt_snd.sqrt ht.ne')).smul
    ((hB.comp z (hE.prodMk contDiffAt_snd)).clm_apply
      ((hE.fderiv_right (by simp)).clm_apply contDiffAt_const))
theorem y2X
    {E : X × ℝ → Y} {A : X × ℝ → ℝ}
    {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ} {R : Y × ℝ → ℝ} {z : X × ℝ}
    (hE : Qo ℝ 2 E z) (hA : Qo ℝ 2 A z)
    (hP : Qw ℝ (dGj E B) z)
    (hL : Qw ℝ (dGl B R)
      (z.2, E z, fderiv ℝ E z (0, 1)))
    (ht : 0 < z.2) (hi : (B (E z, z.2)).IsInvertible)
    (hsym : ∀ u v : Y, B (E z, z.2) u v = B (E z, z.2) v u)
    (oD : ∀ᶠ w in 𝓝 z, ∀ h : X,
      fderiv ℝ A w (h, 0) = dGj E B w (fderiv ℝ E w (h, 0)))
    (htime : ∀ᶠ w in 𝓝 z,
      fderiv ℝ A w (0, 1) = dGl B R
        (w.2, E w, fderiv ℝ E w (0, 1)))
    (hsurj : Function.Surjective (fun h : X ↦ fderiv ℝ E z (h, 0))) :
    Qn (drF E B z.1)
      (fpX B R (drF E B z.1 z.2)) z.2 := by
  have aev (v : Y) :
      fderiv ℝ (dGl B R) (z.2, E z, fderiv ℝ E z (0, 1))
        (0, 0, v) = dGj E B z v := by
    exact y2Y hL hsym v
  have b0k : fderiv ℝ (dGj E B) z (0, 1) =
      (fderiv ℝ (dGl B R) (z.2, E z, fderiv ℝ E z (0, 1))).comp
        ((0 : Y →L[ℝ] ℝ).prod
          ((ContinuousLinearMap.id ℝ Y).prod (0 : Y →L[ℝ] Y))) := by
    ext v
    exact y2Z hE hA hP hL
      oD htime aev hsurj v
  have hd : Qn (drF E B z.1)
      (1, fderiv ℝ E z (0, 1), fderiv ℝ (dGj E B) z (0, 1)) z.2 :=
    (hasDerivAt_id z.2).prodMk
      ((dGk (hE.differentiableAt two_ne_zero)).prodMk
        (dGk hP))
  have heq : fpX B R (drF E B z.1 z.2) =
      (1, fderiv ℝ E z (0, 1), fderiv ℝ (dGj E B) z (0, 1)) := by
    dsimp only [fpX, drF, dGj]
    rw [y1e B (E z) ht hi, b0k]
  rwa [← heq] at hd
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
namespace PoincareMT.abG
variable {M E : Type*} [Qb M] [Qs M] [Qy M]
  [Qc E] [Qs E] [Qy E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
theorem y3p (e : Qj M E)
    {ψ ρ : E → ℝ} {H : M → ℝ} {A : ℝ} (hψ : Qq ψ)
    (hc : Qm ψ) (hs : tsupport ψ ⊆ e.target)
    (hρ : Qg ρ e.target) (hH : Measurable H)
    (hbound : ∀ᵐ y ∂μ, y ∈ tsupport ψ → |ρ y * H (e.symm y)| ≤ A) :
    Integrable (fun y ↦ ψ y * (ρ y * H (e.symm y))) μ := by
  let a := fun y ↦ ψ y * (ρ y * H (e.symm y))
  have hzero (y : E) (hy : y ∉ e.target) : a y = 0 := by
    have hnot : y ∉ tsupport ψ := fun h ↦ hy (hs h)
    simp only [a, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  have hm : AEStronglyMeasurable a (μ.restrict e.target) :=
    (hψ.measurable.aemeasurable.mul
      ((hρ.aemeasurable e.open_target.measurableSet).mul
        (hH.comp_aemeasurable (e.symm.continuousOn.aemeasurable
          e.open_target.measurableSet)))).aestronglyMeasurable
  have y4a : AEStronglyMeasurable a μ := by
    have h := (aestronglyMeasurable_indicator_iff e.open_target.measurableSet).mpr hm
    have he : e.target.indicator a = a := by
      funext y
      by_cases hy : y ∈ e.target
      · exact indicator_of_mem hy a
      · simp only [indicator_of_notMem hy, hzero y hy]
    rwa [he] at h
  apply ((hψ.integrable_of_hasCompactSupport hc).abs.mul_const A).mono' y4a
  filter_upwards [hbound] with y hy
  change ‖a y‖ ≤ |ψ y| * A
  by_cases hys : y ∈ tsupport ψ
  · simp only [a, Real.norm_eq_abs, abs_mul]
    simpa only [abs_mul] using mul_le_mul_of_nonneg_left (hy hys) (abs_nonneg (ψ y))
  · simp only [a, image_eq_zero_of_notMem_tsupport hys, zero_mul, norm_zero, abs_zero, le_refl]
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M] [T3Space M]
set_option backward.isDefEq.respectTransparency false in
theorem foV (g : RiemannianMetric n M) (q : M) :
    letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Qz (Qa ℝ (Fin n))
        (Qd (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    ∃ r : ℝ, 0 < r ∧
      Metric.ball (extChartAt (𝓡 n) q q) r ⊆ (extChartAt (𝓡 n) q).target ∧
      ∃ C : ℝ≥0, Ja C (extChartAt (𝓡 n) q).symm
        (Metric.ball (extChartAt (𝓡 n) q q) r) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qz (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let (x : Qa ℝ (Fin n)) : Qc (Qd (𝓡 n) x) :=
    normedAddCommGroupTangentSpaceVectorSpace x
  let (x : Qa ℝ (Fin n)) : Qh ℝ (Qd (𝓡 n) x) :=
    normedSpaceTangentSpaceVectorSpace x
  obtain ⟨C, hC, hbound⟩ := eventually_norm_mfderivWithin_symm_extChartAt_lt (𝓡 n) q
  have aWT : ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) q q),
      ‖mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm y‖ < C := by
    simpa only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ, mfderivWithin_univ]
      using hbound
  obtain ⟨r, hr, aQe⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (extChartAt_target_mem_nhds (I := 𝓡 n) q) aWT)
  have htarget : Metric.ball (extChartAt (𝓡 n) q q) r ⊆ (extChartAt (𝓡 n) q).target :=
    fun y hy ↦ (aQe hy).1
  refine ⟨r, hr, htarget, ⟨C, hC.le⟩, ?_⟩
  intro x hx y hy
  apply isl g (convex_ball _ _) Metric.isOpen_ball
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := 1) q).mono htarget) ?_ hx hy
  intro z hz v
  have aB7 : ‖mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z v‖ =
      g.cV ((extChartAt (𝓡 n) q).symm z)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z v) :=
    norm_eq_sqrt_real_inner _
  rw [← aB7]
  exact (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z).le_opNorm v |>.trans
    (mul_le_mul_of_nonneg_right (aQe hz).2.le (norm_nonneg _))
end PoincareMT.abG
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.abG
variable {E : Type*} [Qc E] [Qt ℝ E]
theorem y0U {f : E → ℝ} (x v : E) {t : ℝ}
    (hf : Qo ℝ 2 f (x + t • v)) :
    deriv (deriv (fun s : ℝ ↦ f (x + s • v))) t =
      fderiv ℝ (fderiv ℝ f) (x + t • v) v v := by
  let F := fun s : ℝ ↦ f (x + s • v)
  have heq : (fun s : ℝ ↦ f ((x + t • v) + s • v)) = fun s ↦ F (t + s) := by
    funext s
    simp only [F, add_smul, add_assoc]
  have h := j2z hf v
  rw [heq] at h
  have fO : deriv (fun s ↦ F (t + s)) = fun s ↦ deriv F (t + s) :=
    funext (deriv_comp_const_add F t)
  rw [fO, deriv_comp_const_add, add_zero] at h
  exact h
theorem qdc {f : E → ℝ} (x v : E) {t : ℝ}
    (hf : Qo ℝ 2 f (x + t • v)) (K : ℝ) :
    deriv (deriv (fun s : ℝ ↦ f (x + s • v) - K * ‖x + s • v‖ ^ 2 / 2)) t =
      fderiv ℝ (fderiv ℝ f) (x + t • v) v v - K * ‖v‖ ^ 2 := by
  have hnorm (s : ℝ) : K * ‖x + s • v‖ ^ 2 / 2 =
      K * ‖x‖ ^ 2 / 2 + (K * inner ℝ x v) * s + (K * ‖v‖ ^ 2 / 2) * s ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  simp_rw [hnorm]
  have w8 : Qo ℝ 2 (fun s : ℝ ↦ f (x + s • v)) t :=
    hf.comp t (by fun_prop)
  rw [j2A w8, y0U x v hf]
  ring
theorem y0V {s : Set E} {f : E → ℝ} {K : ℝ}
    (hs : Convex ℝ s) (hf : Qg f s)
    (axW : ∀ x ∈ s, ∃ B : E → ℝ,
      B x = f x ∧ (∀ᶠ y in 𝓝 x, f y ≤ B y) ∧ Qo ℝ 2 B x ∧
        ∀ v : E, fderiv ℝ (fderiv ℝ B) x v v ≤ K * ‖v‖ ^ 2) :
    ConcaveOn ℝ s (fun x ↦ f x - K * ‖x‖ ^ 2 / 2) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  let L := fun t : ℝ ↦ x + t • (y - x)
  have qdd (t : ℝ) : L t = (1 - t) • x + t • y := by
    dsimp only [L]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hL : Continuous L := by dsimp only [L]; fun_prop
  have hLmem : MapsTo L (Icc 0 1) s := by
    intro t ht
    rw [qdd]
    exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let F := fun t ↦ f (L t) - K * ‖L t‖ ^ 2 / 2
  have hF : Qg F (Icc 0 1) :=
    (hf.comp hL.continuousOn hLmem).sub
      (show Continuous (fun t ↦ K * ‖L t‖ ^ 2 / 2) by fun_prop).continuousOn
  have j4 (c : ℝ) (hc : c ∈ Ioo 0 1) : ∃ B : ℝ → ℝ,
      B c = F c ∧ (∀ᶠ t in 𝓝 c, F t ≤ B t) ∧
        Qo ℝ 2 B c ∧ deriv (deriv B) c ≤ 0 := by
    obtain ⟨B, hBc, j4, hB, kJ⟩ := axW (L c) (hLmem ⟨hc.1.le, hc.2.le⟩)
    refine ⟨fun t ↦ B (L t) - K * ‖L t‖ ^ 2 / 2, ?_, ?_, ?_, ?_⟩
    · simp only [hBc, F]
    · have iJ : ∀ᶠ t in 𝓝 c, f (L t) ≤ B (L t) := hL.continuousAt j4
      exact iJ.mono (fun t ht ↦ sub_le_sub_right ht _)
    · exact (hB.comp c (by dsimp only [L]; fun_prop)).sub
        ((contDiffAt_const.mul ((show ContDiffAt ℝ 2 L c by
          dsimp only [L]; fun_prop).norm_sq ℝ)).div_const 2)
    · rw [qdc x (y - x) hB K]
      exact sub_nonpos.mpr (kJ (y - x))
  have hb1 : b ≤ 1 := by linarith
  have h := y0W hF j4 (x := b) ⟨hb, hb1⟩
  have h0 : L 0 = x := by simp [L]
  have h1 : L 1 = y := by simp [L]
  have y0X : L b = a • x + b • y := by
    rw [qdd, show 1 - b = a by linarith]
  simpa only [F, h0, h1, y0X, show 1 - b = a by linarith, smul_eq_mul] using h
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y4i (g : RiemannianMetric n M)
    (f : Jk (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (d7 : ∀ x v w : Qa ℝ (Fin n),
      axQ g f x v w = inner ℝ v w)
    (q : M) (v w : Qd (𝓡 n) q) :
    g.inner q v w = inner ℝ (mfderiv (𝓡 n) (𝓡 n) f.symm q v)
      (mfderiv (𝓡 n) (𝓡 n) f.symm q w) := by
  have hid : (f : Qa ℝ (Fin n) → M) ∘ f.symm = id :=
    funext f.apply_symm_apply
  have hcomp (a : Qd (𝓡 n) q) :
      mfderiv (𝓡 n) (𝓡 n) f (f.symm q) (mfderiv (𝓡 n) (𝓡 n) f.symm q a) = a := by
    have h := mfderiv_comp_apply q
      ((f.contMDiffAt (x := f.symm q)).mdifferentiableAt (by simp))
      ((f.symm.contMDiffAt (x := q)).mdifferentiableAt (by simp)) a
    rw [hid, mfderiv_id] at h
    exact h.symm
  have h := d7 (f.symm q) (mfderiv (𝓡 n) (𝓡 n) f.symm q v)
    (mfderiv (𝓡 n) (𝓡 n) f.symm q w)
  change g.inner (f (f.symm q))
    (mfderiv (𝓡 n) (𝓡 n) f (f.symm q) (mfderiv (𝓡 n) (𝓡 n) f.symm q v))
    (mfderiv (𝓡 n) (𝓡 n) f (f.symm q) (mfderiv (𝓡 n) (𝓡 n) f.symm q w)) = _ at h
  have h' : g.inner (f (f.symm q)) v w =
      inner ℝ (mfderiv (𝓡 n) (𝓡 n) f.symm q v)
        (mfderiv (𝓡 n) (𝓡 n) f.symm q w) := by
    simpa only [hcomp] using h
  exact (congrArg (fun y : M ↦ g.inner y v w) (f.apply_symm_apply q)).symm.trans h'
end PoincareMT.abG
end
section
open scoped ContDiff BigOperators
namespace PoincareMT.abG
variable {E : Type*} [Qc E] [Qt ℝ E]
  [FiniteDimensional ℝ E]
theorem mjX {ι : Type*} [Fintype ι]
    (b : Qv ι ℝ E) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ f : E → ℝ} {x : E}
    (hB : Qo ℝ 1 B x) (hρ : Qw ℝ ρ x) (hf : Qo ℝ 2 f x)
    (hi : (B x).IsInvertible) (C : E ≃L[ℝ] E)
    (hC : ∀ v w, B x (C v) (C w) = inner ℝ v w) :
    LinearMap.trace ℝ E (fderiv ℝ (bko B ρ f) x).toLinearMap =
      ρ x * (∑ i, (fderiv ℝ (fderiv ℝ f) x (C (b i)) (C (b i)) -
        fderiv ℝ B x (C (b i)) ((B x).inverse (fderiv ℝ f x)) (C (b i)))) +
      fderiv ℝ ρ x ((B x).inverse (fderiv ℝ f x)) := by
  unfold bko
  rw [qdx hρ
    ((j2D hB hf hi).differentiableAt one_ne_zero),
    qdw b (B x) C hC]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have h := qdt hB hf hi (C (b i)) (C (b i))
  change _ + _ = _ at h
  exact eq_sub_of_add_eq h
end PoincareMT.abG
end
section
namespace PoincareMT.je
theorem l1p
    {A C c rho v : ℝ} (hA : 0 < A) (hC : 0 < C) (jD : 0 < rho) (hv : 0 < v)
    (hc : c ≤ 1 / (64 * A * C)) (cQ : v ≤ rho ^ 2 / (64 * A)) :
    0 < max (rho⁻¹ ^ 2) (C * c / v) ∧
      A * max (rho⁻¹ ^ 2) (C * c / v) * v ≤ 1 / 64 := by
  obtain ⟨hpos, aed⟩ := xMb (A := 16 * A)
    (by positivity) hC jD hv
    (by convert hc using 1; ring) (by convert cQ using 1; ring)
  exact ⟨hpos, by nlinarith⟩
theorem l1s
    {A B L a v : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hL : 0 < L)
    (ha : 0 < a) (hav : a ≤ v) (aed : A * L * v ≤ 1 / 64) :
    0 < Real.sqrt a / (4 * A * B) ∧
      Real.sqrt a / (4 * A * B) < (Real.sqrt (2 * L))⁻¹ / (8 * A) := by
  have agt : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have am1 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hv : 0 < v := ha.trans_le hav
  have hLa : L * a ≤ 1 / 64 := by
    calc
      L * a ≤ L * v := mul_le_mul_of_nonneg_left hav hL.le
      _ ≤ A * L * v := by nlinarith [mul_nonneg hL.le hv.le]
      _ ≤ 1 / 64 := aed
  have l1M := Real.sq_sqrt ha.le
  have xMc := Real.sq_sqrt (by positivity : 0 ≤ 2 * L)
  have hroot : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.2 (by positivity)
  have ad7 : 2 * Real.sqrt a * Real.sqrt (2 * L) < B := by
    have hnonneg : 0 ≤ 2 * Real.sqrt a * Real.sqrt (2 * L) := by positivity
    have aek : (2 * Real.sqrt a * Real.sqrt (2 * L)) ^ 2 = 8 * a * L := by
      calc
        _ = 4 * (Real.sqrt a) ^ 2 * (Real.sqrt (2 * L)) ^ 2 := by ring
        _ = _ := by rw [l1M, xMc]; ring
    nlinarith [sq_nonneg (B - 1)]
  refine ⟨by positivity, ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < 4 * A * B)).2
  have hid : ((Real.sqrt (2 * L))⁻¹ / (8 * A)) * (4 * A * B) =
      B / (2 * Real.sqrt (2 * L)) := by
    field_simp
    ring
  rw [hid]
  apply (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (2 * L))).2
  nlinarith
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
theorem jTb
    {M : Type u} {N : Type v} [Qb M] [Qb N]
    [Qe (Qa ℝ (Fin 3)) M]
    [Qe (Qa ℝ (Fin 3)) N]
    [Ql (𝓡 3) ∞ M] [Ql (𝓡 3) ∞ N]
    [Nonempty M]
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (aQ8 : Topology.IsOpenEmbedding (fun x : U => f x))
    (hsmooth : Jm (𝓡 3) (𝓡 3) ∞ f U) :
    ∃ phi : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞,
      (phi : M → N) = f ∧ phi.source = U ∧ phi.target = f '' U := by
  have hinj : InjOn f U := fun x hx y hy hxy =>
    congrArg Subtype.val (aQ8.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  let q := hinj.toPartialEquiv f U
  let H := OpenPartialHomeomorph.ofContinuousOpenRestrict q
    hsmooth.contMDiffOn.continuousOn aQ8.isOpenMap hU
  have yQ : Qi (𝓡 3) (𝓡 3) ∞ H.symm H.target := by
    intro y hy
    have hx := H.map_target hy
    have hleft : ∀ᶠ z in 𝓝 (H.symm y), H.symm (f z) = z := by
      filter_upwards [H.open_source.mem_nhds hx] with z hz
      exact H.left_inv hz
    have hlocal := hsmooth ⟨H.symm y, hx⟩
    have h := Poincare.cxZ hlocal.contMDiffAt
      (hlocal.mfderivToContinuousLinearEquiv (by simp)).bijective hleft
    have hright : f (H.symm y) = y := H.right_inv hy
    rw [hright] at h
    exact h.contMDiffWithinAt
  exact ⟨{ H.toPartialEquiv with
    open_source := H.open_source
    open_target := H.open_target
    contMDiffOn_toFun := hsmooth.contMDiffOn
    contMDiffOn_invFun := yQ }, rfl, rfl, rfl⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem xpv
    {n k : ℕ} {M N A : Type*}
    [Qb M] [Qb N] [Qb A]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin n)) N]
    [Qe (Qa ℝ (Fin k)) A]
    [Ql (𝓡 n) ∞ M] [Ql (𝓡 n) ∞ N] [Ql (𝓡 k) ∞ A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {projection : N → M} (hcover : IsCoveringMap projection)
    (hlocal : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ projection)
    (f : A → M) (hf : Qp (𝓡 k) (𝓡 n) ∞ f)
    (a0 : A) (p0 : N) (hp0 : projection p0 = f a0) :
    ∃ F : A → N, Qp (𝓡 k) (𝓡 n) ∞ F ∧ F a0 = p0 ∧
      (∀ a, projection (F a) = f a) ∧
      ∀ a, (mfderiv (𝓡 n) (𝓡 n) projection (F a)).comp
        (mfderiv (𝓡 k) (𝓡 n) F a) = mfderiv (𝓡 k) (𝓡 n) f a := by
  obtain ⟨F, ⟨hF0, r8⟩, _⟩ := hcover.existsUnique_continuousMap_lifts
    ⟨f, hf.continuous⟩ a0 p0 hp0
  have heq (a : A) : projection (F a) = f a := congrFun r8 a
  have hF : Qp (𝓡 k) (𝓡 n) ∞ F := by
    intro a
    let hi := hlocal (F a)
    have hinv : Jb (𝓡 n) (𝓡 n) ∞ hi.localInverse (f a) := by
      rw [← heq a]
      exact hi.localInverse_contMDiffAt
    have ae3 : (fun z => hi.localInverse (f z)) =ᶠ[𝓝 a] F := by
      filter_upwards [F.continuous.continuousAt.eventually
        hi.localInverse_eventuallyEq_left] with z hz
      simpa only [Function.comp_apply, id_eq, heq] using hz
    exact (hinv.comp a (hf a)).congr_of_eventuallyEq ae3.symm
  refine ⟨F, hF, hF0, heq, ?_⟩
  intro a
  have hd := mfderiv_comp a ((hlocal (F a)).mdifferentiableAt (by simp))
    ((hF a).mdifferentiableAt (by simp))
  rw [r8] at hd
  exact hd.symm
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.au6.Transport
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  [PreconnectedSpace M]
@[instance_reducible]
noncomputable def p2w (g : RiemannianMetric n M) :
    Jg M := by
  letI : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qz (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  exact EMetricSpace.toMetricSpace cOd
end PoincareMT.au6.Transport
end
section
open Function Set Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace PoincareMT.au6.Transport
section yvF
variable {X E V : Type*} [Je X]
  [Qc E] [Qh ℝ E]
  [Qc V] [Qh ℝ V]
theorem yvG
    (e : Qj X E) (A : E ≃L[ℝ] V)
    {s : Set X} {W : Set V} {C : ℝ≥0} (t : E)
    (yI : Ja C (fun x => A (e x)) s)
    (yQ : Ja C (fun v => e.symm (A.symm v)) W)
    (hshift : ∀ x ∈ s, A (e x - t) ∈ W) :
    Ja (C * C) (fun x => e.symm (e x - t)) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  calc
    dist (e.symm (e x - t)) (e.symm (e y - t))
        = dist (e.symm (A.symm (A (e x - t))))
            (e.symm (A.symm (A (e y - t)))) := by simp
    _ ≤ (C : ℝ) * dist (A (e x - t)) (A (e y - t)) :=
      yQ.dist_le_mul _ (hshift x hx) _ (hshift y hy)
    _ = (C : ℝ) * dist (A (e x)) (A (e y)) := by
      rw [map_sub, map_sub, dist_sub_right]
    _ ≤ (C : ℝ) * ((C : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (yI.dist_le_mul x hx y hy) C.coe_nonneg
    _ = (C * C : ℝ≥0) * dist x y := by simp [mul_assoc]
end yvF
section yvH
variable {X N E F V : Type*} [Je X] [Je N]
  [Qc E] [Qh ℝ E]
  [Qc F] [Qh ℝ F]
  [Qc V] [Qh ℝ V]
theorem yvI
    (e : Qj X E) (h : N → F) (B : F →L[ℝ] V)
    {q : X → N} {f : E → F} {s : Set X} {W : Set N}
    {C K D : ℝ≥0} {r : ℝ}
    (hq : LipschitzWith K q)
    (htarget : Ja C (fun y => B (h y)) W)
    (bWy : ∀ t ∈ ball (0 : E) r,
      Ja D (fun x => e.symm (e x - t)) s)
    (himage : ∀ x ∈ s, ∀ t ∈ ball (0 : E) r, q (e.symm (e x - t)) ∈ W)
    (hext : ∀ x ∈ s, ∀ t ∈ ball (0 : E) r,
      f (e x - t) = h (q (e.symm (e x - t)))) :
    ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ ball (0 : E) r,
      dist (B (f (e x - t))) (B (f (e y - t))) ≤
        (C * K * D : ℝ≥0) * dist x y := by
  intro x hx y hy t ht
  rw [hext x hx t ht, hext y hy t ht]
  calc
    dist (B (h (q (e.symm (e x - t))))) (B (h (q (e.symm (e y - t)))))
        ≤ (C : ℝ) * dist (q (e.symm (e x - t))) (q (e.symm (e y - t))) :=
      htarget.dist_le_mul _ (himage x hx t ht) _ (himage y hy t ht)
    _ ≤ (C : ℝ) * ((K : ℝ) * dist (e.symm (e x - t)) (e.symm (e y - t))) :=
      mul_le_mul_of_nonneg_left (hq.dist_le_mul _ _) C.coe_nonneg
    _ ≤ (C : ℝ) * ((K : ℝ) * ((D : ℝ) * dist x y)) := by
      apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
      exact mul_le_mul_of_nonneg_left
        ((bWy t ht).dist_le_mul x hx y hy) K.coe_nonneg
    _ = (C * K * D : ℝ≥0) * dist x y := by simp [mul_assoc]
end yvH
section yvJ
variable {X N E F V : Type*} [Je X] [PseudoEMetricSpace N]
  [Qc E] [Qh ℝ E] [FiniteDimensional ℝ E]
  [Qs E] [Qy E]
  [Qc F] [Qh ℝ F] [Jd F]
  [Qc V] [Qh ℝ V] [Jd V]
  {μ : Measure E} [μ.IsAddHaarMeasure]
theorem yvD
    (h : Qj N F) (B : F ≃L[ℝ] V)
    (φ : ContDiffBump (0 : E)) (a : X → E)
    {f : E → F} {q : X → F} {ρ : X → ℝ} {s : Set X} {W : Set V}
    {L A δ C : ℝ≥0}
    (hf : LocallyIntegrable f μ)
    (hq : ∀ x ∈ s, q x = f (a x))
    (hbound : ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ ball (0 : E) φ.rOut,
      dist (B (f (a x - t))) (B (f (a y - t))) ≤ (L : ℝ) * dist x y)
    (hρ : Ja A ρ s) (cKt : ∀ x ∈ s, ρ x ∈ Icc 0 1)
    (lZ : ∀ x ∈ s,
      dist (B (bzT μ φ f (a x))) (B (q x)) ≤ δ)
    (yQ : Ja C (fun v => h.symm (B.symm v)) W)
    (hrange : ∀ x ∈ s,
      B (aVn ρ q (fun y => bzT μ φ f (a y)) x) ∈ W) :
    Ja (C * (L + A * δ))
      (fun x => h.symm
        (aVn ρ q (fun y => bzT μ φ f (a y)) x)) s := by
  have yvK : Ja L (fun x => B (q x)) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [sub_zero, ← hq x hx, ← hq y hy] using
      hbound x hx y hy 0 (mem_ball_self φ.rOut_pos)
  have mbG : Ja L
      (fun x => B (bzT μ φ f (a x))) s :=
    yvx
      φ a B.toContinuousLinearMap hf hbound
  have bVT := k7W hρ cKt yvK mbG lZ
  have hmap (x : X) :
      B (aVn ρ q (fun y => bzT μ φ f (a y)) x) =
        aVn ρ (fun y => B (q y))
          (fun y => B (bzT μ φ f (a y))) x := by
    simp only [aVn, map_add, map_smul]
  have hmaps : MapsTo
      (aVn ρ (fun y => B (q y))
        (fun y => B (bzT μ φ f (a y)))) s W := by
    intro x hx
    rw [← hmap]
    exact hrange x hx
  have hc := yQ.comp bVT hmaps
  intro x hx y hy
  simpa only [Function.comp_apply, ← hmap, B.symm_apply_apply] using hc hx hy
end yvJ
end PoincareMT.au6.Transport
end
section
open Set
namespace Poincare.Topology
variable {X : Type*} [Qb X] [T2Space X]
  [LocallyConnectedSpace X] [PreconnectedSpace X]
theorem yd7 (K : CompactExhaustion X)
    {A : Set X} (hA : ∀ L : Set X, Qr L → ¬ A ⊆ L) :
    ∃ p : ℕ → X, (∀ n, p n ∈ (K n)ᶜ) ∧
      Antitone (fun n => connectedComponentIn (K n)ᶜ (p n)) ∧
      ∀ n, ∀ L : Set X, Qr L →
        ¬ A ∩ connectedComponentIn (K n)ᶜ (p n) ⊆ L := by
  classical
  let State (n : ℕ) := {p : X // p ∈ (K n)ᶜ ∧
    ∀ L : Set X, Qr L → ¬ A ∩ connectedComponentIn (K n)ᶜ p ⊆ L}
  have hstep (n : ℕ) (p : State n) :
      ∃ q : State (n + 1), connectedComponentIn (K (n + 1))ᶜ q.val ⊆
        connectedComponentIn (K n)ᶜ p.val := by
    obtain ⟨q, hq, htrace⟩ := pW5 K p.property.2 (n + 1)
    have hne : ((A ∩ connectedComponentIn (K n)ᶜ p.val) ∩
        connectedComponentIn (K (n + 1))ᶜ q).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro heq
      exact htrace ∅ isCompact_empty (heq ▸ subset_rfl)
    obtain ⟨y, ⟨_, hyp⟩, hyq⟩ := hne
    have hmono : connectedComponentIn (K (n + 1))ᶜ q ⊆
        connectedComponentIn (K n)ᶜ q :=
      connectedComponentIn_mono q (compl_subset_compl.mpr (K.subset_succ n))
    have heq : connectedComponentIn (K n)ᶜ q = connectedComponentIn (K n)ᶜ p.val :=
      (connectedComponentIn_eq (hmono hyq)).trans (connectedComponentIn_eq hyp).symm
    have hsub : connectedComponentIn (K (n + 1))ᶜ q ⊆
        connectedComponentIn (K n)ᶜ p.val := heq ▸ hmono
    refine ⟨⟨q, hq, ?_⟩, hsub⟩
    intro L hL hAL
    exact htrace L hL (fun x hx => hAL ⟨hx.1.1, hx.2⟩)
  obtain ⟨p₀, hp₀, ba4⟩ := pW5 K hA 0
  let p : (n : ℕ) → State n := Nat.rec ⟨p₀, hp₀, ba4⟩
    (fun n prev => Classical.choose (hstep n prev))
  refine ⟨fun n => (p n).val, fun n => (p n).property.1, ?_,
    fun n => (p n).property.2⟩
  apply antitone_nat_of_succ_le
  intro n
  exact Classical.choose_spec (hstep n (p n))
end Poincare.Topology
end
section
open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [Qc E] [Qt ℝ E]
theorem wYQ {m : ℕ∞ω} :
    Qu ℝ m (fun z : E × E => stereoInvFunAux z.1 z.2) := by
  have hn : Qu ℝ m (fun z : E × E => ‖z.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  exact ((hn.add contDiff_const).inv (fun z => by positivity)).smul
    ((contDiff_const.smul contDiff_snd).add ((hn.sub contDiff_const).smul contDiff_fst))
end
section
set_option autoImplicit true
namespace PoincareMT.M10
export PoincareMT.abG (axQ)
end PoincareMT.M10
namespace PoincareMT.M10
export PoincareMT.abG (fVK)
end PoincareMT.M10
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
end PoincareMT
end
section
universe u
namespace PoincareMT
structure ntw where
  smooth : ggV.{u}
  topological : gNu.{u}
end PoincareMT
end
