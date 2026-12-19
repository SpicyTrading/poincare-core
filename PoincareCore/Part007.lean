/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Lattice
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Polygon.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Topology.Order.Bornology
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Convert
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Clopen
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic.NormNum
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Maps.Basic
import Mathlib.Data.Set.Function
import Mathlib.Topology.Closure
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homotopy.Path
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homeomorph.TransferInstance
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Set.Image
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Separation.Connected
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Between
import Mathlib.Order.Interval.Set.UnorderedInterval
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => ContDiff
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => IsCompact
local notation:max "Qg" => Continuous
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => EuclideanSpace
local notation:max "Qj" => HasCompactSupport
local notation:max "Qk" => ContDiffOn
local notation:max "Ql" => InnerProductSpace
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => ContMDiffOn
local notation:max "Qo" => HasDerivAt
local notation:max "Qp" => ContDiffAt
local notation:max "Qq" => ContinuousAt
local notation:max "Qr" => ConnectedSpace
local notation:max "Qs" => AffineSubspace
local notation:max "Qt" => AddCircle
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => LocallyConnectedSpace
local notation:max "Qw" => PreconnectedSpace
local notation:max "Qx" => IsCoveringMap
local notation:max "Qy" => LinearIndependent
local notation:max "Qz" => HasDerivWithinAt
local notation:max "Ja" => Diffeomorph
local notation:max "Jb" => AffineIndependent
local notation:max "Jc" => Differentiable
local notation:max "Jd" => IsPathConnected
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
variable {E : Type*} [Qb E] [Ql ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
theorem kwW [FiniteDimensional ℝ E] (q0 : sphere (0 : E) 1) :
    ∃ Q : Qe (sphere (0 : E) 1 × ℝ) E,
      Q.source = univ ×ˢ Ioi 0 ∧ Q.target = ({0} : Set E)ᶜ ∧
      (∀ p, Q p = p.2 • p.1.val) ∧
      (∀ z, (Q.symm z).2 = ‖z‖) ∧
      (∀ z, z ≠ 0 → (Q.symm z).1.val = ‖z‖⁻¹ • z) ∧
      Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ Q ∧
      Qn 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ Q.symm Q.target := by
  classical
  let H := homeomorphUnitSphereProd E
  let N : E → sphere (0 : E) 1 := fun z =>
    if hz : z = 0 then q0 else (H ⟨z, hz⟩).1
  let F : sphere (0 : E) 1 × ℝ → E := fun p => p.2 • p.1.val
  let G : E → sphere (0 : E) 1 × ℝ := fun z => (N z, ‖z‖)
  have hN (z : E) (hz : z ≠ 0) : (N z).val = ‖z‖⁻¹ • z := by
    dsimp only [N]
    rw [dif_neg hz]
    exact homeomorphUnitSphereProd_apply_fst_coe E ⟨z, hz⟩
  have hG (z : (({0} : Set E)ᶜ : Set E)) : G z.val = ((H z).1, ((H z).2 : ℝ)) := by
    apply Prod.ext
    · exact dif_neg z.property
    · exact (homeomorphUnitSphereProd_apply_snd_coe E z).symm
  have hFmem (p : sphere (0 : E) 1 × ℝ) (hp : p ∈ univ ×ˢ Ioi 0) : F p ≠ 0 :=
    smul_ne_zero hp.2.ne' (ne_zero_of_mem_unit_sphere p.1)
  have hGF (p : sphere (0 : E) 1 × ℝ) (hp : p ∈ univ ×ˢ Ioi 0) : G (F p) = p := by
    let pH : sphere (0 : E) 1 × Ioi (0 : ℝ) := (p.1, ⟨p.2, hp.2⟩)
    have hval : (H.symm pH).val = F p := homeomorphUnitSphereProd_symm_apply_coe E pH
    have h := hG (H.symm pH)
    rw [hval, H.apply_symm_apply] at h
    exact h
  have hFG (z : E) (hz : z ≠ 0) : F (G z) = z := by
    change ‖z‖ • (N z).val = z
    rw [hN z hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  have bbI : Qm ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ F :=
    contMDiff_snd.smul (contMDiff_coe_sphere.comp contMDiff_fst)
  let U : TopologicalSpace.Opens E := ⟨({0} : Set E)ᶜ, isOpen_compl_singleton⟩
  have hn : Qm 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y : U => ‖y.val‖) := by
    intro y
    exact (contDiffAt_norm ℝ y.property).contMDiffAt.comp y (contMDiff_subtype_val y)
  have hs : Qm 𝓘(ℝ, E) (𝓡 n) ∞
      (fun y : U => (⟨‖y.val‖⁻¹ • y.val, by
        simp [norm_smul, norm_ne_zero_iff.mpr y.property]⟩ : sphere (0 : E) 1)) :=
    ((hn.inv₀ (fun y => norm_ne_zero_iff.mpr y.property)).smul
      contMDiff_subtype_val).codRestrict_sphere _
  have cgl : Qm 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : U => G y.val) := by
    convert hs.prodMk hn using 1
    funext y
    exact Prod.ext (Subtype.ext (hN y.val y.property)) rfl
  have c70 : Qn 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ G
      ({0} : Set E)ᶜ := by
    intro z hz
    exact (contMDiffAt_subtype_iff.mp (cgl ⟨z, hz⟩)).contMDiffWithinAt
  let Q : Qe (sphere (0 : E) 1 × ℝ) E :=
    { toFun := F
      invFun := G
      source := univ ×ˢ Ioi 0
      target := ({0} : Set E)ᶜ
      map_source' := hFmem
      map_target' := fun z hz => ⟨mem_univ _, norm_pos_iff.mpr hz⟩
      left_inv' := hGF
      right_inv' := hFG
      open_source := isOpen_univ.prod isOpen_Ioi
      open_target := isOpen_compl_singleton
      continuousOn_toFun := bbI.continuous.continuousOn
      continuousOn_invFun := c70.continuousOn }
  exact ⟨Q, rfl, rfl, fun _ => rfl, fun _ => rfl, hN, bbI, c70⟩
theorem adcq [FiniteDimensional ℝ E] (q0 : sphere (0 : E) 1)
    (rho : Qe ℝ ℝ) (l b r0 : ℝ)
    (hsource : rho.source = Ioo l b) (htarget : rho.target = Ioi r0)
    (hr0 : 0 < r0) (jD : Qk ℝ ∞ rho rho.source)
    (d49 : Qk ℝ ∞ rho.symm rho.target) :
    ∃ P : Qe (sphere (0 : E) 1 × ℝ) E,
      P.source = univ ×ˢ Ioo l b ∧ P.target = {z | r0 < ‖z‖} ∧
      (∀ p, P p = rho p.2 • p.1.val) ∧
      (∀ z, (P.symm z).2 = rho.symm ‖z‖) ∧
      (∀ z, z ≠ 0 → (P.symm z).1.val = ‖z‖⁻¹ • z) ∧
      Qn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ P P.source ∧
      Qn 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ P.symm P.target := by
  obtain ⟨Q, hQs, hQt, hQf, a4m, clL, hQ, hQi⟩ :=
    kwW (n := n) q0
  let C := (OpenPartialHomeomorph.refl (sphere (0 : E) 1)).prod rho
  let P := C.trans Q
  have hPs : P.source = univ ×ˢ Ioo l b := by
    ext p
    rw [OpenPartialHomeomorph.trans_source, hQs]
    change (p ∈ univ ×ˢ rho.source ∧ (p.1, rho p.2) ∈ univ ×ˢ Ioi 0) ↔ _
    simp only [mem_prod, mem_univ, true_and, mem_Ioi, hsource]
    refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
    have h := rho.map_source (show p.2 ∈ rho.source by rwa [hsource])
    rw [htarget] at h
    exact hr0.trans h
  have hPt : P.target = {z | r0 < ‖z‖} := by
    ext z
    rw [OpenPartialHomeomorph.trans_target, hQt]
    change (z ∈ ({0} : Set E)ᶜ ∧ Q.symm z ∈ univ ×ˢ rho.target) ↔ r0 < ‖z‖
    simp only [mem_compl_iff, mem_singleton_iff, mem_prod, mem_univ, true_and,
      htarget, mem_Ioi, a4m]
    exact ⟨And.right, fun hz => ⟨norm_pos_iff.mp (hr0.trans hz), hz⟩⟩
  have hC : Qn ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      C C.source := by
    change Qn _ _ ∞ (fun p : sphere (0 : E) 1 × ℝ => (p.1, rho p.2))
      (univ ×ˢ rho.source)
    exact contMDiff_fst.contMDiffOn.prodMk
      (jD.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2))
  have hCi : Qn ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      C.symm C.target := by
    change Qn _ _ ∞ (fun p : sphere (0 : E) 1 × ℝ => (p.1, rho.symm p.2))
      (univ ×ˢ rho.target)
    exact contMDiff_fst.contMDiffOn.prodMk
      (d49.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hz => hz.2))
  refine ⟨P, hPs, hPt, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact hQf (p.1, rho p.2)
  · intro z
    change rho.symm (Q.symm z).2 = rho.symm ‖z‖
    rw [a4m]
  · intro z hz
    exact clL z hz
  · exact hQ.comp_contMDiffOn (hC.mono inter_subset_left)
  · exact hCi.comp (hQi.mono inter_subset_left) inter_subset_right
end
section
open Set Metric
open scoped ContDiff
namespace OpenPartialHomeomorph
theorem rQT
    {E : Type*} [Qb E] [Ql ℝ E]
    (tau : Qe ℝ ℝ)
    {R S m n k : ℝ}
    (hR : 0 < R) (hS : 0 < S)
    (hm : 0 < m) (hmR : m < R)
    (hn : 0 < n) (hnS : n < S)
    (hsource : tau.source = Ioo (-R) R)
    (htarget : tau.target = Ioo (-S) S)
    (kB : Qk ℝ ∞ (tau : ℝ → ℝ) tau.source)
    (cWp : Qk ℝ ∞ tau.symm tau.target)
    (hmono : StrictMonoOn (tau : ℝ → ℝ) (Ioo (-R) R))
    (hzero : tau 0 = 0)
    (hcenter : ∀ r ∈ Icc 0 m,
      0 < 1 + k * r ^ 2 ∧
      tau r = r / Real.sqrt (1 + k * r ^ 2))
    (i6h : ∀ r ∈ Icc 0 n,
      0 < 1 - k * r ^ 2 ∧
      tau.symm r = r / Real.sqrt (1 - k * r ^ 2)) :
    ∃ e : Qe E E,
      e.source = ball 0 R ∧ e.target = ball 0 S ∧
      (e : E → E) = (fun x => (tau ‖x‖ / ‖x‖) • x) ∧
      (e.symm : E → E) = (fun y => (tau.symm ‖y‖ / ‖y‖) • y) ∧
      Qk ℝ ∞ (e : E → E) e.source ∧
      Qk ℝ ∞ e.symm e.target ∧
      e 0 = 0 ∧ e.symm 0 = 0 ∧
      (∀ x ∈ e.source, ‖e x‖ = tau ‖x‖) ∧
      (∀ y ∈ e.target, ‖e.symm y‖ = tau.symm ‖y‖) ∧
      EqOn (e : E → E)
        (fun x => (Real.sqrt (1 + k * ‖x‖ ^ 2))⁻¹ • x)
        (closedBall 0 m) ∧
      EqOn (e.symm : E → E)
        (fun y => (Real.sqrt (1 - k * ‖y‖ ^ 2))⁻¹ • y)
        (closedBall 0 n) ∧
      (∀ a ∈ Ico 0 R,
        e '' {x : E | a < ‖x‖ ∧ ‖x‖ < R} =
          {y : E | tau a < ‖y‖ ∧ ‖y‖ < S}) := by
  have hs0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_neg_of_pos hR, hR⟩
  have hi0 : tau.symm 0 = 0 := by
    have h := tau.left_inv (hsource.symm ▸ hs0)
    change tau.symm (tau 0) = 0 at h
    rw [hzero] at h
    exact h
  have hpos (r : ℝ) (hr : 0 < r) (hrR : r < R) : 0 < tau r := by
    rw [← hzero]
    exact hmono hs0 ⟨hs0.1.trans hr, hrR⟩ hr
  have hipos (r : ℝ) (hr : 0 < r) (hrS : r < S) : 0 < tau.symm r := by
    have hrmem : r ∈ tau.target := by rw [htarget]; constructor <;> linarith
    have himem : tau.symm r ∈ Ioo (-R) R := hsource ▸ tau.map_target hrmem
    by_contra h
    have hle := hmono.monotoneOn himem hs0 (le_of_not_gt h)
    rw [tau.right_inv hrmem, hzero] at hle
    exact not_le_of_gt hr hle
  have eEf (x : E) (hx : x ∈ ball 0 R) : ‖x‖ ∈ Ioo (-R) R :=
    ⟨lt_of_lt_of_le hs0.1 (norm_nonneg x), mem_ball_zero_iff.mp hx⟩
  have i6i (x : E) (hx : x ∈ ball 0 S) : ‖x‖ ∈ Ioo (-S) S :=
    ⟨lt_of_lt_of_le (neg_neg_of_pos hS) (norm_nonneg x), mem_ball_zero_iff.mp hx⟩
  let F : E → E := fun x => (tau ‖x‖ / ‖x‖) • x
  let G : E → E := fun y => (tau.symm ‖y‖ / ‖y‖) • y
  have hF0 : F 0 = 0 := by simp [F]
  have hG0 : G 0 = 0 := by simp [G]
  have bEy (x : E) (hx : x ∈ ball 0 R) : ‖F x‖ = tau ‖x‖ := by
    by_cases hx0 : x = 0
    · subst x; simp only [hF0, norm_zero, hzero]
    have hp := hpos ‖x‖ (norm_pos_iff.mpr hx0) (eEf x hx).2
    change ‖(tau ‖x‖ / ‖x‖) • x‖ = _
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hp (norm_pos_iff.mpr hx0))]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx0)
  have buS (y : E) (hy : y ∈ ball 0 S) : ‖G y‖ = tau.symm ‖y‖ := by
    by_cases hy0 : y = 0
    · subst y; simp only [hG0, norm_zero, hi0]
    have hp := hipos ‖y‖ (norm_pos_iff.mpr hy0) (i6i y hy).2
    change ‖(tau.symm ‖y‖ / ‖y‖) • y‖ = _
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hp (norm_pos_iff.mpr hy0))]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy0)
  have hFmem (x : E) (hx : x ∈ ball 0 R) : F x ∈ ball 0 S := by
    rw [mem_ball_zero_iff, bEy x hx]
    exact (htarget ▸ tau.map_source (hsource.symm ▸ eEf x hx)).2
  have a7G (y : E) (hy : y ∈ ball 0 S) : G y ∈ ball 0 R := by
    rw [mem_ball_zero_iff, buS y hy]
    exact (hsource ▸ tau.map_target (htarget.symm ▸ i6i y hy)).2
  have hGF (x : E) (hx : x ∈ ball 0 R) : G (F x) = x := by
    by_cases hx0 : x = 0
    · subst x; rw [hF0, hG0]
    have hrne := norm_ne_zero_iff.mpr hx0
    have hsne := (hpos ‖x‖ (norm_pos_iff.mpr hx0) (eEf x hx).2).ne'
    change (tau.symm ‖F x‖ / ‖F x‖) • ((tau ‖x‖ / ‖x‖) • x) = x
    rw [bEy x hx, tau.left_inv (hsource.symm ▸ eEf x hx), smul_smul]
    have hmul : (‖x‖ / tau ‖x‖) * (tau ‖x‖ / ‖x‖) = 1 := by
      field_simp
    rw [hmul, one_smul]
  have hFG (y : E) (hy : y ∈ ball 0 S) : F (G y) = y := by
    by_cases hy0 : y = 0
    · subst y; rw [hG0, hF0]
    have hsne := norm_ne_zero_iff.mpr hy0
    have hrne := (hipos ‖y‖ (norm_pos_iff.mpr hy0) (i6i y hy).2).ne'
    change (tau ‖G y‖ / ‖G y‖) • ((tau.symm ‖y‖ / ‖y‖) • y) = y
    rw [buS y hy, tau.right_inv (htarget.symm ▸ i6i y hy), smul_smul]
    have hmul : (‖y‖ / tau.symm ‖y‖) * (tau.symm ‖y‖ / ‖y‖) = 1 := by
      field_simp
    rw [hmul, one_smul]
  have hFc : EqOn F (fun x => (Real.sqrt (1 + k * ‖x‖ ^ 2))⁻¹ • x)
      (closedBall 0 m) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x; simp only [hF0, smul_zero]
    have hc := hcenter ‖x‖ ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩
    change (tau ‖x‖ / ‖x‖) • x = _
    rw [hc.2]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hx0, Real.sqrt_ne_zero'.mpr hc.1]
  have hGc : EqOn G (fun y => (Real.sqrt (1 - k * ‖y‖ ^ 2))⁻¹ • y)
      (closedBall 0 n) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst y; simp only [hG0, smul_zero]
    have hc := i6h ‖y‖ ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩
    change (tau.symm ‖y‖ / ‖y‖) • y = _
    rw [hc.2]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hy0, Real.sqrt_ne_zero'.mpr hc.1]
  have djD : Qp ℝ ∞ F 0 := by
    have oq : Qp ℝ ∞
        (fun x : E => (Real.sqrt (1 + k * ‖x‖ ^ 2))⁻¹ • x) 0 := by
      apply ContDiffAt.smul _ contDiffAt_id
      apply ContDiffAt.inv _ (by simp)
      apply ContDiffAt.sqrt _ (by simp)
      exact contDiffAt_const.add (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)
    apply oq.congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds (0 : E) (lt_min hm (hm.trans hmR))] with x hx
    exact hFc (mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hx).trans (min_le_left m R)))
  have gaK : Qp ℝ ∞ G 0 := by
    have oq : Qp ℝ ∞
        (fun y : E => (Real.sqrt (1 - k * ‖y‖ ^ 2))⁻¹ • y) 0 := by
      apply ContDiffAt.smul _ contDiffAt_id
      apply ContDiffAt.inv _ (by simp)
      apply ContDiffAt.sqrt _ (by simp)
      exact contDiffAt_const.sub (contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt)
    apply oq.congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds (0 : E) (lt_min hn (hn.trans hnS))] with y hy
    exact hGc (mem_closedBall_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hy).trans (min_le_left n S)))
  have bbI : Qk ℝ ∞ F (ball 0 R) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x; exact djD.contDiffWithinAt
    apply ContDiffAt.contDiffWithinAt
    have hnorm : Qp ℝ ∞ (fun z : E => ‖z‖) x := contDiffAt_norm ℝ hx0
    have ht := kB.contDiffAt (tau.open_source.mem_nhds (hsource.symm ▸ eEf x hx))
    exact ((ht.comp x hnorm).div hnorm (norm_ne_zero_iff.mpr hx0)).smul contDiffAt_id
  have c70 : Qk ℝ ∞ G (ball 0 S) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst y; exact gaK.contDiffWithinAt
    apply ContDiffAt.contDiffWithinAt
    have hnorm : Qp ℝ ∞ (fun z : E => ‖z‖) y := contDiffAt_norm ℝ hy0
    have ht := cWp.contDiffAt (tau.open_target.mem_nhds (htarget.symm ▸ i6i y hy))
    exact ((ht.comp y hnorm).div hnorm (norm_ne_zero_iff.mpr hy0)).smul contDiffAt_id
  let e : Qe E E :=
    { toFun := F
      invFun := G
      source := ball 0 R
      target := ball 0 S
      map_source' := hFmem
      map_target' := a7G
      left_inv' := hGF
      right_inv' := hFG
      open_source := isOpen_ball
      open_target := isOpen_ball
      continuousOn_toFun := bbI.continuousOn
      continuousOn_invFun := c70.continuousOn }
  refine ⟨e, rfl, rfl, rfl, rfl, bbI, c70, hF0, hG0,
    bEy, buS, hFc, hGc, ?_⟩
  intro a ha
  have cJu : a ∈ Ioo (-R) R := ⟨lt_of_lt_of_le hs0.1 ha.1, ha.2⟩
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hxb : x ∈ ball 0 R := mem_ball_zero_iff.mpr hx.2
    change tau a < ‖F x‖ ∧ ‖F x‖ < S
    refine ⟨?_, mem_ball_zero_iff.mp (hFmem x hxb)⟩
    rw [bEy x hxb]
    exact hmono cJu (eEf x hxb) hx.1
  · intro y hy
    have hyb : y ∈ ball 0 S := mem_ball_zero_iff.mpr hy.2
    have hxb := a7G y hyb
    have hinv : tau ‖G y‖ = ‖y‖ := by rw [← bEy (G y) hxb, hFG y hyb]
    refine ⟨G y, ⟨?_, mem_ball_zero_iff.mp hxb⟩, hFG y hyb⟩
    by_contra h
    have hle := hmono.monotoneOn (eEf (G y) hxb) cJu (le_of_not_gt h)
    rw [hinv] at hle
    exact not_le_of_gt hy.1 hle
end OpenPartialHomeomorph
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff InnerProductSpace
theorem adcY
    {E : Type*} [Qb E] [Ql ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ B : Qi ℝ (Fin n) ≃ₗᵢ[ℝ] Qi ℝ (Fin n),
      ∀ x : Qi ℝ (Fin n), x ≠ 0 →
        stereographic' n (-v) ((stereographic' n v).symm x) =
          (4 / ‖x‖ ^ 2) • B x := by
  let Pv := (ℝ ∙ (v : E))ᗮ
  let Pm := (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ
  have hspan : ℝ ∙ (-(v : E)) = ℝ ∙ (v : E) := by
    simpa only [Set.neg_singleton] using
      (Submodule.span_neg (R := ℝ) ({(v : E)} : Set E))
  have hp : Pv = Pm := congrArg Submodule.orthogonal hspan.symm
  let e : Pv ≃ₗᵢ[ℝ] Pm := LinearIsometryEquiv.ofEq Pv Pm hp
  let Uv : Pv ≃ₗᵢ[ℝ] Qi ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  let Um : Pm ≃ₗᵢ[ℝ] Qi ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (-v))).repr
  refine ⟨Uv.symm.trans (e.trans Um), ?_⟩
  intro x hx
  let w : Pv := Uv.symm x
  have hw : ‖(w : E)‖ = ‖x‖ := by
    change ‖Uv.symm x‖ = ‖x‖
    exact Uv.symm.norm_map x
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have horth : ⟪(v : E), (w : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hvv : ⟪(v : E), (v : E)⟫_ℝ = 1 := by simp [hv]
  have adcZ : Pm.orthogonalProjectionOnto (w : E) = e w := by
    have h := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e w)
    simpa only [e, LinearIsometryEquiv.coe_ofEq_apply] using h
  have adc0 : Pm.orthogonalProjectionOnto (v : E) = 0 := by
    have h := Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero
      (𝕜 := ℝ) (-(v : E))
    change Pm.orthogonalProjectionOnto (-(v : E)) = 0 at h
    simpa only [map_neg, neg_eq_zero] using h
  have hz : (((stereographic' n v).symm x) : E) =
      (‖x‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w : E) +
        (‖x‖ ^ 2 + 4)⁻¹ • (‖x‖ ^ 2 - 4) • (v : E) := by
    rw [stereographic'_symm_apply]
    change (‖(w : E)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w : E) +
      (‖(w : E)‖ ^ 2 + 4)⁻¹ • (‖(w : E)‖ ^ 2 - 4) • (v : E) = _
    rw [hw]
  have hi : ⟪((-v : sphere (0 : E) 1) : E),
      (((stereographic' n v).symm x) : E)⟫_ℝ =
      -((‖x‖ ^ 2 + 4)⁻¹ * (‖x‖ ^ 2 - 4)) := by
    rw [hz]
    change ⟪-(v : E), _⟫_ℝ = _
    simp only [inner_neg_left, inner_add_right, inner_smul_right, horth, hvv]
    ring
  have r8 : Pm.orthogonalProjectionOnto
      (((stereographic' n v).symm x) : E) =
      (‖x‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • e w := by
    rw [hz]
    simp only [map_add, map_smul, adcZ, adc0, smul_zero, add_zero]
  have hs : 2 / (1 - -((‖x‖ ^ 2 + 4)⁻¹ * (‖x‖ ^ 2 - 4))) *
      (‖x‖ ^ 2 + 4)⁻¹ * 4 = 4 / ‖x‖ ^ 2 := by
    field_simp
    ring_nf
    simp only [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_pow]
  change Um (stereographic (norm_eq_of_mem_sphere (-v))
    ((stereographic' n v).symm x)) = (4 / ‖x‖ ^ 2) • Um (e w)
  rw [stereographic_apply, hi, r8]
  simp only [map_smul, smul_smul, ← mul_assoc, hs]
end
section
open Set Function Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem adlG {E : Type*} [Qa E]
    (F : (E × ℝ) ≃ₜ (E × ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hfix : ∀ x : E × ℝ, |x.2| < ε → F x = x)
    (x : E × ℝ) (hx : 0 < x.2) : 0 < (F x).2 := by
  let v := min x.2 (ε / 2)
  have hv : 0 < v := lt_min hx (half_pos hε)
  have hvy : v ≤ x.2 := min_le_left _ _
  have hve : v < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  let k : ℝ → ℝ := fun s => (F (x.1, s)).2
  have hk : Qg k :=
    continuous_snd.comp (F.continuous.comp (continuous_const.prodMk continuous_id))
  have hkv : k v = v := congrArg Prod.snd (hfix (x.1, v) (by
    simpa only [abs_of_pos hv] using hve))
  by_contra hn
  have hy : k x.2 ≤ 0 := le_of_not_gt hn
  obtain ⟨w, hw, hzero⟩ := intermediate_value_Icc' hvy hk.continuousOn
    (show (0 : ℝ) ∈ Icc (k x.2) (k v) from ⟨hy, by rw [hkv]; exact hv.le⟩)
  let r : E × ℝ := ((F (x.1, w)).1, 0)
  have hFr : F r = r := hfix r (by simpa only [r, abs_zero] using hε)
  have i1b : F (x.1, w) = r := Prod.ext rfl hzero
  have heq : F (x.1, w) = F r := i1b.trans hFr.symm
  have ara : w = 0 := congrArg Prod.snd (F.injective heq)
  exact (ne_of_gt (lt_of_lt_of_le hv hw.1)) ara
theorem adlH
    {E : Type*} [Qb E] [Qd ℝ E]
    (F : ℝ → ((E × ℝ) ≃ₘ[ℝ] (E × ℝ)))
    (hF : Qc ℝ ∞ (fun p : ℝ × (E × ℝ) => F p.1 p.2))
    (hFi : Qc ℝ ∞ (fun p : ℝ × (E × ℝ) => (F p.1).symm p.2))
    {ε : ℝ} (hε : 0 < ε)
    (aa9 : ∀ z x, |x.2| < ε → F z x = x)
    {K : Set (E × ℝ)} (hK : Qf K)
    (nT : ∀ z x, x ∉ K → F z x = x) :
    ∃ G : ℝ → ((E × ℝ) ≃ₘ[ℝ] (E × ℝ)),
      Qc ℝ ∞ (fun p : ℝ × (E × ℝ) => G p.1 p.2) ∧
      Qc ℝ ∞ (fun p : ℝ × (E × ℝ) => (G p.1).symm p.2) ∧
      (∀ z x, 0 ≤ x.2 → G z x = F z x) ∧
      (∀ z x, x.2 ≤ 0 → G z x = x) ∧
      (∀ z x, 0 ≤ x.2 → (G z).symm x = (F z).symm x) ∧
      (∀ z x, x.2 ≤ 0 → (G z).symm x = x) ∧
      (∀ z x, x ∉ K → G z x = x ∧ (G z).symm x = x) ∧
      ∀ z, Qj (fun x => G z x - x) ∧
        Qj (fun x => (G z).symm x - x) := by
  classical
  have nr1 (z : ℝ) (x : E × ℝ) (hx : |x.2| < ε) : (F z).symm x = x := by
    have hh := congrArg (F z).symm (aa9 z x hx)
    simpa only [Diffeomorph.symm_apply_apply] using hh.symm
  have hnonneg (J : (E × ℝ) ≃ₜ (E × ℝ))
      (hJ : ∀ x : E × ℝ, |x.2| < ε → J x = x)
      (x : E × ℝ) (hx : 0 ≤ x.2) : 0 ≤ (J x).2 := by
    rcases eq_or_lt_of_le hx with heq | hpos
    · rw [hJ x (by rw [← heq, abs_zero]; exact hε)]
      exact hx
    · exact (adlG J hε hJ x hpos).le
  let f : ℝ → (E × ℝ) → (E × ℝ) := fun z x => if 0 ≤ x.2 then F z x else x
  let g : ℝ → (E × ℝ) → (E × ℝ) := fun z x => if 0 ≤ x.2 then (F z).symm x else x
  have hleft (z : ℝ) : LeftInverse (g z) (f z) := by
    intro x
    by_cases hx : 0 ≤ x.2
    · have hp : 0 ≤ (F z x).2 := hnonneg (F z).toHomeomorph (aa9 z) x hx
      dsimp only [f, g]
      rw [if_pos hx, if_pos hp, Diffeomorph.symm_apply_apply]
    · simp only [f, g, if_neg hx]
  have hright (z : ℝ) : LeftInverse (f z) (g z) := by
    intro x
    by_cases hx : 0 ≤ x.2
    · have hp : 0 ≤ ((F z).symm x).2 :=
        hnonneg (F z).symm.toHomeomorph (nr1 z) x hx
      dsimp only [f, g]
      rw [if_pos hx, if_pos hp, Diffeomorph.apply_symm_apply]
    · simp only [f, g, if_neg hx]
  have j8 (U : ℝ → (E × ℝ) → (E × ℝ))
      (hU : Qc ℝ ∞ (fun p : ℝ × (E × ℝ) => U p.1 p.2))
      (hUi : ∀ z x, |x.2| < ε → U z x = x) :
      Qc ℝ ∞ (fun p : ℝ × (E × ℝ) => if 0 ≤ p.2.2 then U p.1 p.2 else p.2) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : 0 < p.2.2
    · apply hU.contDiffAt.congr_of_eventuallyEq
      have ho : IsOpen {q : ℝ × (E × ℝ) | 0 < q.2.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
      filter_upwards [ho.mem_nhds hp] with q hq
      exact if_pos hq.le
    · have hs : Qp ℝ ∞ (Prod.snd : ℝ × (E × ℝ) → E × ℝ) p :=
        contDiff_snd.contDiffAt
      apply hs.congr_of_eventuallyEq
      have ho : IsOpen {q : ℝ × (E × ℝ) | q.2.2 < ε} :=
        isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
      have hpe : p.2.2 < ε := lt_of_le_of_lt (le_of_not_gt hp) hε
      filter_upwards [ho.mem_nhds hpe] with q hq
      split_ifs with hh
      · exact hUi q.1 q.2 (by rwa [abs_of_nonneg hh])
      · rfl
  have hf : Qc ℝ ∞ (fun p : ℝ × (E × ℝ) => f p.1 p.2) := j8 _ hF aa9
  have hg : Qc ℝ ∞ (fun p : ℝ × (E × ℝ) => g p.1 p.2) := j8 _ hFi nr1
  let G : ℝ → ((E × ℝ) ≃ₘ[ℝ] (E × ℝ)) := fun z =>
    { toEquiv :=
        { toFun := f z
          invFun := g z
          left_inv := hleft z
          right_inv := hright z }
      contMDiff_toFun := (hf.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hg.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have jG (U : ℝ → (E × ℝ) → (E × ℝ))
      (hUi : ∀ z x, |x.2| < ε → U z x = x)
      (z : ℝ) (x : E × ℝ) (hx : x.2 ≤ 0) :
      (if 0 ≤ x.2 then U z x else x) = x := by
    split_ifs with hh
    · exact hUi z x (by rw [le_antisymm hx hh, abs_zero]; exact hε)
    · rfl
  have a7m (z : ℝ) (x : E × ℝ) (hx : x ∉ K) :
      G z x = x ∧ (G z).symm x = x := by
    have hFx := nT z x hx
    have hFix : (F z).symm x = x := by
      have hh := congrArg (F z).symm hFx
      simpa only [Diffeomorph.symm_apply_apply] using hh.symm
    change (if 0 ≤ x.2 then F z x else x) = x ∧
      (if 0 ≤ x.2 then (F z).symm x else x) = x
    simp only [hFx, hFix, ite_self, and_self]
  refine ⟨G, hf, hg, (fun _ _ hx => if_pos hx), jG _ aa9,
    (fun _ _ hx => if_pos hx), jG _ nr1, a7m, ?_⟩
  intro z
  exact ⟨HasCompactSupport.intro hK (fun x hx => sub_eq_zero.mpr (a7m z x hx).1),
    HasCompactSupport.intro hK (fun x hx => sub_eq_zero.mpr (a7m z x hx).2)⟩
end PoincareMT.M25.abJ
end
section
open Set Function
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem rUu
    {E : Type*} [Qb E] [Qd ℝ E]
    (h : E ≃ₘ[ℝ] E) (v : E) (θ : ℝ → ℝ) (hθ : Qc ℝ ∞ θ)
    (b7l : ∀ z, θ z ∈ Icc 0 1) {K : Set E} (hK : Qf K)
    (hfix : ∀ x, x ∉ K → h x = x) :
    ∃ F : ℝ → (E ≃ₘ[ℝ] E),
      Qc ℝ ∞ (fun p : ℝ × E => F p.1 p.2) ∧
      Qc ℝ ∞ (fun p : ℝ × E => (F p.1).symm p.2) ∧
      (∀ z x, F z x = h (x + θ z • v) - θ z • v) ∧
      (∀ z x, (F z).symm x = h.symm (x + θ z • v) - θ z • v) ∧
      (∃ Q : Set E, Qf Q ∧
        ∀ z x, x ∉ Q → F z x = x ∧ (F z).symm x = x) ∧
      ∀ z, Qj (fun x => F z x - x) ∧
        Qj (fun x => (F z).symm x - x) := by
  let f : ℝ → E → E := fun z x => h (x + θ z • v) - θ z • v
  let g : ℝ → E → E := fun z x => h.symm (x + θ z • v) - θ z • v
  have hv : Qc ℝ ∞ (fun p : ℝ × E => θ p.1 • v) :=
    (hθ.comp contDiff_fst).smul contDiff_const
  have hf : Qc ℝ ∞ (fun p : ℝ × E => f p.1 p.2) :=
    (h.contDiff.comp (contDiff_snd.add hv)).sub hv
  have hg : Qc ℝ ∞ (fun p : ℝ × E => g p.1 p.2) :=
    (h.symm.contDiff.comp (contDiff_snd.add hv)).sub hv
  let F : ℝ → (E ≃ₘ[ℝ] E) := fun z =>
    { toEquiv :=
        { toFun := f z
          invFun := g z
          left_inv := fun x => by
            simp only [f, g, sub_add_cancel, Diffeomorph.symm_apply_apply, add_sub_cancel_right]
          right_inv := fun x => by
            simp only [f, g, sub_add_cancel, Diffeomorph.apply_symm_apply, add_sub_cancel_right] }
      contMDiff_toFun := (hf.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hg.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  let Q : Set E := (fun p : ℝ × E => p.2 - p.1 • v) '' (Icc 0 1 ×ˢ K)
  have hQ : Qf Q := (isCompact_Icc.prod hK).image
    (continuous_snd.sub (continuous_fst.smul continuous_const))
  have nT (z : ℝ) (x : E) (hx : x ∉ Q) : F z x = x ∧ (F z).symm x = x := by
    have hshift : x + θ z • v ∉ K := by
      intro hm
      exact hx ⟨(θ z, x + θ z • v), ⟨b7l z, hm⟩, add_sub_cancel_right x _⟩
    have hh := hfix (x + θ z • v) hshift
    have hhi : h.symm (x + θ z • v) = x + θ z • v := by
      have he := congrArg h.symm hh
      simpa only [Diffeomorph.symm_apply_apply] using he.symm
    change h (x + θ z • v) - θ z • v = x ∧ h.symm (x + θ z • v) - θ z • v = x
    rw [hh, hhi, add_sub_cancel_right]
    exact ⟨rfl, rfl⟩
  refine ⟨F, hf, hg, (fun _ _ => rfl), (fun _ _ => rfl), ⟨Q, hQ, nT⟩, ?_⟩
  intro z
  exact ⟨HasCompactSupport.intro hQ (fun x hx => sub_eq_zero.mpr (nT z x hx).1),
    HasCompactSupport.intro hQ (fun x hx => sub_eq_zero.mpr (nT z x hx).2)⟩
theorem adjV (h : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    {K : Set (ℝ × ℝ)} (hK : Qf K) (hfix : ∀ x, x ∉ K → h x = x)
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (jG : ∀ x : ℝ × ℝ, x.2 < d → h x = x)
    (j4 : ∀ x : ℝ × ℝ, b / 2 ≤ x.2 → h x = x) :
    ∃ F : ℝ → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2) ∧
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (F p.1).symm p.2) ∧
      (∀ z x, F z x = h (x + Real.smoothTransition (3 * z - 1) • (0, b)) -
        Real.smoothTransition (3 * z - 1) • (0, b)) ∧
      (∀ z, z ≤ 1 / 3 → ∀ x, F z x = h x) ∧
      (∀ z, 2 / 3 ≤ z → ∀ x : ℝ × ℝ, 0 ≤ x.2 → F z x = x) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ z, z ≤ 1 / 3 ∨ 2 / 3 ≤ z →
        ∀ x : ℝ × ℝ, |x.2| < ε → F z x = x) ∧
      Qc ℝ ∞ (fun p : ℝ × ℝ => F p.1 (p.2, 0)) ∧
      (∀ z, Injective (fun u : ℝ => F z (u, 0))) ∧
      (∀ z u : ℝ, deriv (fun s => F z (s, 0)) u ≠ 0) ∧
      (∃ Q : Set (ℝ × ℝ), Qf Q ∧
        ∀ z x, x ∉ Q → F z x = x ∧ (F z).symm x = x) ∧
      ∀ z, Qj (fun x => F z x - x) ∧
        Qj (fun x => (F z).symm x - x) := by
  let α : ℝ → ℝ := fun z => Real.smoothTransition (3 * z - 1)
  have hα : Qc ℝ ∞ α := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have iG9 (z : ℝ) : α z ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hα0 (z : ℝ) (hz : z ≤ 1 / 3) : α z = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hα1 (z : ℝ) (hz : 2 / 3 ≤ z) : α z = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨F, hF, hFi, oA, _, hQ, hcompact⟩ :=
    rUu h (0, b) α hα iG9 hK hfix
  have hstart (z : ℝ) (hz : z ≤ 1 / 3) (x : ℝ × ℝ) : F z x = h x := by
    rw [oA, hα0 z hz, zero_smul, add_zero, sub_zero]
  have j6 (z : ℝ) (hz : 2 / 3 ≤ z) (x : ℝ × ℝ) (hx : b / 2 ≤ x.2 + b) :
      F z x = x := by
    rw [oA, hα1 z hz, one_smul, j4 (x + (0, b)) hx, add_sub_cancel_right]
  have aak : Qc ℝ ∞ (fun p : ℝ × ℝ => F p.1 (p.2, 0)) :=
    hF.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  refine ⟨F, hF, hFi, oA, hstart, ?_, ?_, aak, ?_, ?_, hQ, hcompact⟩
  · intro z hz x hx
    exact j6 z hz x (by linarith)
  · refine ⟨min d (b / 4), lt_min hd (by linarith), ?_⟩
    intro z hz x hx
    rcases hz with hz | hz
    · rw [hstart z hz]
      exact jG x (lt_of_lt_of_le (lt_of_le_of_lt (le_abs_self _) hx) (min_le_left _ _))
    · apply j6 z hz x
      have hy := (abs_lt.mp hx).1
      have he := min_le_right d (b / 4)
      linarith
  · intro z u v huv
    exact congrArg Prod.fst ((F z).toEquiv.injective huv)
  · intro z u hzero
    have hs : Qc ℝ ∞ (fun s : ℝ => F z (s, 0)) :=
      (F z).contDiff.comp (contDiff_id.prodMk contDiff_const)
    have o9 := ((F z).symm.contDiff.differentiable (by simp) (F z (u, 0))).hasFDerivAt
    have hh := o9.comp_hasDerivAt u ((hs.differentiable (by simp) u).hasDerivAt)
    have heq : ((F z).symm : (ℝ × ℝ) → (ℝ × ℝ)) ∘ (fun s : ℝ => F z (s, 0)) =
        (fun s : ℝ => (s, 0)) := by
      funext s
      exact (F z).symm_apply_apply _
    rw [heq, hzero, map_zero] at hh
    have hbad : (1, (0 : ℝ)) = (0 : ℝ × ℝ) :=
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ))).deriv.symm.trans hh.deriv
    have adlQ := congrArg Prod.fst hbad
    norm_num at adlQ
end PoincareMT.M25.abJ
end
section
open Set Function
namespace PoincareMT.M25.abJ
theorem adkJ {Z : Type*}
    [Qa Z] {K : Set Z} (hK : Qf K)
    {R r : ℝ} (_hR : 0 < R) (hr : 0 < r)
    (f : Z → ℝ → ℝ × ℝ)
    (hf : Qh (fun p : Z × ℝ => f p.1 p.2) (K ×ˢ univ))
    (hinj : ∀ z ∈ K, Injective (f z))
    (htail : ∀ z ∈ K, ∀ u, R ≤ |u| → f z u = (u, 0)) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, ∀ s t : ℝ,
      r ≤ |s - t| → η ≤ dist (f z s) (f z t) := by
  have lP : Qh (fun p : Z × ℝ => |(f p.1 p.2).1|)
      (K ×ˢ Icc (-R) R) :=
    hf.fst.abs.mono (fun _ hp => ⟨hp.1, mem_univ _⟩)
  obtain ⟨B, hB⟩ := (hK.prod isCompact_Icc).bddAbove_image lP
  let L : ℝ := max R B + r + 1
  have hRL : R < L := by
    dsimp only [L]
    linarith [le_max_left R B]
  have hBL : B + r < L := by
    dsimp only [L]
    linarith [le_max_right R B]
  let C : Set (Z × (ℝ × ℝ)) :=
    (K ×ˢ (Icc (-L) L ×ˢ Icc (-L) L)) ∩
      {p | r ≤ |p.2.1 - p.2.2|}
  have hC : Qf C :=
    (hK.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le continuous_const (continuous_snd.fst.sub continuous_snd.snd).abs)
  have hf₁ : Qh (fun p : Z × (ℝ × ℝ) => f p.1 p.2.1) C :=
    hf.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ hp => ⟨hp.1.1, mem_univ _⟩)
  have hf₂ : Qh (fun p : Z × (ℝ × ℝ) => f p.1 p.2.2) C :=
    hf.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
      (fun _ hp => ⟨hp.1.1, mem_univ _⟩)
  have hd : Qh
      (fun p : Z × (ℝ × ℝ) => dist (f p.1 p.2.1) (f p.1 p.2.2)) C :=
    continuous_dist.continuousOn.comp (hf₁.prodMk hf₂) (mapsTo_univ _ _)
  have hpos : ∀ p ∈ C, 0 < dist (f p.1 p.2.1) (f p.1 p.2.2) := by
    rintro ⟨z, s, t⟩ ⟨⟨hz, _, _⟩, o8⟩
    apply dist_pos.mpr
    intro heq
    have hst : s = t := hinj z hz heq
    change r ≤ |s - t| at o8
    rw [hst, sub_self, abs_zero] at o8
    linarith
  obtain ⟨η, hη, g6H⟩ := hC.exists_forall_le' hd hpos
  have acH (z : Z) (hz : z ∈ K) (s t : ℝ) (hs : L < |s|)
      (hst : r ≤ |s - t|) : r ≤ dist (f z s) (f z t) := by
    rw [htail z hz s (hRL.trans hs).le]
    by_cases ht : R ≤ |t|
    · rw [htail z hz t ht]
      simpa only [dist_prod_same_right, Real.dist_eq] using hst
    · have ls1 : t ∈ Icc (-R) R := abs_le.mp (le_of_not_ge ht)
      have hbound : |(f z t).1| ≤ B :=
        hB ⟨(z, t), ⟨hz, ls1⟩, rfl⟩
      have jU : |s - (f z t).1| ≤ dist (s, 0) (f z t) := by
        rw [Prod.dist_eq, Real.dist_eq]
        exact le_max_left _ _
      have hsum : |s| ≤ |s - (f z t).1| + |(f z t).1| := by
        simpa only [sub_zero] using (_root_.abs_sub_le s (f z t).1 0)
      linarith
  refine ⟨min η r, lt_min hη hr, ?_⟩
  intro z hz s t hst
  by_cases hs : |s| ≤ L
  · by_cases ht : |t| ≤ L
    · exact (min_le_left η r).trans
        (g6H (z, s, t) ⟨⟨hz, abs_le.mp hs, abs_le.mp ht⟩, hst⟩)
    · have hsep := acH z hz t s (lt_of_not_ge ht)
        (by simpa only [abs_sub_comm] using hst)
      exact (min_le_right η r).trans (by simpa only [dist_comm] using hsep)
  · exact (min_le_right η r).trans (acH z hz s t (lt_of_not_ge hs) hst)
theorem adkK {Z : Type*}
    [Qa Z] {K : Set Z} (hK : Qf K)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (f : Z → ℝ → ℝ × ℝ)
    (hf : Qh (fun p : Z × ℝ => f p.1 p.2) (K ×ˢ univ))
    (hinj : ∀ z ∈ K, Injective (f z))
    (htail : ∀ z ∈ K, ∀ u, R ≤ |u| → f z u = (u, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : Z → ℝ → ℝ × ℝ,
      (∀ z ∈ K, ∀ u : ℝ, dist (g z u) (f z u) < ε) →
      (∀ z ∈ K, ∀ s t : ℝ, |s - t| < r → g z s = g z t → s = t) →
      ∀ z ∈ K, Injective (g z) := by
  obtain ⟨η, hη, hsep⟩ :=
    adkJ hK hR hr f hf hinj htail
  refine ⟨η / 3, by linarith, ?_⟩
  intro g lZ hlocal z hz s t heq
  by_cases iJ : |s - t| < r
  · exact hlocal z hz s t iJ heq
  · have o8 := hsep z hz s t (le_of_not_gt iJ)
    have hleft : dist (f z s) (g z s) < η / 3 := by
      rw [dist_comm]
      exact lZ z hz s
    have hright : dist (g z s) (f z t) < η / 3 := by
      rw [heq]
      exact lZ z hz t
    linarith [dist_triangle (f z s) (g z s) (f z t)]
end PoincareMT.M25.abJ
end
section
open Set
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem adjX
    (h g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    (N H : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    (hN : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => N p.1 p.2))
    (hNi : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (N p.1).symm p.2))
    (hN0 : ∀ t, t ≤ 1 / 3 → ∀ x, N t x = h x)
    (hN1 : ∀ t, 2 / 3 ≤ t → ∀ x, N t x = g x)
    (hH : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2))
    (hHi : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (H p.1).symm p.2))
    (hH0 : ∀ z, z ≤ 0 → ∀ x, H z x = g x)
    (hH1 : ∀ z, 1 ≤ z → ∀ x, H z x = x)
    {Q : Set (ℝ × ℝ)} (hQ : Qf Q)
    (efa : ∀ t x, x ∉ Q → N t x = x ∧ (N t).symm x = x)
    (a5W : ∀ x, x ∉ Q → g x = x ∧ g.symm x = x)
    (auH : ∀ z x, x ∉ Q → H z x = x ∧ (H z).symm x = x) :
    ∃ M : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => M p.1 p.2) ∧
      Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (M p.1).symm p.2) ∧
      (∀ t, t ≤ 0 → ∀ x, M t x = h x) ∧
      (∀ t, 1 ≤ t → ∀ x, M t x = x) ∧
      ∃ S : Set (ℝ × ℝ), Qf S ∧
        ∀ t x, x ∉ S → M t x = x ∧ (M t).symm x = x := by
  let M : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) :=
    fun t => (H (2 * t - 1)).trans (g.symm.trans (N (2 * t)))
  have htime : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => 2 * p.1) :=
    contDiff_const.mul contDiff_fst
  have hshift : Qc ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => 2 * p.1 - 1) :=
    htime.sub contDiff_const
  refine ⟨M, ?_, ?_, ?_, ?_, Q, hQ, ?_⟩
  · exact hN.comp (htime.prodMk
      (g.symm.contDiff.comp (hH.comp (hshift.prodMk contDiff_snd))))
  · exact hHi.comp (hshift.prodMk
      (g.contDiff.comp (hNi.comp (htime.prodMk contDiff_snd))))
  · intro t ht x
    change N (2 * t) (g.symm (H (2 * t - 1) x)) = h x
    rw [hH0 (2 * t - 1) (by linarith), Diffeomorph.symm_apply_apply,
      hN0 (2 * t) (by linarith)]
  · intro t ht x
    change N (2 * t) (g.symm (H (2 * t - 1) x)) = x
    rw [hH1 (2 * t - 1) (by linarith), hN1 (2 * t) (by linarith),
      Diffeomorph.apply_symm_apply]
  · intro t x hx
    change N (2 * t) (g.symm (H (2 * t - 1) x)) = x ∧
      (H (2 * t - 1)).symm (g ((N (2 * t)).symm x)) = x
    rw [(auH (2 * t - 1) x hx).1, (a5W x hx).2, (efa (2 * t) x hx).1,
      (efa (2 * t) x hx).2, (a5W x hx).1, (auH (2 * t - 1) x hx).2]
    exact ⟨rfl, rfl⟩
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qd ℝ E]
private theorem kx8 (a b c : E) :
    convexHull ℝ {a, b, c} =
      (fun w : Fin 3 → ℝ => w 0 • a + w 1 • b + w 2 • c) ''
        stdSimplex ℝ (Fin 3) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] E :=
    (LinearMap.proj 0).smulRight a + (LinearMap.proj 1).smulRight b +
      (LinearMap.proj 2).smulRight c
  apply subset_antisymm
  · apply convexHull_min
    · rintro x (rfl | rfl | rfl)
      · exact ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, by simp⟩
      · exact ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1, by simp⟩
      · exact ⟨Pi.single 2 1, single_mem_stdSimplex ℝ 2, by simp⟩
    · exact (convex_stdSimplex ℝ (Fin 3)).linear_image L
  · rintro x ⟨w, hw, rfl⟩
    refine mem_convexHull_of_exists_fintype w ![a, b, c] hw.1 hw.2 ?_ ?_
    · intro i
      fin_cases i <;> simp
    · simp [Fin.sum_univ_three]
variable {Z : Type*} [Qa Z] {z0 : Z}
theorem adni {a b c d e : Z → E}
    (ha : Qq a z0) (hb : Qq b z0) (hc : Qq c z0)
    (hd : Qq d z0) (he : Qq e z0)
    (hdis : Disjoint (convexHull ℝ {a z0, b z0, c z0}) (segment ℝ (d z0) (e z0))) :
    ∀ᶠ z in 𝓝 z0, Disjoint (convexHull ℝ {a z, b z, c z}) (segment ℝ (d z) (e z)) := by
  let K := stdSimplex ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1
  let D : Z → ((Fin 3 → ℝ) × ℝ) → E := fun z q =>
    q.1 0 • a z + q.1 1 • b z + q.1 2 • c z - AffineMap.lineMap (d z) (e z) q.2
  have hK : Qf K := (isCompact_stdSimplex ℝ (Fin 3)).prod isCompact_Icc
  have hne : ∀ᶠ z in 𝓝 z0, ∀ q ∈ K, D z q ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    have hcont : Qq (fun v : Z × ((Fin 3 → ℝ) × ℝ) => D v.1 v.2) (z0, q) := by
      have hw (i : Fin 3) :
          Qq (fun v : Z × ((Fin 3 → ℝ) × ℝ) => v.2.1 i) (z0, q) :=
        (continuous_apply i).continuousAt.comp (continuousAt_fst.comp continuousAt_snd)
      exact (((hw 0).smul (ha.comp continuousAt_fst)).add
        ((hw 1).smul (hb.comp continuousAt_fst))).add
          ((hw 2).smul (hc.comp continuousAt_fst)) |>.sub
            ((hd.comp continuousAt_fst).lineMap (he.comp continuousAt_fst)
              (continuousAt_snd.comp continuousAt_snd))
    apply hcont.eventually_ne
    intro hzero
    have hT : q.1 0 • a z0 + q.1 1 • b z0 + q.1 2 • c z0 ∈
        convexHull ℝ {a z0, b z0, c z0} := by
      rw [kx8]
      exact ⟨q.1, hq.1, rfl⟩
    have heq : q.1 0 • a z0 + q.1 1 • b z0 + q.1 2 • c z0 =
        AffineMap.lineMap (d z0) (e z0) q.2 := sub_eq_zero.mp hzero
    exact Set.disjoint_left.mp hdis hT (heq.symm ▸ lineMap_mem_segment ℝ _ _ hq.2)
  filter_upwards [hne] with z hz
  apply Set.disjoint_left.mpr
  intro x hxT hxS
  rw [kx8] at hxT
  obtain ⟨w, hw, hwx⟩ := hxT
  dsimp only at hwx
  rw [segment_eq_image_lineMap] at hxS
  obtain ⟨t, ht, htx⟩ := hxS
  apply hz (w, t) ⟨hw, ht⟩
  change w 0 • a z + w 1 • b z + w 2 • c z - AffineMap.lineMap (d z) (e z) t = 0
  rw [hwx, htx, sub_self]
private theorem adnj (a b c d : E)
    (ha : a ∉ segment ℝ b c) (had : a ≠ d)
    (hinter : convexHull ℝ {a, b, c} ∩ segment ℝ a d ⊆ {a})
    (w : Fin 3 → ℝ) (hw : w ∈ stdSimplex ℝ (Fin 3)) :
    w 0 • (b - a) + w 1 • (c - a) - w 2 • (d - a) ≠ 0 := by
  intro hzero
  have hsum : w 0 + w 1 + w 2 = 1 := by simpa only [Fin.sum_univ_three] using hw.2
  let x := a + w 0 • (b - a) + w 1 • (c - a)
  have hx : x = w 2 • a + w 0 • b + w 1 • c := by
    rw [show w 2 = 1 - w 0 - w 1 by linarith]
    dsimp [x]
    module
  have hx' : x = a + w 2 • (d - a) := by
    calc
      x = a + (w 0 • (b - a) + w 1 • (c - a)) := by dsimp [x]; abel
      _ = a + w 2 • (d - a) := by rw [sub_eq_zero.mp hzero]
  have hxT : x ∈ convexHull ℝ {a, b, c} := by
    rw [kx8]
    refine ⟨![w 2, w 0, w 1], ⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact hw.1 2
      · exact hw.1 0
      · exact hw.1 1
    · simp only [Fin.sum_univ_three]
      change w 2 + w 0 + w 1 = 1
      linarith
    · exact hx.symm
  have hxS : x ∈ segment ℝ a d := by
    refine ⟨1 - w 2, w 2, sub_nonneg.mpr (mem_Icc_of_mem_stdSimplex hw 2).2,
      hw.1 2, by ring, ?_⟩
    rw [hx']
    module
  have hxa : x = a := hinter ⟨hxT, hxS⟩
  have hz : w 2 • (d - a) = 0 := by
    have hh := hx'.symm.trans hxa
    exact add_eq_left.mp hh
  have hw2 : w 2 = 0 := (smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr had.symm)
  apply ha
  refine ⟨w 0, w 1, hw.1 0, hw.1 1, by linarith, ?_⟩
  simpa only [hw2, zero_smul, zero_add, hxa] using hx.symm
theorem adnk {a b c d : Z → E}
    (ha : Qq a z0) (hb : Qq b z0)
    (hc : Qq c z0) (hd : Qq d z0)
    (hpoint : a z0 ∉ segment ℝ (b z0) (c z0)) (had : a z0 ≠ d z0)
    (hinter : convexHull ℝ {a z0, b z0, c z0} ∩ segment ℝ (a z0) (d z0) ⊆ {a z0}) :
    ∀ᶠ z in 𝓝 z0, convexHull ℝ {a z, b z, c z} ∩ segment ℝ (a z) (d z) ⊆ {a z} := by
  let R : Z → (Fin 3 → ℝ) → E := fun z w =>
    w 0 • (b z - a z) + w 1 • (c z - a z) - w 2 • (d z - a z)
  have hne : ∀ᶠ z in 𝓝 z0, ∀ w ∈ stdSimplex ℝ (Fin 3), R z w ≠ 0 := by
    apply (isCompact_stdSimplex ℝ (Fin 3)).eventually_forall_of_forall_eventually
    intro w hw
    have hcont : Qq (fun v : Z × (Fin 3 → ℝ) => R v.1 v.2) (z0, w) := by
      have hwc (i : Fin 3) : Qq (fun v : Z × (Fin 3 → ℝ) => v.2 i) (z0, w) :=
        (continuous_apply i).continuousAt.comp continuousAt_snd
      have hac := ha.comp (continuousAt_fst (p := (z0, w)))
      exact (((hwc 0).smul ((hb.comp continuousAt_fst).sub hac)).add
        ((hwc 1).smul ((hc.comp continuousAt_fst).sub hac))).sub
          ((hwc 2).smul ((hd.comp continuousAt_fst).sub hac))
    exact hcont.eventually_ne
      (adnj _ _ _ _ hpoint had hinter w hw)
  filter_upwards [hne] with z hz
  intro x hx
  by_contra hxa
  have f5u : x ≠ a z := hxa
  have hxT := hx.1
  rw [kx8] at hxT
  obtain ⟨v, hv, hvx⟩ := hxT
  dsimp only at hvx
  have hxS := hx.2
  rw [segment_eq_image_lineMap] at hxS
  obtain ⟨t, ht, htx⟩ := hxS
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (by
    intro heq
    apply f5u
    rw [← htx, ← heq]
    simp)
  let s := v 1 + v 2 + t
  have hs : 0 < s := add_pos_of_nonneg_of_pos (add_nonneg (hv.1 1) (hv.1 2)) htpos
  let w : Fin 3 → ℝ := ![v 1 / s, v 2 / s, t / s]
  have hw : w ∈ stdSimplex ℝ (Fin 3) := by
    constructor
    · intro i
      fin_cases i
      · exact div_nonneg (hv.1 1) hs.le
      · exact div_nonneg (hv.1 2) hs.le
      · exact div_nonneg ht.1 hs.le
    · simp only [Fin.sum_univ_three]
      change v 1 / s + v 2 / s + t / s = 1
      rw [← add_div, ← add_div]
      exact div_self hs.ne'
  have hsum : v 0 + v 1 + v 2 = 1 := by simpa only [Fin.sum_univ_three] using hv.2
  have hrel : v 1 • (b z - a z) + v 2 • (c z - a z) - t • (d z - a z) = 0 := by
    have heq := hvx.trans htx.symm
    rw [AffineMap.lineMap_apply_module] at heq
    rw [show v 0 = 1 - v 1 - v 2 by linarith] at heq
    calc
      _ = ((1 - v 1 - v 2) • a z + v 1 • b z + v 2 • c z) -
          ((1 - t) • a z + t • d z) := by module
      _ = 0 := sub_eq_zero.mpr heq
  apply hz w hw
  change (v 1 / s) • (b z - a z) + (v 2 / s) • (c z - a z) -
    (t / s) • (d z - a z) = 0
  rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul,
    ← smul_add, ← smul_sub, hrel, smul_zero]
end PoincareMT.M25.abJ
end
section
open Set Metric
namespace PoincareMT.M25.abJ
theorem admb {I : Type*} [Finite I] [Nonempty I]
    (U : I → Set ℝ) (R : I → I → Prop) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∃ j, R i j ∧ t ∈ U j) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : Fin N → I,
      (∀ i : Fin N, Icc ((i.val : ℝ) / N - 1 / (4 * (N : ℝ)))
        (((i.val : ℝ) + 1) / N + 1 / (4 * (N : ℝ))) ⊆ U (c i)) ∧
      (∀ i j : Fin N, i.val + 1 = j.val → R (c i) (c j)) := by
  classical
  let T := {t : ℝ // t ∈ Icc (0 : ℝ) 1}
  choose f hfR hfU using fun (t : T) (i : I) => hcover t.val t.property i
  let W : T → Set ℝ := fun t => ⋂ i, U (f t i)
  have hW (t : T) : IsOpen (W t) := isOpen_iInter_of_finite fun i => hU (f t i)
  have b2P : Icc (0 : ℝ) 1 ⊆ ⋃ t, W t := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_iInter.mpr (hfU ⟨t, ht⟩)⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hW b2P
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hNR : (0 : ℝ) < N := (div_pos (by norm_num) hδ).trans hN
  have hN0 : 0 < N := by exact_mod_cast hNR
  have aIG : 2 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNR]
    have := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have akf (i : Fin N) :
      ∃ t : T, ball ((i.val : ℝ) / N) δ ⊆ W t := by
    apply hball
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hNR.le
    · apply (div_le_one hNR).mpr
      exact_mod_cast i.isLt.le
  choose w hw using akf
  have gNN (i : Fin N) (a : I) :
      Icc ((i.val : ℝ) / N - 1 / (4 * (N : ℝ)))
        (((i.val : ℝ) + 1) / N + 1 / (4 * (N : ℝ))) ⊆ U (f (w i) a) := by
    intro s hs
    apply mem_iInter.mp (hw i ?_) a
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hpos : (0 : ℝ) < 1 / N := one_div_pos.mpr hNR
    have aiw : (1 : ℝ) / (4 * N) = (1 / (N : ℝ)) / 4 := by ring
    have htwo : (2 : ℝ) / N = 2 * (1 / (N : ℝ)) := by ring
    rw [mem_Icc, add_div, aiw] at hs
    rw [htwo] at aIG
    constructor <;> linarith [hs.1, hs.2]
  let w' : ℕ → T := fun j => if h : j < N then w ⟨j, h⟩ else w ⟨0, hN0⟩
  have hw' (i : Fin N) : w' i.val = w i := dif_pos i.isLt
  let a : I := Classical.choice ‹Nonempty I›
  let d : ℕ → I := Nat.rec (f (w' 0) a) (fun k previous => f (w' (k + 1)) previous)
  refine ⟨N, hN0, fun i => d i.val, ?_, ?_⟩
  · rintro ⟨i, hi⟩ s hs
    cases i with
    | zero =>
        change s ∈ U (f (w' 0) a)
        rw [hw' ⟨0, hi⟩]
        exact gNN ⟨0, hi⟩ a hs
    | succ i =>
        change s ∈ U (f (w' (i + 1)) (d i))
        rw [hw' ⟨i + 1, hi⟩]
        exact gNN ⟨i + 1, hi⟩ (d i) hs
  · intro i j hij
    change R (d i.val) (d j.val)
    rw [← hij]
    exact hfR (w' (i.val + 1)) (d i.val)
end PoincareMT.M25.abJ
end
section
open Set Function
namespace PoincareMT.M25.abJ
structure fzS {n : ℕ} (m : Fin n → Fin n) : Prop where
  involutive : Function.Involutive m
  ne_self : ∀ i, m i ≠ i
  rVl : ∀ a b, a < b → b < m a → m a < m b → False
namespace fzS
variable {n : ℕ} {m : Fin n → Fin n} (hm : fzS m)
include hm
private theorem nsE {a b x : Fin n} (hab : m a = b)
    (hax : a < x) (hxb : x < b) : a < m x ∧ m x < b := by
  have hnea : m x ≠ a := by
    intro h
    have hh := congrArg m h
    rw [hm.involutive, hab] at hh
    exact (ne_of_lt hxb) hh
  have hneb : m x ≠ b := by
    intro h
    have hh := hm.involutive.injective (h.trans hab.symm)
    exact (ne_of_gt hax) hh
  constructor
  · by_contra h
    have hlt : m x < a := lt_of_le_of_ne (not_lt.mp h) hnea
    exact hm.rVl (m x) a hlt
      (by rw [hm.involutive]; exact hax) (by rw [hm.involutive, hab]; exact hxb)
  · by_contra h
    have hlt : b < m x := lt_of_le_of_ne (not_lt.mp h) hneb.symm
    exact hm.rVl a x hax (by rw [hab]; exact hxb)
      (by rw [hab]; exact hlt)
private theorem adoT {z j x : Fin n} (hz : z.val = 0)
    (hj : m z = j) (hjx : j < x) : j < m x := by
  have eeh (y : Fin n) : z ≤ y := by change z.val ≤ y.val; omega
  have hnez : m x ≠ z := by
    intro h
    have hh := congrArg m h
    rw [hm.involutive, hj] at hh
    exact (ne_of_gt hjx) hh
  have hnej : m x ≠ j := by
    intro h
    have hh := hm.involutive.injective (h.trans hj.symm)
    have := eeh j
    subst x
    omega
  have hpos : z < m x := lt_of_le_of_ne (eeh _) hnez.symm
  by_contra h
  have hlt : m x < j := lt_of_le_of_ne (not_lt.mp h) hnej
  have hh := hm.nsE hj hpos hlt
  rw [hm.involutive] at hh
  exact (not_lt_of_gt hjx) hh.2
private theorem nsF (l u : Fin n) (hlu : l ≤ u)
    (hclosed : ∀ x, l ≤ x → x ≤ u → l ≤ m x ∧ m x ≤ u) :
    ∃ a b : Fin n, l ≤ a ∧ b ≤ u ∧ a.val + 1 = b.val ∧ m a = b := by
  classical
  let P (d : ℕ) := ∃ a b : Fin n,
    l ≤ a ∧ a < b ∧ b ≤ u ∧ m a = b ∧ b.val - a.val = d
  have hlm : l < m l :=
    lt_of_le_of_ne (hclosed l le_rfl hlu).1 (hm.ne_self l).symm
  have hex : ∃ d, P d :=
    ⟨(m l).val - l.val, l, m l, le_rfl, hlm, (hclosed l le_rfl hlu).2, rfl, rfl⟩
  obtain ⟨a, b, hla, hab, hbu, hpair, o8⟩ := Nat.find_spec hex
  have hadd : a.val + 1 = b.val := by
    by_contra h
    have jNU : a.val + 1 < b.val := by omega
    let c : Fin n := ⟨a.val + 1, jNU.trans b.isLt⟩
    have hac : a < c := by change a.val < a.val + 1; omega
    have hcb : c < b := jNU
    obtain ⟨hamc, hmcb⟩ := hm.nsE hpair hac hcb
    have hcmc : c < m c :=
      lt_of_le_of_ne (show c ≤ m c by change a.val + 1 ≤ (m c).val; omega)
        (hm.ne_self c).symm
    have fJX : (m c).val - c.val < Nat.find hex := by
      have hc : c.val = a.val + 1 := rfl
      omega
    exact Nat.find_min hex fJX
      ⟨c, m c, hla.trans hac.le, hcmc, hmcb.le.trans hbu, rfl, rfl⟩
  exact ⟨a, b, hla, hbu, hadd, hpair⟩
private theorem nsG {z j : Fin n} (hz : z.val = 0)
    (hpair : m z = j) (hj : 1 < j.val) :
    ∃ a b : Fin n, 0 < a.val ∧ b < j ∧ a.val + 1 = b.val ∧ m a = b := by
  let l : Fin n := ⟨1, by omega⟩
  let u : Fin n := ⟨j.val - 1, by omega⟩
  have hlu : l ≤ u := by change 1 ≤ j.val - 1; omega
  have hc (x : Fin n) (hlx : l ≤ x) (hxu : x ≤ u) : l ≤ m x ∧ m x ≤ u := by
    have hzx : z < x := by change 1 ≤ x.val at hlx; omega
    have hxj : x < j := by change x.val ≤ j.val - 1 at hxu; omega
    obtain ⟨ha, hb⟩ := hm.nsE hpair hzx hxj
    change 1 ≤ (m x).val ∧ (m x).val ≤ j.val - 1
    omega
  obtain ⟨a, b, ha, hb, hab, cjv⟩ := hm.nsF l u hlu hc
  refine ⟨a, b, ?_, ?_, hab, cjv⟩
  · change 1 ≤ a.val at ha
    omega
  · change b.val ≤ j.val - 1 at hb
    omega
private theorem nsH {z j : Fin n} (hz : z.val = 0)
    (hpair : m z = j) (hj : j.val + 1 < n) :
    ∃ a b : Fin n, j < a ∧ a.val + 1 = b.val ∧ m a = b := by
  let l : Fin n := ⟨j.val + 1, hj⟩
  let u : Fin n := ⟨n - 1, by omega⟩
  have hlu : l ≤ u := by change j.val + 1 ≤ n - 1; omega
  have hc (x : Fin n) (hlx : l ≤ x) (_ : x ≤ u) : l ≤ m x ∧ m x ≤ u := by
    have hjx : j < x := by change j.val + 1 ≤ x.val at hlx; omega
    have h := hm.adoT hz hpair hjx
    have hbound := (m x).isLt
    change j.val + 1 ≤ (m x).val ∧ (m x).val ≤ n - 1
    omega
  obtain ⟨a, b, ha, _, hab, cjv⟩ := hm.nsF l u hlu hc
  refine ⟨a, b, ?_, hab, cjv⟩
  change j.val + 1 ≤ a.val at ha
  omega
omit hm in
private theorem i7q {a b : Fin n} (hab : a.val + 1 = b.val) :
    finRotate n a = b := by
  cases n with
  | zero => exact a.elim0
  | succ k =>
    have ha : a ≠ Fin.last k := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_last] at hh
      have hb := b.isLt
      omega
    exact Fin.ext ((coe_finRotate_of_ne_last ha).trans hab)
omit hm in
private theorem adoX {a z : Fin n} (ha : a.val + 1 = n)
    (hz : z.val = 0) : finRotate n a = z := by
  cases n with
  | zero => exact a.elim0
  | succ k =>
    have heq : a = Fin.last k :=
      Fin.ext (by simpa only [Fin.val_last] using Nat.add_right_cancel ha)
    rw [heq, finRotate_last]
    exact Fin.ext hz.symm
theorem adot (hn : 0 < n) :
    ∃ a b : Fin n, a.val + 1 = b.val ∧ m a = b := by
  let z : Fin n := ⟨0, hn⟩
  let u : Fin n := ⟨n - 1, by omega⟩
  have hzu : z ≤ u := by change 0 ≤ n - 1; omega
  have hc (x : Fin n) (_ : z ≤ x) (_ : x ≤ u) : z ≤ m x ∧ m x ≤ u := by
    have h := (m x).isLt
    change 0 ≤ (m x).val ∧ (m x).val ≤ n - 1
    omega
  obtain ⟨a, b, _, _, hab, cjv⟩ := hm.nsF z u hzu hc
  exact ⟨a, b, hab, cjv⟩
theorem ados (hn : 4 ≤ n) :
    ∃ a b : Fin n, 0 < a.val ∧ a.val + 1 = b.val ∧ m a = b := by
  let z : Fin n := ⟨0, by omega⟩
  let j := m z
  have hj : 0 < j.val := by
    have h := hm.ne_self z
    have hne : j.val ≠ 0 := fun hh => h (Fin.ext hh)
    omega
  by_cases hj1 : j.val = 1
  · obtain ⟨a, b, hja, hab, cjv⟩ :=
      hm.nsH (z := z) rfl (show m z = j from rfl) (by omega)
    exact ⟨a, b, by omega, hab, cjv⟩
  · obtain ⟨a, b, ha, _, hab, cjv⟩ :=
      hm.nsG (z := z) rfl (show m z = j from rfl) (by omega)
    exact ⟨a, b, ha, hab, cjv⟩
theorem adoY (hn : 4 ≤ n) :
    ∃ a b : Fin n, m a = finRotate n a ∧ m b = finRotate n b ∧
      Disjoint ({a, finRotate n a} : Set (Fin n)) {b, finRotate n b} := by
  let z : Fin n := ⟨0, by omega⟩
  have hz : z.val = 0 := rfl
  let j := m z
  have hj : 0 < j.val := by
    have h := hm.ne_self z
    have hne : j.val ≠ 0 := fun hh => h (Fin.ext hh)
    omega
  have hjn : j.val < n := j.isLt
  have hmj : m j = z := hm.involutive z
  by_cases hj1 : j.val = 1
  · obtain ⟨a, b, hja, hab, cjv⟩ :=
      hm.nsH (z := z) rfl (show m z = j from rfl) (by omega)
    have rVm : finRotate n z = j := i7q (by change 0 + 1 = j.val; omega)
    have fzT : finRotate n a = b := i7q hab
    refine ⟨z, a, rVm.symm, cjv.trans fzT.symm, ?_⟩
    rw [rVm, fzT]
    apply Set.disjoint_left.mpr
    rintro x (rfl | rfl) (h | h) <;> change _ = _ at h <;> omega
  · by_cases bIF : j.val + 1 = n
    · obtain ⟨a, b, ha, hbj, hab, cjv⟩ :=
        hm.nsG (z := z) rfl (show m z = j from rfl) (by omega)
      have rVn : finRotate n j = z := adoX bIF rfl
      have fzT : finRotate n a = b := i7q hab
      refine ⟨j, a, hmj.trans rVn.symm, cjv.trans fzT.symm, ?_⟩
      rw [rVn, fzT]
      apply Set.disjoint_left.mpr
      rintro x (rfl | rfl) (h | h) <;> change _ = _ at h <;> omega
    · obtain ⟨a, b, _, hbj, hab, cjv⟩ :=
        hm.nsG (z := z) rfl (show m z = j from rfl) (by omega)
      obtain ⟨c, d, hjc, hcd, hmcd⟩ :=
        hm.nsH (z := z) rfl (show m z = j from rfl) (by omega)
      have fzT : finRotate n a = b := i7q hab
      have rVo : finRotate n c = d := i7q hcd
      refine ⟨a, c, cjv.trans fzT.symm, hmcd.trans rVo.symm, ?_⟩
      rw [fzT, rVo]
      apply Set.disjoint_left.mpr
      rintro x (rfl | rfl) (h | h) <;> change _ = _ at h <;> omega
end fzS
end PoincareMT.M25.abJ
end
section
open Set Metric
namespace PoincareMT.M25.abJ
theorem adq4
    {X : Type*} [Qa X] [Qw X]
    {K W : Set X} (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W)
    (o9 : IsPreconnected (W \ K)) : IsPreconnected Kᶜ := by
  have step {u v : Set X} (hu : IsOpen u) (hv : IsOpen v)
      (hcover : Kᶜ ⊆ u ∪ v) (hdis : Kᶜ ∩ (u ∩ v) = ∅)
      (kH : W \ K ⊆ u) : Kᶜ ⊆ u ∨ Kᶜ ⊆ v := by
    have oL : (univ : Set X) ⊆ (u ∪ W) ∪ (v \ K) := by
      intro x _
      by_cases hx : x ∈ K
      · exact Or.inl (Or.inr (hKW hx))
      · rcases hcover hx with hu | hv
        · exact Or.inl (Or.inl hu)
        · exact Or.inr ⟨hv, hx⟩
    have adq5 : (univ : Set X) ∩ ((u ∪ W) ∩ (v \ K)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_, hxu, hxv, hxK⟩
      have hxu' : x ∈ u := hxu.elim id (fun hxW => kH ⟨hxW, hxK⟩)
      have hbad : x ∈ Kᶜ ∩ (u ∩ v) := ⟨hxK, hxu', hxv⟩
      rwa [hdis] at hbad
    rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ
      (u ∪ W) (v \ K) (hu.union hW) (hv.sdiff hK) oL adq5 with h | h
    · exact Or.inl (fun x hx => (h (mem_univ x)).elim id (fun hxW => kH ⟨hxW, hx⟩))
    · exact Or.inr (fun x _ => (h (mem_univ x)).1)
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro u v hu hv hcover hdis
  have iMP : (W \ K) ∩ (u ∩ v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hxuv⟩
    have hbad : x ∈ Kᶜ ∩ (u ∩ v) := ⟨hx.2, hxuv⟩
    rwa [hdis] at hbad
  rcases isPreconnected_iff_subset_of_disjoint.mp o9 u v hu hv
    (fun _ hx => hcover hx.2) iMP with h | h
  · exact step hu hv hcover hdis h
  · exact (step hv hu (by simpa only [union_comm] using hcover)
      (by simpa only [inter_comm v u] using hdis) h).symm
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem adq6 (hdim : 1 < Module.rank ℝ E) {R : ℝ} (hR : 1 < R) :
    IsConnected (ball (0 : E) R \ closedBall 0 1) := by
  have himage : (fun p : E × ℝ => p.2 • p.1) ''
      (sphere 0 1 ×ˢ Ioo 1 R) = ball (0 : E) R \ closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
      have hn : ‖t • q‖ = t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans ht.1),
          mem_sphere_zero_iff_norm.mp hq, mul_one]
      simpa only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hn] using
        And.intro ht.2 ht.1
    · intro hx
      rw [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le] at hx
      have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx.2
      refine ⟨((‖x‖)⁻¹ • x, ‖x‖), ⟨?_, hx.2, hx.1⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
      · dsimp
        rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  rw [← himage]
  exact ((isConnected_sphere hdim 0 zero_le_one).prod (isConnected_Ioo hR)).image
    (fun p : E × ℝ => p.2 • p.1) (continuous_snd.smul continuous_fst).continuousOn
theorem adqT [ProperSpace E]
    {X : Type*} [Qa X] [T2Space X] [Qw X]
    (e : Qe E X) (hdim : 1 < Module.rank ℝ E)
    {R : ℝ} (hR : 1 < R) (hsource : ball 0 R ⊆ e.source) :
    IsConnected (e '' closedBall 0 1)ᶜ := by
  have cQ : closedBall (0 : E) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hK : Qf (e '' closedBall 0 1) :=
    (isCompact_closedBall (0 : E) 1).image_of_continuousOn
      (e.continuousOn.mono (cQ.trans hsource))
  have hW : IsOpen (e '' ball 0 R) :=
    e.isOpen_image_of_subset_source isOpen_ball hsource
  have o9 : IsConnected (e '' ball 0 R \ e '' closedBall 0 1) := by
    rw [← (e.injOn.mono hsource).image_sdiff_subset cQ]
    exact (adq6 hdim hR).image e
      (e.continuousOn.mono (sdiff_subset.trans hsource))
  exact ⟨o9.nonempty.mono (fun _ hx => hx.2),
    adq4 hK.isClosed hW (image_mono cQ)
      o9.isPreconnected⟩
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped NNReal Topology
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qd ℝ E] [CompleteSpace E]
variable (f : E → E) {K L : ℝ≥0}
theorem adqz (hK : LipschitzWith K f)
    (hL : ∀ x, ‖f x‖ ≤ L) (x : E) (r : ℝ) (hr : 0 < r) :
    ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Ioo (-r) r, Qo γ (f (γ t)) t := by
  let t₀ : Icc (-r) r := ⟨0, by constructor <;> linarith⟩
  let a : ℝ≥0 := ⟨(L : ℝ) * r, mul_nonneg L.coe_nonneg hr.le⟩
  have adqA : IsPicardLindelof (fun _ : ℝ => f) t₀ x a 0 L K := {
    lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
    continuousOn := fun _ _ => continuousOn_const
    norm_le := fun _ _ y _ => hL y
    mul_max_le := by
      simp only [t₀, a, sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_zero]
      exact le_rfl }
  obtain ⟨γ, hγ, hd⟩ := adqA.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨γ, hγ, fun t ht => ?_⟩
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
theorem nsX (hK : LipschitzWith K f)
    (hL : ∀ x, ‖f x‖ ≤ L) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t, Qo γ (f (γ t)) t := by
  classical
  choose γ hγ0 flm using fun r : {r : ℝ // 0 < r} =>
    adqz f hK hL x r.1 r.2
  have lV (r s : {r : ℝ // 0 < r}) :
      EqOn (γ r) (γ s) (Ioo (-min r.1 s.1) (min r.1 s.1)) := by
    have hm : 0 < min r.1 s.1 := lt_min r.2 s.2
    have aQe : Ioo (-min r.1 s.1) (min r.1 s.1) ⊆ Ioo (-r.1) r.1 :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have rVZ : Ioo (-min r.1 s.1) (min r.1 s.1) ⊆ Ioo (-s.1) s.1 :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    exact ODE_solution_unique_of_mem_Ioo
      (v := fun _ : ℝ => f) (s := fun _ => univ)
      (fun _ _ => hK.lipschitzOnWith)
      (show (0 : ℝ) ∈ Ioo (-min r.1 s.1) (min r.1 s.1) by
        constructor <;> linarith)
      (fun t ht => ⟨flm r t (aQe ht), mem_univ _⟩)
      (fun t ht => ⟨flm s t (rVZ ht), mem_univ _⟩)
      ((hγ0 r).trans (hγ0 s).symm)
  let radius (t : ℝ) : {r : ℝ // 0 < r} := ⟨|t| + 1, by positivity⟩
  let F : ℝ → E := fun t => γ (radius t) t
  have hlocal (r : {r : ℝ // 0 < r}) : EqOn F (γ r) (Ioo (-r.1) r.1) := by
    intro t ht
    apply lV (radius t) r
    apply abs_lt.mp
    exact lt_min (by dsimp [radius]; linarith) (abs_lt.mpr ht)
  refine ⟨F, hγ0 (radius 0), fun t => ?_⟩
  have ht : t ∈ Ioo (-(radius t).1) (radius t).1 := by
    apply abs_lt.mp
    dsimp [radius]
    linarith
  have heq : F =ᶠ[𝓝 t] γ (radius t) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) (hlocal (radius t))
  simpa only [hlocal (radius t) ht] using
    (flm (radius t) t ht).congr_of_eventuallyEq heq
omit [CompleteSpace E] in
theorem adqB (hK : LipschitzWith K f) {γ η : ℝ → E}
    (hγ : ∀ t, Qo γ (f (γ t)) t)
    (hη : ∀ t, Qo η (f (η t)) t) (h0 : γ 0 = η 0) : γ = η :=
  ODE_solution_unique_univ (v := fun _ : ℝ => f) (s := fun _ => univ)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hγ t, mem_univ _⟩)
    (fun t => ⟨hη t, mem_univ _⟩) h0
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
variable {E F : Type*} [Qb E] [Qd ℝ E]
variable [Qb F] [Qd ℝ F]
theorem rV3 (e : Qe E F)
    (he : Qk ℝ ∞ e e.source) (hi : Qk ℝ ∞ e.symm e.target)
    {x : E} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
  have hd := (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hid := (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
    (by simp)
  have hcomp := hid.hasFDerivAt.comp x hd.hasFDerivAt
  have heq : (fun y => e.symm (e y)) =ᶠ[𝓝 x] (fun y => y) :=
    e.eventually_left_inverse hx
  exact (hcomp.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id x)
theorem adqc (e : Qe E F)
    (he : Qk ℝ ∞ e e.source) (hi : Qk ℝ ∞ e.symm e.target)
    {x : E} (hx : x ∈ e.source) :
    ∃ A : E ≃L[ℝ] F, HasFDerivAt e (A : E →L[ℝ] F) x := by
  have hleft := rV3 e he hi hx
  have hright := rV3 e.symm hi he (e.map_source hx)
  rw [e.left_inv hx] at hright
  let A := ContinuousLinearEquiv.equivOfInverse'
    (fderiv ℝ e x) (fderiv ℝ e.symm (e x)) hright hleft
  exact ⟨A, ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt⟩
end PoincareMT.M25.abJ
end
section
open Set
open scoped ContDiff
namespace PoincareMT.M25.abJ
section Topological
variable {X Y : Type*} [Qa X] [Qa Y]
variable (e f : Qe X Y)
variable (h : EqOn e f (e.source ∩ f.source))
variable (hi : EqOn e.symm f.symm (e.target ∩ f.target))
noncomputable def e6D : Qe X Y := by
  classical
  let F : X → Y := e.source.piecewise e f
  let G : Y → X := e.target.piecewise e.symm f.symm
  have hFe : EqOn F e e.source := by
    intro x hx
    simp only [F, piecewise_eq_of_mem e.source e f hx]
  have hFf : EqOn F f f.source := by
    intro x hx
    by_cases he : x ∈ e.source
    · simpa only [F, piecewise_eq_of_mem e.source e f he] using h ⟨he, hx⟩
    · simp only [F, piecewise_eq_of_notMem e.source e f he]
  have hGe : EqOn G e.symm e.target := by
    intro y hy
    simp only [G, piecewise_eq_of_mem e.target e.symm f.symm hy]
  have hGf : EqOn G f.symm f.target := by
    intro y hy
    by_cases he : y ∈ e.target
    · simpa only [G, piecewise_eq_of_mem e.target e.symm f.symm he] using hi ⟨he, hy⟩
    · simp only [G, piecewise_eq_of_notMem e.target e.symm f.symm he]
  exact {
    toFun := F
    invFun := G
    source := e.source ∪ f.source
    target := e.target ∪ f.target
    map_source' := by
      rintro x (hx | hx)
      · rw [hFe hx]
        exact Or.inl (e.map_source hx)
      · rw [hFf hx]
        exact Or.inr (f.map_source hx)
    map_target' := by
      rintro y (hy | hy)
      · rw [hGe hy]
        exact Or.inl (e.map_target hy)
      · rw [hGf hy]
        exact Or.inr (f.map_target hy)
    left_inv' := by
      rintro x (hx | hx)
      · rw [hFe hx, hGe (e.map_source hx), e.left_inv hx]
      · rw [hFf hx, hGf (f.map_source hx), f.left_inv hx]
    right_inv' := by
      rintro y (hy | hy)
      · rw [hGe hy, hFe (e.map_target hy), e.right_inv hy]
      · rw [hGf hy, hFf (f.map_target hy), f.right_inv hy]
    open_source := e.open_source.union f.open_source
    open_target := e.open_target.union f.open_target
    continuousOn_toFun := (e.continuousOn.congr hFe).union_of_isOpen
      (f.continuousOn.congr hFf) e.open_source f.open_source
    continuousOn_invFun := (e.continuousOn_symm.congr hGe).union_of_isOpen
      (f.continuousOn_symm.congr hGf) e.open_target f.open_target }
@[simp] theorem adqn :
    (e6D e f h hi).source = e.source ∪ f.source := rfl
@[simp] theorem afCX :
    (e6D e f h hi).target = e.target ∪ f.target := rfl
theorem rVV : EqOn (e6D e f h hi) e e.source := by
  classical
  intro x hx
  exact piecewise_eq_of_mem e.source e f hx
theorem rVW : EqOn (e6D e f h hi) f f.source := by
  classical
  intro x hx
  change e.source.piecewise e f x = f x
  by_cases he : x ∈ e.source
  · rw [piecewise_eq_of_mem e.source e f he]
    exact h ⟨he, hx⟩
  · exact piecewise_eq_of_notMem e.source e f he
theorem adqs :
    EqOn (e6D e f h hi).symm e.symm e.target := by
  classical
  intro y hy
  exact piecewise_eq_of_mem e.target e.symm f.symm hy
theorem adqt :
    EqOn (e6D e f h hi).symm f.symm f.target := by
  classical
  intro y hy
  change e.target.piecewise e.symm f.symm y = f.symm y
  by_cases he : y ∈ e.target
  · rw [piecewise_eq_of_mem e.target e.symm f.symm he]
    exact hi ⟨he, hy⟩
  · exact piecewise_eq_of_notMem e.target e.symm f.symm he
end Topological
section Smooth
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
variable [Qb E] [Qd 𝕜 E]
variable [Qb F] [Qd 𝕜 F]
variable {n : WithTop ℕ∞} (e f : Qe E F)
variable (h : EqOn e f (e.source ∩ f.source))
variable (hi : EqOn e.symm f.symm (e.target ∩ f.target))
theorem adqo
    (he : Qk 𝕜 n e e.source) (hf : Qk 𝕜 n f f.source) :
    Qk 𝕜 n (e6D e f h hi) (e.source ∪ f.source) :=
  (he.congr (rVV e f h hi)).union_of_isOpen
    (hf.congr (rVW e f h hi)) e.open_source f.open_source
theorem adqp
    (he : Qk 𝕜 n e.symm e.target) (hf : Qk 𝕜 n f.symm f.target) :
    Qk 𝕜 n (e6D e f h hi).symm (e.target ∪ f.target) :=
  (he.congr (adqs e f h hi)).union_of_isOpen
    (hf.congr (adqt e f h hi)) e.open_target f.open_target
end Smooth
end PoincareMT.M25.abJ
end
section
open Set Metric
namespace PoincareMT.M25.abJ
section Topological
variable {X Y : Type*} [Qa X] [Qa Y] [T2Space Y]
theorem adrl (e : Qe X Y) {s : Set X}
    (hc : Qf (closure s)) (hs : closure s ⊆ e.source) :
    closure (e '' s) = e '' closure s := by
  have he : Qh e (closure s) := e.continuousOn.mono hs
  exact subset_antisymm
    (closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn he).isClosed)
    he.image_closure
end Topological
section Ball
variable {E Y : Type*} [Qb E] [Qd ℝ E] [ProperSpace E]
variable [Qa Y] [T2Space Y]
theorem adqS (e : Qe E Y) (x : E)
    {r : ℝ} (hr : 0 < r) (hs : closedBall x r ⊆ e.source) :
    closure (e '' ball x r) = e '' closedBall x r := by
  have hc : Qf (closure (ball x r)) := by
    rw [closure_ball x hr.ne']
    exact isCompact_closedBall x r
  have hsource : closure (ball x r) ⊆ e.source := by
    simpa only [closure_ball x hr.ne'] using hs
  rw [adrl e hc hsource, closure_ball x hr.ne']
end Ball
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
variable {E F G : Type*} [Qb E] [Qd ℝ E]
variable [Qb F] [Qd ℝ F]
variable [Qb G] [Qd ℝ G]
theorem fCm [FiniteDimensional ℝ E]
    {K U : Set E} (hK : Qf K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ρ : E → ℝ, Qc ℝ ∞ ρ ∧ Qj ρ ∧
      tsupport ρ ⊆ U ∧ (∀ᶠ x in 𝓝ˢ K, ρ x = 1) ∧ ∀ x, ρ x ∈ Icc 0 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨ρ, iJ, hzero, hrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) hK.isClosed hKL (n := (⊤ : ℕ∞))
  have hs : Function.support ρ ⊆ L := by
    intro x hx
    by_contra hxL
    exact hx (hzero x hxL)
  have hts : tsupport ρ ⊆ L := closure_minimal hs hL.isClosed
  exact ⟨ρ, ρ.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport ρ) hts,
    hts.trans hLU, iJ, hrange⟩
theorem nsV {U : Set E} (hU : IsOpen U)
    (ρ : E → ℝ) (hρ : Qc ℝ ∞ ρ) (hs : tsupport ρ ⊆ U)
    (f : E → F) (hf : Qk ℝ ∞ f U) :
    Qc ℝ ∞ (fun x => ρ x • f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport ρ
  · exact hρ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hs hx)))
  · have heq : (fun y => ρ y • f y) =ᶠ[𝓝 x] fun _ => (0 : F) := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq heq
theorem adqg [FiniteDimensional ℝ E]
    {K U : Set E} (hK : Qf K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : E → F) (hf : Qk ℝ ∞ f U) (A : E → F →L[ℝ] G)
    (hA : ∀ x ∈ U, A x (f x) = 0) :
    ∃ g : E → F, Qc ℝ ∞ g ∧ Qj g ∧ tsupport g ⊆ U ∧
      (∀ᶠ x in 𝓝ˢ K, g x = f x) ∧ ∀ x, A x (g x) = 0 := by
  obtain ⟨ρ, hρ, hcompact, hs, iJ, _⟩ := fCm hK hU hKU
  refine ⟨fun x => ρ x • f x, nsV hU ρ hρ hs f hf,
    hcompact.smul_right, (tsupport_smul_subset_left ρ f).trans hs, ?_, ?_⟩
  · filter_upwards [iJ] with x hx
    rw [hx, one_smul]
  · intro x
    by_cases hx : ρ x = 0
    · simp only [hx, zero_smul, map_zero]
    · rw [map_smul, hA x (hs (subset_tsupport ρ hx)), smul_zero]
end PoincareMT.M25.abJ
end
section
open Set Metric
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E]
theorem adrq (Φ : ℝ → E ≃ₜ E)
    (hc : ∀ x, Qh (fun t => Φ t x) (Icc (0 : ℝ) 1))
    (hzero : ∀ x, Φ 0 x = x)
    (nT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ = 1 → Φ t x = x)
    {t : ℝ} (ht : t ∈ Icc 0 1) (x : E) :
    (‖Φ t x‖ < 1 ↔ ‖x‖ < 1) ∧ (‖Φ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) := by
  have hone (s : ℝ) (hs : s ∈ Icc 0 1) : ‖Φ s x‖ = 1 ↔ ‖x‖ = 1 := by
    constructor
    · intro hx
      have heq : Φ s x = x := (Φ s).injective (nT s hs (Φ s x) hx)
      simpa only [heq] using hx
    · intro hx
      rw [nT s hs x hx, hx]
  have abf : Qh (fun s => ‖Φ s x‖) (Icc 0 t) :=
    (hc x).norm.mono (fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
  have hlt (hx : ‖x‖ < 1) : ‖Φ t x‖ < 1 := by
    by_contra h
    obtain ⟨s, hs, heq⟩ := intermediate_value_Icc ht.1 abf
      (show (1 : ℝ) ∈ Icc ‖Φ 0 x‖ ‖Φ t x‖ from ⟨by simpa only [hzero] using hx.le,
        le_of_not_gt h⟩)
    exact hx.ne ((hone s ⟨hs.1, hs.2.trans ht.2⟩).mp heq)
  have hgt (hx : 1 < ‖x‖) : 1 < ‖Φ t x‖ := by
    by_contra h
    obtain ⟨s, hs, heq⟩ := intermediate_value_Icc' ht.1 abf
      (show (1 : ℝ) ∈ Icc ‖Φ t x‖ ‖Φ 0 x‖ from ⟨le_of_not_gt h,
        by simpa only [hzero] using hx.le⟩)
    exact hx.ne' ((hone s ⟨hs.1, hs.2.trans ht.2⟩).mp heq)
  constructor
  · constructor
    · intro hy
      rcases lt_trichotomy ‖x‖ 1 with hx | hx | hx
      · exact hx
      · exact (hy.ne ((hone t ht).mpr hx)).elim
      · exact (not_lt_of_gt (hgt hx) hy).elim
    · exact hlt
  · constructor
    · intro hy
      by_contra hx
      exact (not_lt_of_ge hy) (hgt (lt_of_not_ge hx))
    · intro hx
      rcases hx.lt_or_eq with hl | he
      · exact (hlt hl).le
      · exact ((hone t ht).mpr he).le
theorem adqf (Φ : ℝ → E ≃ₜ E)
    (hc : ∀ x, Qh (fun t => Φ t x) (Icc (0 : ℝ) 1))
    (hzero : ∀ x, Φ 0 x = x)
    (nT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ = 1 → Φ t x = x)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    Φ t '' ball (0 : E) 1 = ball 0 1 ∧
      Φ t '' closedBall (0 : E) 1 = closedBall 0 1 := by
  have hs := adrq Φ hc hzero nT ht
  constructor
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.mpr ((hs x).1.mpr (mem_ball_zero_iff.mp hx))
    · intro hy
      refine ⟨(Φ t).symm y, ?_, (Φ t).apply_symm_apply y⟩
      apply mem_ball_zero_iff.mpr
      apply (hs ((Φ t).symm y)).1.mp
      simpa only [(Φ t).apply_symm_apply] using mem_ball_zero_iff.mp hy
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_closedBall_zero_iff.mpr ((hs x).2.mpr (mem_closedBall_zero_iff.mp hx))
    · intro hy
      refine ⟨(Φ t).symm y, ?_, (Φ t).apply_symm_apply y⟩
      apply mem_closedBall_zero_iff.mpr
      apply (hs ((Φ t).symm y)).2.mp
      simpa only [(Φ t).apply_symm_apply] using mem_closedBall_zero_iff.mp hy
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
variable {E F : Type*} [Qb E] [Qd ℝ E] [CompleteSpace E]
variable [Qb F] [Qd ℝ F]
variable (f : E → F) {U : Set E} (hU : IsOpen U) (hf : Qk ℝ ∞ f U)
variable (hd : ∀ x ∈ U, ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x)
include hU hf hd
theorem adrh {T : Set E} (hT : IsOpen T) (hTU : T ⊆ U) :
    IsOpen (f '' T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨A, hA⟩ := hd x (hTU hx)
  have hfx : Qp ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds (hTU hx))
  let e := hfx.toOpenPartialHomeomorph f hA (by simp)
  have hxe : x ∈ e.source := hfx.mem_toOpenPartialHomeomorph_source hA (by simp)
  have ho : IsOpen (f '' (e.source ∩ T)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hT) inter_subset_left
  exact mem_of_superset (ho.mem_nhds ⟨x, ⟨hxe, hx⟩, rfl⟩)
    (image_mono inter_subset_right)
theorem adri : IsOpenMap (U.domRestrict f) := by
  intro T hT
  have hopen : IsOpen (Subtype.val '' T : Set E) :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap T hT
  have hsub : (Subtype.val '' T : Set E) ⊆ U := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  rw [domRestrict_eq, image_comp]
  exact adrh f hU hf hd hopen hsub
variable (hi : InjOn f U)
noncomputable def g1D : Qe E F :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f U)
    hf.continuousOn (adri f hU hf hd) hU
@[simp] theorem afCZ (x : E) : g1D f hU hf hd hi x = f x := rfl
@[simp] theorem afC0 : (g1D f hU hf hd hi).source = U := rfl
@[simp] theorem afC1 : (g1D f hU hf hd hi).target = f '' U := rfl
theorem adrj :
    Qk ℝ ∞ (g1D f hU hf hd hi).symm (f '' U) := by
  let e := g1D f hU hf hd hi
  intro y hy
  have hx : e.symm y ∈ U := e.map_target hy
  obtain ⟨A, hA⟩ := hd (e.symm y) hx
  exact (e.contDiffAt_symm hy hA (hf.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
end PoincareMT.M25.abJ
end
section
open Set Metric
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
variable {E F H M : Type*} [Qb E] [Ql ℝ E]
variable [Qb F] [Qd ℝ F] [Qa H]
variable {I : ModelWithCorners ℝ F H} [Qa M] [ChartedSpace H M]
variable [IsManifold I ∞ M] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
theorem adp5 {U : Set M} (hU : IsOpen U)
    (f : M → sphere (0 : E) 1)
    (hf : Qn I 𝓘(ℝ, E) ∞ (fun x => (f x : E)) U) :
    Qn I (𝓡 n) ∞ f U := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  have hcoe : Qm I 𝓘(ℝ, E) ∞ (fun x : V => (f x : E)) := by
    intro x
    exact contMDiffAt_subtype_iff.mpr (hf.contMDiffAt (hU.mem_nhds x.2))
  have hV : Qm I (𝓡 n) ∞ (fun x : V => f x) :=
    hcoe.codRestrict_sphere (fun x => (f x).2)
  intro x hx
  exact (contMDiffAt_subtype_iff.mp (hV (⟨x, hx⟩ : V))).contMDiffWithinAt
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped Topology InnerProductSpace
namespace PoincareMT.M25.abJ
variable {E F : Type*} [Qb E] [Ql ℝ E]
variable [Qb F] [Ql ℝ F]
theorem adqD (x v : E) (hx : ‖x‖ = 1)
    (hv : ⟪x, v⟫_ℝ = 0) :
    ∃ γ : ℝ → E, γ 0 = x ∧ Qo γ v 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ‖γ t‖ = 1 := by
  let raw : ℝ → E := fun t => x + t • v
  have dPl : raw 0 = x := by simp only [raw, zero_smul, add_zero]
  have z8 : Qo raw v 0 := by
    simpa only [raw, one_smul, zero_add, id_eq] using
      (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hn0 : ‖raw 0‖ ≠ 0 := by rw [dPl, hx]; exact one_ne_zero
  have l2p : raw 0 ≠ 0 := norm_ne_zero_iff.mp hn0
  have hsq : Qo (fun t => ‖raw t‖ ^ 2) 0 0 := by
    simpa only [dPl, hv, mul_zero] using z8.norm_sq
  have hn : Qo (fun t => ‖raw t‖) 0 0 := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, zero_div] using
      hsq.sqrt (pow_ne_zero 2 hn0)
  have hinv : Qo (fun t => ‖raw t‖⁻¹) 0 0 := by
    simpa only [neg_zero, zero_div] using hn.fun_inv hn0
  refine ⟨fun t => NormedSpace.normalize (raw t), ?_, ?_, ?_⟩
  · simp only [NormedSpace.normalize, dPl, hx, inv_one, one_smul]
  · simpa only [NormedSpace.normalize, dPl, hx, inv_one, zero_smul, one_smul, add_zero] using
      hinv.fun_smul z8
  · filter_upwards [z8.continuousAt.eventually (eventually_ne_nhds l2p)] with t ht
    exact NormedSpace.norm_normalize ht
end PoincareMT.M25.abJ
end
section
open Set Function
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem rU0
    {E F : Type*} [Qb E] [Qd ℝ E]
    [Qb F] [Qd ℝ F]
    {H : Type*} [Qa H] (I : ModelWithCorners ℝ F H)
    {M : Type*} [Qa M] [ChartedSpace H M] [T2Space M]
    [IsManifold I ∞ M] (T : Qe M E) (htarget : T.target = univ)
    (hT : Qn I 𝓘(ℝ, E) ∞ T T.source)
    (hInv : Qm 𝓘(ℝ, E) I ∞ T.symm)
    (D : ℝ → E ≃ₘ[ℝ] E)
    (hD : Qc ℝ ∞ (fun p : ℝ × E => D p.1 p.2))
    (hDI : Qc ℝ ∞ (fun p : ℝ × E => (D p.1).symm p.2))
    {K : Set E} (hK : Qf K) (hfix : ∀ t x, x ∉ K → D t x = x) :
    ∃ A : ℝ → M ≃ₘ⟮I, I⟯ M,
      (∀ t x, x ∈ T.source → A t x = T.symm (D t (T x))) ∧
      (∀ t x, x ∈ T.source → (A t).symm x = T.symm ((D t).symm (T x))) ∧
      Qm (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => A p.1 p.2) ∧
      Qm (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (A p.1).symm p.2) ∧
      Qf (T.symm '' K) ∧
      (∀ t x, x ∉ T.symm '' K → A t x = x ∧ (A t).symm x = x) := by
  classical
  have hright (x : E) : T (T.symm x) = x := T.right_inv (htarget ▸ mem_univ x)
  have hsource (x : E) : T.symm x ∈ T.source := T.map_target (htarget ▸ mem_univ x)
  have cUl (t : ℝ) (x : E) (hx : x ∉ K) : (D t).symm x = x := by
    have h := congrArg (D t).symm (hfix t x hx)
    simpa only [(D t).symm_apply_apply] using h.symm
  let C : (E → E) → M → M := fun f x =>
    if x ∈ T.source then T.symm (f (T x)) else x
  have de8 (f : E → E) (x : M) (hx : x ∈ T.source) :
      C f x = T.symm (f (T x)) := by simp only [C, if_pos hx]
  have bM2 (f : E → E) (hf : ∀ x, x ∉ K → f x = x)
      (x : M) (hx : x ∉ T.symm '' K) : C f x = x := by
    by_cases ht : x ∈ T.source
    · have hnK : T x ∉ K := fun h => hx ⟨T x, h, T.left_inv ht⟩
      rw [de8 f x ht, hf _ hnK, T.left_inv ht]
    · simp only [C, if_neg ht]
  have c0k (f g : E → E) (hgf : LeftInverse g f) :
      LeftInverse (C g) (C f) := by
    intro x
    by_cases hx : x ∈ T.source
    · have hs : C f x ∈ T.source := by rw [de8 f x hx]; exact hsource _
      rw [de8 g _ hs, de8 f x hx, hright, hgf, T.left_inv hx]
    · simp only [C, if_neg hx]
  have himage : Qf (T.symm '' K) := hK.image hInv.continuous
  have bPr (f : ℝ → E → E)
      (hf : Qc ℝ ∞ (fun p : ℝ × E => f p.1 p.2))
      (byU : ∀ t x, x ∉ K → f t x = x) :
      Qm (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => C (f p.1) p.2) := by
    intro p
    by_cases hx : p.2 ∈ T.source
    · have hTx : ContMDiffAt I 𝓘(ℝ, E) ∞ T p.2 :=
        hT.contMDiffAt (T.open_source.mem_nhds hx)
      have hinner : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
          (fun q : ℝ × M => (q.1, T q.2)) p :=
        contMDiffAt_fst.prodMk_space (hTx.comp p contMDiffAt_snd)
      have hs := hInv.contMDiffAt.comp p (hf.contMDiff.contMDiffAt.comp p hinner)
      apply hs.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (T.open_source.mem_nhds hx)] with q hq
      exact de8 (f q.1) q.2 hq
    · have hn : p.2 ∉ T.symm '' K := by
        rintro ⟨y, hy, heq⟩
        exact hx (heq ▸ hsource y)
      apply contMDiffAt_snd.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (himage.isClosed.isOpen_compl.mem_nhds hn)] with q hq
      exact bM2 (f q.1) (byU q.1) q.2 hq
  have hCF := bPr (fun t => D t) hD hfix
  have hCI := bPr (fun t => (D t).symm) hDI cUl
  let A : ℝ → M ≃ₘ⟮I, I⟯ M := fun t =>
    { toEquiv :=
        { toFun := C (D t)
          invFun := C (D t).symm
          left_inv := c0k (D t) (D t).symm (D t).symm_apply_apply
          right_inv := c0k (D t).symm (D t) (D t).apply_symm_apply }
      contMDiff_toFun := hCF.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hCI.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨A, fun t x hx => de8 (D t) x hx,
    fun t x hx => de8 (D t).symm x hx, hCF, hCI, himage, ?_⟩
  intro t x hx
  exact ⟨bM2 (D t) (hfix t) x hx, bM2 (D t).symm (cUl t) x hx⟩
end PoincareMT.M25.abJ
end
section
open Set
open scoped Topology
universe u
namespace Poincare.Topology.Orientation.ProjectivePlane
variable {X : Type u} [Qa X]
theorem adwH
    (s : Setoid X) (a : X ≃ₜ X) (ha : Function.Involutive a)
    (hs : ∀ x y : X, s.r x y ↔ x = y ∨ x = a y) :
    IsOpenMap (Quotient.mk s) := by
  intro U hU
  have he : (Quotient.mk s) ⁻¹' ((Quotient.mk s) '' U) = U ∪ a '' U := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rcases (hs x y).mp (Quotient.exact hxy.symm) with h | h
      · exact Or.inl (h ▸ hy)
      · exact Or.inr ⟨y, hy, h.symm⟩
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨y, hy, Quotient.sound ((hs y (a y)).mpr (Or.inr (ha y).symm))⟩
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen ((Quotient.mk s) ⁻¹' ((Quotient.mk s) '' U))
  rw [he]
  exact hU.union (a.isOpenMap U hU)
theorem mHT [T2Space X]
    (s : Setoid X) (a : X ≃ₜ X) (ha : Function.Involutive a)
    (hfree : ∀ x : X, x ≠ a x)
    (hs : ∀ x y : X, s.r x y ↔ x = y ∨ x = a y) :
    IsLocalHomeomorph (Quotient.mk s) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U, V, hU, hV, hxU, haxV, hUV⟩ := t2_separation (hfree x)
  let W : Set X := U ∩ a ⁻¹' V
  have hW : IsOpen W := hU.inter (hV.preimage a.continuous)
  have hxW : x ∈ W := ⟨hxU, haxV⟩
  refine ⟨W, hW.mem_nhds hxW, ?_⟩
  apply _root_.Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_quotient_mk'.comp continuous_subtype_val
  · intro y z hyz
    rcases (hs y z).mp (Quotient.exact hyz) with h | h
    · exact Subtype.ext h
    · exact False.elim (Set.disjoint_left.mp hUV y.property.1 (h ▸ z.property.2))
  · exact (adwH s a ha hs).comp hW.isOpenMap_subtype_val
end Poincare.Topology.Orientation.ProjectivePlane
end
section
noncomputable section
open Set Filter Metric
open scoped Topology unitInterval
universe u v
namespace Poincare.Topology.Orientation.ProjectivePlane
variable {E : Type u} {F : Type v} [Qb E] [Qd Real E]
  [Qb F] [Qd Real F]
theorem adwu {f : E → F} {x : E}
    (L : E ≃L[Real] F) (hf : HasFDerivAt f L.toContinuousLinearMap x) :
    ∃ r : Real, 0 < r ∧ ∀ y ∈ ball x r, y ≠ x →
      ‖f y - f x - L (y - x)‖ < ‖L (y - x)‖ := by
  let c : Real := ‖L.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have oQ : 0 < (2 * c)⁻¹ := inv_pos.mpr (by positivity)
  obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound oQ)
  refine ⟨r, hr, ?_⟩
  intro y hy hxy
  have hb := hbound (mem_ball.mp hy)
  have hL : 0 < ‖L (y - x)‖ := norm_pos_iff.mpr (by
    intro h
    exact hxy (sub_eq_zero.mp (L.injective (h.trans L.map_zero.symm))))
  have hi : ‖y - x‖ ≤ c * ‖L (y - x)‖ := by
    calc
      ‖y - x‖ = ‖L.symm (L (y - x))‖ := by rw [L.symm_apply_apply]
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L (y - x)‖ :=
        L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ c * ‖L (y - x)‖ := by dsimp [c]; nlinarith [norm_nonneg (L (y - x))]
  have he : (2 * c)⁻¹ * c = (1 / 2 : Real) := by field_simp
  calc
    ‖f y - f x - L (y - x)‖ ≤ (2 * c)⁻¹ * ‖y - x‖ := hb
    _ ≤ (2 * c)⁻¹ * (c * ‖L (y - x)‖) := mul_le_mul_of_nonneg_left hi oQ.le
    _ = (1 / 2 : Real) * ‖L (y - x)‖ := by rw [← mul_assoc, he]
    _ < ‖L (y - x)‖ := by linarith
theorem adwa {f : E → F} {x : E} {U : Set E}
    (hU : IsOpen U) (hx : x ∈ U) (hcont : Qh f U)
    (L : E ≃L[Real] F) (hf : HasFDerivAt f L.toContinuousLinearMap x) :
    ∃ (r : Real) (_ : 0 < r) (hrU : ball x r ⊆ U),
      ∃ H : ContinuousMap.Homotopy
        (⟨fun y : ball x r => f x + L (y.val - x), by fun_prop⟩ : C(ball x r, F))
        (⟨fun y : ball x r => f y.val,
          (hcont.mono hrU).domRestrict⟩ : C(ball x r, F)),
        ∀ (t : unitInterval) (y : ball x r), y.val ≠ x → H (t, y) ≠ f x := by
  obtain ⟨s, hs, hb⟩ := adwu L hf
  obtain ⟨q, hq, hqU⟩ := Metric.isOpen_iff.mp hU x hx
  let r := min s q
  have hr : 0 < r := lt_min hs hq
  have hrU : ball x r ⊆ U := (ball_subset_ball (min_le_right s q)).trans hqU
  have hfc : Qg (fun y : ball x r => f y.val) :=
    (hcont.mono hrU).domRestrict
  let H : ContinuousMap.Homotopy
      (⟨fun y : ball x r => f x + L (y.val - x), by fun_prop⟩ : C(ball x r, F))
      (⟨fun y : ball x r => f y.val, hfc⟩ : C(ball x r, F)) :=
    { toFun := fun z => f x + L (z.2.val - x) +
        (z.1 : Real) • (f z.2.val - f x - L (z.2.val - x))
      continuous_toFun := by
        have hlin : Qg (fun z : unitInterval × ball x r => L (z.2.val - x)) :=
          L.continuous.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
        exact (continuous_const.add hlin).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (((hfc.comp continuous_snd).sub continuous_const).sub hlin))
      map_zero_left := by intro y; simp
      map_one_left := by intro y; simp }
  refine ⟨r, hr, hrU, H, ?_⟩
  intro t y hxy he
  have hb' := hb y.val (ball_subset_ball (min_le_left s q) y.property) hxy
  have hv : L (y.val - x) = -((t : Real) • (f y.val - f x - L (y.val - x))) := by
    change f x + L (y.val - x) +
      (t : Real) • (f y.val - f x - L (y.val - x)) = f x at he
    apply eq_neg_iff_add_eq_zero.mpr
    exact add_left_cancel (show f x + (L (y.val - x) +
      (t : Real) • (f y.val - f x - L (y.val - x))) = f x + 0 by
      simpa only [add_assoc, add_zero] using he)
  have hn : ‖L (y.val - x)‖ ≤ ‖f y.val - f x - L (y.val - x)‖ := by
    calc
      ‖L (y.val - x)‖ = |(t : Real)| * ‖f y.val - f x - L (y.val - x)‖ := by
        calc
          _ = ‖-((t : Real) • (f y.val - f x - L (y.val - x)))‖ := congrArg norm hv
          _ = _ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖f y.val - f x - L (y.val - x)‖ :=
        mul_le_mul_of_nonneg_right (by simpa [abs_of_nonneg t.property.1] using t.property.2)
          (norm_nonneg _)
      _ = _ := one_mul _
  exact (not_lt_of_ge hn) hb'
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
open scoped unitInterval Matrix
namespace Poincare.Topology
theorem adv7
    (L : Qi Real (Fin 3) ≃L[Real] Qi Real (Fin 3))
    (hL : 0 < L.toLinearEquiv.toLinearMap.det) :
    ∃ H : ContinuousMap.Homotopy
      (ContinuousMap.id (Qi Real (Fin 3)))
      (⟨L, L.continuous⟩ :
        C(Qi Real (Fin 3), Qi Real (Fin 3))),
      ∀ t : unitInterval,
        Set.MapsTo (fun x => H (t, x)) ({0}ᶜ : Set (Qi Real (Fin 3)))
          ({0}ᶜ : Set (Qi Real (Fin 3))) := by
  classical
  let G := Matrix.SpecialLinearGroup (Fin 3) Real
  have shear (i j : Fin 3) (hij : i ≠ j) (a : Real) :
      Joined (1 : G) (Matrix.SpecialLinearGroup.transvection hij a) := by
    refine ⟨{ toFun := fun t => Matrix.SpecialLinearGroup.transvection hij ((t : Real) * a)
              continuous_toFun := ?_
              source' := by simp
              target' := by simp }⟩
    apply Continuous.subtype_mk
    change Qg (fun t : unitInterval =>
      (1 : Matrix (Fin 3) (Fin 3) Real) + Matrix.single i j ((t : Real) * a))
    apply continuous_pi
    intro k
    apply continuous_pi
    intro l
    simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  have multiply (A B : G) (hA : Joined 1 A) (hB : Joined 1 B) :
      Joined 1 (A * B) := by
    simpa only [one_mul] using hA.mul hB
  have diagonal (i j : Fin 3) (hij : i ≠ j) (c : Real) (hc : c ≠ 0) :
      Joined (1 : G) (Matrix.SpecialLinearGroup.diag2n hij c hc) := by
    have factor : Matrix.SpecialLinearGroup.diag2n hij c hc =
        Matrix.SpecialLinearGroup.transvection hij c *
        Matrix.SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
        Matrix.SpecialLinearGroup.transvection hij c *
        Matrix.SpecialLinearGroup.transvection hij (-1) *
        Matrix.SpecialLinearGroup.transvection hij.symm 1 *
        Matrix.SpecialLinearGroup.transvection hij (-1) := by
      apply Subtype.ext
      simp only [Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.SpecialLinearGroup.diag2n_coe]
      ext k l
      simp only [mul_add, add_mul, one_mul, mul_one,
        Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ hij,
        Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero]
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        by_cases hli : l = i <;> by_cases hlj : l = j <;>
        simp_all [Matrix.diagonal_apply, Matrix.single_apply, Matrix.one_apply, eq_comm]
    rw [factor]
    exact multiply _ _ (multiply _ _ (multiply _ _ (multiply _ _
      (multiply _ _ (shear i j hij c) (shear j i hij.symm (-c⁻¹)))
      (shear i j hij c)) (shear i j hij (-1))) (shear j i hij.symm 1))
      (shear i j hij (-1))
  have connected (A : G) : Joined (1 : G) A := by
    apply Matrix.SpecialLinearGroup.diagonal_transvection_induction'
      (fun B : G => Joined 1 B) A
    · intro i j hij c hc
      exact diagonal i j hij c hc
    · exact shear
    · exact multiply
  let b := (EuclideanSpace.basisFun (Fin 3) Real).toBasis
  let e := b.equivFun.toContinuousLinearEquiv
  let M := LinearMap.toMatrix b b L.toLinearEquiv.toLinearMap
  let d := M.det
  have hd : 0 < d := by
    simpa only [d, M, LinearMap.det_toMatrix] using hL
  let D (a : Real) : Matrix (Fin 3) (Fin 3) Real :=
    Matrix.diagonal (fun i => if i = 0 then a else 1)
  have rXi (a : Real) : (D a).det = a := by
    simp [D, Matrix.det_diagonal]
  have D_one : D 1 = 1 := by simp [D]
  have adwd (a c : Real) : D a * D c = D (a * c) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  let A : G := ⟨D d⁻¹ * M, by
    rw [Matrix.det_mul, rXi]
    exact inv_mul_cancel₀ (ne_of_gt hd)⟩
  let p := (connected A).somePath
  let P (t : unitInterval) : Matrix (Fin 3) (Fin 3) Real :=
    D (1 - (t : Real) + (t : Real) * d) * (p t).val
  have afDr : Qg P := by
    have hD : Qg (fun t : unitInterval => D (1 - (t : Real) + (t : Real) * d)) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      simp only [D, Matrix.diagonal_apply]
      split_ifs <;> fun_prop
    exact hD.mul (continuous_subtype_val.comp p.continuous)
  have P_zero : P 0 = 1 := by simp [P, p, D_one]
  have adwe : P 1 = M := by
    change D (1 - (1 : Real) + 1 * d) * (p 1).val = M
    simp only [sub_self, one_mul, zero_add, Path.target]
    change D d * (D d⁻¹ * M) = M
    rw [← Matrix.mul_assoc, adwd, mul_inv_cancel₀ (ne_of_gt hd), D_one, one_mul]
  have adwf (t : unitInterval) : (P t).det ≠ 0 := by
    change (D (1 - (t : Real) + (t : Real) * d) * (p t).val).det ≠ 0
    rw [Matrix.det_mul, rXi, (p t).property, mul_one]
    have ht0 : 0 ≤ (t : Real) := t.property.1
    have ht1 : (t : Real) ≤ 1 := t.property.2
    apply ne_of_gt
    by_cases ht : (t : Real) = 0
    · simp [ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht1)
        (mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) hd)
  have adwg (x : Qi Real (Fin 3)) :
      M.mulVec (e x) = e (L x) := by
    exact LinearMap.toMatrix_mulVec_repr b b L.toLinearEquiv.toLinearMap x
  let H : ContinuousMap.Homotopy (ContinuousMap.id (Qi Real (Fin 3)))
      (⟨L, L.continuous⟩ :
        C(Qi Real (Fin 3), Qi Real (Fin 3))) :=
    { toFun := fun z => e.symm ((P z.1).mulVec (e z.2))
      continuous_toFun := by fun_prop
      map_zero_left := by
        intro x
        simp only [P_zero, Matrix.one_mulVec, ContinuousLinearEquiv.symm_apply_apply,
          ContinuousMap.id_apply]
      map_one_left := by
        intro x
        simp only [adwe, adwg, ContinuousLinearEquiv.symm_apply_apply,
          ContinuousMap.coe_mk] }
  refine ⟨H, ?_⟩
  intro t x hx hzero
  apply hx
  have hunit : IsUnit (P t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (adwf t))
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hz : (P t).mulVec (e x) = 0 := by
    have hz := congrArg e hzero
    change e (e.symm ((P t).mulVec (e x))) = e 0 at hz
    simpa only [ContinuousLinearEquiv.apply_symm_apply, map_zero] using hz
  apply e.injective
  simpa only [map_zero] using hinj (hz.trans (Matrix.mulVec_zero _).symm)
end Poincare.Topology
end
section
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E : Type*} [Qb E]
theorem fqV
    (F : E × Real ≃ₜ E × Real)
    (fO : ∀ p, (F p).1 = p.1)
    {K : Set (E × Real)} (hK : Qf K)
    (hfix : ∀ p ∉ K, F p = p) (x : E) :
    StrictMono (fun z : Real => (F (x, z)).2) := by
  have hc : Qg (fun z : Real => (F (x, z)).2) :=
    continuous_snd.comp (F.continuous.comp (continuous_const.prodMk continuous_id))
  have hi : Function.Injective (fun z : Real => (F (x, z)).2) := by
    intro a b hab
    have he : F (x, a) = F (x, b) := Prod.ext (by simp only [fO]) hab
    exact congrArg Prod.snd (F.injective he)
  rcases hc.strictMono_of_inj hi with hm | ha
  · exact hm
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hout (z : Real) (hz : R < z) : (x, z) ∉ K := by
      intro hp
      have hn := (norm_snd_le (x, z)).trans (hR _ hp)
      have hl : z ≤ ‖z‖ := le_abs_self z
      linarith
    have ha' := ha (show R + 1 < R + 2 by linarith)
    change (F (x, R + 2)).2 < (F (x, R + 1)).2 at ha'
    rw [hfix _ (hout (R + 2) (by linarith)),
      hfix _ (hout (R + 1) (by linarith))] at ha'
    simp only at ha'
    linarith
theorem zHP
    (F : E × Real ≃ₜ E × Real)
    (fO : ∀ p, (F p).1 = p.1)
    {K : Set (E × Real)} (hK : Qf K)
    (hfix : ∀ p ∉ K, F p = p)
    (b : E -> Real) (hzero : ∀ x, F (x, 0) = (x, b x)) :
    F '' {p : E × Real | p.2 ≤ 0} = {p | p.2 ≤ b p.1} := by
  ext p
  constructor
  · rintro ⟨⟨x, z⟩, hz, rfl⟩
    change (F (x, z)).2 ≤ b (F (x, z)).1
    rw [fO]
    have hm := (fqV F fO hK hfix x).monotone hz
    simpa only [hzero] using hm
  · intro hp
    obtain ⟨q, rfl⟩ := F.surjective p
    refine ⟨q, ?_, rfl⟩
    change q.2 ≤ 0
    apply (fqV F fO hK hfix q.1).le_iff_le.mp
    simpa only [Set.mem_ofPred_eq, hzero, fO, Prod.eta] using hp
end Poincare.Manifold.kG
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Rounding
variable {E : Type*} [Qb E] [Ql Real E]
def bcS (p : E × Real) : E × Real :=
  (((1 + p.2 ^ 2) / (1 + p.2 ^ 2 * ‖p.1‖ ^ 2)) • p.1,
    p.2 * (1 - ‖p.1‖ ^ 2) / (1 + p.2 ^ 2 * ‖p.1‖ ^ 2))
private theorem dWv (x : E) (k : Real) :
    0 < 1 + k ^ 2 * ‖x‖ ^ 2 := by positivity
theorem zHT : Qc Real ∞ (bcS : E × Real → E × Real) := by
  have hd : Qc Real ∞ (fun p : E × Real => 1 + p.2 ^ 2 * ‖p.1‖ ^ 2) :=
    contDiff_const.add ((contDiff_snd.pow 2).mul (contDiff_fst.norm_sq Real))
  exact (((contDiff_const.add (contDiff_snd.pow 2)).div hd
    (fun p => (dWv p.1 p.2).ne')).smul contDiff_fst).prodMk
    ((contDiff_snd.mul (contDiff_const.sub (contDiff_fst.norm_sq Real))).div hd
      (fun p => (dWv p.1 p.2).ne'))
theorem j65 (x : E) (k : Real) :
    ‖(bcS (x, k)).1‖ ^ 2 =
      ((1 + k ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2)) ^ 2 * ‖x‖ ^ 2 := by
  simp only [bcS, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
theorem mth (x : E) (k q : Real) :
    ‖(bcS (x, k)).1‖ ^ 2 + (bcS (x, k)).2 ^ 2 +
      2 * q * (bcS (x, k)).2 - 1 =
      ((1 - ‖x‖ ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2)) * (k ^ 2 + 2 * q * k - 1) := by
  rw [j65]
  simp only [bcS]
  field_simp [(dWv x k).ne']
  <;> ring
def dr7 : Set (E × Real) := {p | p.2 ≠ 0 ∨ ‖p.1‖ < 1}
theorem j5W : IsOpen (dr7 : Set (E × Real)) :=
  (isOpen_ne.preimage continuous_snd).union
    (isOpen_lt continuous_fst.norm continuous_const)
def c3U (p : E × Real) : Real :=
  Real.sqrt ((‖p.1‖ ^ 2 + p.2 ^ 2 - 1) ^ 2 + 4 * p.2 ^ 2)
def c3V (p : E × Real) : Real :=
  (1 + ‖p.1‖ ^ 2 + p.2 ^ 2 + c3U p) / 2
def cvW (p : E × Real) : E × Real :=
  ((c3V p)⁻¹ • p.1,
    2 * p.2 / (c3U p - (‖p.1‖ ^ 2 + p.2 ^ 2 - 1)))
private theorem f3E {x : E} (hx : ‖x‖ < 1) : ‖x‖ ^ 2 < 1 := by
  nlinarith [norm_nonneg x]
theorem j66 {p : E × Real} (hp : p ∈ dr7) :
    0 < c3U p := by
  apply Real.sqrt_pos.mpr
  rcases hp with hp | hp
  · have := sq_pos_of_ne_zero hp
    nlinarith [sq_nonneg (‖p.1‖ ^ 2 + p.2 ^ 2 - 1)]
  · have hn := f3E hp
    by_cases hw : p.2 = 0
    · rw [hw]
      nlinarith [sq_pos_of_ne_zero (show ‖p.1‖ ^ 2 + (0 : Real) ^ 2 - 1 ≠ 0 by
        nlinarith)]
    · nlinarith [sq_pos_of_ne_zero hw, sq_nonneg (‖p.1‖ ^ 2 + p.2 ^ 2 - 1)]
theorem iIC (p : E × Real) :
    c3U p ^ 2 = (‖p.1‖ ^ 2 + p.2 ^ 2 - 1) ^ 2 + 4 * p.2 ^ 2 := by
  apply Real.sq_sqrt
  positivity
theorem j67 {p : E × Real} (hp : p ∈ dr7) :
    0 < c3U p - (‖p.1‖ ^ 2 + p.2 ^ 2 - 1) := by
  have hs := iIC p
  have hd := j66 hp
  rcases hp with hp | hp
  · nlinarith [sq_pos_of_ne_zero hp]
  · have hn := f3E hp
    by_cases hw : p.2 = 0
    · rw [hw] at hs ⊢
      nlinarith
    · nlinarith [sq_pos_of_ne_zero hw]
theorem mti (p : E × Real) : 0 < c3V p := by
  unfold c3V c3U
  positivity
theorem mtj (x : E) (k : Real) (hx : ‖x‖ < 1) :
    bcS (x, k) ∈ dr7 := by
  by_cases hk : k = 0
  · subst k
    right
    simpa [bcS] using hx
  · left
    exact div_ne_zero (mul_ne_zero hk (ne_of_gt (sub_pos.mpr (f3E hx))))
      (dWv x k).ne'
theorem qtG (x : E) (k : Real) (hx : ‖x‖ < 1) :
    c3U (bcS (x, k)) =
      (1 + k ^ 2) * (1 - ‖x‖ ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2) := by
  have hs := iIC (bcS (x, k))
  have he : (‖(bcS (x, k)).1‖ ^ 2 + (bcS (x, k)).2 ^ 2 - 1) ^ 2 +
      4 * (bcS (x, k)).2 ^ 2 =
      ((1 + k ^ 2) * (1 - ‖x‖ ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2)) ^ 2 := by
    rw [j65]
    simp only [bcS]
    field_simp [(dWv x k).ne']
    <;> ring
  rw [he] at hs
  have hd := j66 (mtj x k hx)
  have hv : 0 < (1 + k ^ 2) * (1 - ‖x‖ ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2) :=
    div_pos (mul_pos (by positivity) (sub_pos.mpr (f3E hx)))
      (dWv x k)
  nlinarith
theorem zHU (x : E) (k : Real) (hx : ‖x‖ < 1) :
    c3V (bcS (x, k)) = (1 + k ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2) := by
  unfold c3V
  rw [qtG x k hx, j65]
  simp only [bcS]
  field_simp [(dWv x k).ne']
  <;> ring
theorem zHV (x : E) (k : Real) (hx : ‖x‖ < 1) :
    cvW (bcS (x, k)) = (x, k) := by
  apply Prod.ext
  · change (c3V (bcS (x, k)))⁻¹ • (bcS (x, k)).1 = x
    rw [zHU x k hx]
    change ((1 + k ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2))⁻¹ •
      (((1 + k ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2)) • x) = x
    rw [smul_smul, inv_mul_cancel₀ (div_ne_zero (by positivity)
      (dWv x k).ne'), one_smul]
  · change 2 * (bcS (x, k)).2 /
      (c3U (bcS (x, k)) -
        (‖(bcS (x, k)).1‖ ^ 2 + (bcS (x, k)).2 ^ 2 - 1)) = k
    apply (div_eq_iff (j67 (mtj x k hx)).ne').mpr
    rw [qtG x k hx, j65]
    simp only [bcS]
    field_simp [(dWv x k).ne']
    <;> ring
private theorem qtH (p : E × Real) :
    c3V p ^ 2 - ‖p.1‖ ^ 2 = c3V p * c3U p := by
  have hs := iIC p
  unfold c3V
  nlinarith
private theorem zHW {p : E × Real} (hp : p ∈ dr7) :
    c3V p = 1 + (cvW p).2 * p.2 := by
  have hs := iIC p
  have hd := (j67 hp).ne'
  change c3V p = 1 + (2 * p.2 /
    (c3U p - (‖p.1‖ ^ 2 + p.2 ^ 2 - 1))) * p.2
  unfold c3V
  field_simp
  <;> nlinarith
private theorem zHX {p : E × Real} (hp : p ∈ dr7) :
    (cvW p).2 * c3U p = (1 + (cvW p).2 ^ 2) * p.2 := by
  have hs := iIC p
  have hd := (j67 hp).ne'
  change (2 * p.2 / (c3U p - (‖p.1‖ ^ 2 + p.2 ^ 2 - 1))) *
    c3U p =
      (1 + (2 * p.2 / (c3U p - (‖p.1‖ ^ 2 + p.2 ^ 2 - 1))) ^ 2) * p.2
  field_simp
  <;> linear_combination p.2 * hs
theorem qtI {p : E × Real} (hp : p ∈ dr7) :
    ‖(cvW p).1‖ < 1 := by
  have hl := mti p
  have hs := qtH p
  have hd := j66 hp
  have hn : ‖p.1‖ < c3V p := by
    nlinarith [norm_nonneg p.1, mul_pos hl hd]
  change ‖(c3V p)⁻¹ • p.1‖ < 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl, ← div_eq_inv_mul,
    div_lt_one hl]
  exact hn
theorem zHY {p : E × Real} (hp : p ∈ dr7) :
    bcS (cvW p) = p := by
  let n := ‖p.1‖ ^ 2
  let k := (cvW p).2
  let a := c3V p
  let d := c3U p
  have ha : 0 < a := mti p
  have hsq : a ^ 2 - n = a * d := qtH p
  have hae : a = 1 + k * p.2 := zHW hp
  have hke : k * d = (1 + k ^ 2) * p.2 := zHX hp
  have hnorm : ‖(cvW p).1‖ ^ 2 = n / a ^ 2 := by
    change ‖a⁻¹ • p.1‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp [n, div_eq_mul_inv, mul_comm]
  have hden : a ^ 2 + k ^ 2 * n = a * (1 + k ^ 2) := by
    linear_combination (1 + k ^ 2) * a * hae - k * a * hke - k ^ 2 * hsq
  have hfac : (1 + k ^ 2) / (1 + k ^ 2 * (n / a ^ 2)) = a := by
    apply (div_eq_iff (by positivity : 1 + k ^ 2 * (n / a ^ 2) ≠ 0)).mpr
    field_simp
    nlinarith [ha]
  apply Prod.ext
  · change ((1 + k ^ 2) / (1 + k ^ 2 * ‖(cvW p).1‖ ^ 2)) •
      (a⁻¹ • p.1) = p.1
    rw [hnorm, hfac, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  · change k * (1 - ‖(cvW p).1‖ ^ 2) /
      (1 + k ^ 2 * ‖(cvW p).1‖ ^ 2) = p.2
    rw [hnorm]
    apply (div_eq_iff (by positivity : 1 + k ^ 2 * (n / a ^ 2) ≠ 0)).mpr
    field_simp
    linear_combination k * hsq + a * hke - p.2 * hden
theorem zHZ :
    Qk Real ∞ (cvW : E × Real → E × Real) dr7 := by
  intro p hp
  have hL : Qp Real ∞ (fun y : E × Real => ‖y.1‖ ^ 2 + y.2 ^ 2 - 1) p :=
    ((contDiffAt_fst.norm_sq Real).add (contDiffAt_snd.pow 2)).sub contDiffAt_const
  have hD : Qp Real ∞ (c3U : E × Real → Real) p := by
    apply ((hL.pow 2).add (contDiffAt_const.mul (contDiffAt_snd.pow 2))).sqrt
    exact (Real.sqrt_pos.mp (j66 hp)).ne'
  have hA : Qp Real ∞ (c3V : E × Real → Real) p :=
    (((contDiffAt_const.add (contDiffAt_fst.norm_sq Real)).add
      (contDiffAt_snd.pow 2)).add hD).div_const 2
  exact (((hA.inv (mti p).ne').smul contDiffAt_fst).prodMk
    ((contDiffAt_const.mul contDiffAt_snd).div (hD.sub hL)
      (j67 hp).ne')).contDiffWithinAt
def ezF : TopologicalSpace.Opens (E × Real) :=
  ⟨dr7, j5W⟩
def qtJ :
    Ja 𝓘(Real, E × Real) 𝓘(Real, E × Real)
      (E × Real) (ezF (E := E)) ∞ := by
  let u : Qe E E := OpenPartialHomeomorph.univUnitBall
  have hu (x : E) : ‖u x‖ < 1 := mem_ball_zero_iff.mp (u.map_source (mem_univ x))
  let f : E × Real → ezF (E := E) := fun p =>
    ⟨bcS (u p.1, p.2), mtj _ _ (hu _)⟩
  let g : ezF (E := E) → E × Real := fun q =>
    (u.symm (cvW (q : E × Real)).1, (cvW (q : E × Real)).2)
  have hleft : Function.LeftInverse g f := by
    rintro ⟨x, k⟩
    change (u.symm (cvW (bcS (u x, k))).1,
      (cvW (bcS (u x, k))).2) = (x, k)
    rw [zHV _ _ (hu x), u.left_inv (mem_univ x)]
  have hright : Function.RightInverse g f := by
    intro q
    apply Subtype.ext
    change bcS (u (u.symm (cvW (q : E × Real)).1),
      (cvW (q : E × Real)).2) = q
    rw [u.right_inv (mem_ball_zero_iff.mpr (qtI q.property))]
    exact zHY q.property
  have hf : Qm 𝓘(Real, E × Real) 𝓘(Real, E × Real) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff (ezF (E := E)) f).mp
    exact (zHT.comp
      ((OpenPartialHomeomorph.contDiff_univUnitBall.comp contDiff_fst).prodMk
        contDiff_snd)).contMDiff
  have hsi : Qm 𝓘(Real, E × Real) 𝓘(Real, E × Real) ∞
      (fun q : ezF (E := E) => cvW (q : E × Real)) := by
    intro q
    exact (((zHZ (q : E × Real) q.property).contDiffAt
      (j5W.mem_nhds q.property)).contMDiffAt).comp q
        (contMDiff_subtype_val q)
  have hg : Qm 𝓘(Real, E × Real) 𝓘(Real, E × Real) ∞ g := by
    have iID : ∀ x ∈ ball (0 : E) 1, Qp Real ∞ u.symm x :=
      fun x hx => (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm x hx).contDiffAt
        (isOpen_ball.mem_nhds hx)
    have fO : Qm 𝓘(Real, E × Real) 𝓘(Real, E) ∞
        (fun q : ezF (E := E) => u.symm (cvW (q : E × Real)).1) := by
      intro q
      exact (iID _ (mem_ball_zero_iff.mpr (qtI q.property))).contMDiffAt.comp
        q ((contDiff_fst.contMDiff.comp hsi) q)
    have h := fO.prodMk (contDiff_snd.contMDiff.comp hsi)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  exact ⟨⟨f, g, hleft, hright⟩, hf, hg⟩
@[simp] theorem afu0 (p : E × Real) :
    (qtJ p : E × Real) =
      bcS (OpenPartialHomeomorph.univUnitBall p.1, p.2) := rfl
theorem zH0 (x : E) (k q : Real) (hx : ‖x‖ < 1) :
    ‖(bcS (x, k)).1‖ ^ 2 + ((bcS (x, k)).2 + q) ^ 2 ≤ 1 + q ^ 2 ↔
      k ∈ Icc (-q - Real.sqrt (q ^ 2 + 1)) (-q + Real.sqrt (q ^ 2 + 1)) := by
  have hf : 0 < (1 - ‖x‖ ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2) :=
    div_pos (sub_pos.mpr (f3E hx)) (dWv x k)
  have baf :
      ‖(bcS (x, k)).1‖ ^ 2 + ((bcS (x, k)).2 + q) ^ 2 ≤ 1 + q ^ 2 ↔
        k ^ 2 + 2 * q * k - 1 ≤ 0 := by
    have h := mth x k q
    constructor
    · intro hb
      have hm : ((1 - ‖x‖ ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2)) *
          (k ^ 2 + 2 * q * k - 1) ≤ 0 := by nlinarith
      nlinarith
    · intro hb
      have := mul_nonpos_of_nonneg_of_nonpos hf.le hb
      nlinarith
  rw [baf]
  have hs : Real.sqrt (q ^ 2 + 1) ^ 2 = q ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have he : k ^ 2 + 2 * q * k - 1 ≤ 0 ↔
      (k + q) ^ 2 ≤ Real.sqrt (q ^ 2 + 1) ^ 2 := by
    rw [hs]
    constructor <;> intro h <;> nlinarith
  rw [he, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
def zH1 (q : Real) :
    Ja 𝓘(Real, E × Real) 𝓘(Real, E × Real) (E × Real) (E × Real) ∞ := by
  let a := Real.sqrt (q ^ 2 + 1)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  exact {
    toFun := fun p => (p.1, -q + a - 2 * a * p.2)
    invFun := fun p => (p.1, (-q + a - p.2) / (2 * a))
    left_inv := by
      intro p
      apply Prod.ext
      · rfl
      change (-q + a - (-q + a - 2 * a * p.2)) / (2 * a) = p.2
      field_simp
      <;> ring
    right_inv := by
      intro p
      apply Prod.ext
      · rfl
      change -q + a - 2 * a * ((-q + a - p.2) / (2 * a)) = p.2
      field_simp
      <;> ring
    contMDiff_toFun := (contDiff_fst.prodMk
      (contDiff_const.sub (contDiff_const.mul contDiff_snd))).contMDiff
    contMDiff_invFun := (contDiff_fst.prodMk
      ((contDiff_const.sub contDiff_snd).div_const (2 * a))).contMDiff }
def cDf (q : Real) :
    Ja 𝓘(Real, E × Real) 𝓘(Real, E × Real)
      (E × Real) (ezF (E := E)) ∞ :=
  (zH1 q).trans qtJ
@[simp] theorem zH2 (q : Real) (p : E × Real) :
    (cDf q p : E × Real) =
      bcS (OpenPartialHomeomorph.univUnitBall p.1,
        -q + Real.sqrt (q ^ 2 + 1) - 2 * Real.sqrt (q ^ 2 + 1) * p.2) := rfl
theorem qpR (q : Real) (p : E × Real) :
    ‖(cDf q p : E × Real).1‖ ^ 2 +
      ((cDf q p : E × Real).2 + q) ^ 2 ≤ 1 + q ^ 2 ↔
      p.2 ∈ Icc (0 : Real) 1 := by
  rw [zH2]
  rw [zH0 _ _ _ (mem_ball_zero_iff.mp
    (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p.1)))]
  have ha : 0 < Real.sqrt (q ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
theorem qpS (q : Real) (p : E × Real) :
    ‖(cDf q p : E × Real).1‖ ^ 2 +
      ((cDf q p : E × Real).2 + q) ^ 2 < 1 + q ^ 2 ↔
      p.2 ∈ Ioo (0 : Real) 1 := by
  let x : E := OpenPartialHomeomorph.univUnitBall p.1
  let a := Real.sqrt (q ^ 2 + 1)
  let k := -q + a - 2 * a * p.2
  have hx : ‖x‖ < 1 := mem_ball_zero_iff.mp
    (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p.1))
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hasq : a ^ 2 = q ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hf : 0 < (1 - ‖x‖ ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2) :=
    div_pos (sub_pos.mpr (f3E hx)) (dWv x k)
  have h := mth x k q
  change ‖(bcS (x, k)).1‖ ^ 2 + ((bcS (x, k)).2 + q) ^ 2 <
    1 + q ^ 2 ↔ _
  have he : ‖(bcS (x, k)).1‖ ^ 2 + ((bcS (x, k)).2 + q) ^ 2 <
      1 + q ^ 2 ↔ k ^ 2 + 2 * q * k - 1 < 0 := by
    constructor
    · intro hb
      by_contra hn
      have := mul_nonneg hf.le (le_of_not_gt hn)
      nlinarith
    · intro hb
      have := mul_neg_of_pos_of_neg hf hb
      nlinarith
  rw [he]
  have hk : k ^ 2 + 2 * q * k - 1 = 4 * a ^ 2 * (p.2 * (p.2 - 1)) := by
    dsimp only [k]
    nlinarith [hasq]
  rw [hk]
  have hc : 0 < 4 * a ^ 2 := by positivity
  constructor
  · intro ht
    have hn : p.2 * (p.2 - 1) < 0 := by nlinarith
    constructor <;> nlinarith
  · rintro ⟨ht0, ht1⟩
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg ht0 (sub_neg.mpr ht1))
theorem qpU (q : Real) :
    (fun p : E => (cDf q (p, 0) : E × Real)) '' univ =
      {p | ‖p.1‖ ^ 2 + (p.2 + q) ^ 2 = 1 + q ^ 2 ∧ 0 < p.2} := by
  have sO (p : E × Real) :
      ‖(cDf q p : E × Real).1‖ ^ 2 +
        ((cDf q p : E × Real).2 + q) ^ 2 = 1 + q ^ 2 ∧
        0 < (cDf q p : E × Real).2 ↔ p.2 = 0 := by
    let x : E := OpenPartialHomeomorph.univUnitBall p.1
    let a := Real.sqrt (q ^ 2 + 1)
    let k := -q + a - 2 * a * p.2
    have hx : ‖x‖ < 1 := mem_ball_zero_iff.mp
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ p.1))
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hasq : a ^ 2 = q ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have haq : q < a := by nlinarith
    have haq' : -a < q := by nlinarith
    have hf : 0 < (1 - ‖x‖ ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2) :=
      div_pos (sub_pos.mpr (f3E hx)) (dWv x k)
    have h := mth x k q
    have hz : (bcS (x, k)).2 = k *
        ((1 - ‖x‖ ^ 2) / (1 + k ^ 2 * ‖x‖ ^ 2)) := by simp [bcS, mul_div_assoc]
    change (‖(bcS (x, k)).1‖ ^ 2 + ((bcS (x, k)).2 + q) ^ 2 =
      1 + q ^ 2 ∧ 0 < (bcS (x, k)).2) ↔ _
    constructor
    · rintro ⟨hb, hw⟩
      have am5 : k ^ 2 + 2 * q * k - 1 = 0 := by nlinarith
      have hkpos : 0 < k := by rw [hz] at hw; nlinarith
      have xg : (k + q - a) * (k + q + a) = 0 := by nlinarith
      rcases mul_eq_zero.mp xg with he | he
      · dsimp only [k] at he
        nlinarith
      · nlinarith
    · intro hp
      have hk : k = -q + a := by simp [k, hp]
      have am5 : k ^ 2 + 2 * q * k - 1 = 0 := by rw [hk]; nlinarith
      constructor
      · rw [am5, mul_zero] at h
        nlinarith
      · rw [hz]
        exact mul_pos (by rw [hk]; linarith) hf
  ext y
  constructor
  · rintro ⟨x, _, rfl⟩
    exact (sO (x, 0)).mpr rfl
  · intro hy
    let z : ezF (E := E) := ⟨y, Or.inl (ne_of_gt hy.2)⟩
    let p := (cDf q).symm z
    have hp : p.2 = 0 := (sO p).mp (by
      change _ ∧ _
      simpa only [p, Diffeomorph.apply_symm_apply, z, mem_ofPred_eq] using hy)
    refine ⟨p.1, mem_univ _, ?_⟩
    rw [← hp]
    exact congrArg Subtype.val ((cDf q).apply_symm_apply z)
end Poincare.Manifold.kG.Rounding
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace Poincare.Manifold.kG
variable {E F : Type*} [Qb E] [Ql Real E]
  [Qb F] [Qd Real F]
def fqF (G N : E -> F) (x : E) : F :=
  G x + ((‖x‖ ^ 2 - 1) / 2) • (N x - fderiv Real G x x)
theorem zuL (G N : E -> F) {p : E} (hp : ‖p‖ = 1) :
    fqF G N p = G p := by
  simp [fqF, hp]
theorem zuK {G N : E -> F}
    (hG : Qc Real ∞ G) (hN : Qc Real ∞ N) :
    Qc Real ∞ (fqF G N) := by
  have hd : Qc Real ∞ (fun x => fderiv Real G x x) :=
    (hG.fderiv_right (by simp)).clm_apply contDiff_id
  exact hG.add (((((contDiff_id (𝕜 := Real) (E := E)).norm_sq (𝕜 := Real)).sub
    contDiff_const).div_const 2).smul (hN.sub hd))
theorem qnG {G N : E -> F}
    (hG : Qc Real ∞ G) (hN : Qc Real ∞ N)
    {p : E} (hp : ‖p‖ = 1) (v : E) :
    fderiv Real (fqF G N) p v =
      fderiv Real G p (v - inner Real p v • p) + inner Real p v • N p := by
  have hd : Qu Real (fun x => N x - fderiv Real G x x) p :=
    (hN.sub ((hG.fderiv_right (by simp)).clm_apply contDiff_id)).differentiable
      (by simp) p
  have hs : HasFDerivAt (fun x : E => (‖x‖ ^ 2 - 1) / 2) (innerSL Real p) p := by
    convert ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1).const_smul
      (2⁻¹ : Real) using 1
    all_goals first | rfl | (ext x; simp [div_eq_mul_inv, mul_comm])
  have h := ((hG.differentiable (by simp) p).hasFDerivAt.add (hs.smul hd.hasFDerivAt)).fderiv
  rw [show fderiv Real (fqF G N) p = _ from h]
  simp only [add_apply,
    hp, one_pow, sub_self, zero_div, zero_smul, zero_add,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    map_sub, map_smul, smul_sub]
  abel
end Poincare.Manifold.kG
end
end
section
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace Manifold.IsImmersionAt
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [Qb E] [Qd 𝕜 E]
  {E' : Type*} [Qb E'] [Qd 𝕜 E']
  {H' : Type*} [Qa H'] {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [Qa M] [ChartedSpace E M]
  {N : Type*} [Qa N] [ChartedSpace H' N]
  {n : ℕ∞ω} {f : M → N} {x : M}
theorem drR
    (h : IsImmersionAt 𝓘(𝕜, E) J n f x) (hn : n ≠ 0) :
    Injective (mfderiv 𝓘(𝕜, E) J f x) := by
  let p : E' →L[𝕜] E :=
    (ContinuousLinearMap.fst 𝕜 E h.complement).comp h.equiv.symm.toContinuousLinearMap
  let g : N → M := h.domChart.symm ∘ p ∘ (h.codChart.extend J)
  have hleft : g ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with y hy
    have hy' : y ∈ (h.domChart.extend 𝓘(𝕜, E)).source := by simpa using hy
    have aae : (h.codChart.extend J) (f y) = h.equiv (h.domChart y, 0) := by
      have hw := h.writtenInCharts ((h.domChart.extend 𝓘(𝕜, E)).map_source hy')
      simp only [Function.comp_apply, (h.domChart.extend 𝓘(𝕜, E)).left_inv hy'] at hw
      simpa only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
        Function.comp_apply, id_eq] using hw
    change h.domChart.symm (p ((h.codChart.extend J) (f y))) = y
    rw [aae]
    simpa [p] using h.domChart.left_inv hy
  have hpx : p ((h.codChart.extend J) (f x)) = h.domChart x := by
    have hx' : x ∈ (h.domChart.extend 𝓘(𝕜, E)).source := by
      simpa using h.mem_domChart_source
    have hw := h.writtenInCharts
      ((h.domChart.extend 𝓘(𝕜, E)).map_source hx')
    have aae : (h.codChart.extend J) (f x) = h.equiv (h.domChart x, 0) := by
      simp only [Function.comp_apply,
        (h.domChart.extend 𝓘(𝕜, E)).left_inv hx'] at hw
      simpa only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
        Function.comp_apply, id_eq] using hw
    rw [aae]
    simp [p]
  have hg : ContMDiffAt J 𝓘(𝕜, E) n g (f x) := by
    have hd := contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
      (h.domChart.map_source h.mem_domChart_source)
    rw [← hpx] at hd
    exact hd.comp (f x) (p.contMDiff.contMDiffAt.comp (f x)
      (h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas h.mem_codChart_source))
  have hderiv := hleft.mfderiv_eq (I := 𝓘(𝕜, E)) (I' := 𝓘(𝕜, E))
  rw [mfderiv_comp _ (hg.mdifferentiableAt hn) (h.contMDiffAt.mdifferentiableAt hn),
    mfderiv_id] at hderiv
  intro u v huv
  have heq := congrArg (mfderiv J 𝓘(𝕜, E) g (f x)) huv
  simp only [← ContinuousLinearMap.comp_apply, hderiv] at heq
  exact heq
end Manifold.IsImmersionAt
namespace Poincare.Manifold.kG
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
theorem ccE {f : S2 → E3}
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) (p : S2) :
    Injective (mfderiv (𝓡 2) (𝓡 3) f p) :=
  (hf.isImmersion.isImmersionAt p).drR (by simp)
theorem moY {f : S2 → E3}
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {G : E3 → E3} (hG : Qc ℝ ∞ G)
    (arT : ∀ p : S2, G p = f p) (p : S2) :
    InjOn (fderiv ℝ G p) {v : E3 | inner ℝ (p : E3) v = 0} := by
  let : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  let L : TangentSpace (𝓡 2) p →L[ℝ] E3 :=
    mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 → E3) p
  have hrange : L.range = (ℝ ∙ (p : E3))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have hchain : mfderiv (𝓡 2) (𝓡 3) f p = (fderiv ℝ G p).comp L := by
    have heq : f = G ∘ (Subtype.val : S2 → E3) := funext fun y => (arT y).symm
    rw [heq, mfderiv_comp _ (hG.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_coe_sphere (n := 2) p).mdifferentiableAt
        (show (∞ : ℕ∞ω) ≠ 0 by simp)),
      mfderiv_eq_fderiv]
    rfl
  intro u hu v hv huv
  have hu' : u ∈ L.range := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu
  have hv' : v ∈ L.range := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hv
  obtain ⟨u', rfl⟩ := hu'
  obtain ⟨v', rfl⟩ := hv'
  apply congrArg L
  apply ccE hf p
  rw [hchain]
  exact huv
end Poincare.Manifold.kG
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace
namespace Poincare.Manifold.kG.Hemisphere
variable {E : Type*} [Qb E] [Ql Real E]
  {v : E}
abbrev Plane (v : E) := (Real ∙ v)ᗮ
theorem qnu (hv : ‖v‖ = 1) (x : Plane v) :
    ⟪v, (x : E) + v⟫ = 1 := by
  have hx := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  simp [inner_add_right, hx, hv]
theorem fqE (hv : ‖v‖ = 1) (x : Plane v) : (x : E) + v ≠ 0 := by
  intro h
  have := qnu hv x
  rw [h, inner_zero_right] at this
  exact zero_ne_one this
def toSphere (hv : ‖v‖ = 1) (x : Plane v) : sphere (0 : E) 1 :=
  ⟨‖(x : E) + v‖⁻¹ • ((x : E) + v), by
    rw [mem_sphere_zero_iff_norm, norm_smul]
    simp [norm_ne_zero_iff.mpr (fqE hv x)]⟩
def fromSphere (v : E) (p : sphere (0 : E) 1) : Plane v :=
  (⟪v, (p : E)⟫)⁻¹ • (Plane v).orthogonalProjectionOnto (p : E)
theorem gNC (hv : ‖v‖ = 1) (x : Plane v) :
    ⟪v, (toSphere hv x : E)⟫ = ‖(x : E) + v‖⁻¹ := by
  simp only [toSphere, inner_smul_right, qnu hv, mul_one]
theorem toSphere_mem_hemisphere (hv : ‖v‖ = 1) (x : Plane v) :
    0 < ⟪v, (toSphere hv x : E)⟫ := by
  rw [gNC]
  exact inv_pos.mpr (norm_pos_iff.mpr (fqE hv x))
theorem qnv (hv : ‖v‖ = 1) (x : Plane v) :
    fromSphere v (toSphere hv x) = x := by
  rw [fromSphere, gNC, inv_inv]
  simp only [toSphere, map_smul, map_add,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
    add_zero, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (fqE hv x)), one_smul]
theorem toSphere_fromSphere (hv : ‖v‖ = 1) (p : sphere (0 : E) 1)
    (hp : 0 < ⟪v, (p : E)⟫) : toSphere hv (fromSphere v p) = p := by
  have hsplit : (p : E) = ⟪v, (p : E)⟫ • v +
      ((Plane v).orthogonalProjectionOnto (p : E) : E) := by
    nth_rw 1 [← ((Real ∙ v).starProjection_add_starProjection_orthogonal (p : E))]
    rw [Submodule.starProjection_unit_singleton Real hv (p : E)]
    rfl
  have heq : ((fromSphere v p : Plane v) : E) + v =
      (⟪v, (p : E)⟫)⁻¹ • (p : E) := by
    nth_rw 2 [hsplit]
    simp only [fromSphere, Submodule.coe_smul, smul_add, smul_smul,
      inv_mul_cancel₀ hp.ne', one_smul]
    exact add_comm _ _
  apply Subtype.ext
  change ‖((fromSphere v p : Plane v) : E) + v‖⁻¹ •
    (((fromSphere v p : Plane v) : E) + v) = (p : E)
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
    norm_eq_of_mem_sphere p, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hp.ne', one_smul]
theorem moV (hv : ‖v‖ = 1) :
    Qc Real ∞ (fun x : Plane v => (toSphere hv x : E)) := by
  have h : Qc Real ∞ (fun x : Plane v => (x : E) + v) :=
    (Plane v).subtypeL.contDiff.add contDiff_const
  exact ((h.norm Real (fqE hv)).inv
    (fun x => norm_ne_zero_iff.mpr (fqE hv x))).smul h
theorem zuB (v : E) :
    Qh (fromSphere v) {p | 0 < ⟪v, (p : E)⟫} := by
  unfold fromSphere
  apply ContinuousOn.fun_smul
  · exact ((innerSL Real v).continuous.comp continuous_subtype_val).continuousOn.inv₀
      (fun _ hp => ne_of_gt hp)
  · exact ((Plane v).orthogonalProjectionOnto.continuous.comp
      continuous_subtype_val).continuousOn
def chart (hv : ‖v‖ = 1) : Qe (Plane v) (sphere (0 : E) 1) where
  toFun := toSphere hv
  invFun := fromSphere v
  source := univ
  target := {p | 0 < ⟪v, (p : E)⟫}
  map_source' x _ := toSphere_mem_hemisphere hv x
  map_target' _ _ := mem_univ _
  left_inv' x _ := qnv hv x
  right_inv' p hp := toSphere_fromSphere hv p hp
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const
    ((innerSL Real v).continuous.comp continuous_subtype_val)
  continuousOn_toFun :=
    (continuous_induced_rng.mpr (moV hv).continuous).continuousOn
  continuousOn_invFun := zuB v
@[simp] theorem bxG (hv : ‖v‖ = 1) : (chart hv).source = univ := rfl
@[simp] theorem cC9 (hv : ‖v‖ = 1) :
    (chart hv).target = {p : sphere (0 : E) 1 | 0 < ⟪v, (p : E)⟫} := rfl
@[simp] theorem f2F (hv : ‖v‖ = 1) (x : Plane v) :
    (chart hv x : E) = ‖(x : E) + v‖⁻¹ • ((x : E) + v) := rfl
@[simp] theorem afuj (hv : ‖v‖ = 1) (p : sphere (0 : E) 1) :
    (chart hv).symm p = (⟪v, (p : E)⟫)⁻¹ •
      (Plane v).orthogonalProjectionOnto (p : E) := rfl
@[simp] theorem cvM (hv : ‖v‖ = 1) :
    (chart hv 0 : E) = v := by
  simp [chart, toSphere, hv]
theorem j49 (hv : ‖v‖ = 1)
    (A : E ≃L[Real] E) (B : Plane v ≃L[Real] Plane v)
    (hAv : A v = v) (hAB : ∀ x : Plane v, A (x : E) = (B x : E)) (x : Plane v) :
    ‖A (chart hv x : E)‖⁻¹ • A (chart hv x : E) = (chart hv (B x) : E) := by
  have he : A (chart hv x : E) =
      ‖(x : E) + v‖⁻¹ • ((B x : E) + v) := by
    rw [f2F, map_smul, map_add, hAv, hAB]
  have hn : 0 < ‖(x : E) + v‖ := norm_pos_iff.mpr (fqE hv x)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
  change (‖(x : E) + v‖⁻¹ * ‖(B x : E) + v‖)⁻¹ •
    (‖(x : E) + v‖⁻¹ • ((B x : E) + v)) =
    ‖(B x : E) + v‖⁻¹ • ((B x : E) + v)
  rw [mul_inv_rev, inv_inv, smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
section FiniteDimensional
variable [FiniteDimensional Real E]
def ezq (v : E) (B : Plane v ≃L[Real] Plane v) : E ≃L[Real] E :=
  let e := ((Real ∙ v).prodEquivOfIsCompl (Plane v)
    (Real ∙ v).isCompl_orthogonal).toContinuousLinearEquiv
  e.symm.trans (((ContinuousLinearEquiv.refl Real (Real ∙ v)).prodCongr B).trans e)
@[simp] theorem j5a (B : Plane v ≃L[Real] Plane v) :
    ezq v B v = v := by
  let w : Real ∙ v := ⟨v, Submodule.mem_span_singleton_self v⟩
  change ezq v B (w : E) = (w : E)
  simp [ezq]
@[simp] theorem j5b (B : Plane v ≃L[Real] Plane v) (x : Plane v) :
    ezq v B (x : E) = (B x : E) := by
  simp [ezq]
end FiniteDimensional
variable {n : Nat} [Fact (Module.finrank Real E = n + 1)]
theorem j5c (hv : ‖v‖ = 1) :
    Qm 𝓘(Real, Plane v) (𝓡 n) ∞ (chart hv) :=
  (moV hv).contMDiff.codRestrict_sphere _
theorem contMDiffOn_chart_symm (hv : ‖v‖ = 1) :
    Qn (𝓡 n) 𝓘(Real, Plane v) ∞ (chart hv).symm (chart hv).target := by
  have hi : Qm (𝓡 n) 𝓘(Real, Real) ∞
      (fun p : sphere (0 : E) 1 => ⟪v, (p : E)⟫) :=
    (innerSL Real v).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hp : Qm (𝓡 n) 𝓘(Real, Plane v) ∞
      (fun p : sphere (0 : E) 1 => (Plane v).orthogonalProjectionOnto (p : E)) :=
    (Plane v).orthogonalProjectionOnto.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact (hi.contMDiffOn.inv₀ (fun _ hx => ne_of_gt hx)).smul hp.contMDiffOn
end Poincare.Manifold.kG.Hemisphere
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.by3
variable {E : Type*} [Qb E] [Ql Real E]
def denominator (A : E ≃L[Real] E) (x : E) : Real :=
  1 + ‖A x‖ ^ 2 - ‖x‖ ^ 2
def map (A : E ≃L[Real] E) (x : E) : E :=
  (Real.sqrt (denominator A x))⁻¹ • A x
theorem moW (A : E ≃L[Real] E) :
    Qc Real ∞ (denominator A) :=
  (contDiff_const.add (A.contDiff.norm_sq (𝕜 := Real))).sub (contDiff_norm_sq Real)
theorem j5d (A : E ≃L[Real] E) :
    Qk Real ∞ (map A) {x | 0 < denominator A x} := by
  apply ContDiffOn.smul
  · apply ContDiffOn.inv
    · exact (moW A).contDiffOn.sqrt (fun _ hx => ne_of_gt hx)
    · exact fun _ hx => ne_of_gt (Real.sqrt_pos.mpr hx)
  · exact A.contDiff.contDiffOn
private theorem qnx (d : Real) (hd : 0 < d) (v : E) :
    ‖(Real.sqrt d)⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / d := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hd.le]
  ring
theorem qnz (A : E ≃L[Real] E) {x : E} (hx : 0 < denominator A x) :
    ‖map A x‖ ^ 2 = ‖A x‖ ^ 2 / denominator A x :=
  qnx _ hx _
theorem qnA (A : E ≃L[Real] E) {x : E}
    (hx : 0 < denominator A x) : denominator A.symm (map A x) = (denominator A x)⁻¹ := by
  have he : A.symm (map A x) = (Real.sqrt (denominator A x))⁻¹ • x := by
    simp only [map, map_smul, A.symm_apply_apply]
  rw [denominator, he, qnx _ hx, qnz A hx]
  have hd : denominator A x ≠ 0 := ne_of_gt hx
  field_simp
  simp [denominator]
theorem qnB (A : E ≃L[Real] E) {x : E}
    (hx : 0 < denominator A x) : 0 < denominator A.symm (map A x) := by
  rw [qnA A hx]
  exact inv_pos.mpr hx
theorem map_symm_map (A : E ≃L[Real] E) {x : E} (hx : 0 < denominator A x) :
    map A.symm (map A x) = x := by
  rw [map, qnA A hx, Real.sqrt_inv, inv_inv]
  simp only [map, map_smul, A.symm_apply_apply, smul_smul]
  rw [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hx)), one_smul]
theorem iGK (A : E ≃L[Real] E) :
    closedBall (0 : E) 1 ⊆ {x | 0 < denominator A x} := by
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  change 0 < 1 + ‖A x‖ ^ 2 - ‖x‖ ^ 2
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hAx : A x ≠ 0 := fun h => hx0 (A.injective (by simpa using h))
    have hpos : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAx)
    nlinarith [norm_nonneg x]
theorem qnC (A : E ≃L[Real] E) {x : E}
    (hx : 0 < denominator A x) :
    map A x ∈ closedBall (0 : E) 1 ↔ x ∈ closedBall (0 : E) 1 := by
  simp only [mem_closedBall, dist_zero_right]
  have hnorm := qnz A hx
  have hle : ‖map A x‖ ^ 2 ≤ 1 ↔ ‖x‖ ^ 2 ≤ 1 := by
    rw [hnorm, div_le_one hx]
    dsimp [denominator]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hs := hle.mp (by nlinarith [norm_nonneg (map A x)])
    nlinarith [norm_nonneg x]
  · intro h
    have hs := hle.mpr (by nlinarith [norm_nonneg x])
    nlinarith [norm_nonneg (map A x)]
def neighborhood (A : E ≃L[Real] E) : Qe E E where
  toFun := map A
  invFun := map A.symm
  source := {x | 0 < denominator A x}
  target := {x | 0 < denominator A.symm x}
  map_source' _ hx := qnB A hx
  map_target' _ hx := qnB A.symm hx
  left_inv' _ hx := map_symm_map A hx
  right_inv' _ hx := map_symm_map A.symm hx
  open_source := isOpen_lt continuous_const (moW A).continuous
  open_target := isOpen_lt continuous_const (moW A.symm).continuous
  continuousOn_toFun := (j5d A).continuousOn
  continuousOn_invFun := (j5d A.symm).continuousOn
theorem b2K (A : E ≃L[Real] E) :
    closedBall (0 : E) 1 ⊆ (neighborhood A).source :=
  iGK A
theorem closedBall_subset_target (A : E ≃L[Real] E) :
    closedBall (0 : E) 1 ⊆ (neighborhood A).target :=
  iGK A.symm
theorem iGL (A : E ≃L[Real] E) :
    Qn 𝓘(Real, E) 𝓘(Real, E) ∞ (neighborhood A) (neighborhood A).source :=
  (j5d A).contMDiffOn
theorem moX (A : E ≃L[Real] E) :
    Qn 𝓘(Real, E) 𝓘(Real, E) ∞ (neighborhood A).symm (neighborhood A).target :=
  (j5d A.symm).contMDiffOn
theorem image_closedBall (A : E ≃L[Real] E) :
    neighborhood A '' closedBall (0 : E) 1 = closedBall 0 1 := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact (qnC A (iGK A hx)).mpr hx
  · intro y hy
    refine ⟨map A.symm y, ?_, ?_⟩
    · exact (qnC A.symm (iGK A.symm hy)).mpr hy
    · exact map_symm_map A.symm (iGK A.symm hy)
theorem iGM (A : E ≃L[Real] E) {x : E} (hx : x ∈ sphere (0 : E) 1) :
    neighborhood A x = ‖A x‖⁻¹ • A x := by
  have hnorm : ‖x‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx
  change (Real.sqrt (1 + ‖A x‖ ^ 2 - ‖x‖ ^ 2))⁻¹ • A x = _
  rw [hnorm]
  simp
end Poincare.Manifold.kG.by3
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qi Real (Fin 2)
private abbrev S2 := sphere (0 : Qi Real (Fin 3)) 1
theorem zSw
    {h : S2 -> Real} (hh : Qm (𝓡 2) 𝓘(Real, Real) ∞ h)
    (e : Qe E2 S2)
    (he : Qn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {x : E2} (hx : x ∈ e.source) :
    mfderiv (𝓡 2) 𝓘(Real, Real) h (e x) = 0 ↔
      fderiv Real (h ∘ e) x = 0 := by
  let d : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 S2 ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hei }
  have c3R : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e x :=
    ⟨d, hx, fun _ _ => rfl⟩
  have zSx : Function.Surjective (mfderiv (𝓡 2) (𝓡 2) e x) :=
    (c3R.mfderivToContinuousLinearEquiv (by simp)).surjective
  have hchain := mfderiv_comp x ((hh (e x)).mdifferentiableAt (by simp))
    (c3R.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hchain
  constructor
  · intro hzero
    rw [hchain, hzero]
    rfl
  · intro hzero
    ext u
    obtain ⟨w, rfl⟩ := zSx u
    exact congrArg (fun L : E2 →L[Real] Real => L w) (hchain.symm.trans hzero)
theorem j6a
    {h : S2 -> Real} (hh : Qm (𝓡 2) 𝓘(Real, Real) ∞ h)
    (e : Qe E2 S2)
    (he : Qn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {x : E2} (hx : x ∈ e.source) {g : E2 -> Real}
    (hg : h ∘ e =ᶠ[𝓝 x] g) :
    mfderiv (𝓡 2) 𝓘(Real, Real) h (e x) = 0 ↔ fderiv Real g x = 0 := by
  rw [zSw hh e he hei hx,
    hg.fderiv_eq]
theorem gN3
    {h : S2 -> Real} (hh : Qm (𝓡 2) 𝓘(Real, Real) ∞ h)
    (e : Qe E2 S2)
    (he : Qn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    {x : E2} (hx : x ∈ e.source) {g : E2 -> Real}
    (hg : EqOn (h ∘ e) g e.source) :
    mfderiv (𝓡 2) 𝓘(Real, Real) h (e x) = 0 ↔ fderiv Real g x = 0 :=
  j6a hh e he hei hx
    (eventuallyEq_of_mem (e.open_source.mem_nhds hx) hg)
end Poincare.Manifold.kG
end
end
section
noncomputable section
open scoped ContDiff
namespace Poincare.Manifold.kG
variable {E F : Type*} [Qb E] [Qd Real E]
  [Qb F] [Ql Real F]
theorem zIl
    {g : E -> F} (hg : Qc Real ∞ g) (w : F) (a u v : E) :
    fderiv Real (fderiv Real (fun x => inner Real w (g x))) a v u =
      inner Real w (fderiv Real (fderiv Real g) a v u) := by
  have fO : fderiv Real (fun x => inner Real w (g x)) =
      fun x => (innerSL Real w).comp (fderiv Real g x) := by
    funext x
    exact ((innerSL Real w).hasFDerivAt.comp x
      (hg.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [fO, fderiv_clm_comp (differentiableAt_const _)
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) a)]
  simp
theorem zIm
    {g n : E -> F} (hg : Qc Real ∞ g) (hn : Qc Real ∞ n)
    (horth : ∀ x u, inner Real (n x) (fderiv Real g x u) = 0)
    (a u v : E) :
    inner Real (n a) (fderiv Real (fderiv Real g) a v u) +
      inner Real (fderiv Real n a v) (fderiv Real g a u) = 0 := by
  have hdg : Jc Real (fderiv Real g) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have heq : (fun x => inner Real (n x) (fderiv Real g x u)) = fun _ => 0 :=
    funext fun x => horth x u
  have h := fderiv_inner_apply Real (hn.differentiable (by simp) a)
    ((hdg a).clm_apply (differentiableAt_const u)) v
  rw [heq] at h
  rw [fderiv_clm_apply (hdg a) (differentiableAt_const _)] at h
  simpa using h.symm
theorem zIn
    {n : E -> F} (hn : Qc Real ∞ n) (hunit : ∀ x, ‖n x‖ = 1) (a v : E) :
    inner Real (fderiv Real n a v) (n a) = 0 := by
  have heq : (fun x => inner Real (n x) (n x)) = fun _ => 1 := by
    funext x
    simp [hunit x]
  have h := fderiv_inner_apply Real (hn.differentiable (by simp) a)
    (hn.differentiable (by simp) a) v
  rw [heq] at h
  simp only [fderiv_const_apply, zero_apply] at h
  rw [real_inner_comm (n a)] at h
  rw [real_inner_comm]
  linarith
theorem zIh
    {g n : E -> F} (hg : Qc Real ∞ g) (hn : Qc Real ∞ n)
    (hunit : ∀ x, ‖n x‖ = 1)
    (horth : ∀ x u, inner Real (n x) (fderiv Real g x u) = 0)
    (a : E)
    (hspan : ∀ w, (∀ u, inner Real w (fderiv Real g a u) = 0) ->
      ∃ c : Real, w = c • n a)
    (hinj : Function.Injective (fderiv Real n a)) :
    Function.Injective (fderiv Real (fderiv Real (fun x => inner Real (n a) (g x))) a) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have aom : ∀ u, inner Real (n a) (fderiv Real (fderiv Real g) a v u) = 0 := by
    intro u
    rw [← zIl hg]
    exact congrArg (fun L : E →L[Real] Real => L u) hv
  have hnormal : ∀ u, inner Real (fderiv Real n a v) (fderiv Real g a u) = 0 := by
    intro u
    have h := zIm hg hn horth a u v
    rw [aom u, zero_add] at h
    exact h
  obtain ⟨c, hc⟩ := hspan (fderiv Real n a v) hnormal
  have lpv := zIn hn hunit a v
  have hc0 : c = 0 := by
    simpa [hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hunit a] using lpv
  apply hinj
  simp [hc, hc0]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped ContDiff Topology
namespace Poincare.Manifold.kG
def cDp (u : Real) : Real := Real.smoothTransition (4 * u - 1)
def b2N (u : Real) : Real :=
  (1 - cDp u) + cDp u * u
def bnh (u : Real) : Real := u / b2N u
theorem qub {u : Real} (hu : u ≤ 1 / 4) : cDp u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem zJa {u : Real} (hu : 1 / 2 ≤ u) : cDp u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem ee6 (u : Real) : 0 < b2N u := by
  by_cases hu : u ≤ 1 / 4
  · simp [b2N, qub hu]
  have hw0 : 0 ≤ cDp u := Real.smoothTransition.nonneg _
  have hw1 : cDp u ≤ 1 := Real.smoothTransition.le_one _
  have hmul := mul_nonneg hw0 (show 0 ≤ u - 1 / 4 by linarith)
  dsimp only [b2N]
  nlinarith
theorem mtE : Qc Real ∞ cDp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
theorem quc : Monotone cDp :=
  fun x y hxy => Real.smoothTransition.monotone (by linarith)
theorem zJb : Qc Real ∞ b2N :=
  (contDiff_const.sub mtE).add (mtE.mul contDiff_id)
theorem j7e : Qc Real ∞ bnh :=
  contDiff_id.div zJb (fun u => (ee6 u).ne')
theorem gOw {u : Real} (hu : u ≤ 1 / 4) :
    bnh u = u := by
  simp [bnh, b2N, qub hu]
theorem cK4 {u : Real} (hu : 1 / 2 ≤ u) :
    bnh u = 1 := by
  have hu0 : u ≠ 0 := by linarith
  simp [bnh, b2N, zJa hu, hu0]
theorem qud (u : Real) :
    deriv bnh u =
      (1 - cDp u + u * (1 - u) * deriv cDp u) /
        b2N u ^ 2 := by
  have hw := (mtE.differentiable (by simp) u).hasDerivAt
  have hD : Qo b2N
      (-deriv cDp u + (deriv cDp u * u + cDp u)) u := by
    convert! ((hasDerivAt_const u (1 : Real)).sub hw).add (hw.mul (hasDerivAt_id u)) using 1
    simp
  have hd := (hasDerivAt_id u).div hD (ee6 u).ne'
  change Qo bnh _ u at hd
  rw [hd.deriv]
  simp only [id_eq]
  unfold b2N
  congr 1
  ring
theorem que {u : Real} (hu : u < 1 / 2) :
    0 < deriv bnh u := by
  by_cases hu0 : u < 0
  · have heq : bnh =ᶠ[𝓝 u] id := by
      filter_upwards [gt_mem_nhds (show u < 1 / 4 by linarith)] with x hx
      exact gOw hx.le
    rw [heq.deriv_eq, deriv_id]
    exact zero_lt_one
  have hwd : 0 ≤ deriv cDp u := quc.deriv_nonneg
  have hw1 : cDp u < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by linarith)
  have hprod := mul_nonneg (mul_nonneg (le_of_not_gt hu0)
    (show 0 ≤ 1 - u by linarith)) hwd
  rw [qud]
  exact div_pos (by linarith) (sq_pos_of_pos (ee6 u))
theorem j7f :
    StrictMonoOn bnh (Icc (0 : Real) (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    j7e.continuous.continuousOn
  intro u hu
  rw [interior_Icc] at hu
  exact que hu.2
theorem mtF {z : Real} (hz : 0 ≤ z) (hz1 : z < 1) :
    ∃! u : Real, u ∈ Ico (0 : Real) (1 / 2) ∧ bnh u = z := by
  have h0 : bnh 0 = 0 := gOw (by norm_num)
  have h1 : bnh (1 / 2) = 1 := cK4 le_rfl
  have bIw : z ∈ bnh '' Icc (0 : Real) (1 / 2) := by
    apply intermediate_value_Icc (by norm_num : (0 : Real) ≤ 1 / 2)
      j7e.continuous.continuousOn
    simpa only [h0, h1] using (show z ∈ Icc (0 : Real) 1 from ⟨hz, hz1.le⟩)
  obtain ⟨u, hu, huz⟩ := bIw
  have hu1 : u < 1 / 2 := by
    apply lt_of_le_of_ne hu.2
    intro heq
    rw [heq, h1] at huz
    linarith
  refine ⟨u, ⟨⟨hu.1, hu1⟩, huz⟩, ?_⟩
  rintro w ⟨hw, hwz⟩
  exact j7f.injOn
    ⟨hw.1, hw.2.le⟩ hu (hwz.trans huz.symm)
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG
def bpl (z t : Real) : Real :=
  z + Real.smoothTransition (4 * t ^ 2 / (t ^ 2 + z) - 2) * (t ^ 2 - z)
theorem zRV {z t : Real} (h : t ^ 2 + z ≠ 0) :
    Qp Real ∞ (fun u : Real × Real => bpl u.1 u.2) (z, t) := by
  unfold bpl
  have ht2 : Qp Real ∞ (fun u : Real × Real => u.2 ^ 2) (z, t) :=
    contDiffAt_snd.pow 2
  have hz : Qp Real ∞ (fun u : Real × Real => u.1) (z, t) := contDiffAt_fst
  have harg : Qp Real ∞
      (fun u : Real × Real => 4 * u.2 ^ 2 / (u.2 ^ 2 + u.1) - 2) (z, t) :=
    ((contDiffAt_const.mul ht2).div (ht2.add hz) h).sub contDiffAt_const
  exact contDiffAt_fst.add
    (((Real.smoothTransition.contDiff : Qc Real ∞ _).contDiffAt.comp (z, t) harg).mul
      ((contDiffAt_snd.pow 2).sub contDiffAt_fst))
theorem mwh {z t : Real} (h : t ^ 2 + z ≠ 0) :
    Qo (bpl z)
      (deriv Real.smoothTransition (4 * t ^ 2 / (t ^ 2 + z) - 2) *
        (8 * t * z / (t ^ 2 + z) ^ 2) * (t ^ 2 - z) +
        Real.smoothTransition (4 * t ^ 2 / (t ^ 2 + z) - 2) * (2 * t)) t := by
  unfold bpl
  have harg : Qo (fun u : Real => 4 * u ^ 2 / (u ^ 2 + z) - 2)
      (8 * t * z / (t ^ 2 + z) ^ 2) t := by
    apply (((((hasDerivAt_id t).pow 2).const_mul 4).div
      (((hasDerivAt_id t).pow 2).add_const z) h).sub_const 2).congr_deriv
    simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat]
    ring
  have aNA : Qo Real.smoothTransition
      (deriv Real.smoothTransition (4 * t ^ 2 / (t ^ 2 + z) - 2))
      (4 * t ^ 2 / (t ^ 2 + z) - 2) :=
    ((Real.smoothTransition.contDiff : Qc Real ∞ _).differentiable
      (by simp)).differentiableAt.hasDerivAt
  simpa only [Nat.cast_ofNat, pow_one, mul_one, Pi.pow_apply, id_eq,
    Nat.reduceSub, Function.comp_apply, Pi.mul_apply] using
    ((aNA.comp t harg).mul (((hasDerivAt_id t).pow 2).sub_const z)).const_add z
theorem qyH {z t : Real}
    (hz : 0 ≤ z) (hz1 : z < 1) (ht : 1 ≤ t) :
    0 < deriv (bpl z) t := by
  have ht0 : 0 < t := by linarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hden : 0 < t ^ 2 + z := by positivity
  rw [(mwh hden.ne').deriv]
  have harg : 0 < 4 * t ^ 2 / (t ^ 2 + z) - 2 := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hden).mpr
    nlinarith
  have hw := Real.smoothTransition.pos_of_pos harg
  have hd := Real.smoothTransition.monotone.deriv_nonneg
    (x := 4 * t ^ 2 / (t ^ 2 + z) - 2)
  have hnonneg : 0 ≤ deriv Real.smoothTransition (4 * t ^ 2 / (t ^ 2 + z) - 2) *
      (8 * t * z / (t ^ 2 + z) ^ 2) * (t ^ 2 - z) := by
    apply mul_nonneg
    · exact mul_nonneg hd (by positivity)
    · linarith
  exact add_pos_of_nonneg_of_pos hnonneg (mul_pos hw (by positivity))
theorem zRW {z : Real} (hz : 0 ≤ z) (hz1 : z < 1) :
    StrictMonoOn (bpl z) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro t ht
    exact (mwh (show t ^ 2 + z ≠ 0 by
      have : 0 < t := by have := ht; change 1 ≤ t at this; linarith
      positivity)).continuousAt.continuousWithinAt
  · intro t ht
    exact qyH hz hz1 (interior_subset ht)
theorem qyI {z t : Real}
    (hz1 : z < 1) (ht : 0 ≤ t) (heq : bpl z t = 1) : 1 ≤ t := by
  by_contra h
  have ht1 : t < 1 := lt_of_not_ge h
  have ht2 : t ^ 2 < 1 := by nlinarith
  have hw0 := Real.smoothTransition.nonneg (4 * t ^ 2 / (t ^ 2 + z) - 2)
  have hw1 := Real.smoothTransition.le_one (4 * t ^ 2 / (t ^ 2 + z) - 2)
  have hstrict : (1 - Real.smoothTransition (4 * t ^ 2 / (t ^ 2 + z) - 2)) *
      (1 - z) + Real.smoothTransition (4 * t ^ 2 / (t ^ 2 + z) - 2) * (1 - t ^ 2) > 0 := by
    by_cases hw : Real.smoothTransition (4 * t ^ 2 / (t ^ 2 + z) - 2) = 0
    · rw [hw]; nlinarith
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hw1) (by linarith))
        (mul_pos (lt_of_le_of_ne hw0 (Ne.symm hw)) (by linarith))
  unfold bpl at heq
  nlinarith
theorem mwi {z : Real} (hz : 0 ≤ z) (hz1 : z < 1) :
    ∃! t : Real, 0 ≤ t ∧ bpl z t = 1 := by
  have hcont : Qh (bpl z) (Icc 1 2) := by
    intro t ht
    exact (mwh (show t ^ 2 + z ≠ 0 by
      have : 0 < t := by linarith [ht.1]
      positivity)).continuousAt.continuousWithinAt
  have hleft : bpl z 1 ≤ 1 := by
    have hw := Real.smoothTransition.le_one (4 * 1 ^ 2 / (1 ^ 2 + z) - 2)
    have h := mul_le_mul_of_nonneg_right hw (show 0 ≤ 1 - z by linarith)
    simpa only [bpl, one_pow] using (show z +
      Real.smoothTransition (4 * 1 ^ 2 / (1 ^ 2 + z) - 2) * (1 - z) ≤ 1 by linarith)
  have hright : bpl z 2 = 4 := by
    have hw : Real.smoothTransition (4 * 2 ^ 2 / (2 ^ 2 + z) - 2) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have hd : 0 < (2 : Real) ^ 2 + z := by positivity
      have : 3 ≤ (4 : Real) * 2 ^ 2 / (2 ^ 2 + z) :=
        (le_div_iff₀ hd).mpr (by nlinarith)
      linarith
    unfold bpl
    rw [hw]
    ring
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (by norm_num : (1 : Real) ≤ 2)
    hcont (show (1 : Real) ∈ Icc (bpl z 1) (bpl z 2) by
      rw [hright]; exact ⟨hleft, by norm_num⟩)
  refine ⟨t, ⟨by linarith [ht.1], hteq⟩, ?_⟩
  intro u hu
  exact (zRW hz hz1).injOn
    (qyI hz1 hu.1 hu.2) ht.1 (hu.2.trans hteq.symm)
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace Poincare.Manifold.kG
theorem mu6
    {a b w : Real} (hw : 0 < w) (hsep : a + w < b - w) :
    ∃ θ : Real → Real, Qc Real ∞ θ ∧
      (∀ t, θ t ∈ Icc a b) ∧
      (∀ t, t ≤ a + w / 4 → θ t = a) ∧
      (∀ t, b - w / 4 ≤ t → θ t = b) ∧
      ∀ t ∈ Icc a b,
        (t ∈ Icc a (a + w) ∧ θ t ∈ Icc a (a + w)) ∨
        (t ∈ Icc (b - w) b ∧ θ t ∈ Icc (b - w) b) ∨ θ t = t := by
  let L : Real → Real := fun t =>
    Real.smoothTransition ((t - (a + w / 4)) / (w / 4))
  let U : Real → Real := fun t =>
    Real.smoothTransition (((b - w / 4) - t) / (w / 4))
  let θ : Real → Real := fun t => b + U t * (a + L t * (t - a) - b)
  have hw4 : 0 < w / 4 := by positivity
  have hL : Qc Real ∞ L := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hU : Qc Real ∞ U := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have hθ : Qc Real ∞ θ := contDiff_const.add
    (hU.mul ((contDiff_const.add (hL.mul (contDiff_id.sub contDiff_const))).sub contDiff_const))
  have hL0 (t : Real) (ht : t ≤ a + w / 4) : L t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hw4.le)
  have hL1 (t : Real) (ht : a + w / 2 ≤ t) : L t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw4).mpr (by linarith))
  have hU0 (t : Real) (ht : b - w / 4 ≤ t) : U t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hw4.le)
  have hU1 (t : Real) (ht : t ≤ b - w / 2) : U t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw4).mpr (by linarith))
  have hleft (t : Real) (ht : t ≤ a + w / 4) : θ t = a := by
    simp only [θ, hL0 t ht, hU1 t (by linarith), zero_mul, add_zero, one_mul]
    ring
  have hright (t : Real) (ht : b - w / 4 ≤ t) : θ t = b := by
    simp only [θ, hU0 t ht, zero_mul, add_zero]
  have jG (t : Real) (ht0 : a ≤ t) (ht1 : t ≤ a + w / 2) :
      θ t ∈ Icc a (a + w) := by
    have zRg : 0 ≤ L t := Real.smoothTransition.nonneg _
    have g7k : L t ≤ 1 := Real.smoothTransition.le_one _
    dsimp only [θ]
    rw [hU1 t (by linarith), one_mul]
    constructor <;> nlinarith [mul_nonneg zRg (sub_nonneg.mpr ht0),
      mul_le_mul_of_nonneg_right g7k (sub_nonneg.mpr ht0)]
  have j4 (t : Real) (ht0 : b - w / 2 ≤ t) (ht1 : t ≤ b) :
      θ t ∈ Icc (b - w) b := by
    have zRh : 0 ≤ U t := Real.smoothTransition.nonneg _
    have hUle : U t ≤ 1 := Real.smoothTransition.le_one _
    dsimp only [θ]
    rw [hL1 t (by linarith), one_mul]
    constructor <;> nlinarith [mul_nonneg zRh (sub_nonneg.mpr ht1),
      mul_le_mul_of_nonneg_right hUle (sub_nonneg.mpr ht1)]
  have agG (t : Real) (ht0 : a + w / 2 ≤ t) (ht1 : t ≤ b - w / 2) : θ t = t := by
    simp only [θ, hL1 t ht0, hU1 t ht1, one_mul]
    ring
  have aiE (t : Real) (ht : t ∈ Icc a b) :
      (t ∈ Icc a (a + w) ∧ θ t ∈ Icc a (a + w)) ∨
      (t ∈ Icc (b - w) b ∧ θ t ∈ Icc (b - w) b) ∨ θ t = t := by
    by_cases hl : t ≤ a + w / 2
    · exact Or.inl ⟨⟨ht.1, by linarith⟩, jG t ht.1 hl⟩
    by_cases hu : b - w / 2 ≤ t
    · exact Or.inr (Or.inl ⟨⟨by linarith, ht.2⟩, j4 t hu ht.2⟩)
    exact Or.inr (Or.inr (agG t (by linarith) (by linarith)))
  refine ⟨θ, hθ, ?_, hleft, hright, aiE⟩
  intro t
  by_cases hl : t ≤ a
  · rw [hleft t (by linarith)]
    exact ⟨le_rfl, by linarith⟩
  by_cases hu : b ≤ t
  · rw [hright t (by linarith)]
    exact ⟨by linarith, le_rfl⟩
  have ht : t ∈ Icc a b := ⟨by linarith, by linarith⟩
  rcases aiE t ht with ⟨_, hθt⟩ | ⟨_, hθt⟩ | hθt
  · exact ⟨hθt.1, by linarith [hθt.2]⟩
  · exact ⟨by linarith [hθt.1], hθt.2⟩
  · rwa [hθt]
end Poincare.Manifold.kG
end
end
section
open Set Metric
namespace Poincare.Manifold.kG.Saddle.af4.Closing
theorem qyg
    {E F : Type*} [Qb E] [Qd Real E]
    [Qb F] [Qd Real F]
    {f : E → F} {c : F} {r : Real} (hr : 1 < r)
    (hconst : EqOn f (fun _ => c) (closedBall (0 : E) r \ ball 0 1))
    {q : E} (hq : q ∈ sphere (0 : E) 1) (hf : Qu Real f q) :
    fderiv Real f q = 0 := by
  let δ : Real := (r - 1) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let b : E := (1 + δ) • q
  have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  have hbn : ‖b‖ = 1 + δ := by
    simp only [b, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + δ),
      hqn, mul_one]
  have hqb : dist q b = δ := by
    rw [dist_eq_norm, show q - b = (-δ) • q by
      dsimp [b]
      module]
    simp [norm_smul, Real.norm_eq_abs, hqn, abs_of_pos hδ]
  have hqB : q ∈ closedBall b δ := mem_closedBall.mpr hqb.le
  have hB : closedBall b δ ⊆ closedBall (0 : E) r \ ball 0 1 := by
    intro x hx
    have hxb : ‖x - b‖ ≤ δ := by simpa only [mem_closedBall, dist_eq_norm] using hx
    have j4 := norm_le_norm_sub_add x b
    have jG := norm_le_norm_sub_add b x
    rw [norm_sub_rev b x] at jG
    rw [hbn] at j4 jG
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · dsimp [δ] at hxb j4 jG
      linarith
    · rw [mem_ball_zero_iff]
      linarith
  have hunique : UniqueDiffWithinAt Real (closedBall b δ) q :=
    uniqueDiffWithinAt_convex (convex_closedBall b δ)
      (by rw [interior_closedBall b hδ.ne']; exact ⟨b, mem_ball_self hδ⟩)
      (subset_closure hqB)
  exact hunique.eq hf.hasFDerivAt.hasFDerivWithinAt
    ((hasFDerivWithinAt_const c q (closedBall b δ)).congr'
      (fun x hx => hconst (hB hx)) hqB)
theorem zQA
    {E F : Type*} [Qb E] [Qd Real E]
    [Qb F] [Qd Real F]
    {f g : E → F} {r : Real} (hr : 1 < r)
    (heq : EqOn f g (closedBall (0 : E) r \ ball 0 1))
    {q : E} (hq : q ∈ sphere (0 : E) 1)
    (hf : Qu Real f q) (hg : Qu Real g q) :
    fderiv Real f q = fderiv Real g q := by
  have hzero : fderiv Real (fun x => f x - g x) q = 0 :=
    qyg hr
      (fun x hx => sub_eq_zero.mpr (heq hx)) hq (hf.sub hg)
  change fderiv Real (f - g) q = 0 at hzero
  rw [fderiv_sub hf hg] at hzero
  exact sub_eq_zero.mp hzero
end Poincare.Manifold.kG.Saddle.af4.Closing
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E3 := Qi Real (Fin 3)
def shear : Ja (𝓡 3) (𝓡 3) E3 E3 ∞ where
  toFun p := p - (p 0) ^ 2 • EuclideanSpace.single 2 1
  invFun p := p + (p 0) ^ 2 • EuclideanSpace.single 2 1
  left_inv p := by
    ext i
    simp
  right_inv p := by
    ext i
    simp
  contMDiff_toFun := (contDiff_id.sub
    (((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff.pow 2).smul
      contDiff_const)).contMDiff
  contMDiff_invFun := (contDiff_id.add
    (((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).contDiff.pow 2).smul
      contDiff_const)).contMDiff
theorem f3L (p : E3) :
    shear p = p - (p 0) ^ 2 • EuclideanSpace.single 2 1 := rfl
theorem f3M (p : E3) :
    shear.symm p = p + (p 0) ^ 2 • EuclideanSpace.single 2 1 := rfl
@[simp] theorem zJV (p : E3) : shear p 0 = p 0 := by
  rw [f3L]
  simp
@[simp] theorem zJW (p : E3) : shear p 1 = p 1 := by
  rw [f3L]
  simp
@[simp] theorem mtO (p : E3) : shear p 2 = p 2 - (p 0) ^ 2 := by
  rw [f3L]
  simp
@[simp] theorem zJX (p : E3) : shear.symm p 0 = p 0 := by
  rw [f3M]
  simp
@[simp] theorem zJY (p : E3) : shear.symm p 1 = p 1 := by
  rw [f3M]
  simp
@[simp] theorem zJZ (p : E3) : shear.symm p 2 = p 2 + (p 0) ^ 2 := by
  rw [f3M]
  simp
def polynomial (p : E3) : Real := (p 0) ^ 2 + (p 1) ^ 2 + (p 2 + (p 0) ^ 2) ^ 2
theorem gOz (p : E3) : ‖shear.symm p‖ ^ 2 = polynomial p := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, polynomial,
    Real.norm_eq_abs, sq_abs]
private theorem gOA (p : E3) (K : Set E3) :
    p ∈ shear '' K ↔ shear.symm p ∈ K := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [Diffeomorph.symm_apply_apply] using hq
  · intro hp
    exact ⟨shear.symm p, hp, shear.apply_symm_apply p⟩
theorem mrG :
    shear '' closedBall (0 : E3) 1 = {p | polynomial p ≤ 1} := by
  ext p
  rw [gOA, mem_closedBall_zero_iff]
  change ‖shear.symm p‖ ≤ 1 ↔ polynomial p ≤ 1
  rw [← gOz]
  constructor <;> intro h <;> nlinarith [norm_nonneg (shear.symm p)]
theorem mrH :
    shear '' ball (0 : E3) 1 = {p | polynomial p < 1} := by
  ext p
  rw [gOA, mem_ball_zero_iff]
  change ‖shear.symm p‖ < 1 ↔ polynomial p < 1
  rw [← gOz]
  constructor <;> intro h <;> nlinarith [norm_nonneg (shear.symm p)]
theorem f27 :
    shear '' sphere (0 : E3) 1 = {p | polynomial p = 1} := by
  ext p
  rw [gOA, mem_sphere_zero_iff_norm]
  change ‖shear.symm p‖ = 1 ↔ polynomial p = 1
  rw [← gOz]
  constructor <;> intro h <;> nlinarith [norm_nonneg (shear.symm p)]
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
open Set
open scoped ContDiff
namespace Poincare.Manifold.kG
def dWL (K t : Real) : Real :=
  t + K * Real.smoothTransition (4 * t - 1)
theorem qz1 (K : Real) : Qc Real ∞ (dWL K) :=
  contDiff_id.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))
theorem zVN (K : Real) {t : Real} (ht : t ≤ 1 / 4) :
    dWL K t = t := by
  simp [dWL, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 1 ≤ 0)]
theorem zVO (K : Real) {t : Real} (ht : 1 / 2 ≤ t) :
    dWL K t = t + K := by
  simp [dWL, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 1)]
theorem zVP {K : Real} (hK : 0 ≤ K) (t : Real) :
    0 < deriv (dWL K) t := by
  let w : Real → Real := fun u => Real.smoothTransition (4 * u - 1)
  have hw : Qc Real ∞ w := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hwm : Monotone w := fun x y hxy => Real.smoothTransition.monotone (by linarith)
  have hd := (hasDerivAt_id t).add
    ((hw.differentiable (by simp) t).hasDerivAt.const_mul K)
  change Qo (dWL K) (1 + K * deriv w t) t at hd
  rw [hd.deriv]
  linarith [mul_nonneg hK (hwm.deriv_nonneg (x := t))]
def eAE (c s K h : Real) : Real :=
  c + s * dWL K ((h - c) / s)
theorem qz2 (c s K : Real) :
    Qc Real ∞ (eAE c s K) :=
  contDiff_const.add (contDiff_const.mul ((qz1 K).comp
    ((contDiff_id.sub contDiff_const).div_const s)))
theorem zVQ (c s K t : Real) (hs : s ≠ 0) :
    eAE c s K (c + s * t) = c + s * dWL K t := by
  simp only [eAE, add_sub_cancel_left, mul_div_cancel_left₀ t hs]
theorem qz3 (c s K : Real) (hs : s ≠ 0) {h : Real}
    (hh : (h - c) / s ≤ 1 / 4) : eAE c s K h = h := by
  rw [eAE, zVN K hh]
  field_simp
  ring
theorem zVR (c : Real) {s K : Real} (hs : s ≠ 0)
    (hK : 0 ≤ K) (h : Real) : 0 < deriv (eAE c s K) h := by
  have hin : Qo (fun u : Real => (u - c) / s) (1 / s) h := by
    convert! ((hasDerivAt_id h).sub_const c).div_const s using 1
  have hcomp := ((qz1 K).differentiable (by simp) _).hasDerivAt.comp h hin
  have hd := (hcomp.const_mul s).const_add c
  change Qo (eAE c s K)
    (s * (deriv (dWL K) ((h - c) / s) * (1 / s))) h at hd
  rw [hd.deriv]
  have heq : s * (deriv (dWL K) ((h - c) / s) * (1 / s)) =
      deriv (dWL K) ((h - c) / s) := by field_simp
  rw [heq]
  exact zVP hK _
theorem zVS (a b c : Real) {s : Real} (hs : s ≠ 0) :
    ∃ K : Real, 0 ≤ K ∧ ∀ t : Real, 1 / 2 ≤ t →
      eAE c s K (c + s * t) ∉ Icc a b := by
  let K := (|a| + |b| + |c| + 1) / |s|
  have hK : 0 ≤ K := div_nonneg (by positivity) (abs_nonneg s)
  have hKs : |s| * K = |a| + |b| + |c| + 1 := by
    dsimp [K]
    field_simp
  refine ⟨K, hK, ?_⟩
  intro t ht
  rw [zVQ c s K t hs, zVO K ht]
  intro sW
  rcases lt_or_gt_of_ne hs with bLj | agR
  · rw [abs_of_neg bLj] at hKs
    have hst : s * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg bLj.le (by linarith)
    nlinarith [le_abs_self c, neg_abs_le a, sW.1, abs_nonneg b]
  · rw [abs_of_pos agR] at hKs
    have hst : 0 ≤ s * t := mul_nonneg agR.le (by linarith)
    nlinarith [neg_abs_le c, le_abs_self b, sW.2, abs_nonneg a]
end Poincare.Manifold.kG
end
end
section
open Set
namespace Poincare.Manifold.kG.Reverse
theorem zUZ
    {E : Type*} [Qa E]
    (B : Set (E × Real)) (Q : Set E) {a b q k : Real}
    (hab : a ≤ b) (haq : a ≤ q) (hk : 0 < k)
    (hbelow : ∀ p ∈ B, a ≤ p.2)
    (coo : ∀ x z, z ∈ Icc a b → ((x, z) ∈ B ↔ x ∈ Q))
    (F : E × Real → E × Real) (hF : Qg F)
    (fO : ∀ p, (F p).1 = p.1)
    (hmono : ∀ x, Monotone (fun z : Real => (F (x, z)).2))
    (acR : ∀ x ∈ Q, F (x, a) = (x, a))
    (htop : ∀ p ∈ B, b ≤ p.2 → F p = (p.1, q + k * (p.2 - a))) :
    F '' B = (fun p : E × Real => (p.1, q + k * (p.2 - a))) '' B ∪
      (Q ×ˢ Icc a q) := by
  have j4 (x : E) (hx : x ∈ Q) : F (x, b) = (x, q + k * (b - a)) :=
    htop (x, b) ((coo x b ⟨hab, le_rfl⟩).mpr hx) le_rfl
  have aAb (x : E) (hx : x ∈ Q) (z : Real)
      (hz : z ∈ Icc a (q + k * (b - a))) : (x, z) ∈ F '' B := by
    have hc : Continuous (fun t : Real => (F (x, t)).2) := by fun_prop
    have ht : z ∈ Icc (F (x, a)).2 (F (x, b)).2 := by
      simpa only [acR x hx, j4 x hx] using hz
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab hc.continuousOn ht
    exact ⟨(x, t), (coo x t ht).mpr hx, Prod.ext (fO (x, t)) he⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨x, z⟩, hp, rfl⟩
    by_cases hz : b ≤ z
    · exact Or.inl ⟨(x, z), hp, (htop (x, z) hp hz).symm⟩
    have hza : a ≤ z := hbelow (x, z) hp
    have hzb : z ≤ b := (lt_of_not_ge hz).le
    have hx : x ∈ Q := (coo x z ⟨hza, hzb⟩).mp hp
    have hl : a ≤ (F (x, z)).2 := by
      simpa only [acR x hx] using hmono x hza
    have hu : (F (x, z)).2 ≤ q + k * (b - a) := by
      simpa only [j4 x hx] using hmono x hzb
    by_cases hy : (F (x, z)).2 ≤ q
    · exact Or.inr ⟨(fO (x, z)).symm ▸ hx, hl, hy⟩
    · refine Or.inl ⟨(x, a + ((F (x, z)).2 - q) / k), ?_, ?_⟩
      · apply (coo x _ ⟨?_, ?_⟩).mpr hx
        · linarith [div_nonneg (show 0 ≤ (F (x, z)).2 - q by linarith) hk.le]
        · have hh : ((F (x, z)).2 - q) / k ≤ b - a :=
            (div_le_iff₀ hk).mpr (by nlinarith [hu])
          linarith
      · refine Prod.ext ?_ ?_
        · exact (fO (x, z)).symm
        change q + k * (a + ((F (x, z)).2 - q) / k - a) = (F (x, z)).2
        field_simp
        ring
  · rintro p (⟨⟨x, z⟩, hp, rfl⟩ | hp)
    · by_cases hz : b ≤ z
      · exact ⟨(x, z), hp, htop (x, z) hp hz⟩
      · have hza : a ≤ z := hbelow (x, z) hp
        have hzb : z ≤ b := (lt_of_not_ge hz).le
        exact aAb x ((coo x z ⟨hza, hzb⟩).mp hp) (q + k * (z - a))
          ⟨by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hza)], by nlinarith⟩
    · exact aAb p.1 hp.1 p.2
        ⟨hp.2.1, by nlinarith [hp.2.2, mul_nonneg hk.le (sub_nonneg.mpr hab)]⟩
end Poincare.Manifold.kG.Reverse
end
section
open Set Function
open scoped ContDiff Manifold
namespace Poincare.Manifold.kG.Plane
theorem mpw
    {V : Type*} [Qb V] [Qd ℝ V]
    {W : Type*} [Qb W] [Qd ℝ W]
    (T : Qe V W)
    (hT : Qk ℝ ∞ T T.source) (hInv : Qk ℝ ∞ T.symm T.target)
    (D : V ≃ₘ[ℝ] V) {K : Set V} (hK : Qf K) (hKs : K ⊆ T.source)
    (hfix : ∀ x, x ∉ K → D x = x) :
    ∃ A : W ≃ₘ[ℝ] W,
      (∀ x ∈ T.target, A x = T (D (T.symm x))) ∧
      (∀ x ∈ T.target, A.symm x = T (D.symm (T.symm x))) ∧
      (∀ x, x ∉ T '' K → A x = x) ∧
      (∀ x, x ∉ T '' K → A.symm x = x) ∧
      Qj (fun x => A x - x) ∧
      Qj (fun x => A.symm x - x) := by
  classical
  have cUl (x : V) (hx : x ∉ K) : D.symm x = x := by
    have h := congrArg D.symm (hfix x hx)
    simpa only [D.symm_apply_apply] using h.symm
  have hsource (f : V ≃ₘ[ℝ] V) (hf : ∀ x, x ∉ K → f x = x) :
      MapsTo f T.source T.source := by
    intro x hx
    by_contra hn
    have hnK : f x ∉ K := fun h => hn (hKs h)
    have heq : f x = x := f.injective (hf (f x) hnK)
    exact hn (heq.symm ▸ hx)
  have bkJ := hsource D hfix
  have caK := hsource D.symm cUl
  let C : (V → V) → W → W := fun f x =>
    if x ∈ T.target then T (f (T.symm x)) else x
  have de8 (f : V → V) (x : W) (hx : x ∈ T.target) :
      C f x = T (f (T.symm x)) := by simp only [C, if_pos hx]
  have bM2 (f : V → V) (hf : ∀ x, x ∉ K → f x = x)
      (x : W) (hx : x ∉ T '' K) : C f x = x := by
    by_cases ht : x ∈ T.target
    · have hnK : T.symm x ∉ K := fun h => hx ⟨T.symm x, h, T.right_inv ht⟩
      rw [de8 f x ht, hf _ hnK, T.right_inv ht]
    · simp only [C, if_neg ht]
  have c0k (f g : V → V) (hf : MapsTo f T.source T.source)
      (hgf : LeftInverse g f) : LeftInverse (C g) (C f) := by
    intro x
    by_cases hx : x ∈ T.target
    · have hsf : f (T.symm x) ∈ T.source := hf (T.map_target hx)
      have htarget : C f x ∈ T.target := by
        rw [de8 f x hx]
        exact T.map_source hsf
      calc
        C g (C f x) = T (g (T.symm (C f x))) := de8 g _ htarget
        _ = T (g (T.symm (T (f (T.symm x))))) := by rw [de8 f x hx]
        _ = x := by rw [T.left_inv hsf, hgf, T.right_inv hx]
    · simp only [C, if_neg hx]
  have himage : Qf (T '' K) :=
    hK.image_of_continuousOn (T.continuousOn.mono hKs)
  have bPr (f : V → V) (hf : Qc ℝ ∞ f)
      (bq6 : MapsTo f T.source T.source) (byU : ∀ x, x ∉ K → f x = x) :
      Qc ℝ ∞ (C f) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ T.target
    · have hi := hInv.contDiffAt (T.open_target.mem_nhds hx)
      have ho := hT.contDiffAt
        (T.open_source.mem_nhds (bq6 (T.map_target hx)))
      apply (ho.comp x (hf.contDiffAt.comp x hi)).congr_of_eventuallyEq
      filter_upwards [T.open_target.mem_nhds hx] with y hy
      exact de8 f y hy
    · have hn : x ∉ T '' K := by
        rintro ⟨y, hy, rfl⟩
        exact hx (T.map_source (hKs hy))
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [himage.isClosed.isOpen_compl.mem_nhds hn] with y hy
      exact bM2 f byU y hy
  let A : W ≃ₘ[ℝ] W :=
    { toEquiv :=
        { toFun := C D
          invFun := C D.symm
          left_inv := c0k D D.symm bkJ D.symm_apply_apply
          right_inv := c0k D.symm D caK D.apply_symm_apply }
      contMDiff_toFun := (bPr D D.contDiff bkJ hfix).contMDiff
      contMDiff_invFun := (bPr D.symm D.symm.contDiff caK cUl).contMDiff }
  refine ⟨A, de8 D, de8 D.symm, bM2 D hfix, bM2 D.symm cUl, ?_, ?_⟩
  · exact HasCompactSupport.intro himage (fun x hx => sub_eq_zero.mpr (bM2 D hfix x hx))
  · exact HasCompactSupport.intro himage
      (fun x hx => sub_eq_zero.mpr (bM2 D.symm cUl x hx))
end Poincare.Manifold.kG.Plane
namespace Poincare.Manifold.kG
theorem zEr
    {V : Type*} [Qb V] [Qd ℝ V]
    {W : Type*} [Qb W] [Qd ℝ W]
    (c : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, W) V W ∞)
    (D : V ≃ₘ[ℝ] V) {K : Set V} (hK : Qf K) (hKs : K ⊆ c.source)
    (hfix : ∀ x, x ∉ K → D x = x) :
    ∃ G : W ≃ₘ[ℝ] W,
      Qf (c '' K) ∧
      (∀ y, y ∉ c '' K → G y = y) ∧
      (∀ y, y ∉ c '' K → G.symm y = y) ∧
      (∀ x ∈ c.source, G (c x) = c (D x)) ∧
      (∀ x ∈ c.source, G.symm (c x) = c (D.symm x)) := by
  obtain ⟨G, hG, hGi, c3T, zEs, _, _⟩ :=
    Plane.mpw c.toOpenPartialHomeomorph
      c.contMDiffOn.contDiffOn c.symm.contMDiffOn.contDiffOn D hK hKs hfix
  refine ⟨G, hK.image_of_continuousOn
    (c.toOpenPartialHomeomorph.continuousOn.mono hKs), c3T, zEs, ?_, ?_⟩
  · intro x hx
    have h := hG (c x) (c.map_source hx)
    change G (c x) = c (D (c.symm (c x))) at h
    have hi : c.symm (c x) = x := c.left_inv hx
    simpa only [hi] using h
  · intro x hx
    have h := hGi (c x) (c.map_source hx)
    change G.symm (c x) = c (D.symm (c.symm (c x))) at h
    have hi : c.symm (c x) = x := c.left_inv hx
    simpa only [hi] using h
end Poincare.Manifold.kG
end
section
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
def cKZ (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 - t) * x + t * f x
@[simp] theorem zEl (f : ℝ → ℝ) (x : ℝ) :
    cKZ f 0 x = x := by
  simp [cKZ]
@[simp] theorem zEm (f : ℝ → ℝ) (x : ℝ) :
    cKZ f 1 x = f x := by
  simp [cKZ]
theorem j6O {f : ℝ → ℝ} {x : ℝ} (hx : f x = x) (t : ℝ) :
    cKZ f t x = x := by
  rw [cKZ, hx]
  ring
theorem zEn {f : ℝ → ℝ} {n : ℕ∞ω}
    (hf : Qc ℝ n f) (t : ℝ) : Qc ℝ n (cKZ f t) := by
  exact ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hf))
theorem mr8 {f : ℝ → ℝ} {x d : ℝ}
    (hf : Qo f d x) (t : ℝ) :
    Qo (cKZ f t) ((1 - t) + t * d) x := by
  convert! ((hasDerivAt_id x).const_mul (1 - t)).add (hf.const_mul t) using 1
  simp
theorem iId {d t : ℝ} (hd : 0 < d)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) + t * d := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hd)
theorem zEo {f : ℝ → ℝ}
    (hf : Jc ℝ f) (hpos : ∀ x, 0 < deriv f x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono (cKZ f t) := by
  apply strictMono_of_hasDerivAt_pos
    (fun x => mr8 (hf x).hasDerivAt t)
  exact fun x => iId (hpos x) ht
theorem f3u {f : ℝ → ℝ}
    (hf : Qg f) (a b : ℝ)
    (hfix : ∀ x, x ≤ a ∨ b ≤ x → f x = x) : Surjective f := by
  intro y
  have hlo : f (min a y) = min a y := hfix _ (Or.inl (min_le_left _ _))
  have hhi : f (max b y) = max b y := hfix _ (Or.inr (le_max_left _ _))
  have hy : y ∈ Icc (f (min a y)) (f (max b y)) := by
    rw [hlo, hhi]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc
    ((min_le_right a y).trans (le_max_right b y)) hf.continuousOn hy
  exact ⟨x, hx⟩
theorem qsa {f : ℝ → ℝ} (hf : Qg f)
    (a b : ℝ) (hfix : ∀ x, x ≤ a ∨ b ≤ x → f x = x) (t : ℝ) :
    Surjective (cKZ f t) := by
  apply f3u
    ((continuous_const.mul continuous_id).add (continuous_const.mul hf)) a b
  exact fun x hx => j6O (hfix x hx) t
noncomputable def zEp {f : ℝ → ℝ}
    (hf : Qc ℝ ∞ f) (hpos : ∀ x, 0 < deriv f x)
    (a b : ℝ) (hfix : ∀ x, x ≤ a ∨ b ≤ x → f x = x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ℝ ≃ₘ[ℝ] ℝ := by
  let e : ℝ ≃ₜ ℝ :=
    (StrictMono.orderIsoOfSurjective (cKZ f t)
      (zEo (hf.differentiable (by simp)) hpos ht)
      (qsa hf.continuous a b hfix t)).toHomeomorph
  have he : Qc ℝ ∞ (e : ℝ → ℝ) := zEn hf t
  refine
    { toEquiv := e.toEquiv
      contMDiff_toFun := he.contMDiff
      contMDiff_invFun := ?_ }
  apply ContDiff.contMDiff
  exact e.contDiff_symm_deriv
    (fun x => (iId (hpos x) ht).ne')
    (fun x => mr8
      ((hf.differentiable (by simp)) x).hasDerivAt t) he
@[simp] theorem afuX {f : ℝ → ℝ}
    (hf : Qc ℝ ∞ f) (hpos : ∀ x, 0 < deriv f x)
    (a b : ℝ) (hfix : ∀ x, x ≤ a ∨ b ≤ x → f x = x)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    zEp hf hpos a b hfix t ht x =
      cKZ f t x := rfl
end Poincare.Manifold.kG.Plane
end
section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
section Normed
variable {E : Type*} [Qb E] [Qd ℝ E]
noncomputable def aNj (q0 : sphere (0 : E) 1) (x : E) :
    sphere (0 : E) 1 := by
  classical
  exact if hx : x = 0 then q0 else
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
@[simp] theorem afuW (q0 : sphere (0 : E) 1) :
    aNj q0 0 = q0 := by
  simp [aNj]
theorem eeY (q0 : sphere (0 : E) 1)
    {x : E} (hx : x ≠ 0) :
    (aNj q0 x : E) = ‖x‖⁻¹ • x := by
  simp [aNj, hx]
@[simp] theorem cDd (q0 q : sphere (0 : E) 1) :
    aNj q0 (q : E) = q := by
  apply Subtype.ext
  rw [eeY q0 (ne_zero_of_mem_unit_sphere q)]
  simp [norm_eq_of_mem_sphere q]
noncomputable def a14 {G : Type*} (q0 : sphere (0 : E) 1)
    (c : ℝ → sphere (0 : E) 1 → G) (p : ℝ × E) : G :=
  c p.1 (aNj q0 p.2)
@[simp] theorem qoL {G : Type*}
    (q0 : sphere (0 : E) 1) (c : ℝ → sphere (0 : E) 1 → G)
    (z : ℝ) (q : sphere (0 : E) 1) :
    a14 q0 c (z, (q : E)) = c z q := by
  simp [a14]
end Normed
section InnerProduct
variable {E : Type*} [Qb E] [Ql ℝ E]
variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] {m : ℕ∞ω}
theorem eeD (q0 : sphere (0 : E) 1) :
    Qn 𝓘(ℝ, E) (𝓡 n) m (aNj q0) ({0} : Set E)ᶜ := by
  let U : TopologicalSpace.Opens E := ⟨({0} : Set E)ᶜ, isClosed_singleton.isOpen_compl⟩
  have hR : Qm 𝓘(ℝ, E) 𝓘(ℝ, E) m (fun x : U => ‖(x : E)‖⁻¹ • (x : E)) := by
    intro x
    have hx : (x : E) ≠ 0 := x.2
    exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
      contDiffAt_id).contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
  have hunit : ∀ x : U, ‖(x : E)‖⁻¹ • (x : E) ∈ sphere (0 : E) 1 := by
    intro x
    rw [← eeY q0 (show (x : E) ≠ 0 from x.2)]
    exact (aNj q0 (x : E)).2
  have hS : Qm 𝓘(ℝ, E) (𝓡 n) m (fun x : U => aNj q0 (x : E)) := by
    have heq : (fun x : U => aNj q0 (x : E)) =
        (fun x : U => (⟨‖(x : E)‖⁻¹ • (x : E), hunit x⟩ : sphere (0 : E) 1)) := by
      funext x
      apply Subtype.ext
      exact eeY q0 (show (x : E) ≠ 0 from x.2)
    rw [heq]
    exact hR.codRestrict_sphere (n := n) hunit
  intro x hx
  exact ((contMDiffAt_subtype_iff (U := U) (f := aNj q0)
    (x := ⟨x, hx⟩)).mp (hS ⟨x, hx⟩)).contMDiffWithinAt
theorem fqO {F : Type*}
    [Qb F] [Qd ℝ F]
    (q0 : sphere (0 : E) 1) (c : ℝ → sphere (0 : E) 1 → F)
    (hc : Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, F) m
      (fun p : ℝ × sphere (0 : E) 1 => c p.1 p.2)) :
    Qk ℝ m (a14 q0 c) (univ ×ˢ ({0} : Set E)ᶜ) := by
  have r8 : Qn 𝓘(ℝ, ℝ × E) (𝓡 n) m
      (fun p : ℝ × E => aNj q0 p.2) (univ ×ˢ ({0} : Set E)ᶜ) :=
    (eeD (n := n) q0).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hx => hx.2)
  exact (hc.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk r8)).contDiffOn
end InnerProduct
end Poincare.Manifold.kG.Plane
end
section
open Set Function NormedSpace
open scoped ContDiff
namespace Poincare.Manifold.kG.Plane
section Normed
variable {E : Type*} [Qb E] [Qd ℝ E]
noncomputable def cDm (f : (ℝ × E) × ℝ → ℝ) (p : ℝ × E) : ℝ × E :=
  (p.1, (1 + f ((p.1, normalize p.2), ‖p.2‖ - 1)) • normalize p.2)
@[simp] theorem zEq (f : (ℝ × E) × ℝ → ℝ) (z : ℝ) :
    cDm f (z, 0) = (z, 0) := by
  simp [cDm]
theorem mr9 (f : (ℝ × E) × ℝ → ℝ) (p : ℝ × E)
    (hf : f ((p.1, normalize p.2), ‖p.2‖ - 1) = ‖p.2‖ - 1) :
    cDm f p = p := by
  simp only [cDm, hf, show 1 + (‖p.2‖ - 1) = ‖p.2‖ by ring,
    norm_smul_normalize, Prod.mk.eta]
theorem msa (f : (ℝ × E) × ℝ → ℝ) (z : ℝ)
    (q : E) (hq : ‖q‖ = 1) {r : ℝ} (hr : -1 < r) :
    cDm f (z, (1 + r) • q) = (z, (1 + f ((z, q), r)) • q) := by
  have hpos : 0 < 1 + r := by linarith
  simp [cDm, normalize_smul_of_pos hpos, normalize_eq_self_of_norm_eq_one hq,
    norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hq]
theorem qsb (f g : (ℝ × E) × ℝ → ℝ)
    (hleft : ∀ z : ℝ, ∀ q : E, ‖q‖ = 1 → ∀ r : ℝ, -1 < r →
      g ((z, q), f ((z, q), r)) = r)
    (hpos : ∀ z : ℝ, ∀ q : E, ‖q‖ = 1 → ∀ r : ℝ, -1 < r →
      -1 < f ((z, q), r)) :
    LeftInverse (cDm g) (cDm f) := by
  rintro ⟨z, x⟩
  by_cases hx : x = 0
  · subst x
    simp only [zEq]
  · let q := normalize x
    let r := ‖x‖ - 1
    have hq : ‖q‖ = 1 := norm_normalize hx
    have hr : -1 < r := by dsimp only [r]; linarith [norm_pos_iff.mpr hx]
    have hrep : (1 + r) • q = x := by
      dsimp only [r, q]
      rw [show 1 + (‖x‖ - 1) = ‖x‖ by ring, norm_smul_normalize]
    rw [← hrep, msa f z q hq hr,
      msa g z q hq (hpos z q hq r hr), hleft z q hq r hr]
end Normed
theorem qsc
    {E : Type*} [Qb E] [Ql ℝ E]
    (f : (ℝ × E) × ℝ → ℝ) (hf : Qc ℝ ∞ f) {w : ℝ} (hw : w < 1)
    (hfix : ∀ p : (ℝ × E) × ℝ, w ≤ |p.2| → f p = p.2) :
    Qc ℝ ∞ (cDm f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 = 0
  · apply contDiffAt_id.congr_of_eventuallyEq
    have iJ : ∀ᶠ y : ℝ × E in nhds p, ‖y.2‖ < 1 - w :=
      continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
        (by simpa only [hp, norm_zero] using sub_pos.mpr hw)
    filter_upwards [iJ] with y hy
    apply mr9 f y
    apply hfix
    change w ≤ |‖y.2‖ - 1|
    linarith [neg_le_abs (‖y.2‖ - 1)]
  · have hn : Qp ℝ ∞ (fun y : ℝ × E => ‖y.2‖) p :=
      (contDiffAt_norm ℝ hp).comp p contDiffAt_snd
    have hq : Qp ℝ ∞ (fun y : ℝ × E => normalize y.2) p :=
      (hn.inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_snd
    exact contDiffAt_fst.prodMk
      ((contDiffAt_const.add (hf.contDiffAt.comp p
        ((contDiffAt_fst.prodMk hq).prodMk (hn.sub contDiffAt_const)))).smul hq)
end Poincare.Manifold.kG.Plane
end
section
open Set Function
open scoped ContDiff Manifold
namespace Poincare.Manifold.kG.Plane
theorem j5x
    {E : Type*} [Qb E] [Qd ℝ E]
    (D : (ℝ × E) ≃ₘ[ℝ] (ℝ × E)) (htime : ∀ p, (D p).1 = p.1)
    (hcompact : Qj (fun p => D p - p)) :
    ∃ F : ℝ → (E ≃ₘ[ℝ] E),
      (∀ z x, F z x = (D (z, x)).2) ∧
      (∀ z x, (F z).symm x = (D.symm (z, x)).2) ∧
      Qc ℝ ∞ (fun p : ℝ × E => F p.1 p.2) ∧
      Qc ℝ ∞ (fun p : ℝ × E => (F p.1).symm p.2) ∧
      (∃ K : Set E, Qf K ∧
        ∀ z x, x ∉ K → F z x = x ∧ (F z).symm x = x) ∧
      ∀ z, Qj (fun x => F z x - x) ∧
        Qj (fun x => (F z).symm x - x) := by
  let f : ℝ → E → E := fun z x => (D (z, x)).2
  let g : ℝ → E → E := fun z x => (D.symm (z, x)).2
  have mpx (p : ℝ × E) : (D.symm p).1 = p.1 := by
    simpa only [D.apply_symm_apply] using (htime (D.symm p)).symm
  have hD (z : ℝ) (x : E) : D (z, x) = (z, f z x) :=
    Prod.ext (htime (z, x)) rfl
  have hG (z : ℝ) (x : E) : D.symm (z, x) = (z, g z x) :=
    Prod.ext (mpx (z, x)) rfl
  have hleft (z : ℝ) : LeftInverse (g z) (f z) := by
    intro x
    have h := congrArg Prod.snd (D.symm_apply_apply (z, x))
    rw [hD] at h
    exact h
  have hright (z : ℝ) : LeftInverse (f z) (g z) := by
    intro x
    have h := congrArg Prod.snd (D.apply_symm_apply (z, x))
    rw [hG] at h
    exact h
  let F : ℝ → (E ≃ₘ[ℝ] E) := fun z =>
    { toEquiv :=
        { toFun := f z
          invFun := g z
          left_inv := hleft z
          right_inv := hright z }
      contMDiff_toFun := (D.contDiff.comp (contDiff_const.prodMk contDiff_id)).snd.contMDiff
      contMDiff_invFun :=
        (D.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).snd.contMDiff }
  obtain ⟨C, hC, bWl⟩ := exists_compact_iff_hasCompactSupport.mpr hcompact
  let K : Set E := Prod.snd '' C
  have hK : Qf K := hC.image continuous_snd
  have nT (z : ℝ) (x : E) (hx : x ∉ K) : F z x = x ∧ (F z).symm x = x := by
    have hp : (z, x) ∉ C := fun h => hx ⟨(z, x), h, rfl⟩
    have hDx : D (z, x) = (z, x) := sub_eq_zero.mp (bWl (z, x) hp)
    have hf : F z x = x := congrArg Prod.snd hDx
    refine ⟨hf, ?_⟩
    have h := congrArg (F z).symm hf
    simpa only [(F z).symm_apply_apply] using h.symm
  refine ⟨F, (fun _ _ => rfl), (fun _ _ => rfl), D.contDiff.snd,
    D.symm.contDiff.snd, ⟨K, hK, nT⟩, ?_⟩
  intro z
  exact ⟨HasCompactSupport.intro hK (fun x hx => sub_eq_zero.mpr (nT z x hx).1),
    HasCompactSupport.intro hK (fun x hx => sub_eq_zero.mpr (nT z x hx).2)⟩
end Poincare.Manifold.kG.Plane
end
section
open Set Function
namespace Poincare.Manifold.kG.Plane
theorem qnN {Z E : Type*}
    [Qa Z] [MetricSpace E] {K : Set Z} (hK : Qf K)
    {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (_hrT : r < T / 2)
    (f : Z → ℝ → E)
    (hf : Qh (fun p : Z × ℝ => f p.1 p.2) (K ×ˢ Icc 0 T))
    (hper : ∀ z ∈ K, Periodic (f z) T)
    (hinj : ∀ z ∈ K, InjOn (f z) (Ico 0 T)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : Z → ℝ → E,
      (∀ z ∈ K, Periodic (g z) T) →
      (∀ z ∈ K, ∀ t ∈ Icc 0 T, dist (g z t) (f z t) < ε) →
      (∀ z ∈ K, ∀ s t : ℝ, |s - t| < r → g z s = g z t → s = t) →
      ∀ z ∈ K, InjOn (g z) (Ico 0 T) := by
  let C : Set (Z × (ℝ × ℝ)) :=
    (K ×ˢ (Icc 0 T ×ˢ Icc 0 T)) ∩
      {p | r ≤ |p.2.1 - p.2.2| ∧ |p.2.1 - p.2.2| ≤ T - r}
  have hC : Qf C :=
    (hK.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      ((isClosed_le continuous_const (continuous_snd.fst.sub continuous_snd.snd).abs).inter
        (isClosed_le (continuous_snd.fst.sub continuous_snd.snd).abs continuous_const))
  have hf₁ : Qh (fun p : Z × (ℝ × ℝ) => f p.1 p.2.1) C :=
    hf.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ hp => ⟨hp.1.1, hp.1.2.1⟩)
  have hf₂ : Qh (fun p : Z × (ℝ × ℝ) => f p.1 p.2.2) C :=
    hf.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
      (fun _ hp => ⟨hp.1.1, hp.1.2.2⟩)
  have hd : Qh (fun p : Z × (ℝ × ℝ) => dist (f p.1 p.2.1) (f p.1 p.2.2)) C :=
    continuous_dist.continuousOn.comp (hf₁.prodMk hf₂) (mapsTo_univ _ _)
  have hpos : ∀ p ∈ C, 0 < dist (f p.1 p.2.1) (f p.1 p.2.2) := by
    rintro ⟨z, s, t⟩ ⟨⟨hz, hs, ht⟩, o8⟩
    change r ≤ |s - t| ∧ |s - t| ≤ T - r at o8
    apply dist_pos.mpr
    intro heq
    have aGz : f z T = f z 0 := by simpa only [zero_add] using hper z hz 0
    by_cases hsT : s = T
    · subst s
      rw [aGz] at heq
      by_cases htT : t = T
      · subst t
        simp only [sub_self, abs_zero] at o8
        linarith [o8.1]
      · have ht0 : t = 0 := (hinj z hz ⟨le_rfl, hT⟩
          ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩ heq).symm
        subst t
        simp only [sub_zero, abs_of_pos hT] at o8
        linarith [o8.2]
    · have hs' : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_ne hs.2 hsT⟩
      by_cases htT : t = T
      · subst t
        rw [aGz] at heq
        have hs0 : s = 0 := hinj z hz hs' ⟨le_rfl, hT⟩ heq
        subst s
        simp only [zero_sub, abs_neg, abs_of_pos hT] at o8
        linarith [o8.2]
      · have hst : s = t := hinj z hz hs' ⟨ht.1, lt_of_le_of_ne ht.2 htT⟩ heq
        subst t
        simp only [sub_self, abs_zero] at o8
        linarith [o8.1]
  obtain ⟨η, hη, g6H⟩ := hC.exists_forall_le' hd hpos
  refine ⟨η / 3, by linarith, ?_⟩
  intro g jpa lZ hlocal z hz s hs t ht heq
  by_cases iJ : |s - t| < r
  · exact hlocal z hz s t iJ heq
  · have acH : r ≤ |s - t| := le_of_not_gt iJ
    by_cases j4 : |s - t| ≤ T - r
    · have o8 := g6H (z, s, t)
        ⟨⟨hz, ⟨hs.1, hs.2.le⟩, ⟨ht.1, ht.2.le⟩⟩, acH, j4⟩
      have hleft : dist (f z s) (g z s) < η / 3 := by
        rw [dist_comm]
        exact lZ z hz s ⟨hs.1, hs.2.le⟩
      have hright : dist (g z s) (f z t) < η / 3 := by
        rw [heq]
        exact lZ z hz t ⟨ht.1, ht.2.le⟩
      linarith [dist_triangle (f z s) (g z s) (f z t)]
    · by_cases hst : s ≤ t
      · have mr5 : |(s + T) - t| < r := by
          rw [abs_of_nonneg (by linarith [hs.1, ht.2])]
          rw [abs_of_nonpos (sub_nonpos.mpr hst)] at j4
          linarith
        have heq' := hlocal z hz (s + T) t mr5 ((jpa z hz s).trans heq)
        linarith [hs.1, ht.2]
      · have mr5 : |(t + T) - s| < r := by
          rw [abs_of_nonneg (by linarith [ht.1, hs.2])]
          rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hst))] at j4
          linarith
        have heq' := hlocal z hz (t + T) s mr5 ((jpa z hz t).trans heq.symm)
        linarith [ht.1, hs.2]
end Poincare.Manifold.kG.Plane
end
section
open Set Topology
namespace Poincare.Manifold.kG.Plane
variable {X : Type*} [Qa X]
def ezu (C : Set X) : Prop :=
  ∀ q ∈ C, ∃ W A B : Set X, IsOpen W ∧ q ∈ W ∧ IsConnected A ∧ IsConnected B ∧
    A ∪ B = W \ C ∧ C ∩ W ⊆ closure A ∧ C ∩ W ⊆ closure B
theorem zwA [Qv X]
    {U : Set X} (hU : IsOpen U) (x : X) :
    closure (connectedComponentIn U x) ∩ U ⊆ connectedComponentIn U x := by
  rintro z ⟨hz, hzU⟩
  obtain ⟨p, hpz, hpx⟩ := mem_closure_iff.mp hz (connectedComponentIn U z)
    hU.connectedComponentIn (mem_connectedComponentIn hzU)
  have he : connectedComponentIn U z = connectedComponentIn U x :=
    (connectedComponentIn_eq hpz).trans (connectedComponentIn_eq hpx).symm
  rw [← he]
  exact mem_connectedComponentIn hzU
theorem jZo [Qv X]
    {U : Set X} (hU : IsOpen U) (x : X) :
    frontier (connectedComponentIn U x) ⊆ Uᶜ := by
  intro z hz hzU
  rw [hU.connectedComponentIn.frontier_eq] at hz
  exact hz.2 (zwA hU x ⟨hz.1, hzU⟩)
variable [Qw X] [Qv X] {C : Set X}
theorem ezu.iGX (hloc : ezu C)
    (hC : IsClosed C) (hconn : IsConnected C) {x : X} (hx : x ∉ C) :
    frontier (connectedComponentIn Cᶜ x) = C := by
  let K := connectedComponentIn Cᶜ x
  have hKopen : IsOpen K := hC.isOpen_compl.connectedComponentIn
  have hKsub : K ⊆ Cᶜ := connectedComponentIn_subset Cᶜ x
  have aBz : frontier K ⊆ C := by
    simpa only [compl_compl] using
      jZo hC.isOpen_compl x
  have j5y : K ≠ univ := by
    intro he
    obtain ⟨q, hq⟩ := hconn.nonempty
    have hqK : q ∈ K := by rw [he]; exact mem_univ q
    exact hKsub hqK hq
  have a90 : (frontier K).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨x, mem_connectedComponentIn hx⟩, j5y⟩
  have hlocal : ∀ q ∈ frontier K, ∃ W : Set X,
      IsOpen W ∧ q ∈ W ∧ C ∩ W ⊆ frontier K := by
    intro q hq
    obtain ⟨W, A, B, hW, hqW, hA, hB, hAB, hCA, hCB⟩ := hloc q (aBz hq)
    obtain ⟨z, hzW, hzK⟩ :=
      mem_closure_iff.mp (frontier_subset_closure hq) W hW hqW
    have f2N : A ∪ B ⊆ Cᶜ := by
      rw [hAB]
      exact fun _ hz => hz.2
    have b9n : ∀ {S : Set X}, IsPreconnected S → S ⊆ Cᶜ → z ∈ S → S ⊆ K := by
      intro S hS hSU hzS
      calc
        S ⊆ connectedComponentIn Cᶜ z := hS.subset_connectedComponentIn hzS hSU
        _ = K := (connectedComponentIn_eq hzK).symm
    have fLB : z ∈ A ∪ B := hAB.symm ▸ ⟨hzW, hKsub hzK⟩
    have hCW : C ∩ W ⊆ closure K := by
      rcases fLB with hzA | hzB
      · exact hCA.trans (closure_mono
          (b9n hA.isPreconnected (subset_union_left.trans f2N) hzA))
      · exact hCB.trans (closure_mono
          (b9n hB.isPreconnected (subset_union_right.trans f2N) hzB))
    refine ⟨W, hW, hqW, ?_⟩
    intro p hp
    rw [hKopen.frontier_eq]
    exact ⟨hCW hp, fun hpK => hKsub hpK hp.1⟩
  have zwB : IsOpen ((Subtype.val : C → X) ⁻¹' frontier K) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro q hq
    obtain ⟨W, hW, hqW, hCW⟩ := hlocal q hq
    exact ⟨Subtype.val ⁻¹' W, fun p hp => hCW ⟨p.property, hp⟩,
      hW.preimage continuous_subtype_val, hqW⟩
  have zwC : IsClopen ((Subtype.val : C → X) ⁻¹' frontier K) :=
    ⟨isClosed_frontier.preimage continuous_subtype_val, zwB⟩
  have zwD : ((Subtype.val : C → X) ⁻¹' frontier K).Nonempty := by
    obtain ⟨q, hq⟩ := a90
    exact ⟨⟨q, aBz hq⟩, hq⟩
  let : Qw C := Subtype.preconnectedSpace hconn.isPreconnected
  apply subset_antisymm aBz
  intro q hq
  have hmem : (⟨q, hq⟩ : C) ∈ (Subtype.val : C → X) ⁻¹' frontier K := by
    rw [zwC.eq_univ zwD]
    exact mem_univ _
  exact hmem
theorem ezu.zwE (hloc : ezu C)
    (hC : IsClosed C) (hconn : IsConnected C) :
    ∃ a ∈ Cᶜ, ∃ b ∈ Cᶜ, ∀ x ∈ Cᶜ,
      connectedComponentIn Cᶜ x = connectedComponentIn Cᶜ a ∨
        connectedComponentIn Cᶜ x = connectedComponentIn Cᶜ b := by
  obtain ⟨q, hq⟩ := hconn.nonempty
  obtain ⟨W, A, B, hW, hqW, hA, hB, hAB, _, _⟩ := hloc q hq
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨b, hb⟩ := hB.nonempty
  have f2N : A ∪ B ⊆ Cᶜ := by
    rw [hAB]
    exact fun _ hz => hz.2
  refine ⟨a, f2N (Or.inl ha), b, f2N (Or.inr hb), ?_⟩
  intro x hx
  have hqK : q ∈ closure (connectedComponentIn Cᶜ x) :=
    frontier_subset_closure ((hloc.iGX hC hconn hx).symm ▸ hq)
  obtain ⟨z, hzW, hzK⟩ := mem_closure_iff.mp hqK W hW hqW
  have fLB : z ∈ A ∪ B :=
    hAB.symm ▸ ⟨hzW, connectedComponentIn_subset Cᶜ x hzK⟩
  have b9n : ∀ {S : Set X}, IsPreconnected S → S ⊆ Cᶜ → z ∈ S →
      S ⊆ connectedComponentIn Cᶜ x := by
    intro S hS hSU hzS
    calc
      S ⊆ connectedComponentIn Cᶜ z := hS.subset_connectedComponentIn hzS hSU
      _ = connectedComponentIn Cᶜ x := (connectedComponentIn_eq hzK).symm
  rcases fLB with hzA | hzB
  · exact Or.inl (connectedComponentIn_eq
      (b9n hA.isPreconnected (subset_union_left.trans f2N) hzA ha))
  · exact Or.inr (connectedComponentIn_eq
      (b9n hB.isPreconnected (subset_union_right.trans f2N) hzB hb))
theorem ezu.zwF (hloc : ezu C)
    (hC : IsClosed C) (hconn : IsConnected C) (hsep : ¬ IsPreconnected Cᶜ) :
    ∃ a ∈ Cᶜ, ∃ b ∈ Cᶜ,
      connectedComponentIn Cᶜ a ≠ connectedComponentIn Cᶜ b ∧
        connectedComponentIn Cᶜ a ∪ connectedComponentIn Cᶜ b = Cᶜ := by
  obtain ⟨a, ha, b, hb, hcover⟩ := hloc.zwE hC hconn
  have hunion : connectedComponentIn Cᶜ a ∪ connectedComponentIn Cᶜ b = Cᶜ := by
    apply subset_antisymm
    · exact union_subset (connectedComponentIn_subset Cᶜ a) (connectedComponentIn_subset Cᶜ b)
    · intro x hx
      rcases hcover x hx with he | he
      · exact Or.inl (he ▸ mem_connectedComponentIn hx)
      · exact Or.inr (he ▸ mem_connectedComponentIn hx)
  refine ⟨a, ha, b, hb, ?_, hunion⟩
  intro he
  rw [he, union_self] at hunion
  exact hsep (hunion ▸ isPreconnected_connectedComponentIn)
end Poincare.Manifold.kG.Plane
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E2 := Qi Real (Fin 2)
private theorem qqA
    (F : Ja (𝓡 2) (𝓡 2) E2 E2 ∞) {C : Set E2}
    (hF : EqOn F id C) : EqOn F.symm id C := by
  intro x hx
  apply F.injective
  change F (F.symm x) = F x
  rw [F.apply_symm_apply, hF hx]
  rfl
private theorem zAU
    (F : Ja (𝓡 2) (𝓡 2) E2 E2 ∞) {C : Set E2}
    (hF : EqOn F id C) (S : Set E2) : F '' (S \ C) = F '' S \ C := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    refine ⟨mem_image_of_mem F hy, ?_⟩
    intro hx
    have he := qqA F hF hx
    rw [F.symm_apply_apply] at he
    exact hn (he.symm ▸ hx)
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    exact ⟨y, ⟨hy, fun hc => hn (hF hc ▸ hc)⟩, rfl⟩
theorem zAK
    (A B : Real → Set E2) (C : Set E2) (I : Set Real) {a : Real} (ha : a ∈ I)
    (aX7 : ∀ t ∈ I, A t \ C = A 0 \ C)
    (agh : ∀ t ∈ I, A t ∩ C = B t ∩ C)
    (Ψ Q : Real → Ja (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hΨ : Qc Real ∞ (fun z : Real × E2 => Ψ z.1 z.2))
    (hΨi : Qc Real ∞ (fun z : Real × E2 => (Ψ z.1).symm z.2))
    (hQ : Qc Real ∞ (fun z : Real × E2 => Q z.1 z.2))
    (hQi : Qc Real ∞ (fun z : Real × E2 => (Q z.1).symm z.2))
    (hΨC : ∀ t, EqOn (Ψ t) id C) (hQC : ∀ u, EqOn (Q u) id C)
    (KΨ KQ : Set E2) (hKΨ : Qf KΨ) (hKQ : Qf KQ)
    (drU : ∀ t x, x ∉ KΨ → Ψ t x = x)
    (a16 : ∀ u x, x ∉ KQ → Q u x = x)
    (aeF : ∀ t ∈ I, Ψ t '' (B 0 \ C) = B t \ C)
    (hQ0 : ∀ x, Q 0 x = x) (axB : Q 1 '' A a = B a) :
    ∃ K : Set E2, K = KΨ ∪ KQ ∧ Qf K ∧
      ∃ Φ : Real → Real → Ja (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ u t x, Φ u t x = Ψ (a + u * (t - a)) ((Ψ a).symm (Q u x))) ∧
        (∀ t x, Φ 0 t x = x) ∧
        Qc Real ∞ (fun z : Real × Real × E2 => Φ z.1 z.2.1 z.2.2) ∧
        Qc Real ∞ (fun z : Real × Real × E2 => (Φ z.1 z.2.1).symm z.2.2) ∧
        (∀ u t x, x ∉ K → Φ u t x = x) ∧
        (∀ u t, EqOn (Φ u t) id C) ∧
        ∀ t ∈ I, Φ 1 t '' A t = B t := by
  let Φ (u t : Real) := ((Q u).trans (Ψ a).symm).trans (Ψ (a + u * (t - a)))
  have hΦC (u t : Real) : EqOn (Φ u t) id C := by
    intro x hx
    change Ψ (a + u * (t - a)) ((Ψ a).symm (Q u x)) = x
    simp only [hQC u hx, id_eq, qqA (Ψ a) (hΨC a) hx,
      hΨC (a + u * (t - a)) hx]
  have u7 : Qc Real ∞ (fun z : Real × Real × E2 => a + z.1 * (z.2.1 - a)) := by
    fun_prop
  have ffP : Qc Real ∞ (fun z : Real × Real × E2 => Q z.1 z.2.2) :=
    hQ.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have zAW : Qc Real ∞
      (fun z : Real × Real × E2 => (Ψ (a + z.1 * (z.2.1 - a))).symm z.2.2) :=
    hΨi.comp (u7.prodMk (contDiff_snd.comp contDiff_snd))
  refine ⟨KΨ ∪ KQ, rfl, hKΨ.union hKQ, Φ, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, hΦC, ?_⟩
  · intro t x
    change Ψ (a + 0 * (t - a)) ((Ψ a).symm (Q 0 x)) = x
    simp only [zero_mul, add_zero, hQ0, Diffeomorph.apply_symm_apply]
  · exact hΨ.comp (u7.prodMk ((Ψ a).symm.contDiff.comp ffP))
  · exact hQi.comp (contDiff_fst.prodMk ((Ψ a).contDiff.comp zAW))
  · intro u t x hx
    have hxΨ : x ∉ KΨ := fun hh => hx (Or.inl hh)
    have hxQ : x ∉ KQ := fun hh => hx (Or.inr hh)
    have hinv : (Ψ a).symm x = x := by
      apply (Ψ a).injective
      change Ψ a ((Ψ a).symm x) = Ψ a x
      rw [(Ψ a).apply_symm_apply, drU a x hxΨ]
    change Ψ (a + u * (t - a)) ((Ψ a).symm (Q u x)) = x
    rw [a16 u x hxQ, hinv, drU _ x hxΨ]
  · intro t ht
    have zAX : Q 1 '' (A a \ C) = B a \ C := by
      rw [zAU (Q 1) (hQC 1), axB]
    have yQ : (Ψ a).symm '' (B a \ C) = B 0 \ C := by
      rw [← aeF a ha, ← image_comp]
      simp only [comp_def, Diffeomorph.symm_apply_apply, image_id']
    have ayC : Φ 1 t '' (A t \ C) = B t \ C := by
      change (Ψ (a + 1 * (t - a)) ∘ (Ψ a).symm ∘ Q 1) '' (A t \ C) = _
      have htime : a + 1 * (t - a) = t := by ring
      rw [htime, image_comp, image_comp, aX7 t ht, ← aX7 a ha,
        zAX, yQ, aeF t ht]
    have hinterior : Φ 1 t '' (A t ∩ C) = A t ∩ C :=
      ((hΦC 1 t).mono inter_subset_right).image_eq_self
    calc
      Φ 1 t '' A t = Φ 1 t '' ((A t \ C) ∪ (A t ∩ C)) := by
        rw [sdiff_union_inter]
      _ = (B t \ C) ∪ (A t ∩ C) := by rw [image_union, ayC, hinterior]
      _ = B t := by rw [agh t ht, sdiff_union_inter]
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qd ℝ E] {n : ℕ}
theorem aRu (p : Polygon E n) (i : Fin n) :
    p.edgeSet ℝ i = segment ℝ (p i) (p (finRotate n i)) :=
  affineSegment_eq_segment ℝ _ _
theorem iIg (p : Polygon E n) (i : Fin n) :
    p i ∈ p.edgeSet ℝ i := by
  rw [aRu]
  exact left_mem_segment ℝ _ _
theorem msf (p : Polygon E n) (i : Fin n) :
    p (finRotate n i) ∈ p.edgeSet ℝ i := by
  rw [aRu]
  exact right_mem_segment ℝ _ _
theorem bGN (p : Polygon E n) (i : Fin n) :
    p.edgeSet ℝ i ⊆ p.boundary ℝ :=
  subset_iUnion (fun j => p.edgeSet ℝ j) i
theorem cDn (p : Polygon E n) (i : Fin n) :
    p i ∈ p.boundary ℝ :=
  bGN p i (iIg p i)
theorem cK0 (p : Polygon E n) (x : E) :
    x ∈ p.boundary ℝ ↔ ∃ i, x ∈ p.edgeSet ℝ i :=
  mem_iUnion
theorem eYH (p : Polygon E n) (i : Fin n) :
    Qf (p.edgeSet ℝ i) := by
  rw [Polygon.edgeSet_eq_image_edgePath]
  exact isCompact_Icc.image AffineMap.lineMap_continuous
theorem qso (p : Polygon E n) : Qf (p.boundary ℝ) :=
  isCompact_iUnion (eYH p)
theorem msh (p : Polygon E n) : IsClosed (p.boundary ℝ) :=
  (qso p).isClosed
theorem zEP (p : Polygon E n) :
    Bornology.IsBounded (p.boundary ℝ) :=
  (qso p).isBounded
theorem qsp (p : Polygon E n) :
    p.boundary ℝ ⊆ convexHull ℝ (range p) := by
  intro x hx
  obtain ⟨i, hi⟩ := (cK0 p x).mp hx
  rw [aRu] at hi
  exact segment_subset_convexHull (mem_range_self i) (mem_range_self _) hi
theorem zEQ (p : Polygon E n) (hn : 0 < n) :
    Jd (p.boundary ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have aeu : ∀ i : Fin (m + 1), JoinedIn (p.boundary ℝ) (p 0) (p i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact JoinedIn.refl (cDn p 0)
    | succ i ih =>
      apply ih.trans
      apply JoinedIn.of_segment_subset
      have cHf : finRotate (m + 1) i.castSucc = i.succ :=
        finRotate_of_lt i.isLt
      rw [← cHf, ← aRu]
      exact bGN p i.castSucc
  refine ⟨p 0, cDn p 0, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := (cK0 p x).mp hx
  apply (aeu i).trans
  apply JoinedIn.of_segment_subset
  apply Subset.trans _ (bGN p i)
  rw [aRu] at hi ⊢
  exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hi
theorem msi (p : Polygon E n) (hn : 0 < n) :
    IsConnected (p.boundary ℝ) :=
  (zEQ p hn).isConnected
end Poincare.Manifold.kG.Plane
end
section
open Set Metric
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qd ℝ E]
variable {f f' : ℝ → E} {a b ε : ℝ} {v : E}
theorem iGP (hab : a < b)
    (hd : ∀ s ∈ Icc a b, Qz f (f' s) (Icc a b) s)
    (hb : ∀ s ∈ Icc a b, ‖f' s - v‖ ≤ ε) : ‖slope f a b - v‖ ≤ ε := by
  let g : ℝ → E := fun s => f s - s • v
  have hg : ∀ s ∈ Icc a b, Qz g (f' s - v) (Icc a b) s := by
    intro s hs
    simpa only [g, id_eq, one_smul] using (hd s hs).fun_sub
      ((hasDerivWithinAt_id (x := s) (s := Icc a b)).smul_const v)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (convex_Icc a b) (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  have heq : g b - g a = f b - f a - (b - a) • v := by
    dsimp [g]
    simp only [sub_smul]
    abel
  rw [heq, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at h
  have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hs : slope f a b - v = (b - a)⁻¹ • (f b - f a - (b - a) • v) := by
    simp only [slope_def_module, smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul]
  calc
    ‖slope f a b - v‖ = (b - a)⁻¹ * ‖f b - f a - (b - a) • v‖ := by
      rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))]
    _ ≤ (b - a)⁻¹ * (ε * (b - a)) :=
      mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos.mpr (sub_pos.mpr hab)))
    _ = ε := by rw [mul_left_comm, inv_mul_cancel₀ hne, mul_one]
theorem zEK (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, Qz f (f' s) (Icc a b) s)
    (hb : ∀ s ∈ Icc a b, ‖f' s - v‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖AffineMap.lineMap (f a) (f b) t - f (AffineMap.lineMap a b t)‖ ≤ 2 * ε * (b - a) := by
  let g : ℝ → E := fun s => f s - s • v
  have hg : ∀ s ∈ Icc a b, Qz g (f' s - v) (Icc a b) s := by
    intro s hs
    simpa only [g, id_eq, one_smul] using (hd s hs).fun_sub
      ((hasDerivWithinAt_id (x := s) (s := Icc a b)).smul_const v)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hb a (left_mem_Icc.mpr hab))
  let s := AffineMap.lineMap a b t
  have hs : s ∈ Icc a b := by
    dsimp [s]
    rw [AffineMap.lineMap_apply_ring']
    constructor <;> nlinarith [ht.1, ht.2]
  have hm (x : ℝ) (hx : x ∈ Icc a b) : ‖g x - g a‖ ≤ ε * (x - a) := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
      (convex_Icc a b) (left_mem_Icc.mpr hab) hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] using h
  have heq : AffineMap.lineMap (f a) (f b) t - f s =
      t • (g b - g a) - (g s - g a) := by
    dsimp [g, s]
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_ring']
    simp only [smul_sub, sub_smul, add_smul, mul_smul]
    abel
  change ‖AffineMap.lineMap (f a) (f b) t - f s‖ ≤ _
  rw [heq]
  calc
    ‖t • (g b - g a) - (g s - g a)‖ ≤ ‖t • (g b - g a)‖ + ‖g s - g a‖ := norm_sub_le _ _
    _ = t * ‖g b - g a‖ + ‖g s - g a‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    _ ≤ t * (ε * (b - a)) + ε * (s - a) :=
      add_le_add (mul_le_mul_of_nonneg_left (hm b (right_mem_Icc.mpr hab)) ht.1) (hm s hs)
    _ ≤ ε * (b - a) + ε * (b - a) := add_le_add
      (mul_le_of_le_one_left (mul_nonneg hε (sub_nonneg.mpr hab)) ht.2)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) hε)
    _ = 2 * ε * (b - a) := by ring
theorem zEL {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : Qf K) {c d : X → ℝ → E} {l u : ℝ}
    (hd : ∀ z ∈ K, ∀ s ∈ Icc l u, Qz (c z) (d z s) (Icc l u) s)
    (hcont : Qh (fun p : X × ℝ => d p.1 p.2) (K ×ˢ Icc l u))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ a ∈ Icc l u, ∀ b ∈ Icc l u,
      a < b → b - a < δ →
      ‖slope (c z) a b - d z a‖ ≤ ε ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖AffineMap.lineMap (c z a) (c z b) t - c z (AffineMap.lineMap a b t)‖ ≤
            2 * ε * (b - a) := by
  obtain ⟨δ, hδ, lZ⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont) ε he
  refine ⟨δ, hδ, ?_⟩
  intro z hz a ha b hb hab aIG
  have hsub : Icc a b ⊆ Icc l u := fun s hs => ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  have hder : ∀ s ∈ Icc a b, Qz (c z) (d z s) (Icc a b) s :=
    fun s hs => (hd z hz s (hsub hs)).mono hsub
  have hbound : ∀ s ∈ Icc a b, ‖d z s - d z a‖ ≤ ε := by
    intro s hs
    have hdist : dist (z, s) (z, a) < δ := by
      rw [dist_prod_same_left, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_le_sub_right hs.2 a).trans_lt aIG
    have h := lZ (z, s) ⟨hz, hsub hs⟩ (z, a) ⟨hz, ha⟩ hdist
    exact le_of_lt (by simpa only [dist_eq_norm] using h)
  exact ⟨iGP hab hder hbound,
    fun t ht => zEK hab.le hder hbound ht⟩
end Poincare.Manifold.kG.Plane
end
section
open Set Function
namespace Poincare.Manifold.kG.Plane
section Algebra
variable {K V I : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
theorem zEH [Finite I] (v : I → V) (hv : Injective v) :
    ∃ f : V →ₗ[K] K, Injective (f ∘ v) := by
  classical
  let w : {ij : I × I // ij.1 ≠ ij.2} → V := fun ij => v ij.1.1 - v ij.1.2
  have hw : ∀ ij, w ij ≠ 0 := fun ij =>
    sub_ne_zero.mpr (fun heq => ij.2 (hv heq))
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) w hw
  refine ⟨f, fun i j hij => ?_⟩
  by_contra hne
  apply hf ⟨(i, j), hne⟩
  change f (v i - v j) = 0
  rw [map_sub, sub_eq_zero]
  exact hij
end Algebra
end Poincare.Manifold.kG.Plane
end
section
open scoped ContDiff
open Set
namespace Poincare.Manifold.kG.Plane
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def bYg (H : E →ₗ[ℝ] ℝ) (a b : E) (y : ℝ) : E :=
  AffineMap.lineMap a b ((y - H a) / (H b - H a))
theorem mse (H : E →ₗ[ℝ] ℝ) {a b : E} (hab : H a ≠ H b) (y : ℝ) :
    H (bYg H a b y) = y := by
  simp only [bYg, AffineMap.lineMap_apply_module', map_add, map_smul,
    map_sub, smul_eq_mul]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm), sub_add_cancel]
theorem zEM (H : E →ₗ[ℝ] ℝ) {a b : E}
    (hab : H a ≠ H b) (t : ℝ) :
    bYg H a b (H (AffineMap.lineMap a b t)) = AffineMap.lineMap a b t := by
  apply congrArg (fun s : ℝ => AffineMap.lineMap a b s)
  simp only [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub,
    smul_eq_mul, add_sub_cancel_right]
  exact mul_div_cancel_right₀ t (sub_ne_zero.mpr hab.symm)
theorem qsl (H : E →ₗ[ℝ] ℝ) (a b : E) :
    bYg H a b (H a) = a := by
  simp [bYg]
theorem zEN (H : E →ₗ[ℝ] ℝ) {a b : E} (hab : H a ≠ H b) :
    bYg H a b (H b) = b := by
  simp [bYg, sub_ne_zero.mpr hab.symm]
theorem f2O (H : E →ₗ[ℝ] ℝ) {a b x : E}
    (hab : H a ≠ H b) (hx : x ∈ segment ℝ a b) : bYg H a b (H x) = x := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  exact zEM H hab t
theorem j5z (H : E →ₗ[ℝ] ℝ) {a b : E}
    (hab : H a ≠ H b) (y : ℝ) :
    bYg H a b y ∈ segment ℝ a b ↔ y ∈ uIcc (H a) (H b) := by
  have himage : H '' segment ℝ a b = uIcc (H a) (H b) := by
    simpa only [segment_eq_uIcc, LinearMap.coe_toAffineMap] using
      image_segment ℝ H.toAffineMap a b
  constructor
  · intro hx
    simpa only [himage, mse H hab y] using mem_image_of_mem H hx
  · intro hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [f2O H hab hx]
    exact hx
end Module
theorem zEO {E : Type*} [Qb E] [Qd ℝ E]
    (H : E →ₗ[ℝ] ℝ) (a b : E) : Qc ℝ ∞ (bYg H a b) := by
  exact (AffineMap.contDiff_lineMap a b).comp
    ((contDiff_id.sub contDiff_const).div_const (H b - H a))
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
theorem qsO {X : Type*}
    [Qa X] {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hdis : Disjoint U V) (hcover : U ∪ V = W) (hconn : IsPreconnected U)
    {x : X} (hx : x ∈ U) : connectedComponentIn W x = U := by
  have hUW : U ⊆ W := fun _ hz => hcover ▸ Or.inl hz
  have hK : connectedComponentIn W x ⊆ U ∪ V := by
    rw [hcover]
    exact connectedComponentIn_subset W x
  apply subset_antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hU hV hdis hK ⟨x, mem_connectedComponentIn (hUW hx), hx⟩
  · exact hconn.subset_connectedComponentIn hx hUW
end Poincare.Manifold.kG.Plane
end
section
open Set Metric
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem qsR (hdim : 1 < Module.rank ℝ E)
    (c : E) (r : ℝ) : Jd (closedBall c r)ᶜ := by
  rcases le_or_gt 0 r with hr | hr
  · let f : E × ℝ → E := fun p => c + p.2 • p.1
    have hprod : Jd (sphere (0 : E) 1 ×ˢ Ioi r) :=
      (isPathConnected_sphere hdim 0 zero_le_one).prod
        ((convex_Ioi r).isPathConnected nonempty_Ioi)
    have himage : f '' (sphere (0 : E) 1 ×ˢ Ioi r) = (closedBall c r)ᶜ := by
      apply subset_antisymm
      · rintro _ ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
        have hunit : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
        have htpos : 0 < t := hr.trans_lt ht
        simpa [f, mem_closedBall, dist_eq_norm, norm_smul, hunit, abs_of_pos htpos]
          using ht
      · intro x hx
        have ht : r < ‖x - c‖ := by
          simpa only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using hx
        have htpos : 0 < ‖x - c‖ := hr.trans_lt ht
        refine ⟨(‖x - c‖⁻¹ • (x - c), ‖x - c‖), ⟨?_, ht⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr htpos), inv_mul_cancel₀ htpos.ne']
        · change c + ‖x - c‖ • (‖x - c‖⁻¹ • (x - c)) = x
          rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
          abel
    rw [← himage]
    exact hprod.image (continuous_const.add (continuous_snd.smul continuous_fst))
  · rw [closedBall_eq_empty.mpr hr, compl_empty]
    exact (convex_univ : Convex ℝ (univ : Set E)).isPathConnected ⟨0, mem_univ 0⟩
theorem zFB (hdim : 1 < Module.rank ℝ E)
    {s : Set E} (hc : Convex ℝ s) (hne : (interior s).Nonempty)
    (hb : Bornology.IsBounded s) : Jd (closure s)ᶜ := by
  obtain ⟨h, _, hclosure, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  apply h.isPathConnected_image.mp
  rw [h.image_compl, hclosure]
  exact qsR hdim 0 1
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
def by5 : Set (ℝ × ℝ) :=
  segment ℝ (0, 0) (1, 0) ∪ segment ℝ (0, 0) (0, 1)
theorem b7q (z : ℝ × ℝ) :
    z ∈ by5 ↔
      (0 ≤ z.1 ∧ z.1 ≤ 1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) := by
  rw [by5, mem_union, segment_eq_image, segment_eq_image]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · left
      simpa using And.intro ht.1 (And.intro ht.2 (rfl : (0 : ℝ) = 0))
    · right
      simpa using And.intro (rfl : (0 : ℝ) = 0) ht
  · rintro (⟨hz0, hz1, hz2⟩ | ⟨hz1, hz0, hz2⟩)
    · left
      refine ⟨z.1, ⟨hz0, hz1⟩, ?_⟩
      ext <;> simp [hz2]
    · right
      refine ⟨z.2, ⟨hz0, hz2⟩, ?_⟩
      ext <;> simp [hz1]
theorem zFO {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let W : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
    let A : Set (ℝ × ℝ) := Ioo 0 r ×ˢ Ioo 0 r
    let B : Set (ℝ × ℝ) :=
      (Ioo (-r) 0 ×ˢ Ioo (-r) r) ∪ (Ioo (-r) r ×ˢ Ioo (-r) 0)
    IsOpen W ∧ (0, 0) ∈ W ∧ IsPreconnected A ∧ IsPreconnected B ∧
      A ∪ B = W \ by5 := by
  dsimp only
  have hneg : -r < 0 := neg_neg_of_pos hr
  have hmid : -r < -r / 2 ∧ -r / 2 < 0 := by constructor <;> linarith
  refine ⟨isOpen_Ioo.prod isOpen_Ioo, ⟨⟨hneg, hr⟩, hneg, hr⟩,
    ((convex_Ioo (𝕜 := ℝ) 0 r).prod (convex_Ioo 0 r)).isPreconnected, ?_, ?_⟩
  · apply IsPreconnected.union' (s := Ioo (-r) 0 ×ˢ Ioo (-r) r)
      (t := Ioo (-r) r ×ˢ Ioo (-r) 0)
    · exact ⟨(-r / 2, -r / 2), ⟨hmid, hmid.1, hmid.2.trans hr⟩,
        ⟨⟨hmid.1, hmid.2.trans hr⟩, hmid⟩⟩
    · exact ((convex_Ioo (𝕜 := ℝ) (-r) 0).prod (convex_Ioo (-r) r)).isPreconnected
    · exact ((convex_Ioo (𝕜 := ℝ) (-r) r).prod (convex_Ioo (-r) 0)).isPreconnected
  · ext z
    constructor
    · rintro (hz | hz | hz)
      · refine ⟨⟨⟨hneg.trans hz.1.1, hz.1.2⟩, hneg.trans hz.2.1, hz.2.2⟩, ?_⟩
        rw [b7q]
        rintro (hc | hc)
        · exact hz.2.1.ne' hc.2.2
        · exact hz.1.1.ne' hc.1
      · refine ⟨⟨⟨hz.1.1, hz.1.2.trans hr⟩, hz.2⟩, ?_⟩
        rw [b7q]
        rintro (hc | hc)
        · exact (not_le_of_gt hz.1.2) hc.1
        · exact hz.1.2.ne hc.1
      · refine ⟨⟨hz.1, hz.2.1, hz.2.2.trans hr⟩, ?_⟩
        rw [b7q]
        rintro (hc | hc)
        · exact hz.2.2.ne hc.2.2
        · exact (not_le_of_gt hz.2.2) hc.2.1
    · rintro ⟨hz, hc⟩
      by_cases hx : z.1 < 0
      · exact Or.inr (Or.inl ⟨⟨hz.1.1, hx⟩, hz.2⟩)
      by_cases hy : z.2 < 0
      · exact Or.inr (Or.inr ⟨hz.1, hz.2.1, hy⟩)
      have hx0 : 0 ≤ z.1 := le_of_not_gt hx
      have hy0 : 0 ≤ z.2 := le_of_not_gt hy
      have hxn : z.1 ≠ 0 := by
        intro heq
        exact hc ((b7q z).mpr (Or.inr ⟨heq, hy0, hz.2.2.le.trans hr1⟩))
      have hyn : z.2 ≠ 0 := by
        intro heq
        exact hc ((b7q z).mpr (Or.inl ⟨hx0, hz.1.2.le.trans hr1, heq⟩))
      exact Or.inl ⟨⟨lt_of_le_of_ne hx0 hxn.symm, hz.1.2⟩,
        lt_of_le_of_ne hy0 hyn.symm, hz.2.2⟩
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem zFR (X : E →L[ℝ] ℝ) (hX : Function.Surjective X)
    (c : ℝ) : ¬ Bornology.IsBounded {x | X x < c} := by
  intro h
  obtain ⟨b, hb⟩ := (X.lipschitz.isBounded_image h).bddBelow
  obtain ⟨z, hz⟩ := hX (min b c - 1)
  have hzH : X z < c := by
    rw [hz]
    have := min_le_right b c
    linarith
  have hbz : b ≤ X z := hb ⟨z, hzH, rfl⟩
  rw [hz] at hbz
  have := min_le_left b c
  linarith
theorem zFS (X : E →L[ℝ] ℝ)
    (hX : Function.Surjective X) (c : ℝ) {C : Set E}
    (hC : C ⊆ {z | c ≤ X z}) {x : E} (hx : X x < c) :
    ¬ Bornology.IsBounded (connectedComponentIn Cᶜ x) := by
  have hconn : IsPreconnected {z | X z < c} :=
    ((convex_Iio (𝕜 := ℝ) c).linear_preimage X.toLinearMap).isPreconnected
  have hsub : {z | X z < c} ⊆ Cᶜ := by
    intro z hz hzC
    exact (not_lt_of_ge (show c ≤ X z from hC hzC)) hz
  have hcomp : {z | X z < c} ⊆ connectedComponentIn Cᶜ x :=
    hconn.subset_connectedComponentIn hx hsub
  exact fun hb => zFR X hX c (hb.subset hcomp)
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
theorem iIo {X : Type*} [Qa X]
    {I O C W A B : Set X} {q : X}
    (hI : IsOpen I) (hO : IsOpen O) (hIO : Disjoint I O) (hcover : I ∪ O = Cᶜ)
    (hW : IsOpen W) (hqW : q ∈ W) (hq : q ∈ frontier I)
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hlocal : A ∪ B = W \ C)
    (hBO : (B ∩ O).Nonempty) : A ⊆ I ∧ B ⊆ O := by
  have hAC : A ⊆ I ∪ O := by
    intro x hx
    rw [hcover]
    exact (show x ∈ W \ C from hlocal ▸ Or.inl hx).2
  have hBC : B ⊆ I ∪ O := by
    intro x hx
    rw [hcover]
    exact (show x ∈ W \ C from hlocal ▸ Or.inr hx).2
  have qsN : B ⊆ O := hB.subset_right_of_subset_union hI hO hIO hBC hBO
  obtain ⟨x, hxW, hxI⟩ := mem_closure_iff.mp (frontier_subset_closure hq) W hW hqW
  have hxC : x ∈ Cᶜ := hcover ▸ Or.inl hxI
  have ee3 : x ∈ A ∪ B := hlocal.symm ▸ (show x ∈ W \ C from ⟨hxW, hxC⟩)
  have hxA : x ∈ A := ee3.resolve_right fun hxB => Set.disjoint_left.mp hIO hxI (qsN hxB)
  exact ⟨hA.subset_left_of_subset_union hI hO hIO hAC ⟨x, hxA, hxI⟩, qsN⟩
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
theorem gOk {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b q : E} (hq : q ∈ segment ℝ a b) :
    segment ℝ q a ∪ segment ℝ q b = segment ℝ a b ∧
      segment ℝ q a ∩ segment ℝ q b = {q} := by
  by_cases hab : a = b
  · subst b
    have hqa : q = a := by simpa only [segment_same, mem_singleton_iff] using hq
    subst q
    simp
  rw [segment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap a b
  have hleft : segment ℝ (L t) a = L '' Icc 0 t := by
    rw [← segment_eq_Icc ht.1, image_segment]
    simpa only [L, AffineMap.lineMap_apply_zero] using segment_symm ℝ (L t) a
  have hright : segment ℝ (L t) b = L '' Icc t 1 := by
    rw [← segment_eq_Icc ht.2, image_segment]
    simp only [L, AffineMap.lineMap_apply_one]
  change segment ℝ (L t) a ∪ segment ℝ (L t) b = segment ℝ a b ∧
    segment ℝ (L t) a ∩ segment ℝ (L t) b = {L t}
  rw [hleft, hright]
  constructor
  · rw [← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
    exact (segment_eq_image_lineMap ℝ a b).symm
  · rw [← image_inter (AffineMap.lineMap_injective ℝ hab),
      Icc_inter_Icc_eq_singleton ht.1 ht.2, image_singleton]
theorem gOj {X I : Type*} [Qa X] [Finite I]
    (S : I → Set X) (hS : ∀ i, IsClosed (S i)) (J : Set I) (q : X)
    (hq : ∀ i, q ∈ S i → i ∈ J) :
    ∃ U : Set X, IsOpen U ∧ q ∈ U ∧
      ∀ z ∈ U, z ∈ ⋃ i, S i ↔ ∃ i ∈ J, z ∈ S i := by
  classical
  refine ⟨(⋃ i ∈ Jᶜ, S i)ᶜ,
    ((Set.toFinite Jᶜ).isClosed_biUnion (fun i _ => hS i)).isOpen_compl, ?_, ?_⟩
  · intro hbad
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp hbad
    exact hi (hq i hqi)
  · intro z hz
    constructor
    · intro hzu
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hzu
      refine ⟨i, ?_, hzi⟩
      by_contra hi
      exact hz (mem_iUnion₂.mpr ⟨i, hi, hzi⟩)
    · rintro ⟨i, _, hzi⟩
      exact mem_iUnion.mpr ⟨i, hzi⟩
end Poincare.Manifold.kG.Plane
end
section
namespace Poincare.Manifold.kG.Plane
open Module
theorem zFI {K E : Type*} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (hdim : Module.finrank K E = 2)
    {u v : E} (hli : Qy K ![u, v]) :
    ∃ e : E ≃ₗ[K] (K × K), e u = (1, 0) ∧ e v = (0, 1) := by
  let b : Basis (Fin 2) K E :=
    basisOfLinearIndependentOfCardEqFinrank' ![u, v] hli (by simp [hdim])
  have hb0 : b 0 = u := by simp [b]
  have hb1 : b 1 = v := by simp [b]
  refine ⟨b.equiv (Basis.finTwoProd K) (Equiv.refl (Fin 2)), ?_, ?_⟩
  · rw [← hb0]
    simp
  · rw [← hb1]
    simp
theorem msH {E : Type*}
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {q a b : E}
    (hli : Qy ℝ ![a - q, b - q]) :
    ∃ f : E ≃ᴬ[ℝ] (ℝ × ℝ), f q = (0, 0) ∧ f a = (1, 0) ∧ f b = (0, 1) := by
  obtain ⟨e, hea, heb⟩ := zFI hdim hli
  let f := (ContinuousAffineEquiv.vaddConst ℝ q).symm.trans
    e.toContinuousLinearEquiv.toContinuousAffineEquiv
  refine ⟨f, ?_, ?_, ?_⟩
  · change e (q - q) = (0, 0)
    rw [sub_self, map_zero]
    rfl
  · change e (a - q) = (1, 0)
    exact hea
  · change e (b - q) = (0, 1)
    exact heb
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
def aFX : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
theorem msD : Convex ℝ aFX :=
  ((convex_Ici (𝕜 := ℝ) 0).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
    (((convex_Ici (𝕜 := ℝ) 0).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
      ((convex_Iic (𝕜 := ℝ) 1).linear_preimage
        (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)))
theorem f3y :
    aFX = convexHull ℝ {(0, 0), (1, 0), (0, 1)} := by
  apply subset_antisymm
  · intro z hz
    change 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1 at hz
    refine mem_convexHull_of_exists_fintype
      ![1 - z.1 - z.2, z.1, z.2] ![(0, 0), (1, 0), (0, 1)] ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      · change 0 ≤ 1 - z.1 - z.2
        linarith [hz.2.2]
      · exact hz.1
      · exact hz.2.1
    · simp only [Fin.sum_univ_three]
      change 1 - z.1 - z.2 + z.1 + z.2 = 1
      ring
    · intro i
      fin_cases i <;> simp
    · simp only [Fin.sum_univ_three]
      ext <;> simp
  · apply convexHull_min _ msD
    rintro z (rfl | rfl | rfl) <;> norm_num [aFX]
theorem coj :
    interior aFX = {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1} := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have hL : Qg L := continuous_fst.add continuous_snd
  have hLo : IsOpenMap L := L.isOpenMap_of_finiteDimensional fun t => ⟨(t, 0), by simp [L]⟩
  have hF := IsOpenMap.preimage_interior_eq_interior_preimage
    (isOpenMap_fst : IsOpenMap (Prod.fst : ℝ × ℝ → ℝ)) continuous_fst (Ici 0)
  have hS := IsOpenMap.preimage_interior_eq_interior_preimage
    (isOpenMap_snd : IsOpenMap (Prod.snd : ℝ × ℝ → ℝ)) continuous_snd (Ici 0)
  have hT := hLo.preimage_interior_eq_interior_preimage hL (Iic 1)
  change interior ((Prod.fst ⁻¹' Ici 0) ∩ ((Prod.snd ⁻¹' Ici 0) ∩ (L ⁻¹' Iic 1))) = _
  rw [interior_inter, interior_inter, ← hF, ← hS, ← hT, interior_Ici, interior_Iic]
  rfl
theorem zFz : closure (interior aFX) = aFX := by
  have hclosed : IsClosed aFX :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hnonempty : (interior aFX).Nonempty := by
    rw [coj]
    exact ⟨(1 / 3, 1 / 3), by norm_num⟩
  rw [msD.closure_interior_eq_closure_of_nonempty_interior hnonempty,
    hclosed.closure_eq]
end Poincare.Manifold.kG.Plane
end
section
open Function
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem qok {f : ℝ → E} {T : ℝ}
    (hf : Jc ℝ f) (hper : Periodic f T) : Periodic (deriv f) T := by
  intro t
  have hd := (hf (t + T)).hasDerivAt.scomp t ((hasDerivAt_id t).add_const T)
  have heq : (fun s => f (s + T)) = f := funext hper
  simpa only [Function.comp_def, one_smul, id_eq, heq] using hd.deriv.symm
theorem zvF
    {n : ℕ} (hn : 0 < n) {α β : ℝ → E} {r : ℝ}
    (hα : Jc ℝ α) (hβ : Jc ℝ β)
    (fqL : Periodic α (n : ℝ)) (ezt : Periodic β (n : ℝ))
    (hfinite : ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) →
      ∃ ℓ : E →L[ℝ] ℝ, ∀ t : ℝ, |t - (i : ℝ)| < r →
        0 < ℓ (deriv α t) ∧ 0 < ℓ (deriv β t)) :
    ∀ i : ℤ, ∃ ℓ : E →L[ℝ] ℝ, ∀ t : ℝ, |t - (i : ℝ)| < r →
      0 < ℓ (deriv α t) ∧ 0 < ℓ (deriv β t) := by
  intro i
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  obtain ⟨ℓ, hℓ⟩ := hfinite (i % n) (Int.emod_nonneg _ (ne_of_gt hn'))
    (Int.emod_lt_of_pos _ hn')
  refine ⟨ℓ, fun t ht => ?_⟩
  have hi : (i : ℝ) = ((i % n : ℤ) : ℝ) + ((i / n : ℤ) : ℝ) * (n : ℝ) := by
    exact_mod_cast (Int.emod_add_ediv_mul i (n : ℤ)).symm
  have ht' : |(t - ((i / n : ℤ) : ℝ) * (n : ℝ)) - ((i % n : ℤ) : ℝ)| < r := by
    convert ht using 2
    linarith
  have zvH := qok hα fqL
  have zvI := qok hβ ezt
  simpa only [zvH.sub_int_mul_eq (i / n), zvI.sub_int_mul_eq (i / n)] using
    hℓ (t - ((i / n : ℤ) : ℝ) * (n : ℝ)) ht'
end Poincare.Manifold.kG.Plane
end
section
open Function
open scoped ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E V : Type*} [Qb E] [Qd ℝ E]
  [Qb V] [Qd ℝ V]
noncomputable def aIp (ρ : ℝ → ℝ) (p u v : E) (t : ℝ) : E :=
  p + ((t - ρ t) / 2) • u + ((t + ρ t) / 2) • v
theorem zu6 {ρ : ℝ → ℝ} {p u v : V → E}
    (hρ : Qc ℝ ∞ ρ) (hp : Qc ℝ ∞ p)
    (hu : Qc ℝ ∞ u) (hv : Qc ℝ ∞ v) :
    Qc ℝ ∞ (fun x : V × ℝ => aIp ρ (p x.1) (u x.1) (v x.1) x.2) :=
  ((hp.comp contDiff_fst).add
    (((contDiff_snd.sub (hρ.comp contDiff_snd)).div_const 2).smul
      (hu.comp contDiff_fst))).add
    (((contDiff_snd.add (hρ.comp contDiff_snd)).div_const 2).smul
      (hv.comp contDiff_fst))
theorem ezr {ρ : ℝ → ℝ} (p u v : E) {t : ℝ}
    (hρ : Qu ℝ ρ t) :
    Qo (aIp ρ p u v)
      (((1 - deriv ρ t) / 2) • u + ((1 + deriv ρ t) / 2) • v) t :=
  ((((hasDerivAt_id t).sub hρ.hasDerivAt).div_const 2).smul_const u).const_add p |>.add
    ((((hasDerivAt_id t).add hρ.hasDerivAt).div_const 2).smul_const v)
theorem gNF {ρ : ℝ → ℝ} (p u v : E) {δ : ℝ}
    (hδ : 0 < δ) (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ) :
    (∀ t, t ≤ -δ → aIp ρ p u v t = p + t • u) ∧
    (∀ t, δ ≤ t → aIp ρ p u v t = p + t • v) ∧
    ∀ t, dist (aIp ρ p u v t)
      (if t ≤ 0 then p + t • u else p + t • v) ≤ δ / 2 * ‖v - u‖ := by
  have aqP (t : ℝ) : aIp abs p u v t =
      (if t ≤ 0 then p + t • u else p + t • v) := by
    by_cases ht : t ≤ 0
    · rw [if_pos ht, aIp, abs_of_nonpos ht]
      module
    · rw [if_neg ht, aIp, abs_of_pos (lt_of_not_ge ht)]
      module
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht0 : t ≤ 0 := by linarith
    have htδ : δ ≤ |t| := by rw [abs_of_nonpos ht0]; linarith
    rw [aIp, htail t htδ, abs_of_nonpos ht0]
    module
  · intro t ht
    have ht0 : 0 ≤ t := le_trans hδ.le ht
    have htδ : δ ≤ |t| := by rwa [abs_of_nonneg ht0]
    rw [aIp, htail t htδ, abs_of_nonneg ht0]
    module
  · intro t
    have heq : aIp ρ p u v t - aIp abs p u v t =
        ((ρ t - |t|) / 2) • (v - u) := by
      dsimp [aIp]
      module
    have hnonneg : 0 ≤ (ρ t - |t|) / 2 := by linarith [(hbound t).1]
    have hle : (ρ t - |t|) / 2 ≤ δ / 2 := by linarith [(hbound t).2]
    rw [← aqP t, dist_eq_norm, heq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
theorem gNG {ρ : ℝ → ℝ} (p u v : E)
    (hρ : Jc ℝ ρ) (hbound : ∀ t, |deriv ρ t| ≤ 1)
    (ℓ : E →L[ℝ] ℝ) (hu : 0 < ℓ u) (hv : 0 < ℓ v) :
    (∀ t, 0 < ℓ (deriv (aIp ρ p u v) t)) ∧
    StrictMono (ℓ ∘ aIp ρ p u v) ∧ Injective (aIp ρ p u v) := by
  have hpos (t : ℝ) :
      0 < ℓ (((1 - deriv ρ t) / 2) • u + ((1 + deriv ρ t) / 2) • v) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases abs_le.mp (hbound t) with ⟨hl, hr⟩
    have ha : 0 ≤ (1 - deriv ρ t) / 2 := by linarith
    have hb : 0 ≤ (1 + deriv ρ t) / 2 := by linarith
    by_cases ha0 : 0 < (1 - deriv ρ t) / 2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha0 hu) (mul_nonneg hb hv.le)
    · have heq : (1 - deriv ρ t) / 2 = 0 := le_antisymm (le_of_not_gt ha0) ha
      have heq' : (1 + deriv ρ t) / 2 = 1 := by linarith
      simpa only [heq, heq', zero_mul, one_mul, zero_add] using hv
  have hmono : StrictMono (ℓ ∘ aIp ρ p u v) :=
    strictMono_of_hasDerivAt_pos
      (fun t => ℓ.hasFDerivAt.comp_hasDerivAt t (ezr p u v (hρ t))) hpos
  refine ⟨?_, hmono, ?_⟩
  · intro t
    rw [(ezr p u v (hρ t)).deriv]
    exact hpos t
  · intro s t hst
    exact hmono.injective (congrArg ℓ hst)
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution
namespace Poincare.Manifold.kG.Plane
theorem moZ {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, Qc ℝ ∞ ρ ∧
      (∀ x, ρ (-x) = ρ x) ∧ LipschitzWith 1 ρ ∧
      (∀ x, δ ≤ |x| → ρ x = |x|) ∧
      (∀ x, |x| ≤ ρ x ∧ ρ x ≤ |x| + δ) ∧
      ∀ x, |deriv ρ x| ≤ 1 := by
  let φ : ContDiffBump (0 : ℝ) :=
    ⟨δ / 2, δ, div_pos hδ (by norm_num), by linarith⟩
  let k : ℝ → ℝ := φ.normed volume
  have hk0 (t : ℝ) : 0 ≤ k t := φ.nonneg_normed t
  have qnQ (t : ℝ) : k (-t) = k t := φ.normed_neg t
  have fdM : Qc ℝ ∞ k := φ.contDiff_normed
  have c9r : Qg k := φ.continuous_normed
  have mo5 : Qj k := φ.hasCompactSupport_normed
  have hkI : Integrable k := φ.integrable_normed
  have djw : ∫ t : ℝ, k t = 1 := φ.integral_normed
  have zvb : support k = ball (0 : ℝ) δ := φ.support_normed_eq
  have hmI : Integrable (fun t : ℝ => k t * t) :=
    (c9r.mul continuous_id).integrable_of_hasCompactSupport mo5.mul_right
  have hI (x : ℝ) : Integrable (fun t : ℝ => k t * |x - t|) :=
    (c9r.mul (continuous_const.sub continuous_id).abs).integrable_of_hasCompactSupport
      mo5.mul_right
  have b0k : ∫ t : ℝ, k t * t = 0 := by
    have hm : (∫ t : ℝ, k t * t) = -(∫ t : ℝ, k t * t) := by
      calc
        (∫ t : ℝ, k t * t) = ∫ t : ℝ, k (-t) * (-t) :=
          (integral_neg_eq_self (fun t : ℝ => k t * t) volume).symm
        _ = -(∫ t : ℝ, k t * t) := by
          simp_rw [qnQ, mul_neg]
          exact integral_neg _
    linarith
  have aj7 (x : ℝ) : ∫ t : ℝ, k t * (x - t) = x := by
    simp_rw [mul_sub]
    rw [integral_sub (hkI.mul_const x) hmI, integral_mul_const, djw, b0k,
      one_mul, sub_zero]
  let ρ : ℝ → ℝ := fun x => ∫ t : ℝ, k t * |x - t|
  have ide : ρ = (k ⋆[lsmul ℝ ℝ, volume] abs) := by
    funext x
    simp only [ρ, convolution_def, lsmul_apply, smul_eq_mul]
  have hρ : Qc ℝ ∞ ρ := by
    rw [ide]
    exact mo5.contDiff_convolution_left (lsmul ℝ ℝ) (n := ⊤) fdM
      continuous_abs.locallyIntegrable
  have heven (x : ℝ) : ρ (-x) = ρ x := by
    change (∫ t : ℝ, k t * |-x - t|) = ∫ t : ℝ, k t * |x - t|
    rw [← integral_neg_eq_self (fun t : ℝ => k t * |-x - t|) volume]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [qnQ, show -x - -t = -(x - t) by ring, abs_neg]
  have mo (x : ℝ) (hx : δ ≤ x) : ρ x = x := by
    calc
      ρ x = ∫ t : ℝ, k t * (x - t) := by
        apply integral_congr_ae
        filter_upwards [] with t
        by_cases hkt : k t = 0
        · simp only [hkt, zero_mul]
        · have ht : t ∈ support k := hkt
          rw [zvb] at ht
          have htδ : |t| < δ := by
            simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
          rw [abs_of_nonneg (sub_nonneg.mpr ((le_abs_self t).trans (htδ.le.trans hx)))]
      _ = x := aj7 x
  have jG (x : ℝ) : |x| ≤ ρ x := by
    calc
      |x| = |∫ t : ℝ, k t * (x - t)| := congrArg abs (aj7 x).symm
      _ ≤ ∫ t : ℝ, |k t * (x - t)| := abs_integral_le_integral_abs
      _ = ρ x := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [abs_mul, abs_of_nonneg (hk0 t)]
  have hdiff (x y : ℝ) : |ρ x - ρ y| ≤ |x - y| := by
    have heq : ρ x - ρ y = ∫ t : ℝ, k t * (|x - t| - |y - t|) := by
      calc
        ρ x - ρ y = ∫ t : ℝ, k t * |x - t| - k t * |y - t| :=
          (integral_sub (hI x) (hI y)).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with t
          ring
    have hb : ‖∫ t : ℝ, k t * (|x - t| - |y - t|)‖ ≤
        ∫ t : ℝ, k t * |x - y| := by
      apply norm_integral_le_of_norm_le (hkI.mul_const |x - y|)
      filter_upwards [] with t
      have hxy : x - t - (y - t) = x - y := by ring
      have habs : abs (|x - t| - |y - t|) ≤ |x - y| := by
        simpa only [Real.norm_eq_abs, hxy] using norm_abs_sub_abs (x - t) (y - t)
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 t)] using
        mul_le_mul_of_nonneg_left habs (hk0 t)
    rw [heq]
    simpa only [Real.norm_eq_abs, integral_mul_const, djw, one_mul] using hb
  have zO : LipschitzWith 1 ρ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hdiff x y
  have akM (x : ℝ) : abs (ρ x - |x|) ≤ δ := by
    have hb : ∀ y ∈ ball x φ.rOut, dist (|y|) (|x|) ≤ δ := by
      intro y hy
      have hyδ : dist y x < δ := mem_ball.mp hy
      have habs : dist (|y|) (|x|) ≤ dist y x := by
        simpa only [dist_eq_norm] using norm_abs_sub_abs y x
      exact habs.trans hyδ.le
    have h := ContDiffBump.dist_normed_convolution_le (φ := φ) (μ := volume)
      continuous_abs.aestronglyMeasurable hb
    simpa only [ρ, k, convolution_def, lsmul_apply, smul_eq_mul, Real.dist_eq] using h
  refine ⟨ρ, hρ, heven, zO, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hx0 : 0 ≤ x
    · rw [abs_of_nonneg hx0] at hx ⊢
      exact mo x hx
    · have hxneg : x < 0 := lt_of_not_ge hx0
      rw [abs_of_neg hxneg] at hx ⊢
      rw [← heven x]
      exact mo (-x) hx
  · intro x
    refine ⟨jG x, ?_⟩
    linarith [le_abs_self (ρ x - |x|), akM x]
  · intro x
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using
      norm_deriv_le_of_lipschitz (x₀ := x) zO
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E F : Type*} [Qb E] [Ql ℝ E]
variable [Qb F] [Qd ℝ F]
section Sphere
variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
variable {G : E → F} {c : sphere (0 : E) 1 → F}
theorem zF9 (q : sphere (0 : E) 1)
    (hG : Qu ℝ G (q : E))
    (hGc : ∀ p : sphere (0 : E) 1, G (p : E) = c p) :
    mvfderiv (𝓡 n) c q = (fderiv ℝ G (q : E)).comp
      (mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) q) := by
  have heq : c = G ∘ (Subtype.val : sphere (0 : E) 1 → E) := by
    funext p
    exact (hGc p).symm
  rw [heq, mvfderiv]
  rw [mfderiv_comp q hG.mdifferentiableAt
    ((contMDiff_coe_sphere (m := 1) (n := n) q).mdifferentiableAt one_ne_zero)]
  rw [mfderiv_eq_fderiv]
  ext u
  rfl
theorem zGa (q : sphere (0 : E) 1)
    (hG : Qu ℝ G (q : E))
    (hGc : ∀ p : sphere (0 : E) 1, G (p : E) = c p)
    (hi : Injective (mfderiv (𝓡 n) 𝓘(ℝ, F) c q))
    {v : E} (hv : v ∈ (ℝ ∙ (q : E))ᗮ) (hv0 : v ≠ 0) :
    fderiv ℝ G (q : E) v ≠ 0 := by
  rw [← range_mvfderiv_subtypeVal (n := n) q] at hv
  obtain ⟨u, hu⟩ := hv
  change mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) q u = v at hu
  intro hzero
  have hinj : Injective (mvfderiv (𝓡 n) c q) :=
    (NormedSpace.fromTangentSpace (c q)).injective.comp hi
  have hcu : mvfderiv (𝓡 n) c q u = 0 := by
    rw [zF9 q hG hGc]
    simpa only [ContinuousLinearMap.comp_apply, hu] using hzero
  have hu0 : u = 0 := hinj (hcu.trans (map_zero _).symm)
  apply hv0
  rw [← hu, hu0, map_zero]
end Sphere
theorem zF4
    [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))
    {G : E → F} {c : sphere (0 : E) 1 → F} (q : sphere (0 : E) 1)
    (hG : Qu ℝ G (q : E))
    (hGc : ∀ p : sphere (0 : E) 1, G (p : E) = c p)
    (hi : Injective (mfderiv (𝓡 1) 𝓘(ℝ, F) c q)) :
    fderiv ℝ G (q : E) (o.rightAngleRotation (q : E)) ≠ 0 := by
  apply zGa q hG hGc hi
  · exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr
      (o.inner_rightAngleRotation_self (q : E))
  · exact o.rightAngleRotation.injective.ne
      (ne_zero_of_mem_unit_sphere q) |>.trans_eq (map_zero _)
end Poincare.Manifold.kG.Plane
end
section
open Set Filter
open scoped Topology
namespace Poincare.Manifold.kG.Plane
theorem f3A {a b : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (hK : Icc a b ⊆ U) :
    ∃ m : ℝ, 0 < m ∧ Ioo (a - m) (b + m) ⊆ U := by
  obtain ⟨la, ua, ha, hIa⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (hK ⟨le_rfl, hab⟩))
  obtain ⟨lb, ub, hb, hIb⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds (hK ⟨hab, le_rfl⟩))
  refine ⟨min (a - la) (ub - b), lt_min (sub_pos.mpr ha.1) (sub_pos.mpr hb.2), ?_⟩
  intro x hx
  have hleft := min_le_left (a - la) (ub - b)
  have hright := min_le_right (a - la) (ub - b)
  by_cases hxa : x < a
  · exact hIa ⟨by linarith [hx.1], hxa.trans ha.2⟩
  · by_cases hbx : b < x
    · exact hIb ⟨hb.1.trans hbx, by linarith [hx.2]⟩
    · exact hK ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩
variable {X : Type*} [Qa X] [CompactSpace X]
theorem zF0 {a b : ℝ} (hab : a ≤ b)
    {U : Set ((ℝ × X) × ℝ)} (hU : IsOpen U)
    (hK : (Icc a b ×ˢ (univ : Set X)) ×ˢ ({0} : Set ℝ) ⊆ U) :
    ∃ m : ℝ, 0 < m ∧ ∃ w : ℝ, 0 < w ∧
      (Ioo (a - m) (b + m) ×ˢ (univ : Set X)) ×ˢ Ioo (-w) w ⊆ U := by
  obtain ⟨A, B, hA, hB, hKA, h0B, hAB⟩ :=
    generalized_tube_lemma (isCompact_Icc.prod isCompact_univ) isCompact_singleton hU hK
  obtain ⟨C, D, hC, _, hIC, hUD, hCD⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_univ hA hKA
  obtain ⟨m, hm, hmC⟩ := f3A hab hC hIC
  obtain ⟨w, hw, hwB⟩ := f3A (a := 0) (b := 0) le_rfl hB
    (by simpa using h0B)
  refine ⟨m, hm, w, hw, ?_⟩
  rintro ⟨⟨z, q⟩, r⟩ ⟨⟨hz, _⟩, hr⟩
  exact hAB ⟨hCD ⟨hmC hz, hUD trivial⟩, hwB (by simpa using hr)⟩
end Poincare.Manifold.kG.Plane
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.bYl
abbrev Plane := Qi Real (Fin 2)
abbrev Circle := sphere (0 : Plane) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private instance : Fact (Module.finrank Real Plane = 1 + 1) := ⟨by simp⟩
def direction (x : Plane) : Circle := by
  classical
  exact if hx : x = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
    else ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
theorem f3C {x : Plane} (hx : x ≠ 0) :
    (direction x : Plane) = ‖x‖⁻¹ • x := by simp [direction, hx]
theorem direction_smul (p : Circle) {ρ : Real} (hρ : 0 < ρ) :
    direction (ρ • (p : Plane)) = p := by
  apply Subtype.ext
  rw [f3C (smul_ne_zero hρ.ne' (ne_zero_of_mem_unit_sphere p))]
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, smul_smul, hρ.ne']
@[simp] theorem afuY (p : Circle) : direction p = p := by
  simpa using direction_smul p zero_lt_one
theorem zHw {x : Plane} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 2) (𝓡 1) ∞ direction x := by
  let U : Opens Plane := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hn : Qm (𝓡 2) 𝓘(Real, Real) ∞ (fun y : U => ‖(y : Plane)‖) := by
    intro y
    exact (contDiffAt_norm Real y.property).contMDiffAt.comp y (contMDiff_subtype_val y)
  have hs : Qm (𝓡 2) (𝓡 2) ∞ (fun y : U => ‖(y : Plane)‖⁻¹ • (y : Plane)) :=
    (hn.inv₀ (fun y => norm_ne_zero_iff.mpr y.property)).smul contMDiff_subtype_val
  have hd : Qm (𝓡 2) (𝓡 1) ∞ (fun y : U => direction y) := by
    have ht := hs.codRestrict_sphere (n := 1) (fun y => by
      rw [← f3C y.property]
      exact (direction y).property)
    apply ht.congr
    intro y
    exact Subtype.ext (f3C y.property)
  exact (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp (hd ⟨x, hx⟩)
def radial : PartialDiffeomorph (𝓡 2) Iprod Plane (Circle × Real) ∞ where
  toFun x := (direction x, ‖x‖ - 1)
  invFun z := (1 + z.2) • (z.1 : Plane)
  source := {0}ᶜ
  target := univ ×ˢ Ioi (-1)
  map_source' := by
    intro x hx
    refine ⟨mem_univ _, ?_⟩
    change -1 < ‖x‖ - 1
    have := norm_pos_iff.mpr hx
    linarith
  map_target' := by
    intro z hz
    have ht : -1 < z.2 := hz.2
    exact smul_ne_zero (by linarith : 1 + z.2 ≠ 0) (ne_zero_of_mem_unit_sphere z.1)
  left_inv' := by
    intro x hx
    change (1 + (‖x‖ - 1)) • (direction x : Plane) = x
    rw [f3C hx, show 1 + (‖x‖ - 1) = ‖x‖ by ring,
      smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  right_inv' := by
    intro z hz
    have ht : -1 < z.2 := hz.2
    have hpos : 0 < 1 + z.2 := by linarith
    apply Prod.ext
    · exact direction_smul z.1 hpos
    · change ‖(1 + z.2) • (z.1 : Plane)‖ - 1 = z.2
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  open_source := isClosed_singleton.isOpen_compl
  open_target := isOpen_univ.prod isOpen_Ioi
  contMDiffOn_toFun := by
    intro x hx
    exact ((zHw hx).prodMk
      ((contDiffAt_norm Real hx).contMDiffAt.sub contMDiffAt_const)).contMDiffWithinAt
  contMDiffOn_invFun :=
    ((contMDiff_const.add contMDiff_snd).smul
      (contMDiff_coe_sphere.comp contMDiff_fst)).contMDiffOn
@[simp] theorem qte (p : Circle) : radial p = (p, 0) := by
  change (direction p, ‖(p : Plane)‖ - 1) = _
  simp
theorem msY (p : Circle) {ρ : Real} (hρ : 0 < ρ) :
    radial (ρ • (p : Plane)) = (p, ρ - 1) := by
  change (direction (ρ • (p : Plane)), ‖ρ • (p : Plane)‖ - 1) = _
  simp [direction_smul p hρ, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
end Poincare.Manifold.kG.bYl
end
end
section
set_option autoImplicit true
noncomputable section
open Set Metric
namespace Poincare.Topology
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem jVo (hdim : 1 < Module.rank ℝ E) {r : ℝ}
    (hr : 0 < r) : IsPreconnected {x : E | r ≤ ‖x‖} := by
  have himage : (fun p : ℝ × E => p.1 • p.2) ''
      (Ici r ×ˢ sphere (0 : E) 1) = {x : E | r ≤ ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      have hv' : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr.le.trans ht), hv'] using ht
    · intro hx
      have hx0 : ‖x‖ ≠ 0 := ne_of_gt (hr.trans_le hx)
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · simp [norm_smul, inv_mul_cancel₀ hx0]
      · simp [smul_smul, mul_inv_cancel₀ hx0]
  rw [← himage]
  exact (isPreconnected_Ici.prod (isPreconnected_sphere hdim 0 1)).image _ (by fun_prop)
theorem zuw [Nontrivial E]
    (hdim : 1 < Module.rank ℝ E) {S A B : Set E} (hS : Qf S)
    (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint A B)
    (hcover : A ∪ B = Sᶜ) :
    (Bornology.IsBounded A ∧ ¬Bornology.IsBounded B) ∨
      (Bornology.IsBounded B ∧ ¬Bornology.IsBounded A) := by
  obtain ⟨r, hr, hSr⟩ := hS.isBounded.subset_ball_lt 0 (0 : E)
  have abY : {x : E | r ≤ ‖x‖} ⊆ A ∪ B := by
    intro x hx
    rw [hcover]
    intro hxS
    have hxr : ‖x‖ < r := by simpa [mem_ball, dist_zero_right] using hSr hxS
    exact (not_le_of_gt hxr) hx
  have b0i : ¬(Bornology.IsBounded A ∧ Bornology.IsBounded B) := by
    rintro ⟨hAb, hBb⟩
    apply NormedSpace.unbounded_univ ℝ E
    simpa [hcover] using hS.isBounded.union (hAb.union hBb)
  rcases (jVo hdim hr).subset_or_subset hA hB hdisj abY with hCA | hCB
  · have hBb : Bornology.IsBounded B := by
      apply (isBounded_ball : Bornology.IsBounded (ball (0 : E) r)).subset
      intro x hxB
      simp only [mem_ball, dist_zero_right]
      by_contra hxr
      exact Set.disjoint_left.mp hdisj (hCA (le_of_not_gt hxr)) hxB
    exact Or.inr ⟨hBb, fun hAb => b0i ⟨hAb, hBb⟩⟩
  · have hAb : Bornology.IsBounded A := by
      apply (isBounded_ball : Bornology.IsBounded (ball (0 : E) r)).subset
      intro x hxA
      simp only [mem_ball, dist_zero_right]
      by_contra hxr
      exact Set.disjoint_left.mp hdisj hxA (hCB (le_of_not_gt hxr))
    exact Or.inl ⟨hAb, fun hBb => b0i ⟨hAb, hBb⟩⟩
theorem ioj
    {S A B : Set (Qi ℝ (Fin 3))} (hS : Qf S)
    (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint A B)
    (hcover : A ∪ B = Sᶜ) :
    (Bornology.IsBounded A ∧ ¬Bornology.IsBounded B) ∨
      (Bornology.IsBounded B ∧ ¬Bornology.IsBounded A) := by
  apply zuw (E := Qi ℝ (Fin 3))
    (by rw [← Module.finrank_eq_rank]; simp) hS hA hB hdisj hcover
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set Topology
namespace Poincare.Topology
variable {Y X : Type*} [Qa Y] [Qr Y]
  [Qa X] {r : ℝ} (hr : 0 < r) {U : Set X}
  (e : (Y × Ioo (-r) r) ≃ₜ U)
include hr
theorem gxY :
    IsConnected ((fun z => (e z : X)) '' {z | (z.2 : ℝ) < 0}) := by
  have hc : IsConnected {t : Ioo (-r) r | (t : ℝ) < 0} := by
    have h := (isConnected_Ioo (neg_lt_zero.mpr hr)).preimage_of_isOpenMap
      (f := (Subtype.val : Ioo (-r) r → ℝ)) Subtype.val_injective
      isOpen_Ioo.isOpenMap_subtype_val (by
        intro t ht
        exact ⟨⟨t, ht.1, ht.2.trans hr⟩, rfl⟩)
    convert h using 1
    ext t
    exact (and_iff_right t.property.1).symm
  have hset : {z : Y × Ioo (-r) r | (z.2 : ℝ) < 0} =
      univ ×ˢ {t : Ioo (-r) r | (t : ℝ) < 0} := by ext z; simp
  rw [hset]
  exact (isConnected_univ.prod hc).image _
    (continuous_subtype_val.comp e.continuous).continuousOn
theorem gxZ :
    IsConnected ((fun z => (e z : X)) '' {z | 0 < (z.2 : ℝ)}) := by
  have hc : IsConnected {t : Ioo (-r) r | 0 < (t : ℝ)} := by
    have h := (isConnected_Ioo hr).preimage_of_isOpenMap
      (f := (Subtype.val : Ioo (-r) r → ℝ)) Subtype.val_injective
      isOpen_Ioo.isOpenMap_subtype_val (by
        intro t ht
        exact ⟨⟨t, (neg_lt_zero.mpr hr).trans ht.1, ht.2⟩, rfl⟩)
    convert h using 1
    ext t
    exact (and_iff_left t.property.2).symm
  have hset : {z : Y × Ioo (-r) r | 0 < (z.2 : ℝ)} =
      univ ×ˢ {t : Ioo (-r) r | 0 < (t : ℝ)} := by ext z; simp
  rw [hset]
  exact (isConnected_univ.prod hc).image _
    (continuous_subtype_val.comp e.continuous).continuousOn
omit [Qr Y] in
theorem gx0 (y : Y) :
    (e (y, ⟨0, by constructor <;> linarith⟩) : X) ∈
      closure ((fun z => (e z : X)) '' {z | (z.2 : ℝ) < 0}) := by
  apply mem_closure_image (continuous_subtype_val.comp e.continuous).continuousAt
  have hset : {z : Y × Ioo (-r) r | (z.2 : ℝ) < 0} =
      univ ×ˢ {t : Ioo (-r) r | (t : ℝ) < 0} := by ext z; simp
  rw [hset]
  rw [closure_prod_eq, closure_univ]
  refine ⟨mem_univ _, ?_⟩
  apply IsOpenMap.preimage_closure_subset_closure_preimage
    (isOpen_Ioo : IsOpen (Ioo (-r) r)).isOpenMap_subtype_val (s := Iio (0 : ℝ))
  change (0 : ℝ) ∈ closure (Iio 0)
  rw [closure_Iio]
  exact (le_rfl : (0 : ℝ) ≤ 0)
omit [Qr Y] in
theorem gx1 (y : Y) :
    (e (y, ⟨0, by constructor <;> linarith⟩) : X) ∈
      closure ((fun z => (e z : X)) '' {z | 0 < (z.2 : ℝ)}) := by
  apply mem_closure_image (continuous_subtype_val.comp e.continuous).continuousAt
  have hset : {z : Y × Ioo (-r) r | 0 < (z.2 : ℝ)} =
      univ ×ˢ {t : Ioo (-r) r | 0 < (t : ℝ)} := by ext z; simp
  rw [hset]
  rw [closure_prod_eq, closure_univ]
  refine ⟨mem_univ _, ?_⟩
  apply IsOpenMap.preimage_closure_subset_closure_preimage
    (isOpen_Ioo : IsOpen (Ioo (-r) r)).isOpenMap_subtype_val (s := Ioi (0 : ℝ))
  change (0 : ℝ) ∈ closure (Ioi 0)
  rw [closure_Ioi]
  exact (le_rfl : (0 : ℝ) ≤ 0)
end Poincare.Topology
end
section
open Set
namespace Poincare.Topology
variable {X : Type*} [Qa X]
theorem j47 [T2Space X] {Y K : Set X}
    (hY : IsClopen Y) (isd : Qf Y)
    (hK : Qf K) (hKY : K ⊆ Y)
    (l7 : closure (interior K) = K) :
    Qf (Y \ interior K) ∧
      interior (Y \ interior K) = Y \ K ∧
      closure (interior (Y \ interior K)) = Y \ interior K ∧
      frontier (Y \ interior K) = frontier K := by
  have hL : Qf (Y \ interior K) := isd.diff isOpen_interior
  have hLi : interior (Y \ interior K) = Y \ K := by
    rw [sdiff_eq, interior_inter, hY.isOpen.interior_eq, interior_compl, l7]
    rfl
  have hclosure : closure (Y \ K) = Y \ interior K := by
    have hinter : closure (Y ∩ Kᶜ) = Y ∩ closure Kᶜ := by
      apply Subset.antisymm
      · simpa only [hY.isClosed.closure_eq] using
          (closure_inter_subset (s := Y) (t := Kᶜ))
      · exact hY.isOpen.inter_closure
    simpa only [sdiff_eq, closure_compl] using hinter
  refine ⟨hL, hLi, by rw [hLi, hclosure], ?_⟩
  rw [hL.isClosed.frontier_eq, hLi, hK.isClosed.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨hxY, hxi⟩, hx⟩
    refine ⟨?_, hxi⟩
    by_contra hxK
    exact hx ⟨hxY, hxK⟩
  · rintro ⟨hxK, hxi⟩
    exact ⟨⟨hKY hxK, hxi⟩, fun hx => hx.2 hxK⟩
theorem zuv {Y K D : Set X}
    (f2D : Y \ D ⊆ interior K) : Y \ interior K ⊆ D := by
  intro x hx
  by_contra hxD
  exact hx.2 (f2D ⟨hx.1, hxD⟩)
end Poincare.Topology
end
section
set_option autoImplicit true
open Set Topology
namespace Poincare.Topology
variable {X : Type*} [Qa X] [Qr X]
  [Qv X]
omit [Qr X] [Qv X] in
theorem qnp {A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hdis : Disjoint A B)
    (hconn : IsPreconnected A) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = A := by
  apply Subset.antisymm
  · rcases isPreconnected_connectedComponentIn.subset_or_subset hA hB hdis
      (connectedComponentIn_subset (A ∪ B) x) with h | h
    · exact h
    · exact False.elim (Set.disjoint_left.mp hdis hx
        (h (mem_connectedComponentIn (Or.inl hx))))
  · exact hconn.subset_connectedComponentIn hx subset_union_left
theorem eSw {A U : Set X}
    (hA : IsOpen A) (hU : IsOpen U) (hAU : IsConnected (A ∩ U))
    (cW : frontier A ⊆ U) (hne : A ≠ univ) : IsConnected A := by
  have nZ (x : X) (hx : x ∈ A) :
      (connectedComponentIn A x ∩ U).Nonempty := by
    by_contra hn
    have hdis : connectedComponentIn A x ⊆ Uᶜ := by
      intro y hy hyU
      exact hn ⟨y, hy, hyU⟩
    have f2E : closure (connectedComponentIn A x) ⊆ Uᶜ :=
      closure_minimal hdis hU.isClosed_compl
    have ctP : closure (connectedComponentIn A x) ⊆ A := by
      intro y hy
      have cl5 : y ∈ closure A :=
        closure_mono (connectedComponentIn_subset A x) hy
      by_contra hyA
      exact f2E hy (cW ⟨cl5, fun hi => hyA (interior_subset hi)⟩)
    have hclosed : IsClosed (connectedComponentIn A x) := by
      apply isClosed_of_closure_subset
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx)) ctP
    have hall : connectedComponentIn A x = univ :=
      (show IsClopen (connectedComponentIn A x) from
        ⟨hclosed, hA.connectedComponentIn⟩).eq_univ
          ⟨x, mem_connectedComponentIn hx⟩
    apply hne
    exact Set.eq_univ_of_univ_subset (hall ▸ connectedComponentIn_subset A x)
  obtain ⟨a, ha, haU⟩ := hAU.nonempty
  have hEq : connectedComponentIn A a = A := by
    apply Subset.antisymm (connectedComponentIn_subset A a)
    intro x hx
    obtain ⟨y, hy, hyU⟩ := nZ x hx
    have hsub : A ∩ U ⊆ connectedComponentIn A y :=
      hAU.isPreconnected.subset_connectedComponentIn
        ⟨connectedComponentIn_subset A x hy, hyU⟩ inter_subset_left
    have hay : a ∈ connectedComponentIn A x := by
      rw [connectedComponentIn_eq hy]
      exact hsub ⟨ha, haU⟩
    rw [← connectedComponentIn_eq hay]
    exact mem_connectedComponentIn hx
  rw [← hEq]
  exact isConnected_connectedComponentIn_iff.mpr ha
end Poincare.Topology
end
section
set_option autoImplicit true
open Set Function Topology
namespace Poincare.Topology
noncomputable def deT (r t : ℝ) : ℝ := max (-(1 / 2 : ℝ)) (min (1 / 2) (t / r))
theorem qnm (r : ℝ) : Qg (deT r) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const r))
@[simp] theorem moP (r : ℝ) : deT r 0 = 0 := by
  norm_num [deT]
theorem zup {r t : ℝ} (hr : 0 < r) :
    0 < deT r t ↔ 0 < t := by
  simp [deT, div_pos_iff_of_pos_right hr]
theorem zuq {r t : ℝ} (hr : 0 < r) :
    deT r t < 0 ↔ t < 0 := by
  have hdiv : t / r < 0 ↔ t < 0 := by
    rw [div_lt_iff₀ hr, zero_mul]
  simp [deT, hdiv]
theorem zur {r t : ℝ} (hr : 0 < r) :
    deT r t = 0 ↔ t = 0 := by
  unfold deT
  constructor
  · intro h
    have ht : t / r = 0 := by
      rcases le_total (1 / 2 : ℝ) (t / r) with hle | hle
      · rw [min_eq_left hle] at h
        norm_num at h
      · rw [min_eq_right hle] at h
        rcases le_total (-(1 / 2 : ℝ)) (t / r) with hge | hge
        · rwa [max_eq_right hge] at h
        · rw [max_eq_left hge] at h
          norm_num at h
    exact (div_eq_zero_iff.mp ht).resolve_right hr.ne'
  · rintro rfl
    norm_num
private theorem zus :
    (((-(1 / 2) : ℝ)) : Qt (1 : ℝ)) = ((1 / 2 : ℝ) : Qt (1 : ℝ)) := by
  have h := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2 : ℝ))
  norm_num at h ⊢
  exact h.symm
theorem zut {Y X : Type*} [Qa Y] [CompactSpace Y]
    [Qr Y] [Qa X] [T2Space X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (r : ℝ) (hr : 0 < r) {U : Set X}
    (hU : IsOpen U) (e : (Y × Ioo (-r) r) ≃ₜ U) :
    ∃ f : C(X, ℝ),
      (∀ (y : Y) (t : Ioo (-r) r),
        f (e (y, t) : X) = deT r t) ∧
      ∀ x, f x = 0 ↔
        x ∈ range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X)) := by
  classical
  let t₀ : Ioo (-r) r := ⟨0, neg_lt_zero.mpr hr, hr⟩
  let : T2Space (Y × Ioo (-r) r) := e.symm.t2Space
  let q : Y × Ioo (-r) r → Qt (1 : ℝ) :=
    fun z => (deT r z.2 : Qt (1 : ℝ)) - ((1 / 2 : ℝ) : Qt (1 : ℝ))
  have hq : Qg q :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
      ((qnm r).comp (continuous_subtype_val.comp continuous_snd))).sub
      continuous_const
  have hK : Qf ((Subtype.val : Ioo (-r) r → ℝ) ⁻¹' Icc (-r / 2) (r / 2)) := by
    apply IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
    rintro t ⟨ht₁, ht₂⟩
    exact ⟨⟨t, by constructor <;> linarith⟩, rfl⟩
  have hsupp : Qj q := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hK)
    rintro ⟨y, t⟩ ht
    refine ⟨mem_univ _, ?_⟩
    by_contra h
    apply ht
    simp only [mem_preimage, mem_Icc, not_and_or, not_le] at h
    dsimp [q, deT]
    rcases h with h | h
    · have htr : (t : ℝ) / r ≤ -(1 / 2 : ℝ) := by
        apply (div_le_iff₀ hr).mpr
        linarith
      rw [min_eq_right (by linarith : (t : ℝ) / r ≤ (1 / 2 : ℝ)), max_eq_left htr]
      exact sub_eq_zero.mpr zus
    · have htr : (1 / 2 : ℝ) ≤ (t : ℝ) / r := by
        apply (le_div_iff₀ hr).mpr
        linarith
      rw [min_eq_left htr, max_eq_right (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
      exact sub_self _
  let qU : U → Qt (1 : ℝ) := q ∘ e.symm
  have hqU : Qg qU := hq.comp e.symm.continuous
  have zuu : Qj qU := hsupp.comp_homeomorph e.symm
  let Q : C(X, Qt (1 : ℝ)) :=
    ⟨fun x => Subtype.val.extend qU 0 x + ((1 / 2 : ℝ) : Qt (1 : ℝ)),
      (HasCompactSupport.continuous_extend_zero hU hqU zuu).add continuous_const⟩
  have hQ (z : Y × Ioo (-r) r) : Q (e z : X) = (deT r z.2 : Qt (1 : ℝ)) := by
    dsimp [Q]
    rw [Subtype.val_injective.extend_apply]
    dsimp [qU, q]
    rw [e.symm_apply_apply, sub_add_cancel]
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨f, ⟨hf₀, hf⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    Q (e (y₀, t₀) : X) 0 (by rw [hQ]; simp [t₀])
  have oA (z : Y × Ioo (-r) r) : f (e z : X) = deT r z.2 := by
    let : Qw (Ioo (-r) r) := Subtype.preconnectedSpace isPreconnected_Ioo
    apply congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (f.continuous.comp (continuous_subtype_val.comp e.continuous))
      ((qnm r).comp (continuous_subtype_val.comp continuous_snd))
      (by funext w; exact (congr_fun hf (e w : X)).trans (hQ w))
      (y₀, t₀) (by simpa [t₀] using hf₀)) z
  refine ⟨f, fun y t => oA (y, t), ?_⟩
  intro x
  constructor
  · intro hzero
    have hxU : x ∈ U := by
      by_contra hxU
      have hQx : Q x = ((1 / 2 : ℝ) : Qt (1 : ℝ)) := by
        dsimp [Q]
        rw [Function.extend_apply' _ _ _ (by simpa using hxU)]
        simp
      have kF : ((1 / 2 : ℝ) : Qt (1 : ℝ)) = 0 := by
        rw [← hQx, ← congr_fun hf x]
        change ((f x : ℝ) : Qt (1 : ℝ)) = 0
        rw [hzero]
        rfl
      have hh := (AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp kF
      norm_num at hh
    let z := e.symm ⟨x, hxU⟩
    have hz : f x = deT r z.2 := by simpa [z] using oA z
    have hzt : z.2 = t₀ := Subtype.ext ((zur hr).mp (hz.symm.trans hzero))
    refine ⟨z.1, ?_⟩
    change (e (z.1, t₀) : X) = x
    rw [← hzt]
    exact congr_arg Subtype.val (e.apply_symm_apply ⟨x, hxU⟩)
  · rintro ⟨y, rfl⟩
    rw [oA]
    exact moP r
end Poincare.Topology
end
section
open Set
namespace Homeomorph
theorem abyC
    {X : Type*} [Qa X] (b : Icc (0 : ℝ) 1 ≃ₜ X)
    {f : Icc (0 : ℝ) 1 → X} (hf : Qg f)
    (hzero : f ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = b ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    (hone : f ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = b ⟨1, ⟨zero_le_one, le_rfl⟩⟩) :
    Function.Surjective f := by
  let g : Icc (0 : ℝ) 1 → ℝ := fun t => b.symm (f t)
  have hg : Qg g := continuous_subtype_val.comp (b.symm.continuous.comp hf)
  have aLD : g ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 := by
    simp only [g, hzero, b.symm_apply_apply]
  have m3h : g ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = 1 := by
    simp only [g, hone, b.symm_apply_apply]
  have hcover : Icc (0 : ℝ) 1 ⊆ range g :=
    (isPreconnected_range hg).Icc_subset
      ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, aLD⟩
      ⟨⟨1, ⟨zero_le_one, le_rfl⟩⟩, m3h⟩
  intro x
  obtain ⟨t, ht⟩ := hcover (b.symm x).property
  exact ⟨t, b.symm.injective (Subtype.ext ht)⟩
end Homeomorph
end
section
open Set
namespace PoincareMT.aY
theorem abvq
    {E X : Type*} [Qa E] [Qa X]
    {D B : Set E} {Y F : Set X} {g : E → X}
    (hB : IsClosed B) (hBD : B ⊆ interior D)
    (hg : Qh g D) (hgY : MapsTo g D Y)
    (fill : C(B, Y))
    (lW : ∀ (x : B), (x : E) ∈ frontier B → (fill x : X) = g x)
    (kO : ∀ x : B, (fill x : X) ∉ F) :
    ∃ g' : E → X, Qh g' D ∧ MapsTo g' D Y ∧
      (∀ x : B, g' x = (fill x : X)) ∧ EqOn g' g Bᶜ ∧
      EqOn g' g (frontier D) ∧ D ∩ g' ⁻¹' F = (D ∩ g ⁻¹' F) \ B := by
  classical
  let f : E → X := fun x => if hx : x ∈ B then (fill ⟨x, hx⟩ : X) else g x
  have hf (x : B) : f x = (fill x : X) := by simp only [f, dif_pos x.property]
  have hfB : Qh f B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : B.domRestrict f = fun x : B => (fill x : X) := funext hf
    rw [heq]
    exact continuous_subtype_val.comp fill.continuous
  let g' : E → X := B.piecewise f g
  have hval (x : B) : g' x = (fill x : X) := by
    rw [show g' x = f x from piecewise_eq_of_mem B f g x.property]
    exact hf x
  have hout : EqOn g' g Bᶜ := fun x hx => piecewise_eq_of_notMem B f g hx
  have hcont : Qh g' D := by
    apply ContinuousOn.piecewise
    · intro x hx
      exact (hf ⟨x, hB.frontier_subset hx.2⟩).trans
        (lW ⟨x, hB.frontier_subset hx.2⟩ hx.2)
    · rw [hB.closure_eq]
      exact hfB.mono inter_subset_right
    · exact hg.mono inter_subset_left
  refine ⟨g', hcont, ?_, hval, hout, ?_, ?_⟩
  · intro x hx
    by_cases hxB : x ∈ B
    · rw [hval ⟨x, hxB⟩]
      exact (fill ⟨x, hxB⟩).property
    · rw [hout hxB]
      exact hgY hx
  · intro x hx
    apply hout
    intro hxB
    exact hx.2 (hBD hxB)
  · ext x
    by_cases hxB : x ∈ B
    · have hnot : g' x ∉ F := by rw [hval ⟨x, hxB⟩]; exact kO ⟨x, hxB⟩
      simp only [mem_inter_iff, mem_preimage, mem_sdiff, hxB, hnot, and_false, not_true_eq_false]
    · simp only [mem_inter_iff, mem_preimage, mem_sdiff, hxB, not_false_eq_true,
        and_true, show g' x = g x from hout hxB]
theorem abu3
    {E X : Type*} [Qa E] [Qa X]
    {D B : Set E} {Y F : Set X} {g : E → X}
    (hB : IsClosed B) (hBD : B ⊆ interior D)
    (hg : Qh g D) (hgY : MapsTo g D Y)
    (fill : C(B, Y))
    (lW : ∀ (x : B), (x : E) ∈ frontier B → (fill x : X) = g x)
    (kO : ∀ x : B, (fill x : X) ∉ F)
    {S : Set (Set E)} (hS : S.Finite) (hdisj : S.PairwiseDisjoint id)
    {s : Set E} (hs : s ∈ S) (hinter : B ∩ (⋃ t ∈ S, t) = s)
    (hcover : D ∩ g ⁻¹' F = ⋃ t ∈ S, t) :
    ∃ g' : E → X, Qh g' D ∧ MapsTo g' D Y ∧
      (∀ x : B, g' x = (fill x : X)) ∧ EqOn g' g Bᶜ ∧
      EqOn g' g (frontier D) ∧ D ∩ g' ⁻¹' F = ⋃ t ∈ S \ {s}, t ∧
      (S \ {s}).Finite ∧ (S \ {s}).PairwiseDisjoint id ∧
      (S \ {s}).ncard = S.ncard - 1 ∧ (S \ {s}).ncard < S.ncard := by
  obtain ⟨g', hg', e3R, aAc, hout, cW, aHl⟩ :=
    abvq hB hBD hg hgY fill lW kO
  have hunion : (⋃ t ∈ S, t) \ B = ⋃ t ∈ S \ {s}, t := by
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
      refine mem_iUnion₂.mpr ⟨t, ⟨ht, ?_⟩, hxt⟩
      intro hts
      have hxs : x ∈ s := hts ▸ hxt
      exact hxB (hinter.superset hxs).1
    · intro hx
      obtain ⟨t, ⟨ht, hts⟩, hxt⟩ := mem_iUnion₂.mp hx
      have hxS : x ∈ ⋃ t ∈ S, t := mem_iUnion₂.mpr ⟨t, ht, hxt⟩
      refine ⟨hxS, fun hxB => ?_⟩
      have hxs := hinter.subset ⟨hxB, hxS⟩
      exact Set.disjoint_left.mp (hdisj ht hs (fun heq => hts heq)) hxt hxs
  refine ⟨g', hg', e3R, aAc, hout, cW, ?_, hS.sdiff, ?_,
    ncard_sdiff_singleton_of_mem hs, ncard_sdiff_singleton_lt_of_mem hs hS⟩
  · rw [aHl, hcover, hunion]
  · intro t ht u hu htu
    exact hdisj ht.1 hu.1 htu
end PoincareMT.aY
end
section
open Set Metric unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abuU
    {B s : Set V2} (a : D ≃ₜ B) (hsB : s ⊆ B)
    (lW : ∀ x : D, (a x : V2) ∈ s ↔ (x : V2) ∈ Q)
    (c : C(s × I, V2)) (hc : Topology.IsEmbedding c)
    (hbase : ∀ u : s, c (u, 0) = u)
    (hout : ∀ (u : s) (t : I), 0 < (t : ℝ) → c (u, t) ∉ B) :
    ∃ c' : C(Q × I, V2),
      (∀ (u : Q) (t : I), c' (u, t) =
        c (⟨a ⟨u, sphere_subset_closedBall u.property⟩,
          (lW _).mpr u.property⟩, t)) ∧
      Topology.IsEmbedding c' ∧
      (∀ u : Q, c' (u, 0) = a ⟨u, sphere_subset_closedBall u.property⟩) ∧
      range c' = range c ∧
      (∀ t : I, range (fun u : Q => c' (u, t)) = range (fun u : s => c (u, t))) ∧
      (∀ (u : Q) (t : I), 0 < (t : ℝ) → c' (u, t) ∉ B) ∧
      (∀ W : Set V2, range c' ⊆ W ↔ range c ⊆ W) ∧
      ∀ E : Set V2, frontier E ⊆ range (fun u : Q => c' (u, 1)) ↔
        frontier E ⊆ range (fun u : s => c (u, 1)) := by
  let r : Q ≃ₜ s := {
    toFun := fun u => ⟨a ⟨u, sphere_subset_closedBall u.property⟩, (lW _).mpr u.property⟩
    invFun := fun v => ⟨a.symm ⟨v, hsB v.property⟩, (lW _).mp (by
      simpa only [a.apply_symm_apply] using v.property)⟩
    left_inv := fun u => by
      apply Subtype.ext
      change (a.symm (a ⟨u, sphere_subset_closedBall u.property⟩) : V2) = u
      exact congrArg (fun x : D => (x : V2))
        (a.symm_apply_apply ⟨u, sphere_subset_closedBall u.property⟩)
    right_inv := fun v => by
      apply Subtype.ext
      change (a (a.symm ⟨v, hsB v.property⟩) : V2) = v
      exact congrArg (fun x : B => (x : V2)) (a.apply_symm_apply ⟨v, hsB v.property⟩)
    continuous_toFun := by
      exact (continuous_subtype_val.comp (a.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
    continuous_invFun := by
      exact (continuous_subtype_val.comp (a.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  let rprod : Q × I ≃ₜ s × I := r.prodCongr (Homeomorph.refl I)
  let c' : C(Q × I, V2) := c.comp ⟨rprod, rprod.continuous⟩
  have hrange : range c' = range c := by
    exact rprod.surjective.range_comp c
  have oW (t : I) : range (fun u : Q => c' (u, t)) =
      range (fun u : s => c (u, t)) := r.surjective.range_comp (fun u => c (u, t))
  refine ⟨c', fun _ _ => rfl, hc.comp rprod.isEmbedding,
    fun u => hbase (r u), hrange, oW, fun u t ht => hout (r u) t ht, ?_, ?_⟩
  · intro W
    rw [hrange]
  · intro E
    rw [oW]
end PoincareMT.aY
end
section
namespace PoincareMT.aY.Wall
def bwV (klY : List ℕ) : ℕ :=
  (klY.map fun g => 2 * g - 1).sum
theorem abuc {kept klY : List ℕ} (h : kept.Sublist klY) :
    bwV kept ≤ bwV klY := by
  exact (h.map (fun g => 2 * g - 1)).sum_le_sum (fun _ _ => Nat.zero_le _)
end PoincareMT.aY.Wall
end
section
open Set unitInterval
namespace AffineMap
theorem rgv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ t : I, lineMap a b (t : ℝ) ≠ 0) ∨
      ∃ r : I, 0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧
        (r : ℝ) = a / (a - b) ∧
        ((a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a)) ∧
        (∀ t : ℝ, lineMap a b t = 0 ↔ t = (r : ℝ)) ∧
        (∀ t : ℝ, t < r → 0 < a * lineMap a b t) ∧
        ∀ t : ℝ, (r : ℝ) < t → 0 < b * lineMap a b t := by
  classical
  by_cases hz : ∃ r : I, lineMap a b (r : ℝ) = 0
  · obtain ⟨r, hr⟩ := hz
    have hr0 : (r : ℝ) ≠ 0 := by
      intro h
      rw [h, lineMap_apply_zero] at hr
      exact ha hr
    have hr1 : (r : ℝ) ≠ 1 := by
      intro h
      rw [h, lineMap_apply_one] at hr
      exact hb hr
    have hrl : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 hr0.symm
    have hru : (r : ℝ) < 1 := lt_of_le_of_ne r.property.2 hr1
    have heq : (1 - (r : ℝ)) * a + (r : ℝ) * b = 0 := by
      simpa only [lineMap_apply_ring] using hr
    have hop : (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a) := by
      rcases lt_or_gt_of_ne ha with ha | ha
      · left
        refine ⟨ha, ?_⟩
        by_contra h
        have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hru) ha
        have atw := mul_nonpos_of_nonneg_of_nonpos hrl.le (le_of_not_gt h)
        linarith
      · right
        refine ⟨?_, ha⟩
        by_contra h
        have hpos := mul_pos (sub_pos.mpr hru) ha
        have hnonneg := mul_nonneg hrl.le (le_of_not_gt h)
        linarith
    have hab : a ≠ b := by rcases hop with h | h <;> linarith
    have xg (t : ℝ) : lineMap a b t = (t - (r : ℝ)) * (b - a) := by
      rw [lineMap_apply_ring]
      nlinarith [heq]
    have hroot : (r : ℝ) = a / (a - b) := by
      apply (eq_div_iff (sub_ne_zero.mpr hab)).mpr
      nlinarith [heq]
    refine Or.inr ⟨r, hrl, hru, hroot, hop, ?_, ?_, ?_⟩
    · intro t
      rw [xg, mul_eq_zero, or_iff_left (sub_ne_zero.mpr hab.symm), sub_eq_zero]
    · intro t ht
      rw [xg]
      rcases hop with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact mul_pos_of_neg_of_neg ha
          (mul_neg_of_neg_of_pos (sub_neg.mpr ht) (by linarith))
      · exact mul_pos ha (mul_pos_of_neg_of_neg (sub_neg.mpr ht) (by linarith))
    · intro t ht
      rw [xg]
      rcases hop with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact mul_pos hb (mul_pos (sub_pos.mpr ht) (by linarith))
      · exact mul_pos_of_neg_of_neg hb
          (mul_neg_of_pos_of_neg (sub_pos.mpr ht) (by linarith))
  · exact Or.inl fun t ht => hz ⟨t, ht⟩
end AffineMap
namespace OpenPartialHomeomorph
theorem abBe
    {X V : Type*} [Qa X] [Qa V] [AddCommGroup V] [Module ℝ V]
    (B : Qe X V) (f : I → X) {F : Set X}
    (hsource : ∀ t, f t ∈ B.source)
    (w8 : ∀ t : I, B (f t) = AffineMap.lineMap (B (f 0)) (B (f 1)) (t : ℝ))
    (h0 : f 0 ∉ F) (h1 : f 1 ∉ F)
    (lC : Disjoint B.source F ∨ ∃ ell : V →ᴬ[ℝ] ℝ,
      ∀ y ∈ B.source, y ∈ F ↔ ell (B y) = 0) :
    f ⁻¹' F = ∅ ∨ ∃ (r : I) (ell : V →ᴬ[ℝ] ℝ),
      0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧ f ⁻¹' F = {r} ∧
      (∀ y ∈ B.source, y ∈ F ↔ ell (B y) = 0) ∧
      (r : ℝ) = ell (B (f 0)) / (ell (B (f 0)) - ell (B (f 1))) ∧
      ((ell (B (f 0)) < 0 ∧ 0 < ell (B (f 1))) ∨
        (ell (B (f 1)) < 0 ∧ 0 < ell (B (f 0)))) ∧
      (∀ t : I, ell (B (f t)) = 0 ↔ t = r) ∧
      (∀ t : I, (t : ℝ) < r → 0 < ell (B (f 0)) * ell (B (f t))) ∧
      ∀ t : I, (r : ℝ) < t → 0 < ell (B (f 1)) * ell (B (f t)) := by
  rcases lC with hdis | ⟨ell, hell⟩
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact disjoint_left.mp hdis (hsource t) ht
  · have ceA : ell (B (f 0)) ≠ 0 := fun h => h0 ((hell _ (hsource 0)).mpr h)
    have dQh : ell (B (f 1)) ≠ 0 := fun h => h1 ((hell _ (hsource 1)).mpr h)
    have ju (t : I) : ell (B (f t)) =
        AffineMap.lineMap (ell (B (f 0))) (ell (B (f 1))) (t : ℝ) := by
      rw [w8]
      exact ell.toAffineMap.apply_lineMap _ _ _
    rcases AffineMap.rgv ceA dQh with hnone |
      ⟨r, hr0, hr1, hroot, hop, hzero, aeP, aw7⟩
    · left
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hnone t ((ju t).symm.trans ((hell _ (hsource t)).mp ht))
    · have hzero' (t : I) : ell (B (f t)) = 0 ↔ t = r := by
        rw [ju, hzero]
        exact Subtype.val_injective.eq_iff
      have aHl : f ⁻¹' F = {r} := by
        ext t
        exact (hell _ (hsource t)).trans (hzero' t)
      refine Or.inr ⟨r, ell, hr0, hr1, aHl, hell, hroot, hop, hzero', ?_, ?_⟩
      · intro t ht
        rw [ju t]
        exact aeP t ht
      · intro t ht
        rw [ju t]
        exact aw7 t ht
end OpenPartialHomeomorph
end
section
namespace SimpleGraph
theorem rgr
    {V : Type*} (G T : SimpleGraph V) (hTG : T ≤ G) (hT : T.Connected)
    (e : G.edgeSet) (he : e.val ∉ T.edgeSet) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ e.val ∈ c.edges ∧
      ∀ f ∈ c.edges, f ∈ T.edgeSet ∨ f = e.val := by
  classical
  rcases e with ⟨e, heG⟩
  induction e using Sym2.ind with
  | h u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp heG
    obtain ⟨p, hp⟩ := (hT v u).exists_isPath
    let q := p.mapLe hTG
    have gLk : s(u, v) ∉ q.edges := by
      rw [Walk.edges_mapLe_eq_edges]
      exact fun h => he (p.edges_subset_edgeSet h)
    refine ⟨u, Walk.cons huv q,
      (Walk.cons_isCycle_iff q huv).mpr ⟨hp.mapLe hTG, gLk⟩, ?_, ?_⟩
    · simp
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inr rfl
      · apply Or.inl
        exact p.edges_subset_edgeSet ((Walk.edges_mapLe_eq_edges hTG p) ▸ hf)
end SimpleGraph
end
section
open Set
namespace Set
theorem abvB
    {E : Type*} {S₀ S₁ N D d₀ r₀ d₁ r₁ : Set E} {h : E → ℝ} {beta : ℝ}
    (hDN : D ⊆ N) (hS₀ : S₀ ⊆ D) (hS₁ : S₁ ⊆ D)
    (hc₀ : (N ∩ {x | beta ≤ h x}) ∩ S₀ = d₀)
    (hc₁ : (N ∩ {x | beta ≤ h x}) ∩ S₁ = d₁)
    (bnG : d₀ ∪ d₁ = D ∩ {x | beta ≤ h x})
    (hr₀ : r₀ = d₀ ∩ {x | h x = beta})
    (hr₁ : r₁ = d₁ ∩ {x | h x = beta}) :
    ((S₀ \ (d₀ \ r₀)) ∪ (S₁ \ (d₁ \ r₁))) ∪
        (((N ∩ {x | h x = beta}) ∪ (D ∩ {x | beta ≤ h x})) \
          ((d₀ \ r₀) ∪ (d₁ \ r₁))) =
      ((S₀ ∪ S₁) ∩ {x | h x ≤ beta}) ∪ (N ∩ {x | h x = beta}) := by
  have hcap (S d r : Set E) (hSD : S ⊆ D)
      (hc : (N ∩ {x | beta ≤ h x}) ∩ S = d)
      (hr : r = d ∩ {x | h x = beta}) :
      S \ (d \ r) = S ∩ {x | h x ≤ beta} := by
    ext x
    constructor
    · rintro ⟨hxS, hxnot⟩
      refine ⟨hxS, ?_⟩
      change h x ≤ beta
      apply le_of_not_gt
      intro cfY
      have hxd : x ∈ d := hc.subset ⟨⟨hDN (hSD hxS), cfY.le⟩, hxS⟩
      apply hxnot
      refine ⟨hxd, ?_⟩
      intro hxr
      exact cfY.ne' (hr.subset hxr).2
    · rintro ⟨hxS, caF⟩
      refine ⟨hxS, ?_⟩
      rintro ⟨hxd, hxnot⟩
      exact hxnot (hr.symm.subset
        ⟨hxd, le_antisymm caF (hc.symm.subset hxd).1.2⟩)
  have ahi :
      ((N ∩ {x | h x = beta}) ∪ (D ∩ {x | beta ≤ h x})) \
          ((d₀ \ r₀) ∪ (d₁ \ r₁)) = N ∩ {x | h x = beta} := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxnot⟩
      · exact hx
      · rcases bnG.symm.subset hx with hxd | hxd
        · have hxr : x ∈ r₀ := by
            by_contra hn
            exact hxnot (Or.inl ⟨hxd, hn⟩)
          exact ⟨hDN hx.1, (hr₀.subset hxr).2⟩
        · have hxr : x ∈ r₁ := by
            by_contra hn
            exact hxnot (Or.inr ⟨hxd, hn⟩)
          exact ⟨hDN hx.1, (hr₁.subset hxr).2⟩
    · intro hx
      refine ⟨Or.inl hx, ?_⟩
      rintro (⟨hxd, hxnot⟩ | ⟨hxd, hxnot⟩)
      · exact hxnot (hr₀.symm.subset ⟨hxd, hx.2⟩)
      · exact hxnot (hr₁.symm.subset ⟨hxd, hx.2⟩)
  rw [hcap S₀ d₀ r₀ hS₀ hc₀ hr₀, hcap S₁ d₁ r₁ hS₁ hc₁ hr₁, ahi,
    union_inter_distrib_right]
end Set
end
section
namespace Equiv.Perm
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem abC6 (f : Perm α)
    (hf : ∀ x, f x ≠ x) :
    f.cycleType.card = Nat.card (Quotient (SameCycle.setoid f)) := by
  classical
  let g : Quotient (SameCycle.setoid f) → f.cycleFactorsFinset :=
    Quotient.lift (fun x => ⟨f.cycleOf x,
      cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hf x))⟩)
      (fun _ _ h => Subtype.ext h.cycleOf_eq)
  have hgi : Function.Injective g := by
    intro x y h
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        apply Quotient.sound
        exact (sameCycle_iff_cycleOf_eq_of_mem_support
          (mem_support.mpr (hf x)) (mem_support.mpr (hf y))).mpr (congrArg Subtype.val h)
  have hgs : Function.Surjective g := by
    intro c
    obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
    refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
    exact (cycle_is_cycleOf hx c.property).symm
  have hc := Nat.card_congr (Equiv.ofBijective g ⟨hgi, hgs⟩)
  simpa [cycleType] using hc.symm
theorem abCP (f : Perm α)
    (hf : ∀ x, f x ≠ x) :
    sign f = (-1 : ℤˣ) ^ (Fintype.card α + Nat.card (Quotient (SameCycle.setoid f))) := by
  have hs : f.support = Finset.univ := by
    ext x
    simp [mem_support, hf x]
  rw [sign_of_cycleType, sum_cycleType, hs, Finset.card_univ,
    abC6 f hf]
end Equiv.Perm
end
section
open Set
namespace Set
variable {X : Type*} [Qa X] {P L U : Set X}
theorem b2Z (hLP : L ⊆ P)
    (hL : IsOpen ((Subtype.val : P → X) ⁻¹' L)) :
    ∃ U : Set X, IsOpen U ∧ L = P ∩ U := by
  obtain ⟨U, hU, hUL⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hL
  refine ⟨U, hU, ?_⟩
  ext x
  constructor
  · intro hxL
    refine ⟨hLP hxL, ?_⟩
    have hx : (⟨x, hLP hxL⟩ : P) ∈ (Subtype.val : P → X) ⁻¹' L := hxL
    rw [← hUL] at hx
    exact hx
  · rintro ⟨hxP, hxU⟩
    have hx : (⟨x, hxP⟩ : P) ∈ (Subtype.val : P → X) ⁻¹' U := hxU
    rw [hUL] at hx
    exact hx
theorem iL1 (hU : IsOpen U) (hL : L = P ∩ U) :
    interior L = L ∩ interior P := by
  rw [hL, interior_inter, hU.interior_eq]
  ext x
  exact ⟨fun hx => ⟨⟨interior_subset hx.1, hx.2⟩, hx.1⟩,
    fun hx => ⟨hx.2, hx.1.2⟩⟩
theorem b20 (hP : IsClosed P) (hL : IsClosed L)
    (hU : IsOpen U) (hLU : L = P ∩ U) :
    frontier L = L ∩ frontier P := by
  have hLP : L ⊆ P := by
    rw [hLU]
    exact inter_subset_left
  rw [hL.frontier_eq, hP.frontier_eq,
    iL1 hU hLU]
  ext x
  constructor
  · rintro ⟨hxL, hxnot⟩
    exact ⟨hxL, hLP hxL, fun fxn => hxnot ⟨hxL, fxn⟩⟩
  · rintro ⟨hxL, _, hxnot⟩
    exact ⟨hxL, fun hx => hxnot hx.2⟩
theorem bnk (hP : Qf P)
    {x : X} (hxP : x ∈ P) : Qf (connectedComponentIn P x) := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  rw [connectedComponentIn_eq_image hxP]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
theorem bNc [Qv P]
    {x : X} (hxP : x ∈ P) :
    IsOpen ((Subtype.val : P → X) ⁻¹' connectedComponentIn P x) := by
  rw [connectedComponentIn_eq_image hxP,
    preimage_image_eq _ Subtype.coe_injective]
  exact isOpen_connectedComponent
end Set
end
section
open Set
namespace Set
theorem abtW
    {X : Type*} [Qa X] {C L R : Set X}
    (hL : IsClosed L) (hR : IsClosed R) (hLC : L ⊆ C)
    (hRC : R ⊆ interior C) {f : X → ℝ} (hf : Qh f C) {beta : ℝ}
    (wD : R = (C \ interior L) ∩ {y | beta ≤ f y}) :
    frontier R ⊆ ((C \ interior L) ∩ {y | f y = beta}) ∪
        (frontier L ∩ {y | beta ≤ f y}) ∧
      frontier (L ∪ R) ⊆ (frontier L ∩ {y | f y ≤ beta}) ∪
        ((C \ interior L) ∩ {y | f y = beta}) := by
  have hmem (y : X) : y ∈ R ↔ y ∈ C \ interior L ∧ beta ≤ f y := by
    rw [wD]
    rfl
  let O := interior C ∩ f ⁻¹' Ioi beta
  have hO : IsOpen O :=
    (hf.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Ioi
  have hOU : O ⊆ L ∪ R := by
    intro y hy
    by_cases hyL : y ∈ L
    · exact Or.inl hyL
    · exact Or.inr ((hmem y).mpr
        ⟨⟨interior_subset hy.1, fun hi => hyL (interior_subset hi)⟩, le_of_lt hy.2⟩)
  have hOR : O ∩ Lᶜ ⊆ R := by
    intro y hy
    exact (hmem y).mpr
      ⟨⟨interior_subset hy.1.1, fun hi => hy.2 (interior_subset hi)⟩, le_of_lt hy.1.2⟩
  have m16 : O ⊆ interior (L ∪ R) := interior_maximal hOU hO
  have abDH : O ∩ Lᶜ ⊆ interior R :=
    interior_maximal hOR (hO.inter hL.isOpen_compl)
  constructor
  · intro x hx
    have hxR : x ∈ R := hR.frontier_subset hx
    have hxmem := (hmem x).mp hxR
    by_cases heq : f x = beta
    · exact Or.inl ⟨hxmem.1, heq⟩
    · have tW : beta < f x := lt_of_le_of_ne hxmem.2 (Ne.symm heq)
      by_cases hxL : x ∈ L
      · exact Or.inr ⟨⟨subset_closure hxL, hxmem.1.2⟩, hxmem.2⟩
      · exact False.elim (hx.2 (abDH ⟨⟨hRC hxR, tW⟩, hxL⟩))
  · intro x hx
    by_cases hxR : x ∈ R
    · have hxmem := (hmem x).mp hxR
      have heq : f x = beta := by
        by_contra hne
        have tW : beta < f x := lt_of_le_of_ne hxmem.2 (Ne.symm hne)
        exact hx.2 (m16 ⟨hRC hxR, tW⟩)
      exact Or.inr ⟨hxmem.1, heq⟩
    · have hxL : x ∈ frontier L := by
        rcases frontier_union_subset L R hx with hxL | hxR'
        · exact hxL.1
        · exact False.elim (hxR (hR.frontier_subset hxR'.2))
      have cQ : f x ≤ beta := by
        by_contra hn
        exact hxR ((hmem x).mpr
          ⟨⟨hLC (hL.frontier_subset hxL), hxL.2⟩, (lt_of_not_ge hn).le⟩)
      exact Or.inl ⟨hxL, cQ⟩
end Set
end
section
open Set
namespace Set
variable {X : Type*} [Qa X] {P R : Set X}
theorem f5F
    (hP : IsClosed P) (hR : IsClosed R) (hB : frontier R ⊆ interior P) :
    frontier (P ∩ R) = frontier R ∪ (frontier P ∩ R) := by
  rw [(hP.inter hR).frontier_eq, hR.frontier_eq, hP.frontier_eq, interior_inter]
  ext x
  constructor
  · rintro ⟨⟨hxP, hxR⟩, hxnot⟩
    by_cases dhA : x ∈ interior R
    · exact Or.inr ⟨⟨hxP, fun fxn => hxnot ⟨fxn, dhA⟩⟩, hxR⟩
    · exact Or.inl ⟨hxR, dhA⟩
  · rintro (⟨hxR, dhA⟩ | ⟨⟨hxP, fxn⟩, hxR⟩)
    · have hxB : x ∈ frontier R := hR.frontier_eq.symm ▸ ⟨hxR, dhA⟩
      exact ⟨⟨interior_subset (hB hxB), hxR⟩, fun h => dhA h.2⟩
    · exact ⟨⟨hxP, hxR⟩, fun h => fxn h.1⟩
theorem m0B
    (hB : frontier R ⊆ interior P) : frontier P ∩ R ⊆ interior R := by
  intro x hx
  exact (mem_interior_iff_notMem_frontier hx.2).mpr fun hxB => hx.1.2 (hB hxB)
theorem rdN
    (hB : frontier R ⊆ interior P) : Disjoint (frontier R) (frontier P ∩ R) := by
  apply disjoint_left.mpr
  intro x hxB hx
  exact hx.1.2 (hB hxB)
theorem m0G
    (hB : frontier R ⊆ interior P) :
    interior ((Subtype.val : R → X) ⁻¹' P) =
      (Subtype.val : R → X) ⁻¹' interior P := by
  apply Subset.antisymm
  · intro x hx
    change (x : X) ∈ interior P
    by_contra fxn
    have dhA : (x : X) ∈ interior R :=
      (mem_interior_iff_notMem_frontier x.property).mpr fun hxB => fxn (hB hxB)
    obtain ⟨U, hU, hUeq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp
      (isOpen_interior : IsOpen (interior ((Subtype.val : R → X) ⁻¹' P)))
    have hxU : (x : X) ∈ U := by
      change x ∈ (Subtype.val : R → X) ⁻¹' U
      rw [hUeq]
      exact hx
    have hUP : U ∩ interior R ⊆ P := by
      intro y hy
      have hyR : y ∈ R := interior_subset hy.2
      have fnY : (⟨y, hyR⟩ : R) ∈
          interior ((Subtype.val : R → X) ⁻¹' P) := by
        rw [← hUeq]
        exact hy.1
      have hyP : (⟨y, hyR⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' P :=
        interior_subset fnY
      exact hyP
    exact fxn (interior_maximal hUP (hU.inter isOpen_interior) ⟨hxU, dhA⟩)
  · exact preimage_interior_subset_interior_preimage continuous_subtype_val
theorem rdO
    (hP : IsClosed P) (hB : frontier R ⊆ interior P) :
    frontier ((Subtype.val : R → X) ⁻¹' P) =
      (Subtype.val : R → X) ⁻¹' frontier P := by
  rw [(hP.preimage continuous_subtype_val).frontier_eq,
    m0G hB, hP.frontier_eq]
  rfl
end Set
end
section
open Set
namespace Set
variable {X : Type*} [Qa X] {K L R S : Set X}
theorem iQp
    (x : R) (hx : (x : X) ∈ interior R) :
    x ∈ interior ((Subtype.val : R → X) ⁻¹' L) ↔ (x : X) ∈ interior L := by
  constructor
  · intro dTD
    obtain ⟨U, hU, hUeq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp
      (isOpen_interior : IsOpen (interior ((Subtype.val : R → X) ⁻¹' L)))
    have hxU : (x : X) ∈ U := by
      change x ∈ (Subtype.val : R → X) ⁻¹' U
      rw [hUeq]
      exact dTD
    have hUL : U ∩ interior R ⊆ L := by
      intro y hy
      have fnY : (⟨y, interior_subset hy.2⟩ : R) ∈
          interior ((Subtype.val : R → X) ⁻¹' L) := by
        rw [← hUeq]
        exact hy.1
      have hyL : (⟨y, interior_subset hy.2⟩ : R) ∈
          (Subtype.val : R → X) ⁻¹' L := interior_subset fnY
      exact hyL
    exact interior_maximal hUL (hU.inter isOpen_interior) ⟨hxU, hx⟩
  · exact fun h => preimage_interior_subset_interior_preimage continuous_subtype_val h
theorem abtS
    (hKL : K ⊆ L) (hLR : L ⊆ R) (x : R)
    (hx : x ∈ interior ((Subtype.val : R → X) ⁻¹' K)) :
    ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧
      ∀ y ∈ U, y ∈ L ↔ y ∈ R := by
  obtain ⟨U, hU, hUeq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp
    (isOpen_interior : IsOpen (interior ((Subtype.val : R → X) ⁻¹' K)))
  refine ⟨U, hU, ?_, ?_⟩
  · change x ∈ (Subtype.val : R → X) ⁻¹' U
    rw [hUeq]
    exact hx
  · intro y hy
    refine ⟨fun hyL => hLR hyL, ?_⟩
    intro hyR
    have fnY : (⟨y, hyR⟩ : R) ∈
        interior ((Subtype.val : R → X) ⁻¹' K) := by
      rw [← hUeq]
      exact hy
    have hyK : (⟨y, hyR⟩ : R) ∈
        (Subtype.val : R → X) ⁻¹' K := interior_subset fnY
    exact hKL hyK
theorem abtR
    (hR : IsClosed R) (hL : IsClosed L) (hLR : L ⊆ R)
    (hS : S ⊆ interior R)
    (aHb : (Subtype.val : R → X) ⁻¹' frontier R ⊆
      interior ((Subtype.val : R → X) ⁻¹' L))
    (cW : frontier ((Subtype.val : R → X) ⁻¹' L) =
      (Subtype.val : R → X) ⁻¹' S) :
    frontier L = frontier R ∪ S := by
  ext x
  constructor
  · intro hx
    have hxL : x ∈ L := hL.frontier_subset hx
    have hxR : x ∈ R := hLR hxL
    by_cases dhA : x ∈ interior R
    · have dTD : (⟨x, hxR⟩ : R) ∈
          frontier ((Subtype.val : R → X) ⁻¹' L) := by
        rw [(hL.preimage continuous_subtype_val).frontier_eq]
        refine ⟨hxL, ?_⟩
        intro hi
        exact hx.2 ((iQp
          (⟨x, hxR⟩ : R) dhA).mp hi)
      exact Or.inr (cW.subset dTD)
    · left
      rw [hR.frontier_eq]
      exact ⟨hxR, dhA⟩
  · rintro (hxB | hxS)
    · have hxR : x ∈ R := hR.frontier_subset hxB
      have dTD : (⟨x, hxR⟩ : R) ∈ (Subtype.val : R → X) ⁻¹' L :=
        interior_subset (aHb (show (⟨x, hxR⟩ : R) ∈
          (Subtype.val : R → X) ⁻¹' frontier R from hxB))
      have hxL : x ∈ L := dTD
      exact ⟨subset_closure hxL, fun hi => hxB.2 (interior_mono hLR hi)⟩
    · have hxR : x ∈ R := interior_subset (hS hxS)
      have dTD : (⟨x, hxR⟩ : R) ∈
          frontier ((Subtype.val : R → X) ⁻¹' L) := by
        rw [cW]
        exact hxS
      have hxL : x ∈ L := (hL.preimage continuous_subtype_val).frontier_subset dTD
      exact ⟨subset_closure hxL, fun hi => dTD.2
        (preimage_interior_subset_interior_preimage continuous_subtype_val hi)⟩
end Set
end
section
open Set
namespace PoincareMT.aY
theorem abuf
    {X E : Type*} [Qa X] {C L R : Set X}
    (hL : IsClosed L) (hLC : L ⊆ C) {F : X → E} {g : E → X}
    (hgF : LeftInvOn g F C) {N D : Set E}
    (hN : N = F '' (C \ interior L)) (hD : D = F '' frontier L)
    {h : E → ℝ} {beta : ℝ}
    (hnew : frontier R = ((C \ interior L) ∩ {y | h (F y) = beta}) ∪
      (frontier L ∩ {y | beta ≤ h (F y)}))
    (hunion : frontier (L ∪ R) = (frontier L ∩ {y | h (F y) ≤ beta}) ∪
      ((C \ interior L) ∩ {y | h (F y) = beta})) :
    frontier R = g '' ((N ∩ {z | h z = beta}) ∪ (D ∩ {z | beta ≤ h z})) ∧
      frontier (L ∪ R) =
        g '' ((D ∩ {z | h z ≤ beta}) ∪ (N ∩ {z | h z = beta})) := by
  have hfilter (S : Set X) (hSC : S ⊆ C) (T : Set E) :
      g '' (F '' S ∩ T) = S ∩ F ⁻¹' T := by
    have hleft : LeftInvOn g F S := hgF.mono hSC
    have hright : LeftInvOn F g (F '' S) := hleft.rightInvOn_image
    calc
      g '' (F '' S ∩ T) = g '' (T ∩ F '' S) := by rw [inter_comm]
      _ = F ⁻¹' T ∩ g '' (F '' S) := hright.image_inter'
      _ = S ∩ F ⁻¹' T := by rw [hleft.image_image, inter_comm]
  have oW : g '' (N ∩ {z | h z = beta}) =
      (C \ interior L) ∩ {y | h (F y) = beta} := by
    rw [hN]
    exact hfilter _ sdiff_subset _
  have tW : g '' (D ∩ {z | beta ≤ h z}) =
      frontier L ∩ {y | beta ≤ h (F y)} := by
    rw [hD]
    exact hfilter _ (hL.frontier_subset.trans hLC) _
  have nW : g '' (D ∩ {z | h z ≤ beta}) =
      frontier L ∩ {y | h (F y) ≤ beta} := by
    rw [hD]
    exact hfilter _ (hL.frontier_subset.trans hLC) _
  constructor
  · rw [image_union, oW, tW]
    exact hnew
  · rw [image_union, nW, oW]
    exact hunion
end PoincareMT.aY
end
section
open Set
namespace Set
variable {X : Type*} [Qa X] {R C K F : Set X}
theorem abDe
    (hBC : frontier R ⊆ C) : R \ C = interior R \ C := by
  ext x
  constructor
  · intro hx
    exact ⟨(mem_interior_iff_notMem_frontier hx.1).mpr
      (fun hf => hx.2 (hBC hf)), hx.2⟩
  · intro hx
    exact ⟨interior_subset hx.1, hx.2⟩
theorem eiM (hC : IsClosed C)
    (hBC : frontier R ⊆ C) (hFR : F ⊆ R)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) =
      (Subtype.val : R → X) ⁻¹' F)
    (cW : frontier K = frontier R ∪ F) :
    IsOpen (R \ C) ∧ F ⊆ R \ C ∧ (R \ C) ∩ frontier K = F := by
  have hopen : IsOpen (R \ C) := by
    rw [abDe hBC]
    exact isOpen_interior.sdiff hC
  have hFY : F ⊆ R \ C := by
    intro x hx
    refine ⟨hFR hx, ?_⟩
    intro hxC
    have hi : (⟨x, hFR hx⟩ : R) ∈
        interior ((Subtype.val : R → X) ⁻¹' K) := aHb hxC
    have hf : (⟨x, hFR hx⟩ : R) ∈
        frontier ((Subtype.val : R → X) ⁻¹' K) := by
      rw [hrel]
      exact hx
    exact Set.disjoint_left.mp disjoint_interior_frontier hi hf
  refine ⟨hopen, hFY, ?_⟩
  ext x
  rw [cW]
  constructor
  · rintro ⟨hxY, hxB | hxF⟩
    · exact False.elim (hxY.2 (hBC hxB))
    · exact hxF
  · intro hxF
    exact ⟨hFY hxF, Or.inr hxF⟩
end Set
end
section
open Set
namespace PoincareMT.aY
theorem m1N
    {X : Type*} [Qa X] {R C F : Set X}
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (x : (R \ C : Set X)) (p : Path x x) (hp : ∀ t, (p t : X) ∈ F) :
    Nonempty (p.Homotopy (Path.refl x)) := by
  let v : (R \ C : Set X) → R := fun y => ⟨y, y.property.1⟩
  have hv : Qg v := continuous_subtype_val.subtype_mk _
  let q : Path (v x) (v x) := p.map hv
  obtain ⟨H, hH⟩ := hloops (v x) q (fun t => hp t)
  let G : p.Homotopy (Path.refl x) :=
    { toFun := fun z => ⟨(H z : X), (H z).property, hH z⟩
      continuous_toFun :=
        (continuous_subtype_val.comp H.continuous).subtype_mk _
      map_zero_left := by
        intro t
        apply Subtype.ext
        exact congrArg (Subtype.val : R → X) (H.apply_zero t)
      map_one_left := by
        intro t
        apply Subtype.ext
        exact congrArg (Subtype.val : R → X) (H.apply_one t)
      prop' := by
        intro t s hs
        apply Subtype.ext
        exact congrArg (Subtype.val : R → X) (H.eq_fst t hs) }
  exact ⟨G⟩
end PoincareMT.aY
end
section
open Set
namespace AffineBasis
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
private theorem abx9 [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ E) (i : ι) (v : E) :
    e.det (Function.update e i v) = e.coord i v := by
  have jU : e.det.toMultilinearMap.toLinearMap e i = e.coord i := by
    apply e.ext
    intro k
    by_cases hki : k = i
    · subst k
      simp [MultilinearMap.toLinearMap_apply, Module.Basis.det_self,
        Module.Basis.coord_apply]
    · change e.det (Function.update e i (e k)) = e.coord i (e k)
      rw [e.det.map_update_self e (Ne.symm hki)]
      simp [Module.Basis.coord_apply, hki]
  exact congrArg (fun L : E →ₗ[ℝ] ℝ => L v) jU
theorem abya [Finite ι] (b : AffineBasis ι ℝ E)
    (i j : ι) (hij : i ≠ j) (T : E →ᵃ[ℝ] E)
    (hfix : ∀ k, k ≠ i → T (b k) = b k) :
    LinearMap.det T.linear = b.coord i (T (b i)) := by
  classical
  let := Fintype.ofFinite ι
  let e := b.basisOf j
  let ii : {k : ι // k ≠ j} := ⟨i, hij⟩
  have jU : (b.coord i).linear = e.coord ii := by
    apply e.ext
    intro k
    calc
      (b.coord i).linear (e k) = b.coord i (b k.val) - b.coord i (b j) := by
        simpa only [e, basisOf_apply, vsub_eq_sub] using
          (b.coord i).linearMap_vsub (b k.val) (b j)
      _ = if i = k.val then 1 else 0 := by
        rw [b.coord_apply_ne hij, sub_zero, b.coord_apply]
      _ = e.coord ii (e k) := by
        by_cases hik : i = k.val
        · have hk : k = ii := Subtype.ext hik.symm
          subst k
          simp [ii, Module.Basis.coord_apply]
        · have hki : k ≠ ii := fun h => hik (congrArg Subtype.val h).symm
          simp [hik, hki, Module.Basis.coord_apply]
  have acg : T.linear ∘ e = Function.update e ii (T.linear (e ii)) := by
    funext k
    by_cases hki : k = ii
    · subst k
      simp
    · rw [Function.update_of_ne hki]
      simp only [Function.comp_apply, e, basisOf_apply]
      rw [T.linearMap_vsub, hfix j (Ne.symm hij)]
      rw [hfix k.val (fun h => hki (Subtype.ext h))]
  calc
    LinearMap.det T.linear = e.det (T.linear ∘ e) := by
      rw [e.det_comp, e.det_self, mul_one]
    _ = e.coord ii (T.linear (e ii)) := by
      rw [acg, abx9]
    _ = b.coord i (T (b i)) := by
      rw [← jU]
      simp only [e, basisOf_apply, ii]
      rw [T.linearMap_vsub, hfix j (Ne.symm hij), (b.coord i).linearMap_vsub,
        b.coord_apply_ne hij]
      simp
end AffineBasis
end
section
open Set
namespace Path.Homotopic
theorem re4
    {X Y : Type*} [Qa X] [Qa Y]
    (H : X ≃ₜ Y) {a b : X} {p q : Path a b}
    (h : (p.map H.continuous).Homotopic (q.map H.continuous)) : p.Homotopic q := by
  obtain ⟨L⟩ := h
  refine ⟨{
    toFun := fun z => H.symm (L z)
    continuous_toFun := H.symm.continuous.comp L.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    exact (congrArg H.symm (L.map_zero_left t)).trans (H.symm_apply_apply _)
  · intro t
    exact (congrArg H.symm (L.map_one_left t)).trans (H.symm_apply_apply _)
  · intro t x hx
    exact (congrArg H.symm (L.prop t x hx)).trans (H.symm_apply_apply _)
theorem cast_refl {X : Type*} [Qa X] {a b : X} {p : Path a a}
    (h : p.Homotopic (Path.refl a)) (hab : b = a) :
    (p.cast hab hab).Homotopic (Path.refl b) := by
  subst b
  exact h
theorem re3
    {X : Type*} [Qa X] {S F : Set X} (hSF : S ⊆ F)
    (xO : ∀ x ∈ S, connectedComponentIn F x = S)
    {a b : S} {p q : Path a b}
    (h : (p.map (continuous_inclusion hSF)).Homotopic
      (q.map (continuous_inclusion hSF))) : p.Homotopic q := by
  obtain ⟨H⟩ := h
  let f : unitInterval × unitInterval → X := fun z => (H z : X)
  have hf : Qg f := continuous_subtype_val.comp H.continuous
  have ha : (a : X) ∈ range f := by
    refine ⟨(0, 0), ?_⟩
    exact congrArg Subtype.val ((H.map_zero_left 0).trans (p.map (continuous_inclusion hSF)).source)
  have hF : range f ⊆ F := by
    rintro _ ⟨z, rfl⟩
    exact (H z).property
  have hS : range f ⊆ S := by
    rw [← xO a a.property]
    exact (isPreconnected_range hf).subset_connectedComponentIn ha hF
  refine ⟨{
    toFun := fun z => ⟨H z, hS (mem_range_self z)⟩
    continuous_toFun := hf.subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    exact Subtype.ext (congrArg (fun y : F => (y : X)) (H.map_zero_left t))
  · intro t
    exact Subtype.ext (congrArg (fun y : F => (y : X)) (H.map_one_left t))
  · intro t x hx
    exact Subtype.ext (congrArg (fun y : F => (y : X)) (H.prop t x hx))
end Path.Homotopic
end
section
open Set
namespace Set
theorem abxX
    {X ι : Type*} [Qa X] [Finite ι]
    (S : ι → Set X) (hclosed : ∀ i, IsClosed (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j)) (i : ι) :
    IsOpen ((Subtype.val : (⋃ j, S j) → X) ⁻¹' S i) := by
  let A : Set X := ⋃ j : {j : ι // j ≠ i}, S j.val
  have hA : IsClosed A := isClosed_iUnion_of_finite fun j => hclosed j.val
  have heq : (Subtype.val : (⋃ j, S j) → X) ⁻¹' S i =
      ((Subtype.val : (⋃ j, S j) → X) ⁻¹' A)ᶜ := by
    ext x
    constructor
    · intro hx hxA
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxA
      exact disjoint_left.mp (hdisjoint (Ne.symm j.property)) hx hj
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp x.property
      by_cases hji : j = i
      · change (x : X) ∈ S i
        simpa only [hji] using hj
      · exact False.elim (hx (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩))
  rw [heq]
  exact (hA.preimage continuous_subtype_val).isOpen_compl
end Set
end
section
open Set Module
namespace AffineSubspace
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem kj4
    (A B : Qs ℝ E) {x : E} (hxA : x ∈ A) (hxB : x ∈ B) :
    finrank ℝ (A ⊓ B).direction + finrank ℝ (A ⊔ B).direction =
      finrank ℝ A.direction + finrank ℝ B.direction := by
  rw [direction_inf_of_mem hxA hxB, direction_sup_eq_sup_direction hxA hxB, add_comm]
  exact Submodule.finrank_sup_add_finrank_inf_eq A.direction B.direction
theorem f5w
    (A B : Qs ℝ E) {x : E} (hxA : x ∈ A) (hxB : x ∈ B)
  (hAB : A ⊔ B = ⊤) :
    finrank ℝ (A ⊓ B).direction + finrank ℝ E =
      finrank ℝ A.direction + finrank ℝ B.direction := by
  have h := A.kj4 B hxA hxB
  rw [hAB] at h
  rw [direction_top] at h
  simpa only [finrank_top] using h
theorem aape
    {s t : Set E} (hspan : affineSpan ℝ (s ∪ t) = ⊤)
    (hrank : finrank ℝ (affineSpan ℝ s).direction +
      finrank ℝ (affineSpan ℝ t).direction < finrank ℝ E) :
    Disjoint (convexHull ℝ s) (convexHull ℝ t) := by
  apply Set.disjoint_left.mpr
  intro x hxs hxt
  have hxA := convexHull_subset_affineSpan (s := s) hxs
  have hxB := convexHull_subset_affineSpan (s := t) hxt
  have hAB : affineSpan ℝ s ⊔ affineSpan ℝ t = ⊤ := by
    rw [← span_union]
    exact hspan
  have h := (affineSpan ℝ s).f5w
    (affineSpan ℝ t) hxA hxB hAB
  omega
end AffineSubspace
end
section
open Set
namespace AffineMap
theorem abhL
    {E : Type*} [Qb E] [Qd ℝ E]
    (ell : E →ᵃ[ℝ] ℝ) (hell : ell.linear ≠ 0) :
    ∃ A : Qs ℝ E,
      (A : Set E) = {x | ell x = 0} ∧ A.direction = ell.linear.ker := by
  obtain ⟨p, hp⟩ := (ell.linear_surjective_iff.mp (LinearMap.surjective hell)) 0
  refine ⟨AffineSubspace.mk' p ell.linear.ker, ?_, AffineSubspace.direction_mk' _ _⟩
  ext x
  change ell.linear (x - p) = 0 ↔ ell x = 0
  have hval : ell.linear (x - p) = ell x - ell p := ell.linearMap_vsub x p
  rw [hval, hp, sub_zero]
end AffineMap
namespace Homeomorph
theorem abhM
    {E : Type*} [Qb E] [Qd ℝ E]
    (H : E ≃ₜ E) (ell : E →ᵃ[ℝ] ℝ)
    (hdir : ∀ x, H x - x ∈ ell.linear.ker) (x : E) :
    ell (H x) = ell x := by
  have hz : ell.linear (H x - x) = 0 := hdir x
  have heq : ell.linear (H x - x) = ell (H x) - ell x :=
    ell.linearMap_vsub (H x) x
  exact sub_eq_zero.mp (heq.symm.trans hz)
end Homeomorph
end
section
open scoped BigOperators
namespace PoincareMT.aY.dO.Annuli
variable {C : Type*}
def dZc (r : Bool → Bool → C) : SimpleGraph C where
  Adj c d := c ≠ d ∧ ∃ b s, r b s = c ∧ r b (!s) = d
  symm := ⟨by
    rintro c d ⟨hne, b, s, hc, hd⟩
    exact ⟨hne.symm, b, !s, hd, by simpa using hc⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem abej
    (r : Bool → Bool → C) (hconn : (dZc r).Connected) :
    ∃ s t, r false s = r true t := by
  by_contra hnot
  have hne (s t : Bool) : r false s ≠ r true t :=
    fun h ↦ hnot ⟨s, t, h⟩
  have hadj {c d : C} (h : (dZc r).Adj c d) :
      (∃ s, r false s = c) ↔ ∃ s, r false s = d := by
    obtain ⟨_, b, s, rfl, rfl⟩ := h
    cases b
    · exact ⟨fun _ ↦ ⟨!s, rfl⟩, fun _ ↦ ⟨s, rfl⟩⟩
    · exact ⟨fun ⟨t, ht⟩ ↦ False.elim (hne t s ht),
        fun ⟨t, ht⟩ ↦ False.elim (hne t (!s) ht)⟩
  have coW {c d : C} (p : (dZc r).Walk c d) :
      (∃ s, r false s = c) ↔ ∃ s, r false s = d := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨p⟩ := hconn.preconnected (r false false) (r true false)
  obtain ⟨s, hs⟩ := (coW p).mp ⟨false, rfl⟩
  exact hne s false hs
open Classical in
noncomputable def cjf (r : Bool → Bool → C) (c : C) : Finset (Bool × Bool) :=
  Finset.univ.filter (fun z ↦ r z.1 z.2 = c)
theorem abdT [Fintype C]
    (r : Bool → Bool → C) (hconn : (dZc r).Connected)
    (hcover : ∀ c, ∃ b s, r b s = c) (χ : C → ℤ)
    (hbound : ∀ c, χ c ≤ 2 - ((cjf r c).card : ℤ))
    (mVC : ∀ c, (cjf r c).card = 1 → χ c ≠ 1)
    (ajC : 0 ≤ ∑ c, χ c) :
    (∀ c, χ c = 0) ∧ ∃ c s t, χ c = 0 ∧ r false s = c ∧ r true t = c ∧
      cjf r c = {(false, s), (true, t)} := by
  classical
  have mo (c : C) : 0 < (cjf r c).card := by
    obtain ⟨b, s, hbs⟩ := hcover c
    exact Finset.card_pos.mpr ⟨(b, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbs⟩⟩
  have atw (c : C) : χ c ≤ 0 := by
    have hb := hbound c
    have hp := mo c
    by_cases hcard : (cjf r c).card = 1
    · have hn := mVC c hcard
      omega
    · omega
  have hsum : ∑ c, χ c = 0 :=
    le_antisymm (Finset.sum_nonpos (fun c _ ↦ atw c)) ajC
  have hzero (c : C) : χ c = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun c _ ↦ atw c)).mp hsum c (Finset.mem_univ _)
  obtain ⟨s, t, hst⟩ := abej r hconn
  let c := r false s
  have hpair : {(false, s), (true, t)} ⊆ cjf r c := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst.symm⟩
  have hcard : (cjf r c).card ≤ 2 := by
    have hb := hbound c
    rw [hzero] at hb
    omega
  have heq : cjf r c = {(false, s), (true, t)} := by
    apply (Finset.eq_of_subset_of_card_le hpair ?_).symm
    have hne : (false, s) ≠ (true, t) := by
      intro h
      have := congrArg Prod.fst h
      cases this
    simpa only [Finset.card_pair hne] using hcard
  exact ⟨hzero, c, s, t, hzero c, rfl, hst.symm, heq⟩
end PoincareMT.aY.dO.Annuli
end
section
open scoped BigOperators
namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)
def bHc : SimpleGraph (V ⊕ G.edgeSet) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e => v ∈ e.val
    | Sum.inr e, Sum.inl v => v ∈ e.val
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩
theorem abkT {v w : V} (h : G.Reachable v w) :
    G.bHc.Reachable (Sum.inl v) (Sum.inl w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v w huv p ih =>
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    have hleft : G.bHc.Adj (Sum.inl u) (Sum.inr e) :=
      Sym2.mem_mk_left u v
    have hright : G.bHc.Adj (Sum.inr e) (Sum.inl v) :=
      Sym2.mem_mk_right u v
    exact hleft.reachable.trans (hright.reachable.trans ih)
theorem Connected.bHc (hG : G.Connected) :
    G.bHc.Connected := by
  let : Nonempty V := hG.nonempty
  have attached (x : V ⊕ G.edgeSet) :
      ∃ v : V, G.bHc.Reachable x (Sum.inl v) := by
    rcases x with v | e
    · exact ⟨v, Reachable.refl _⟩
    · have h : G.bHc.Adj (Sum.inr e) (Sum.inl e.val.out.1) :=
        Sym2.out_fst_mem e.val
      exact ⟨e.val.out.1, h.reachable⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨v, hx⟩ := attached x
  obtain ⟨w, hy⟩ := attached y
  exact hx.trans ((G.abkT (hG.preconnected v w)).trans hy.symm)
noncomputable def abkU :
    (Σ e : G.edgeSet, {v : V // v ∈ e.val}) ≃ G.bHc.edgeSet := by
  let f : (Σ e : G.edgeSet, {v : V // v ∈ e.val}) → G.bHc.edgeSet :=
    fun q => ⟨s(Sum.inl q.2.val, Sum.inr q.1), G.bHc.mem_edgeSet.mpr q.2.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨e, v⟩ ⟨d, w⟩ h
    have hval := congrArg Subtype.val h
    change s(Sum.inl v.val, Sum.inr e) = s(Sum.inl w.val, Sum.inr d) at hval
    rcases Sym2.eq_iff.mp hval with ⟨hvw, hed⟩ | ⟨hbad, _⟩
    · cases Sum.inr.inj hed
      have hvw' : v = w := Subtype.ext (Sum.inl.inj hvw)
      cases hvw'
      rfl
    · cases hbad
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | h x y =>
      have hxy := G.bHc.mem_edgeSet.mp hs
      rcases x with v | e <;> rcases y with w | d
      · exact hxy.elim
      · exact ⟨⟨d, ⟨v, hxy⟩⟩, rfl⟩
      · refine ⟨⟨e, ⟨w, hxy⟩⟩, Subtype.ext ?_⟩
        exact Sym2.eq_swap
      · exact hxy.elim
theorem abkV [Finite V] :
    Nat.card G.bHc.edgeSet = 2 * Nat.card G.edgeSet := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have aiS (e : G.edgeSet) : Nat.card {v : V // v ∈ e.val} = 2 := by
    calc
      _ = Nat.card (e.val.toFinset : Set V) := Nat.card_congr
        (Equiv.subtypeEquivRight (fun _ => Sym2.mem_toFinset.symm))
      _ = e.val.toFinset.card := by
        simp only [Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = 2 := Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
  rw [← Nat.card_congr G.abkU, Nat.card_sigma]
  simp only [aiS, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card, Nat.mul_comm]
theorem IsTree.bHc [Finite V] (hG : G.IsTree) :
    G.bHc.IsTree := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hcount := (isTree_iff_connected_and_card.mp hG).2
  apply isTree_iff_connected_and_card.mpr
  refine ⟨SimpleGraph.Connected.bHc G hG.connected, ?_⟩
  rw [G.abkV, Nat.card_sum]
  omega
end SimpleGraph
end
section
open Set Filter
open scoped Topology
namespace dO
theorem iU1
    {X Y : Type*} [Qa X] {A : Set X} (hA : IsClosed A)
    {f : X → Y} (hf : IsLocallyInjective (fun x : A => f x)) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn f (U ∩ A) := by
  by_cases hx : x ∈ A
  · obtain ⟨V, hV, hxV, hinj⟩ := hf ⟨x, hx⟩
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
    refine ⟨U, hU, hxV, ?_⟩
    intro y hy z hz heq
    exact congrArg Subtype.val (hinj (show (⟨y, hy.2⟩ : A) ∈ Subtype.val ⁻¹' U from hy.1)
      (show (⟨z, hz.2⟩ : A) ∈ Subtype.val ⁻¹' U from hz.1) heq)
  · refine ⟨Aᶜ, hA.isOpen_compl, hx, ?_⟩
    intro y hy
    exact (hy.1 hy.2).elim
theorem abiU
    {X Y : Type*} [Qa X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = univ)
    {f : X → Y}
    (hfA : IsLocallyInjective (fun x : A => f x))
    (hfB : IsLocallyInjective (fun x : B => f x))
    (mD : ∀ x ∈ A, ∀ y ∈ B, f x = f y → x = y) :
    IsLocallyInjective f := by
  intro x
  obtain ⟨U, hU, hxU, hiU⟩ := iU1 hA hfA x
  obtain ⟨V, hV, hxV, hiV⟩ := iU1 hB hfB x
  refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
  intro y hy z hz heq
  have caS : y ∈ A ∪ B := hcover.symm ▸ mem_univ y
  have fTT : z ∈ A ∪ B := hcover.symm ▸ mem_univ z
  rcases caS with hyA | hyB <;> rcases fTT with hzA | hzB
  · exact hiU ⟨hy.1, hyA⟩ ⟨hz.1, hzA⟩ heq
  · exact mD y hyA z hzB heq
  · exact (mD z hzA y hyB heq.symm).symm
  · exact hiV ⟨hy.2, hyB⟩ ⟨hz.2, hzB⟩ heq
theorem q86
    {X Y : Type*} [Qa X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) {f : X → Y}
    (hfA : IsLocallyInjective (fun x : A => f x))
    (hfB : IsLocallyInjective (fun x : B => f x))
    (mD : ∀ x ∈ A, ∀ y ∈ B, f x = f y → x = y) :
    IsLocallyInjective (fun x : ↥(A ∪ B) => f x) := by
  let A' : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  let B' : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  have hcover : A' ∪ B' = univ := by
    ext x
    exact iff_true_intro x.property
  apply abiU
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) hcover
  · let j : A' → A := fun x => ⟨x.1, x.2⟩
    exact hfA.comp_right
      (by fun_prop : Continuous j) (fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : A => (z : X)) h)))
  · let j : B' → B := fun x => ⟨x.1, x.2⟩
    exact hfB.comp_right
      (by fun_prop : Continuous j) (fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : B => (z : X)) h)))
  · intro x hx y hy heq
    exact Subtype.ext (mD x hx y hy heq)
theorem mXB
    {X Y : Type*} [Qa X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B) {f : X → Y}
    (hfA : IsLocallyInjective (fun x : A => f x))
    (hfB : IsLocallyInjective (fun x : B => f x)) :
    IsLocallyInjective (fun x : ↥(A ∪ B) => f x) := by
  intro x
  rcases x.property with hxA | hxB
  · obtain ⟨U, hU, hxU, hiU⟩ := iU1 hA hfA x
    refine ⟨Subtype.val ⁻¹' (U ∩ Bᶜ), (hU.inter hB.isOpen_compl).preimage continuous_subtype_val,
      ⟨hxU, Set.disjoint_left.mp hdis hxA⟩, ?_⟩
    intro y hy z hz heq
    exact Subtype.ext (hiU ⟨hy.1, y.property.resolve_right hy.2⟩
      ⟨hz.1, z.property.resolve_right hz.2⟩ heq)
  · obtain ⟨U, hU, hxU, hiU⟩ := iU1 hB hfB x
    refine ⟨Subtype.val ⁻¹' (U ∩ Aᶜ), (hU.inter hA.isOpen_compl).preimage continuous_subtype_val,
      ⟨hxU, Set.disjoint_right.mp hdis hxB⟩, ?_⟩
    intro y hy z hz heq
    exact Subtype.ext (hiU ⟨hy.1, y.property.resolve_left hy.2⟩
      ⟨hz.1, z.property.resolve_left hz.2⟩ heq)
theorem q87
    {X Y : Type*} [Qa X] [CompactSpace X] [T2Space X]
    [Qa Y] [T2Space Y] {f : X → Y}
    (hf : Qg f) (hlocal : IsLocallyInjective f) (x : X) :
    ∃ K : Set X, Qf K ∧ K ∈ 𝓝 x ∧
      Topology.IsEmbedding (fun y : K => f y) := by
  obtain ⟨U, hU, hxU, hiU⟩ := hlocal x
  obtain ⟨K, hxK, hK, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  refine ⟨K, hK.isCompact, hxK, ?_⟩
  exact (hf.comp continuous_subtype_val).isClosedEmbedding
    (fun y z h => Subtype.ext (hiU (hKU y.property) (hKU z.property) h)) |>.isEmbedding
end dO
end
section
namespace IsCoveringMap
variable {E X : Type*} [Qa E] [Qa X] {p : E → X}
theorem aa2i [ContractibleSpace X]
    (hp : Qx p) (hsurj : Function.Surjective p) :
    ∃ s : C(X, E), ∀ x, p (s x) = x := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
  obtain ⟨y₀, hy₀⟩ := hsurj x₀
  let f : C(X, E) := ContinuousMap.const X y₀
  have hzero : ∀ x, H.symm (0, x) = p (f x) :=
    fun x => (H.symm.apply_zero x).trans hy₀.symm
  let G := hp.liftHomotopy H.symm.toContinuousMap f hzero
  let s : C(X, E) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨s, fun x => ?_⟩
  exact (congrFun (hp.liftHomotopy_lifts H.symm.toContinuousMap f hzero) (1, x)).trans
    (H.symm.apply_one x)
theorem aa2k
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : Qx p) (hsurj : Function.Surjective p) :
    ∃ s : C(X, E), ∀ x, p (s x) = x := by
  classical
  let x₀ : X := Classical.arbitrary X
  obtain ⟨y₀, hy₀⟩ := hsurj x₀
  obtain ⟨s, ⟨_, hs⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ y₀ hy₀
  exact ⟨s, fun x => congrFun hs x⟩
theorem mEt [Qw E]
    (hp : Qx p) (s : C(X, E)) (hs : ∀ x, p (s x) = x) (x₀ : X) :
    Function.Injective p := by
  have heq : (fun y => s (p y)) = id := by
    apply hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
      (a := s x₀)
    · exact funext fun y => hs (p y)
    · exact congrArg s (hs x₀)
  have yQ : Function.LeftInverse s p := fun y => congrFun heq y
  exact yQ.injective
end IsCoveringMap
end
section
open Set
namespace cpC
variable {E X Y : Type*} [Qa E] [Qa X]
  [Qa Y]
abbrev Total (p : E → X) (f : Y → X) := {z : Y × E // f z.1 = p z.2}
def proj (p : E → X) (f : Y → X) : Total p f → Y := fun z => z.1.1
omit [Qa X] in
theorem continuous_proj (p : E → X) (f : Y → X) : Qg (proj p f) :=
  continuous_fst.comp continuous_subtype_val
def fiberHomeomorph (p : E → X) (f : Y → X) (y : Y) :
    (proj p f ⁻¹' {y}) ≃ₜ (p ⁻¹' {f y}) where
  toFun z := ⟨z.1.1.2, z.1.2.symm.trans (congrArg f z.2)⟩
  invFun e := ⟨⟨(y, e.1), e.2.symm⟩, rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext z.2.symm rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _
omit [Qa X] in
theorem iRa (p : E → X) (f : Y → X) (y : Y) :
    (proj p f ⁻¹' {y}).ncard = (p ⁻¹' {f y}).ncard :=
  ncard_congr' (fiberHomeomorph p f y).toEquiv
theorem isCoveringMap {p : E → X} (hp : Qx p)
    {f : Y → X} (hf : Qg f) : Qx (proj p f) := by
  intro y
  obtain ⟨hdisc, U, hyU, hU, _, H, hH⟩ := hp (f y)
  let : DiscreteTopology (p ⁻¹' {f y}) := hdisc
  let V : Set Y := f ⁻¹' U
  let L : (proj p f ⁻¹' V) → (p ⁻¹' U) := fun z =>
    ⟨z.1.1.2, by
      change p z.1.1.2 ∈ U
      rw [← z.1.2]
      exact z.2⟩
  have hL : Qg L :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let T : (proj p f ⁻¹' V) ≃ₜ V × (p ⁻¹' {f y}) :=
    { toFun := fun z => (⟨proj p f z, z.2⟩, (H (L z)).2)
      invFun := fun z =>
        ⟨⟨(z.1.1, (H.symm (⟨f z.1, z.1.2⟩, z.2) : E)), by
          have hh := hH (H.symm (⟨f z.1, z.1.2⟩, z.2))
          simpa only [H.apply_symm_apply] using hh⟩, z.1.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · have hbase : (⟨f (proj p f z), z.2⟩ : U) = (H (L z)).1 := by
            apply Subtype.ext
            exact z.1.2.trans (hH (L z)).symm
          change (H.symm (⟨f (proj p f z), z.2⟩, (H (L z)).2) : E) = z.1.1.2
          rw [hbase]
          exact congrArg Subtype.val (H.symm_apply_apply (L z))
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        · change (H (H.symm (⟨f z.1, z.1.2⟩, z.2))).2 = z.2
          rw [H.apply_symm_apply]
      continuous_toFun :=
        ((continuous_proj p f).comp continuous_subtype_val).subtype_mk _ |>.prodMk
          (continuous_snd.comp (H.continuous.comp hL))
      continuous_invFun := by
        fun_prop }
  have hV : IsOpen V := hU.preimage hf
  have heven : IsEvenlyCovered (proj p f) y (p ⁻¹' {f y}) :=
    ⟨hdisc, V, hyU, hV, hV.preimage (continuous_proj p f), T, fun _ => rfl⟩
  exact heven.to_isEvenlyCovered_preimage
end cpC
end
section
universe u v
open Set
namespace mZQ
noncomputable def abqB {E : Type v} {X : Type u} (p : E → X)
    (htwo : ∀ x, (p ⁻¹' {x}).ncard = 2) : E ≃ X × Fin 2 := by
  classical
  let e : ∀ x, (p ⁻¹' {x}) ≃ Fin 2 := fun x => by
    letI := (finite_of_ncard_ne_zero (by rw [htwo x]; decide)).fintype
    exact Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard _).trans (htwo x))
  exact (Equiv.sigmaPreimageEquiv p).symm.trans (Equiv.sigmaEquivProdOfEquiv e)
theorem abqC {X : Type u} (x : X) :
    ((Prod.fst : X × Fin 2 → X) ⁻¹' {x}).ncard = 2 := by
  let e : ((Prod.fst : X × Fin 2 → X) ⁻¹' {x}) ≃ Fin 2 :=
    { toFun := fun y => y.val.2
      invFun := fun b => ⟨(x, b), rfl⟩
      left_inv := fun y => Subtype.ext (Prod.ext y.property.symm rfl)
      right_inv := fun _ => rfl }
  change Nat.card ((Prod.fst : X × Fin 2 → X) ⁻¹' {x}) = 2
  rw [Nat.card_congr e, Nat.card_fin]
end mZQ
namespace IsCoveringMap
theorem q0J
    {E : Type v} {X : Type u} [Qa E] [Qa X]
    [T2Space E] [Qr E] {p : E → X} (hp : Qx p)
    (htwo : ∀ x, (p ⁻¹' {x}).ncard = 2) :
    ∃ t : Qa (X × Fin 2),
      letI := t
      ∃ H : (X × Fin 2) ≃ₜ E,
        (∀ z, p (H z) = z.1) ∧ T2Space (X × Fin 2) ∧
        Qr (X × Fin 2) ∧
        Qx (Prod.fst : X × Fin 2 → X) ∧
        ∀ x, ((Prod.fst : X × Fin 2 → X) ⁻¹' {x}).ncard = 2 := by
  let b := mZQ.abqB p htwo
  let : Qa (X × Fin 2) := b.symm.topologicalSpace
  let H : (X × Fin 2) ≃ₜ E := b.symm.homeomorph
  have hH (z : X × Fin 2) : p (H z) = z.1 := by
    exact congrArg Prod.fst (b.apply_symm_apply z)
  have hT2 : T2Space (X × Fin 2) := H.symm.t2Space
  have hconn : Qr (X × Fin 2) :=
    H.symm.surjective.connectedSpace H.symm.continuous
  have r8 : (p ∘ H) = (Prod.fst : X × Fin 2 → X) := funext hH
  have hcover : Qx (Prod.fst : X × Fin 2 → X) := by
    rw [← r8]
    exact hp.comp_homeomorph H
  exact ⟨inferInstance, H, hH, hT2, hconn, hcover, mZQ.abqC⟩
end IsCoveringMap
end
section
open Set
namespace PoincareMT.aY.dO
noncomputable def bBt {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) (jA : A → Y) (jB : B → Y) : (A ∪ B : Set E) → Y := by
  classical
  exact Sum.elim jA jB ∘ Equiv.Set.union hAB
theorem cja {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) (jA : A → Y) (jB : B → Y) (x : (A ∪ B : Set E)) (hx : (x : E) ∈ A) :
    bBt hAB jA jB x = jA ⟨x, hx⟩ := by
  classical
  simp only [bBt, Function.comp_apply, Equiv.Set.union_apply_left hAB hx,
    Sum.elim_inl]
theorem cwS {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) (jA : A → Y) (jB : B → Y) (x : (A ∪ B : Set E)) (hx : (x : E) ∈ B) :
    bBt hAB jA jB x = jB ⟨x, hx⟩ := by
  classical
  simp only [bBt, Function.comp_apply, Equiv.Set.union_apply_right hAB hx,
    Sum.elim_inr]
theorem c5d {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) (jA : A → Y) (jB : B → Y) :
    range (bBt hAB jA jB) = range jA ∪ range jB := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rcases x.property with hx | hx
    · exact Or.inl ⟨⟨x, hx⟩, (cja hAB jA jB x hx).symm⟩
    · exact Or.inr ⟨⟨x, hx⟩, (cwS hAB jA jB x hx).symm⟩
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨⟨x, Or.inl x.property⟩, cja hAB jA jB _ x.property⟩
    · exact ⟨⟨x, Or.inr x.property⟩, cwS hAB jA jB _ x.property⟩
theorem dYP {E Y : Type*} {A B : Set E}
    (hAB : Disjoint A B) {jA : A → Y} {jB : B → Y}
    (hA : Function.Injective jA) (hB : Function.Injective jB)
    (a6E : Disjoint (range jA) (range jB)) :
    Function.Injective (bBt hAB jA jB) := by
  intro x y h
  rcases x.property with hx | hx <;> rcases y.property with hy | hy
  · rw [cja hAB jA jB x hx, cja hAB jA jB y hy] at h
    exact Subtype.ext (congrArg (fun z : A ↦ (z : E)) (hA h))
  · rw [cja hAB jA jB x hx, cwS hAB jA jB y hy] at h
    exact False.elim (disjoint_left.mp a6E ⟨⟨x, hx⟩, rfl⟩ ⟨⟨y, hy⟩, h.symm⟩)
  · rw [cwS hAB jA jB x hx, cja hAB jA jB y hy] at h
    exact False.elim (disjoint_left.mp a6E ⟨⟨y, hy⟩, h.symm⟩ ⟨⟨x, hx⟩, rfl⟩)
  · rw [cwS hAB jA jB x hx, cwS hAB jA jB y hy] at h
    exact Subtype.ext (congrArg (fun z : B ↦ (z : E)) (hB h))
theorem dYQ {E Y X : Type*} {A B : Set E}
    (hAB : Disjoint A B) {jA : A → Y} {jB : B → Y} {f : E → X} {g : Y → X}
    (hA : ∀ x : A, g (jA x) = f x) (hB : ∀ x : B, g (jB x) = f x)
    (x : (A ∪ B : Set E)) : g (bBt hAB jA jB x) = f x := by
  rcases x.property with hx | hx
  · rw [cja hAB jA jB x hx]
    exact hA ⟨x, hx⟩
  · rw [cwS hAB jA jB x hx]
    exact hB ⟨x, hx⟩
theorem eCR
    {E Y X : Type*} {K : Set E} {D N : Set Y} {f : E → X} {g : Y → X}
    (j : K → Y) (hj : Function.Injective j)
    (hcover : range j ∪ N = D) (aas : ∀ x : K, g (j x) = f x)
    (af9 : ∀ z ∈ N, ∀ w ∈ D, g w = g z → w = z) :
    {v : Y × Y | v.1 ∈ D ∧ v.2 ∈ D ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
      (fun v : K × K ↦ (j v.1, j v.2)) ''
        {v : K × K | f v.1 = f v.2 ∧ (v.1 : E) ≠ v.2} := by
  ext v
  constructor
  · rintro ⟨hv0, hv1, heq, hne⟩
    have hn0 : v.1 ∉ N := fun hz ↦ hne (af9 v.1 hz v.2 hv1 heq.symm).symm
    have hn1 : v.2 ∉ N := fun hz ↦ hne (af9 v.2 hz v.1 hv0 heq)
    obtain ⟨x, hx⟩ := (hcover.symm.subset hv0).resolve_right hn0
    obtain ⟨y, hy⟩ := (hcover.symm.subset hv1).resolve_right hn1
    refine ⟨(x, y), ⟨?_, ?_⟩, Prod.ext hx hy⟩
    · rw [← aas, ← aas, hx, hy]
      exact heq
    · intro hxy
      exact hne (hx.symm.trans ((congrArg j (Subtype.ext hxy)).trans hy))
  · rintro ⟨⟨x, y⟩, ⟨heq, hne⟩, rfl⟩
    refine ⟨hcover.subset (Or.inl ⟨x, rfl⟩), hcover.subset (Or.inl ⟨y, rfl⟩), ?_, ?_⟩
    · simpa only [aas] using heq
    · intro hxy
      exact hne (congrArg Subtype.val (hj hxy))
theorem e2r
    {E Y X : Type*} {K : Set E} {D N : Set Y} {f : E → X} {g : Y → X}
    (j : K → Y) (hj : Function.Injective j)
    (hcover : range j ∪ N = D) (aas : ∀ x : K, g (j x) = f x)
    (af9 : ∀ z ∈ N, ∀ w ∈ D, g w = g z → w = z) :
    {z : Y | z ∈ D ∧ ∃ w ∈ D, g z = g w ∧ z ≠ w} =
      j '' {x : K | ∃ y : K, f x = f y ∧ (x : E) ≠ y} := by
  have hrel := eCR j hj hcover aas af9
  ext z
  constructor
  · rintro ⟨hz, w, hw, heq, hne⟩
    obtain ⟨⟨x, y⟩, hxy, hv⟩ := hrel.subset (show
      (z, w) ∈ {v : Y × Y | v.1 ∈ D ∧ v.2 ∈ D ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2}
      from ⟨hz, hw, heq, hne⟩)
    exact ⟨x, ⟨y, hxy⟩, congrArg Prod.fst hv⟩
  · rintro ⟨x, ⟨y, heq, hne⟩, rfl⟩
    have hxy := hrel.symm.subset ⟨(x, y), ⟨heq, hne⟩, rfl⟩
    exact ⟨hxy.1, j y, hxy.2.1, hxy.2.2⟩
end PoincareMT.aY.dO
end
section
open Set
theorem IsLocallyInjective.abpt
    {X Y : Type*} [Qa X] [Qa Y]
    [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : IsLocallyInjective f) (hc : Qg f) :
    Qf {z : X × X | f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
  have hT : Qf {z : X × X | f z.1 = f z.2} :=
    (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)).isCompact
  let : CompactSpace (f.Pullback f) := isCompact_iff_compactSpace.mp hT
  have hD : Qf (f.pullbackDiagonal)ᶜ :=
    (isLocallyInjective_iff_isOpen_diagonal.mp hf).isClosed_compl.isCompact
  have himage : (Subtype.val : f.Pullback f → X × X) '' (f.pullbackDiagonal)ᶜ =
      {z : X × X | f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.property, hp⟩
    · rintro ⟨heq, hne⟩
      exact ⟨⟨z, heq⟩, hne, rfl⟩
  rw [← himage]
  exact hD.image continuous_subtype_val
end
section
open Set
theorem Function.rb6
    {X Y : Type*} {f : X → Y}
    (hf : ∀ y, (f ⁻¹' {y}).Finite) (hn : ∀ y, (f ⁻¹' {y}).ncard ≤ 2) :
    InjOn Prod.fst {z : X × X | f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
  intro z hz w hw fO
  have hpair : ({z.1, z.2} : Set X) ⊆ f ⁻¹' {f z.1} := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · rfl
    · rw [mem_singleton_iff] at hx
      subst x
      exact hz.1.symm
  have oL : ({z.1, z.2} : Set X) = f ⁻¹' {f z.1} :=
    eq_of_subset_of_ncard_le hpair (by rw [ncard_pair hz.2]; exact hn (f z.1)) (hf _)
  have abpx : w.2 ∈ ({z.1, z.2} : Set X) :=
    oL.superset (hw.1.symm.trans (congrArg f fO.symm))
  rcases mem_insert_iff.mp abpx with heq | heq
  · exact False.elim (hw.2 (fO.symm.trans heq.symm))
  · exact Prod.ext fO (mem_singleton_iff.mp heq).symm
end
section
open Set
namespace PoincareMT.aY.dO
theorem q0K
    {X : Type*} [Qa X] {R F : Set X}
    (hF : F ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F)) :
    ∃ O : Set X, IsOpen O ∧ interior R ∪ F ⊆ O ∧ O ∩ frontier R = F := by
  obtain ⟨U, hU, hUF⟩ := isOpen_induced_iff.mp hopen
  have htrace (x : X) (hx : x ∈ frontier R) : x ∈ U ↔ x ∈ F := by
    exact Set.ext_iff.mp hUF ⟨x, hx⟩
  refine ⟨interior R ∪ U, isOpen_interior.union hU, ?_, ?_⟩
  · intro x hx
    exact hx.elim Or.inl (fun h ↦ Or.inr ((htrace x (hF h)).mpr h))
  · ext x
    constructor
    · rintro ⟨hx | hx, cW⟩
      · exact (cW.2 hx).elim
      · exact (htrace x cW).mp hx
    · intro hx
      exact ⟨Or.inr ((htrace x (hF hx)).mpr hx), hF hx⟩
theorem q0L
    {X A : Type*} [Qa X] {R F : Set X} {S B : Set A} {f : A → X}
    (hF : F ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (hin : MapsTo f S R) (kZ : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ B)
    (hmark : MapsTo f B F) :
    ∃ O : Set X, IsOpen O ∧ MapsTo f S O ∧ O ∩ frontier R = F := by
  obtain ⟨O, hO, hsub, htrace⟩ := q0K hF hopen
  refine ⟨O, hO, ?_, htrace⟩
  intro x hx
  apply hsub
  by_cases cW : f x ∈ frontier R
  · exact Or.inr (hmark ((kZ x hx).mp cW))
  · apply Or.inl
    by_contra hni
    exact cW ⟨subset_closure (hin hx), hni⟩
end PoincareMT.aY.dO
end
section
open Set Metric Topology
namespace Geometry
local notation "V3" => (Fin 3 → ℝ)
theorem aa2Z
    {X ι : Type*} [Qa X]
    (T : Qe X V3) (A : Set X) (J K P : Set V3)
    (ρ : ℝ) (hclosed : closedBall (0 : V3) ρ ⊆ interior J)
    (hJT : J ⊆ T.target)
    (hK : K = T '' (A ∩ T.source) ∩ J)
    (hP : P = K \ ball (0 : V3) ρ)
    (G : ι → X → X)
    (hout : ∀ u, EqOn (G u) id (T.symm '' J)ᶜ)
    (auI : ∀ u, EqOn (G u) id (T.symm '' P)) :
    Qf (T.symm '' closedBall (0 : V3) ρ) ∧
      T.symm '' closedBall (0 : V3) ρ ⊆ T.symm '' interior J ∧
      ∀ u, EqOn (G u) id (A \ T.symm '' closedBall (0 : V3) ρ) := by
  have aa20 : closedBall (0 : V3) ρ ⊆ T.target :=
    hclosed.trans (interior_subset.trans hJT)
  refine ⟨(isCompact_closedBall (0 : V3) ρ).image_of_continuousOn
    (T.continuousOn_symm.mono aa20), image_mono hclosed, ?_⟩
  intro u x hx
  by_cases hxJ : x ∈ T.symm '' J
  · obtain ⟨z, hzJ, rfl⟩ := hxJ
    have hzT := hJT hzJ
    have hzK : z ∈ K := hK.symm.subset
      ⟨⟨T.symm z, ⟨hx.1, T.map_target hzT⟩, T.right_inv hzT⟩, hzJ⟩
    have aa21 : z ∉ ball (0 : V3) ρ :=
      fun hz ↦ hx.2 ⟨z, ball_subset_closedBall hz, rfl⟩
    exact auI u ⟨z, hP.symm.subset ⟨hzK, aa21⟩, rfl⟩
  · exact hout u hxJ
end Geometry
end
section
open Set Metric
namespace Geometry
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem mPA
    {X Y : Type*} [Qa X] [Qa Y]
    (f : V2 → X) (hf : Qh f D2)
    (T : Qe X Y) (B J : Set Y) (q : Y → V2)
    (hB : B = T '' (f '' D2 ∩ T.source) ∩ J)
    (hqD : MapsTo q B D2)
    (hright : ∀ z ∈ B, f (q z) ∈ T.source ∧ T (f (q z)) = z)
    (hleft : ∀ x ∈ D2, f x ∈ T.source → T (f x) ∈ J → q (T (f x)) = x)
    (z : Y) (hz : z ∈ B) (hzJ : z ∈ interior J) :
    q z ∈ closure (interior (q '' B)) ∧
      (q z ∈ ball (0 : V2) 1 → q z ∈ interior (q '' B)) := by
  let V := T.source ∩ T ⁻¹' interior J
  have hV : IsOpen V := T.isOpen_inter_preimage isOpen_interior
  have hpre : IsOpen ((fun x : D2 => f x) ⁻¹' V) := hV.preimage hf.domRestrict
  obtain ⟨O, hO, ehj⟩ := isOpen_induced_iff.mp hpre
  have hpoint : q z ∈ O := by
    have hxV : (⟨q z, hqD hz⟩ : D2) ∈ (fun x : D2 => f x) ⁻¹' V := by
      change f (q z) ∈ V
      refine ⟨(hright z hz).1, ?_⟩
      change T (f (q z)) ∈ interior J
      rw [(hright z hz).2]
      exact hzJ
    exact ehj.symm.subset hxV
  have hcover : D2 ∩ O ⊆ q '' B := by
    intro x hx
    have hxV : f x ∈ V := ehj.subset
      (show (⟨x, hx.1⟩ : D2) ∈ Subtype.val ⁻¹' O from hx.2)
    have jU : T (f x) ∈ B := hB.symm.subset
      ⟨mem_image_of_mem T ⟨mem_image_of_mem f hx.1, hxV.1⟩, interior_subset hxV.2⟩
    exact ⟨T (f x), jU, hleft x hx.1 hxV.1 (interior_subset hxV.2)⟩
  have hlocal : interior D2 ∩ O ⊆ interior (q '' B) :=
    interior_maximal (fun _ hx => hcover ⟨interior_subset hx.1, hx.2⟩)
      (isOpen_interior.inter hO)
  constructor
  · apply closure_mono hlocal
    apply hO.closure_inter
    refine ⟨?_, hpoint⟩
    rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
    exact hqD hz
  · intro hball
    apply hlocal
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨hball, hpoint⟩
end Geometry
end
section
namespace ContinuousMap
variable {X Y : Type*} [Qa X] [Qa Y]
theorem aa2g [ContractibleSpace X]
    (r : C(X, Y)) (s : C(Y, X)) (h : Function.LeftInverse r s) :
    ContractibleSpace Y := by
  apply (contractible_iff_id_nullhomotopic Y).mpr
  have hn := ((id_nullhomotopic X).comp_left s).comp_right r
  have heq : r.comp ((ContinuousMap.id X).comp s) = ContinuousMap.id Y := by
    ext y
    exact h y
  exact heq ▸ hn
end ContinuousMap
end
section
open Set
namespace Geometry
variable {X T α : Type*} [Qa X] [Qa T]
theorem gTK (H : X ≃ₜ X) {S : Set X}
    (hfix : EqOn H id Sᶜ) : MapsTo H S S := by
  intro x hx
  by_contra h
  have heq : H x = x := H.injective (hfix h)
  exact h (heq.symm ▸ hx)
def a7j (F : α → T → X ≃ₜ X) : List α → T → X ≃ₜ X
  | [], _ => Homeomorph.refl X
  | a :: l, t => (a7j F l t).trans (F a t)
theorem q0C
    (F : α → T → X ≃ₜ X)
    (hF : ∀ a, Qg (fun z : T × X => F a z.1 z.2)) (l : List α) :
    Qg (fun z : T × X => a7j F l z.1 z.2) := by
  induction l with
  | nil => exact continuous_snd
  | cons a l ih =>
    exact (hF a).comp (continuous_fst.prodMk ih)
theorem aa2z
    (F : α → T → X ≃ₜ X)
    (hF : ∀ a, Qg (fun z : T × X => (F a z.1).symm z.2)) (l : List α) :
    Qg (fun z : T × X => (a7j F l z.1).symm z.2) := by
  induction l with
  | nil => exact continuous_snd
  | cons a l ih =>
    exact ih.comp (continuous_fst.prodMk (hF a))
omit [Qa T] in
theorem q0E
    (F : α → T → X ≃ₜ X) (t₀ : T) (hF : ∀ a x, F a t₀ x = x) (l : List α) :
    ∀ x, a7j F l t₀ x = x := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih =>
    intro x
    change F a t₀ (a7j F l t₀ x) = x
    rw [hF, ih]
omit [Qa T] in
theorem aa2A
    (F : α → T → X ≃ₜ X) (U : α → Set X)
    (hfix : ∀ a t, EqOn (F a t) id (U a)ᶜ) (l : List α) (t : T) :
    EqOn (a7j F l t) id (⋃ a ∈ l, U a)ᶜ := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    intro x hx
    have hxa : x ∉ U a := fun h => hx (mem_iUnion.mpr
      ⟨a, mem_iUnion.mpr ⟨List.mem_cons_self, h⟩⟩)
    have hxl : x ∉ ⋃ b ∈ l, U b := by
      intro h
      obtain ⟨b, hb, hxU⟩ := mem_iUnion₂.mp h
      exact hx (mem_iUnion₂.mpr ⟨b, List.mem_cons_of_mem a hb, hxU⟩)
    change F a t (a7j F l t x) = x
    rw [ih hxl]
    exact hfix a t hxa
omit [Qa T] in
theorem mP4
    (F : α → T → X ≃ₜ X) (U : α → Set X)
    (hfix : ∀ a t, EqOn (F a t) id (U a)ᶜ)
    (hdis : Pairwise (fun a b => Disjoint (U a) (U b)))
    (l : List α) (hl : l.Nodup) (t : T) :
    ∀ a ∈ l, EqOn (a7j F l t) (F a t) (U a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hal, hln⟩ := List.nodup_cons.mp hl
    intro b hb x hx
    rcases List.mem_cons.mp hb with heq | hb
    · subst b
      have hxl : x ∉ ⋃ b ∈ l, U b := by
        intro h
        obtain ⟨b, hb, hxB⟩ := mem_iUnion₂.mp h
        exact disjoint_left.mp (hdis (show a ≠ b from
          fun heq => hal (heq.symm ▸ hb))) hx hxB
      change F a t (a7j F l t x) = F a t x
      rw [aa2A F U hfix l t hxl]
      rfl
    · have hba : b ≠ a := fun heq => hal (heq ▸ hb)
      have hm : F b t x ∈ U b := gTK (F b t) (hfix b t) hx
      have hnot : F b t x ∉ U a := fun h => disjoint_left.mp (hdis hba) hm h
      change F a t (a7j F l t x) = F b t x
      rw [ih hln b hb hx]
      exact hfix a t hnot
end Geometry
end
section
open Set unitInterval
namespace Homeomorph
theorem q1h
    {X V : Type*} [Qa X] {n : ℕ}
    (G : Fin n → I → X ≃ₜ X)
    (hG : ∀ i, Qg (fun z : I × X => G i z.1 z.2))
    (hGi : ∀ i, Qg (fun z : I × X => (G i z.1).symm z.2))
    (hzero : ∀ i x, G i 0 x = x)
    {R F : Set X}
    (hR : ∀ i a, (G i a) ⁻¹' R = R)
    (hF : ∀ i a, (G i a) ⁻¹' F = F)
    (maps : ℕ → V → X)
    (hstep : ∀ i (hi : i < n), maps (i + 1) = G ⟨i, hi⟩ 1 ∘ maps i) :
    ∃ H : I → X ≃ₜ X,
      Qg (fun z : I × X => H z.1 z.2) ∧
      Qg (fun z : I × X => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ a, (H a) ⁻¹' R = R ∧ (H a) ⁻¹' F = F) ∧
      maps n = H 1 ∘ maps 0 := by
  classical
  let A (k : ℕ) (a : I) : X ≃ₜ X :=
    if hk : k < n then G ⟨k, hk⟩ a else Homeomorph.refl X
  have hAc (k : ℕ) : Qg (fun z : I × X => A k z.1 z.2) := by
    by_cases hk : k < n
    · simpa only [A, dif_pos hk] using hG ⟨k, hk⟩
    · simpa only [A, dif_neg hk, Homeomorph.refl_apply, id_eq] using
        (continuous_snd : Qg (fun z : I × X => z.2))
  have iRc (k : ℕ) : Qg (fun z : I × X => (A k z.1).symm z.2) := by
    by_cases hk : k < n
    · simpa only [A, dif_pos hk] using hGi ⟨k, hk⟩
    · simpa only [A, dif_neg hk, Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq] using
        (continuous_snd : Qg (fun z : I × X => z.2))
  have a5e (k : ℕ) (x : X) : A k 0 x = x := by
    by_cases hk : k < n
    · simpa only [A, dif_pos hk] using hzero ⟨k, hk⟩ x
    · simp only [A, dif_neg hk, Homeomorph.refl_apply, id_eq]
  have q1i (k : ℕ) (a : I) : (A k a) ⁻¹' R = R ∧ (A k a) ⁻¹' F = F := by
    by_cases hk : k < n
    · simpa only [A, dif_pos hk] using And.intro (hR ⟨k, hk⟩ a) (hF ⟨k, hk⟩ a)
    · simp only [A, dif_neg hk, Homeomorph.refl_apply, preimage_id, and_self]
  let H : ℕ → I → X ≃ₜ X := Nat.rec (fun _ => Homeomorph.refl X)
    (fun k prev a => (prev a).trans (A k a))
  have hH (k : ℕ) :
      Qg (fun z : I × X => H k z.1 z.2) ∧
      Qg (fun z : I × X => (H k z.1).symm z.2) ∧
      (∀ x, H k 0 x = x) ∧
      ∀ a, (H k a) ⁻¹' R = R ∧ (H k a) ⁻¹' F = F := by
    induction k with
    | zero =>
      exact ⟨continuous_snd, continuous_snd, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      refine ⟨(hAc k).comp (continuous_fst.prodMk ih.1),
        ih.2.1.comp (continuous_fst.prodMk (iRc k)), ?_, ?_⟩
      · intro x
        change A k 0 (H k 0 x) = x
        rw [ih.2.2.1, a5e]
      · intro a
        change (H k a) ⁻¹' ((A k a) ⁻¹' R) = R ∧
          (H k a) ⁻¹' ((A k a) ⁻¹' F) = F
        rw [(q1i k a).1, (q1i k a).2]
        exact ih.2.2.2 a
  have ao4 : ∀ k ≤ n, maps k = H k 1 ∘ maps 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hkn
      have hk : k < n := (Nat.lt_succ_self k).trans_le hkn
      rw [hstep k hk, ih ((Nat.le_succ k).trans hkn)]
      funext x
      change G ⟨k, hk⟩ 1 (H k 1 (maps 0 x)) = A k 1 (H k 1 (maps 0 x))
      simp only [A, dif_pos hk]
  exact ⟨H n, (hH n).1, (hH n).2.1, (hH n).2.2.1, (hH n).2.2.2,
    ao4 n le_rfl⟩
end Homeomorph
end
section
open Set
namespace Geometry
theorem mPW
    {X : Type*} [Qa X] [T2Space X] [LocallyCompactSpace X]
    {B : Set X} (hB : B.Finite) (W : B → Set X)
    (hW : ∀ x, IsOpen (W x)) (hxW : ∀ x, (x : X) ∈ W x) :
    ∃ (n : ℕ) (q : Fin n ≃ B) (V : Fin n → Set X),
      (∀ k, IsOpen (V k) ∧ (q k : X) ∈ V k ∧ Qf (closure (V k)) ∧
        closure (V k) ⊆ W (q k) ∧ B ∩ closure (V k) = {(q k : X)}) ∧
      Pairwise (fun k l ↦ Disjoint (closure (V k)) (closure (V l))) := by
  classical
  let _ : Fintype B := hB.fintype
  obtain ⟨U, hU, hdis⟩ := hB.t2_separation
  have hex (x : B) : ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
      closure V ⊆ U x ∩ W x ∧ Qf (closure V) := by
    obtain ⟨V, hV, hxV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := (x : X))) ((hU x).2.inter (hW x))
      (singleton_subset_iff.mpr ⟨(hU x).1, hxW x⟩)
    exact ⟨V, hV, singleton_subset_iff.mp hxV, hVU, hVc⟩
  choose V hVo hxV hVU hVc using hex
  let q := (Fintype.equivFin B).symm
  have hVD : Pairwise (fun x y : B ↦ Disjoint (closure (V x)) (closure (V y))) := by
    intro x y hxy
    exact (hdis x.property y.property (fun heq ↦ hxy (Subtype.ext heq))).mono
      (fun _ hx ↦ (hVU x hx).1) (fun _ hy ↦ (hVU y hy).1)
  refine ⟨Fintype.card B, q, V ∘ q, ?_, fun k l hkl ↦ hVD (q.injective.ne hkl)⟩
  intro k
  refine ⟨hVo _, hxV _, hVc _, fun x hx ↦ (hVU _ hx).2, ?_⟩
  ext x
  constructor
  · rintro ⟨hxB, hx⟩
    by_contra hne
    have hne' : (⟨x, hxB⟩ : B) ≠ q k := fun heq ↦ hne (congrArg Subtype.val heq)
    exact disjoint_left.mp (hVD hne') (subset_closure (hxV ⟨x, hxB⟩)) hx
  · rintro rfl
    exact ⟨(q k).property, subset_closure (hxV _)⟩
theorem mPX
    {X Y α : Type*} [Qa Y] (p : X → Y) (V : α → Set Y)
    (hdis : Pairwise (fun k l ↦ Disjoint (closure (V k)) (closure (V l)))) :
    Pairwise (fun k l ↦ Disjoint (p ⁻¹' closure (V k)) (p ⁻¹' closure (V l))) :=
  fun _ _ hne ↦ (hdis hne).preimage p
end Geometry
end
section
open Set unitInterval
namespace ContinuousMap
theorem aa2a
    {X : Type*} [Qa X] {N A : Set X}
    (T : C(I × N, X)) (hTN : ∀ p, T p ∈ N)
    (hT0 : ∀ x : N, T (0, x) = (x : X))
    (hT1 : ∀ x : N, T (1, x) ∈ A)
    (hfix : ∀ (tau : I) (x : N), (x : X) ∈ A → T (tau, x) = (x : X)) :
    ∃ (a : C(N, N)) (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' A)),
      (∀ p, (H p : X) = T p) ∧ range a = Subtype.val ⁻¹' A := by
  let a : C(N, N) := ⟨fun x => ⟨T (1, x), hTN (1, x)⟩,
    (T.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' A) :=
    { toFun := fun p => ⟨T p, hTN p⟩
      continuous_toFun := T.continuous.subtype_mk _
      map_zero_left := fun x => Subtype.ext (hT0 x)
      map_one_left := fun _ => rfl
      prop' := fun tau x hx => Subtype.ext (hfix tau x hx) }
  refine ⟨a, H, fun _ => rfl, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact hT1 y
  · intro hx
    exact ⟨x, Subtype.ext (hfix 1 x hx)⟩
end ContinuousMap
end
section
namespace PoincareMT.aY.dO
theorem aa2O {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {α β γ δ : G} (h₁ : α * γ ∈ N) (h₂ : α * β⁻¹ * γ * δ⁻¹ ∈ N) :
    α * β * γ * δ ∈ N := by
  have h₃ : γ⁻¹ * β⁻¹ * γ * δ⁻¹ ∈ N := by
    have h := N.mul_mem (N.inv_mem h₁) h₂
    simpa [mul_assoc, mul_inv_rev] using h
  have h₄ : δ * (γ⁻¹ * β * γ) ∈ N := by
    have h := N.inv_mem h₃
    simpa [mul_assoc, mul_inv_rev] using h
  have h₅ : γ⁻¹ * β * γ * δ ∈ N := by
    have h := Subgroup.Normal.conj_mem' ‹N.Normal› _ h₄ δ
    simpa [mul_assoc] using h
  have xg : α * β * γ * δ =
      (α * γ) * (γ⁻¹ * β * γ * δ) := by
    group
  rw [xg]
  exact N.mul_mem h₁ h₅
theorem aa2P {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {α β γ δ : G} (h₁ : α * γ⁻¹ ∈ N) (h₂ : α * δ * γ * β ∈ N) :
    α * β * γ * δ ∈ N := by
  have h₃ : γ * δ * γ * β ∈ N := by
    have h := N.mul_mem (N.inv_mem h₁) h₂
    simpa [mul_assoc, mul_inv_rev] using h
  have h₄ : γ * β * γ * δ ∈ N := by
    have h := Subgroup.Normal.conj_mem' ‹N.Normal› _ h₃ (γ * δ)
    simpa [mul_assoc, mul_inv_rev] using h
  have xg : α * β * γ * δ =
      (α * γ⁻¹) * (γ * β * γ * δ) := by
    group
  rw [xg]
  exact N.mul_mem h₁ h₄
end PoincareMT.aY.dO
end
section
open Set Metric
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
def bQS (i : Fin 4) : Q :=
  ⟨![![-1, -1], ![1, -1], ![1, 1], ![-1, 1]] i, by
    apply mem_sphere_zero_iff_norm.mpr
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro j
      fin_cases i <;> fin_cases j <;> norm_num
    · have h := norm_le_pi_norm
        (![![-1, -1], ![1, -1], ![1, 1], ![-1, 1]] i : V2) 0
      fin_cases i <;> simpa using h⟩
def ajf : Q := bQS 0
private theorem aa2q (a b : Q) (k : Fin 2)
    (nT : a.val k = b.val k) (hunit : ‖a.val k‖ = 1)
    (t : unitInterval) : Path.segment a.val b.val t ∈ Q := by
  have ahG : Path.segment a.val b.val t ∈ segment ℝ a.val b.val := by
    rw [← Path.range_segment]
    exact mem_range_self t
  have hball := (convex_closedBall (0 : V2) 1).segment_subset
    (sphere_subset_closedBall a.property) (sphere_subset_closedBall b.property) ahG
  have hle : ‖Path.segment a.val b.val t‖ ≤ 1 := mem_closedBall_zero_iff.mp hball
  have apV : Path.segment a.val b.val t k = a.val k := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, nT]
    ring
  have hge := norm_le_pi_norm (Path.segment a.val b.val t) k
  rw [apV, hunit] at hge
  exact mem_sphere_zero_iff_norm.mpr (le_antisymm hle hge)
private noncomputable def khB (a b : Q) (k : Fin 2)
    (nT : a.val k = b.val k) (hunit : ‖a.val k‖ = 1) : Path a b where
  toFun t := ⟨Path.segment a.val b.val t, aa2q a b k nT hunit t⟩
  continuous_toFun := (Path.segment a.val b.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment a.val b.val).source
  target' := Subtype.ext (Path.segment a.val b.val).target
noncomputable def bQ1 (i : Fin 4) :
    Path (bQS i) (bQS (i + 1)) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact khB _ _ 1 (by rfl) (by norm_num [bQS])
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact khB _ _ 0 (by rfl) (by norm_num [bQS])
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact khB _ _ 1 (by rfl) (by change ‖(1 : ℝ)‖ = 1; norm_num)
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) i
        exact khB _ _ 0 (by rfl) (by change ‖(-1 : ℝ)‖ = 1; norm_num)
noncomputable def acZ : Path ajf ajf :=
  ((bQ1 0).trans (bQ1 1)).trans
    ((bQ1 2).trans (bQ1 3))
end PoincareMT.aY.dO
end
section
open Set Topology
namespace Topology
variable {X Y : Type*} [Qa X] [Qa Y]
structure a3z (r : X → Y) where
  left : Qe X Y
  right : Qe X Y
  target : Set Y
  open_target : IsOpen target
  dIL : left.target = target
  bG6 : right.target = target
  aU2 : (left : X → Y) = r
  arF : (right : X → Y) = r
  disjoint : Disjoint left.source right.source
  aS1 : r ⁻¹' target = left.source ∪ right.source
end Topology
theorem IsLocalHomeomorph.eCO
    {X Y : Type*} [Qa X] [Qa Y] [T2Space X]
    {r : X → Y} (hr : IsLocalHomeomorph r)
    (hf : ∀ y, (r ⁻¹' {y}).Finite) (hn : ∀ y, (r ⁻¹' {y}).ncard ≤ 2)
    {a b : X} (hab : r a = r b) (hne : a ≠ b) :
    ∃ w : a3z r, a ∈ w.left.source ∧ b ∈ w.right.source := by
  obtain ⟨A, haA, hA⟩ := hr a
  obtain ⟨B, hbB, hB⟩ := hr b
  obtain ⟨V, W, hV, hW, haV, hbW, hVW⟩ := t2_separation hne
  let c₁ := A.restrOpen V hV
  let c₂ := B.restrOpen W hW
  have hc₁ : (c₁ : X → Y) = r := hA.symm
  have hc₂ : (c₂ : X → Y) = r := hB.symm
  have ha : a ∈ c₁.source := ⟨haA, haV⟩
  have hb : b ∈ c₂.source := ⟨hbB, hbW⟩
  have hy₁ : r a ∈ c₁.target := by simpa only [hc₁] using c₁.map_source ha
  have hy₂ : r a ∈ c₂.target := by
    rw [hab]
    simpa only [hc₂] using c₂.map_source hb
  let U := c₁.target ∩ c₂.target
  have hU : IsOpen U := c₁.open_target.inter c₂.open_target
  let e₁ := (c₁.symm.restrOpen U hU).symm
  let e₂ := (c₂.symm.restrOpen U hU).symm
  have he₁ : (e₁ : X → Y) = r := hc₁
  have he₂ : (e₂ : X → Y) = r := hc₂
  have ht₁ : e₁.target = U := by
    change c₁.target ∩ U = U
    exact inter_eq_right.mpr inter_subset_left
  have ht₂ : e₂.target = U := by
    change c₂.target ∩ U = U
    exact inter_eq_right.mpr inter_subset_right
  have hs₁ : e₁.source = c₁.source ∩ r ⁻¹' U := by
    change c₁.source ∩ c₁ ⁻¹' U = c₁.source ∩ r ⁻¹' U
    rw [hc₁]
  have hs₂ : e₂.source = c₂.source ∩ r ⁻¹' U := by
    change c₂.source ∩ c₂ ⁻¹' U = c₂.source ∩ r ⁻¹' U
    rw [hc₂]
  have hdis : Disjoint e₁.source e₂.source := by
    apply hVW.mono
    · intro x hx
      rw [hs₁] at hx
      exact hx.1.2
    · intro x hx
      rw [hs₂] at hx
      exact hx.1.2
  have oL : r ⁻¹' U = e₁.source ∪ e₂.source := by
    apply Subset.antisymm
    · intro x hx
      have hx₁ : r x ∈ e₁.target := by rw [ht₁]; exact hx
      have hx₂ : r x ∈ e₂.target := by rw [ht₂]; exact hx
      let u := e₁.symm (r x)
      let v := e₂.symm (r x)
      have hu : u ∈ e₁.source := e₁.map_target hx₁
      have hv : v ∈ e₂.source := e₂.map_target hx₂
      have huv : u ≠ v := hdis.ne_of_mem hu hv
      have hru : r u = r x := (congrFun he₁ u).symm.trans (e₁.right_inv hx₁)
      have hrv : r v = r x := (congrFun he₂ v).symm.trans (e₂.right_inv hx₂)
      have hpair : ({u, v} : Set X) ⊆ r ⁻¹' {r x} := by
        intro z hz
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hru
        · exact hrv
      have heq : ({u, v} : Set X) = r ⁻¹' {r x} :=
        eq_of_subset_of_ncard_le hpair (by rw [ncard_pair huv]; exact hn (r x)) (hf (r x))
      have hxuv : x ∈ ({u, v} : Set X) := heq.superset rfl
      simp only [mem_insert_iff, mem_singleton_iff] at hxuv
      rcases hxuv with hxu | hxv
      · rw [hxu]
        exact Or.inl hu
      · rw [hxv]
        exact Or.inr hv
    · intro x hx
      rcases hx with hx | hx
      · rw [hs₁] at hx
        exact hx.2
      · rw [hs₂] at hx
        exact hx.2
  refine ⟨⟨e₁, e₂, U, hU, ht₁, ht₂, he₁, he₂, hdis, oL⟩, ?_, ?_⟩
  · rw [hs₁]
    exact ⟨ha, hy₁, hy₂⟩
  · rw [hs₂]
    refine ⟨hb, ?_⟩
    change r b ∈ U
    rw [← hab]
    exact ⟨hy₁, hy₂⟩
end
section
namespace Path
variable {X : Type*} [Qa X] {b v w : X}
noncomputable def auX (p : Path b v) (q : Path v v) :
    FundamentalGroup X b :=
  FundamentalGroup.fromPath (Homotopic.Quotient.mk ((p.trans q).trans p.symm))
theorem qVg (p : Path b v) :
    p.auX (Path.refl v) = 1 := by
  change ((Homotopic.Quotient.mk p).trans (Homotopic.Quotient.refl v)).trans
    (Homotopic.Quotient.mk p).symm = Homotopic.Quotient.refl b
  rw [Homotopic.Quotient.trans_refl, Homotopic.Quotient.trans_symm]
theorem aa29 (p : Path b v) (a : Path v w)
    (q : Path w w) (c : Path w v) :
    p.auX ((a.trans q).trans c) =
      p.auX (a.trans c) * (p.trans a).auX q := by
  simp only [auX, FundamentalGroup.mul_def, Path.trans_symm,
    Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_symm,
    Homotopic.Quotient.trans_assoc]
  rw [← Homotopic.Quotient.trans_assoc
      (Homotopic.Quotient.mk p).symm (Homotopic.Quotient.mk p),
    Homotopic.Quotient.symm_trans, Homotopic.Quotient.refl_trans,
    ← Homotopic.Quotient.trans_assoc
      (Homotopic.Quotient.mk a).symm (Homotopic.Quotient.mk a),
    Homotopic.Quotient.symm_trans, Homotopic.Quotient.refl_trans]
theorem aa3a
    (J : Subgroup (FundamentalGroup X b)) (p : Path b v) (a : Path v w)
    (q : Path w w) (c : Path w v)
    (h : p.auX ((a.trans q).trans c) ∉ J) :
    (p.trans a).auX q ∉ J ∨ p.auX (a.trans c) ∉ J := by
  classical
  by_cases hq : (p.trans a).auX q ∈ J
  · right
    intro hc
    apply h
    rw [aa29]
    exact J.mul_mem hc hq
  · exact Or.inl hq
end Path
end
section
namespace SimpleGraph.Walk
variable {V X : Type*} [Qa X] {G : SimpleGraph V}
  (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
noncomputable def bpC : {u v : V} → G.Walk u v → _root_.Path (a u) (a v)
  | _, _, .nil => Path.refl _
  | _, _, .cons h p => (edge h).trans (bpC p)
theorem mYh {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    Path.Homotopic.Quotient.mk (bpC a edge (p.append q)) =
      (Path.Homotopic.Quotient.mk (bpC a edge p)).trans
        (Path.Homotopic.Quotient.mk (bpC a edge q)) := by
  induction p with
  | nil =>
    simp only [nil_append, bpC, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans]
  | cons h p ih =>
    change (Path.Homotopic.Quotient.mk (edge h)).trans
        (Path.Homotopic.Quotient.mk (bpC a edge (p.append q))) =
      ((Path.Homotopic.Quotient.mk (edge h)).trans
        (Path.Homotopic.Quotient.mk (bpC a edge p))).trans
        (Path.Homotopic.Quotient.mk (bpC a edge q))
    rw [ih, Path.Homotopic.Quotient.trans_assoc]
theorem abla
    (ano : ∀ {u v : V} (h : G.Adj u v), (edge h.symm).Homotopic (edge h).symm)
    {v : V} (p : G.Walk v v) (hp : p.length < 3) :
    Path.Homotopic.Quotient.mk (bpC a edge p) =
      Path.Homotopic.Quotient.refl (a v) := by
  cases p with
  | nil => rfl
  | cons h p =>
    cases p with
    | nil => exact (G.loopless.irrefl _ h).elim
    | cons k p =>
      cases p with
      | nil =>
        have hr : Path.Homotopic.Quotient.mk (edge k) =
            (Path.Homotopic.Quotient.mk (edge h)).symm :=
          Path.Homotopic.Quotient.eq.mpr (ano h)
        simp only [bpC, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
          hr, Path.Homotopic.Quotient.trans_symm]
      | cons l p => simp only [length_cons] at hp; omega
end SimpleGraph.Walk
end
section
namespace ContinuousMap.Homotopy
variable {X Y : Type*} [Qa X] [Qa Y]
  {f g : C(X, Y)}
theorem mOV (H : f.Homotopy g) {x : X} (rho : Path x x) :
    Path.Homotopic.Quotient.mk (rho.map f.continuous) =
      Path.Homotopic.Quotient.mk
        (((H.evalAt x).trans (rho.map g.continuous)).trans (H.evalAt x).symm) := by
  have h := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H rho)
  have hright := congrArg
    (fun q : Path.Homotopic.Quotient (f x) (g x) =>
      q.trans (Path.Homotopic.Quotient.mk (H.evalAt x).symm)) h
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] using hright
end ContinuousMap.Homotopy
end
section
open Set Topology
theorem Function.Injective.mOm
    {X Y Z : Type*} {j : X → Y} (hj : Function.Injective j)
    {p : Y → Z} {y : Z} (hy : (p ⁻¹' {y}).Finite) :
    ((p ∘ j) ⁻¹' {y}).Finite ∧
      ((p ∘ j) ⁻¹' {y}).ncard ≤ (p ⁻¹' {y}).ncard := by
  have hmap : MapsTo j ((p ∘ j) ⁻¹' {y}) (p ⁻¹' {y}) := fun _ hx => hx
  exact ⟨Set.Finite.of_injOn hmap hj.injOn hy,
    ncard_le_ncard_of_injOn j hmap hj.injOn hy⟩
end
section
open Set
namespace Geometry
theorem dXT
    {E : Type*} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {u : E} (hu : u ≠ 0) {a b : ℝ} (ha : a < 0) (hb : 0 < b) (c : ℝ) :
    ∃ U : Set (E × ℝ), IsOpen U ∧ (0 : E × ℝ) ∈ U ∧
      ∀ x ∈ U,
        x ∈ convexHull ℝ ({(0, a), (0, b), (u, c)} : Set (E × ℝ)) ↔
          ∃ t : ℝ, 0 ≤ t ∧ x.1 = t • u := by
  obtain ⟨phi, jw⟩ := Module.Projective.exists_dual_eq_one ℝ hu
  let psi := phi.toContinuousLinearMap
  let A : E × ℝ → ℝ := fun x =>
    (b * (1 - psi x.1) - x.2 + c * psi x.1) / (b - a)
  let B : E × ℝ → ℝ := fun x =>
    (x.2 - a * (1 - psi x.1) - c * psi x.1) / (b - a)
  have abgh : Continuous A := by dsimp only [A]; fun_prop
  have fYl : Continuous B := by dsimp only [B]; fun_prop
  have hab : 0 < b - a := sub_pos.mpr (ha.trans hb)
  let U := {x : E × ℝ | 0 < A x} ∩ {x : E × ℝ | 0 < B x}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const abgh).inter (isOpen_lt continuous_const fYl)
  have hzero : (0 : E × ℝ) ∈ U := by
    constructor
    · simpa [A] using div_pos hb hab
    · simpa [B] using div_pos (neg_pos.mpr ha) hab
  let C : Set (E × ℝ) := {x | ∃ t : ℝ, 0 ≤ t ∧ x.1 = t • u}
  have hcv : Convex ℝ C := by
    intro x hx y hy r s hr hs _
    obtain ⟨tx, htx, hx⟩ := hx
    obtain ⟨ty, hty, hy⟩ := hy
    refine ⟨r * tx + s * ty, add_nonneg (mul_nonneg hr htx) (mul_nonneg hs hty), ?_⟩
    change r • x.1 + s • y.1 = (r * tx + s * ty) • u
    rw [hx, hy, add_smul, mul_smul, mul_smul]
  have am4 : ({(0, a), (0, b), (u, c)} : Set (E × ℝ)) ⊆ C := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, le_rfl, (zero_smul ℝ u).symm⟩
    · exact ⟨0, le_rfl, (zero_smul ℝ u).symm⟩
    · exact ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
  refine ⟨U, hU, hzero, ?_⟩
  intro x hx
  constructor
  · exact fun h => convexHull_min am4 hcv h
  · rintro ⟨t, ht, hxt⟩
    have aad : psi x.1 = t := by
      rw [hxt, map_smul]
      change t * phi u = t
      rw [jw, mul_one]
    have hsum : A x + B x + t = 1 := by
      dsimp only [A, B]
      rw [aad]
      field_simp [hab.ne']
      ring
    have hvalue : A x * a + B x * b + t * c = x.2 := by
      dsimp only [A, B]
      rw [aad]
      field_simp [hab.ne']
      ring
    apply mem_convexHull_of_exists_fintype ![A x, B x, t] ![(0, a), (0, b), (u, c)]
    · intro i
      fin_cases i
      · exact hx.1.le
      · exact hx.2.le
      · exact ht
    · simpa [Fin.sum_univ_succ, add_assoc] using hsum
    · intro i
      fin_cases i <;> simp
    · apply Prod.ext
      · simpa [Fin.sum_univ_succ] using hxt.symm
      · simpa [Fin.sum_univ_succ, add_assoc] using hvalue
end Geometry
end
section
open Set Topology
namespace PoincareMT.aY.dO
theorem q71
    {X I : Type*} [Qa X] [Finite I] (U : I → Set X)
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⋃ i, U i = univ) (i : I) : IsClopen (U i) := by
  refine ⟨hclosed i, ?_⟩
  rw [← isClosed_compl_iff, compl_eq_univ_sdiff, ← hcover, iUnion_sdiff]
  apply isClosed_iUnion_of_finite
  intro j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simpa only [(hdisj hji).sdiff_eq_left] using hclosed j
theorem q72
    {X I : Type*} [Qa X] [Finite I] (U : I → Set X)
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⋃ i, U i = univ) (hconn : ∀ i, IsConnected (U i)) :
    ∃ e : ConnectedComponents X ≃ I,
      ∀ (x : X) (i : I), e (ConnectedComponents.mk x) = i ↔ x ∈ U i := by
  let hc := q71 U hclosed hdisj hcover
  let e := ConnectedComponents.equivOfIsClopenOfIsConnected hc hdisj hcover hconn
  refine ⟨e, ?_⟩
  intro x i
  constructor
  · intro h
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcover x
    have hj' : e (ConnectedComponents.mk x) = j :=
      ConnectedComponents.equivOfIsClopenOfIsConnected_mk hc hdisj hcover hconn x hj
    exact (hj'.symm.trans h) ▸ hj
  · intro hx
    exact ConnectedComponents.equivOfIsClopenOfIsConnected_mk hc hdisj hcover hconn x hx
theorem abgA
    {X I : Type*} [Qa X] [Finite I] (U : I → Set X)
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⋃ i, U i = univ) (hconn : ∀ i, IsConnected (U i)) (Q : Set X) :
    (ConnectedComponents.mk '' Q).ncard = {i | (U i ∩ Q).Nonempty}.ncard ∧
      (ConnectedComponents.mk '' Q)ᶜ.ncard = {i | Disjoint (U i) Q}.ncard := by
  obtain ⟨e, he⟩ := q72
    U hclosed hdisj hcover hconn
  have himage : e '' (ConnectedComponents.mk '' Q) = {i | (U i ∩ Q).Nonempty} := by
    ext i
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hi⟩
      exact ⟨x, (he x i).mp hi, hx⟩
    · rintro ⟨x, hxU, hxQ⟩
      exact ⟨ConnectedComponents.mk x, ⟨x, hxQ, rfl⟩, (he x i).mpr hxU⟩
  constructor
  · rw [← himage, Set.ncard_image_of_injective _ e.injective]
  · have hcompl : e '' (ConnectedComponents.mk '' Q)ᶜ = {i | Disjoint (U i) Q} := by
      rw [e.image_compl, himage]
      ext i
      simp only [mem_compl_iff, mem_ofPred_eq, Set.not_nonempty_iff_eq_empty,
        disjoint_iff_inter_eq_empty]
    rw [← hcompl, Set.ncard_image_of_injective _ e.injective]
theorem fvD
    {X I : Type*} [Qa X] [Finite I] {S : Set X} (U : I → Set X)
    (hclosed : ∀ i, IsClosed (U i)) (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⋃ i, U i = S) (hconn : ∀ i, IsConnected (U i)) (Q : Set X) :
    (ConnectedComponents.mk '' ((Subtype.val : S → X) ⁻¹' Q)).ncard =
        {i | (U i ∩ Q).Nonempty}.ncard ∧
      (ConnectedComponents.mk '' ((Subtype.val : S → X) ⁻¹' Q))ᶜ.ncard =
        {i | Disjoint (U i) Q}.ncard := by
  let V (i : I) : Set S := (Subtype.val : S → X) ⁻¹' U i
  have hsub (i : I) : U i ⊆ S := by
    rw [← hcover]
    exact subset_iUnion U i
  have iUt : ⋃ i, V i = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    change ∃ i, (x : X) ∈ U i
    exact mem_iUnion.mp (hcover.symm ▸ x.property)
  have abgB (i : I) : IsConnected (V i) := by
    let : Qr (U i) := isConnected_iff_connectedSpace.mp (hconn i)
    let c : U i → S := fun x ↦ ⟨x, hsub i x.property⟩
    have hc : Qg c := continuous_subtype_val.subtype_mk _
    have hr : range c = V i := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    exact hr ▸ isConnected_range hc
  have mW6 : Pairwise (fun i j ↦ Disjoint (V i) (V j)) :=
    fun i j hij ↦ (hdisj hij).preimage _
  have h := abgA V
    (fun i ↦ (hclosed i).preimage continuous_subtype_val) mW6 iUt abgB
    ((Subtype.val : S → X) ⁻¹' Q)
  have nZ (i : I) :
      (V i ∩ ((Subtype.val : S → X) ⁻¹' Q)).Nonempty ↔ (U i ∩ Q).Nonempty := by
    constructor
    · rintro ⟨x, hx, hq⟩
      exact ⟨x, hx, hq⟩
    · rintro ⟨x, hx, hq⟩
      exact ⟨⟨x, hsub i hx⟩, hx, hq⟩
  have kO (i : I) :
      Disjoint (V i) ((Subtype.val : S → X) ⁻¹' Q) ↔ Disjoint (U i) Q := by
    rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty,
      ← not_nonempty_iff_eq_empty, ← not_nonempty_iff_eq_empty, nZ]
  simpa only [nZ, kO] using h
end PoincareMT.aY.dO
end
section
open Affine
theorem AffineBasis.nlh {ι K V W P Q : Type*}
    [Ring K] [AddCommGroup V] [Module K V] [AffineSpace V P]
    [AddCommGroup W] [Module K W] [AffineSpace W Q]
    (b : AffineBasis ι K P) (c : AffineBasis ι K Q) (i₀ : ι) :
    ∃ e : P ≃ᵃ[K] Q, ∀ i, e (b i) = c i := by
  classical
  let L := (b.basisOf i₀).equiv (c.basisOf i₀) (Equiv.refl _)
  let e : P ≃ᵃ[K] Q := (AffineEquiv.vaddConst K (b i₀)).symm.trans
    (L.toAffineEquiv.trans (AffineEquiv.vaddConst K (c i₀)))
  refine ⟨e, ?_⟩
  intro i
  change L (b i -ᵥ b i₀) +ᵥ c i₀ = c i
  by_cases hi : i = i₀
  · subst i
    simp only [vsub_self, map_zero, zero_vadd]
  · rw [← b.basisOf_apply i₀ ⟨i, hi⟩]
    change (b.basisOf i₀).equiv (c.basisOf i₀) (Equiv.refl _) (b.basisOf i₀ ⟨i, hi⟩)
      +ᵥ c i₀ = c i
    rw [Module.Basis.equiv_apply]
    simp only [Equiv.refl_apply, AffineBasis.basisOf_apply, vsub_vadd]
end
section
open Set
namespace AffineMap
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
  [FiniteDimensional ℝ F]
theorem ccX (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    ∃ (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F),
      Function.LeftInverse r a ∧ LeftInvOn a r {x | A x = 0} ∧
      ∀ y, A (a y) = 0 := by
  classical
  obtain ⟨p, hp⟩ := (A.linear_surjective_iff.mp (LinearMap.surjective hA)) 0
  have hker : Module.finrank ℝ F = Module.finrank ℝ A.linear.ker := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hA
    omega
  let e : F ≃ₗ[ℝ] A.linear.ker := LinearEquiv.ofFinrankEq _ _ hker
  let i : F →ₗ[ℝ] E := A.linear.ker.subtype.comp e.toLinearMap
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  obtain ⟨R, hR⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hRi (y : F) : R (i y) = y := LinearMap.congr_fun hR y
  let a₀ : F →ᵃ[ℝ] E := i.toAffineMap + AffineMap.const ℝ F p
  let r₀ : E →ᵃ[ℝ] F := R.toAffineMap - AffineMap.const ℝ E (R p)
  let a : F →ᴬ[ℝ] E := ⟨a₀, a₀.continuous_of_finiteDimensional⟩
  let r : E →ᴬ[ℝ] F := ⟨r₀, r₀.continuous_of_finiteDimensional⟩
  have hleft : Function.LeftInverse r a := by
    intro y
    change R (i y + p) - R p = y
    simp [map_add, hRi]
  refine ⟨a, r, hleft, ?_, ?_⟩
  · intro x hx
    change A x = 0 at hx
    have ac00 : x - p ∈ A.linear.ker := by
      change A.linear (x - p) = 0
      simpa only [vsub_eq_sub, hx, hp, sub_self] using A.linearMap_vsub x p
    let z : A.linear.ker := ⟨x - p, ac00⟩
    have aIa : a (e.symm z) = x := by
      change (e (e.symm z) : E) + p = x
      simp [z]
    rw [← aIa, hleft]
  · intro y
    change A ((e y : E) + p) = 0
    have hy : A.linear (e y : E) = 0 := (e y).property
    simpa only [vadd_eq_add, hy, hp, add_zero] using A.map_vadd p (e y : E)
end AffineMap
end
section
open Set Affine
namespace AffineIndependent
variable {ι 𝕜 E F P Q : Type*} [Ring 𝕜] [Nontrivial 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AffineSpace E P]
  [AddCommGroup F] [Module 𝕜 F] [AffineSpace F Q]
theorem rMP {p : ι → P} (hp : Jb 𝕜 p)
    (f : P →ᵃ[𝕜] Q) (hf : InjOn f (affineSpan 𝕜 (range p))) :
    Jb 𝕜 (f ∘ p) := by
  rw [affineIndependent_iff_indicator_eq_of_affineCombination_eq]
  intro s t w z hw hz he
  apply hp.indicator_eq_of_affineCombination_eq s t w z hw hz
  apply hf (affineCombination_mem_affineSpan hw p) (affineCombination_mem_affineSpan hz p)
  simpa only [Finset.map_affineCombination _ p w hw f,
    Finset.map_affineCombination _ p z hz f] using he
end AffineIndependent
end
section
open Set
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Qb E] [Qd 𝕜 E] [FiniteDimensional 𝕜 E]
  [Qb F] [Qd 𝕜 F]
theorem AffineIndependent.eBT {s : Set E}
    (hs : Jb 𝕜 ((↑) : s → E)) (f : E → F) :
    ∃ a : E →ᴬ[𝕜] F, EqOn a f s := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t 𝕜 E := ⟨Subtype.val, ht, by simpa using hspan⟩
  let : Finite t := b.finite
  let : Fintype t := Fintype.ofFinite t
  let a : E →ᵃ[𝕜] F :=
    (Fintype.linearCombination 𝕜 (fun i : t => f i)).toAffineMap.comp b.coords
  refine ⟨⟨a, a.continuous_of_finiteDimensional⟩, ?_⟩
  intro x hx
  have hbx : b ⟨x, hst hx⟩ = x := rfl
  change (Fintype.linearCombination 𝕜 (fun i : t => f i)) (b.coords x) = f x
  rw [← hbx, Fintype.linearCombination_apply]
  simp [AffineBasis.coords_apply, AffineBasis.coord_apply]
  rfl
end
section
open Set
namespace AffineMap
variable {E F : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
theorem dtp (f : E →ᵃ[ℝ] F) (s : Set E)
    (hf : InjOn f (affineSpan ℝ s)) :
    intrinsicFrontier ℝ (f '' s) = f '' intrinsicFrontier ℝ s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let A := affineSpan ℝ s
  let B := affineSpan ℝ (f '' s)
  let : Nonempty A := ⟨⟨hs.choose, subset_affineSpan ℝ s hs.choose_spec⟩⟩
  let : Nonempty B := ⟨⟨f hs.choose,
    subset_affineSpan ℝ (f '' s) (mem_image_of_mem f hs.choose_spec)⟩⟩
  have hmap : A.map f = B := AffineSubspace.map_span f s
  let g : A →ᵃ[ℝ] B := f.restrict hmap.le
  have hginj : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (hf x.property y.property (congrArg Subtype.val hxy))
  let e : A ≃ᵃ[ℝ] B := AffineEquiv.ofBijective
    ⟨hginj, AffineMap.restrict.surjective f hmap⟩
  let h := e.toContinuousAffineEquiv.toHomeomorph
  have hpre : h '' (Subtype.val ⁻¹' s : Set A) =
      (Subtype.val ⁻¹' (f '' s) : Set B) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hy
      refine ⟨⟨x, subset_affineSpan ℝ s hx⟩, hx, ?_⟩
      exact Subtype.ext hxy
  change Subtype.val '' frontier (Subtype.val ⁻¹' (f '' s) : Set B) =
    f '' (Subtype.val '' frontier (Subtype.val ⁻¹' s : Set A))
  rw [← hpre, ← h.image_frontier, image_image, image_image]
  rfl
end AffineMap
end
section
open Set
section Algebraic
variable {𝕜 ι E F : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]
theorem AffineIndependent.ac1X {v : ι → E}
    (hv : Jb 𝕜 v) {s : Set ι} (hs : s.Nonempty) {p : E}
    (hp : p ∈ affineSpan 𝕜 (v '' s)) (Q : E →ₗ[𝕜] F)
    (hker : Q.ker = (affineSpan 𝕜 (v '' s)).direction) :
    Qy 𝕜 (fun i : {i // i ∉ s} => Q (v i - p)) := by
  classical
  obtain ⟨i0, hi0⟩ := hs
  let v0 : {i : ι // i ≠ i0} → E := fun i => v i - v i0
  have hv0 : Qy 𝕜 v0 := by
    simpa only [vsub_eq_sub] using
      (affineIndependent_iff_linearIndependent_vsub 𝕜 v i0).mp hv
  let outer : {i // i ∉ s} → {i : ι // i ≠ i0} :=
    fun i => ⟨i.val, fun he => i.property (he ▸ hi0)⟩
  have hout : Function.Injective outer := by
    intro i j hij
    exact Subtype.ext (congrArg (fun z : {i : ι // i ≠ i0} => z.val) hij)
  let central : Set {i : ι // i ≠ i0} := {i | i.val ∈ s}
  have hd : Disjoint (range outer) central := by
    apply disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ hi
    exact i.property hi
  have hdir : (affineSpan 𝕜 (v '' s)).direction =
      Submodule.span 𝕜 (v0 '' central) := by
    rw [direction_affineSpan, vectorSpan_image_eq_span_vsub_set_right_ne 𝕜 v hi0]
    congr 1
    rw [image_image]
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi.2⟩, hi.1, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.val, ⟨hi, i.property⟩, rfl⟩
  have hmap : Qy 𝕜 (Q ∘ (v0 ∘ outer)) := by
    apply (hv0.comp outer hout).map
    rw [hker, hdir, Set.range_comp]
    exact hv0.disjoint_span_image hd
  have hpa : Q (p - v i0) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [hker]
    exact (affineSpan 𝕜 (v '' s)).vsub_mem_direction hp
      (mem_affineSpan 𝕜 (mem_image_of_mem v hi0))
  have he : (fun i : {i // i ∉ s} => Q (v i - p)) = Q ∘ (v0 ∘ outer) := by
    funext i
    change Q (v i - p) = Q (v i - v i0)
    have hvp : v i - p = (v i - v i0) - (p - v i0) := by abel
    rw [hvp, map_sub, hpa, sub_zero]
  rwa [he]
end Algebraic
section Orthogonal
variable {ι E : Type*} [Qb E] [Ql ℝ E]
  [FiniteDimensional ℝ E]
theorem AffineIndependent.acYy {v : ι → E}
    (hv : Jb ℝ v) {s : Set ι} (hs : s.Nonempty) {p : E}
    (hp : p ∈ affineSpan ℝ (v '' s)) :
    Qy ℝ (fun i : {i // i ∉ s} =>
      (affineSpan ℝ (v '' s)).directionᗮ.orthogonalProjectionOnto (v i - p)) := by
  apply hv.ac1X hs hp
  exact Submodule.ker_orthogonalProjectionOnto.trans
    (Submodule.orthogonal_orthogonal _)
end Orthogonal
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rGl (A : E →ᵃ[ℝ] ℝ)
    {S d : Set E} (hdS : d ⊆ S) (aiW : d ⊆ {x | A x = 0})
    (q v : E) (hv : A.linear v = 1) (g : E → ℝ)
    (hg : ∀ x ∈ S, 0 ≤ g x) (bV4 : ∀ x ∈ d, g x = 0 ↔ x = q)
    (hneg : ∀ x ∈ S, A x < 0 → g x = 0)
    (abZ : ∀ x ∈ S, A x = 0 → x ∉ d → g x = 0)
    {t : ℝ} (ht : 0 < t) (H : E → E)
    (hH : ∀ x ∈ S, H x = x + (t * g x) • v) :
    H '' S ∩ {x | A x = 0} = ((S ∩ {x | A x = 0}) \ d) ∪ (d ∩ {q}) := by
  have ju (x : E) (hx : x ∈ S) : A (H x) = A x + t * g x := by
    rw [hH x hx, add_comm x]
    change A ((t * g x) • v +ᵥ x) = A x + t * g x
    rw [A.map_vadd, map_smul, hv]
    simp [add_comm]
  have hfix (x : E) (hx : x ∈ S) (hz : g x = 0) : H x = x := by
    rw [hH x hx, hz, mul_zero, zero_smul, add_zero]
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hzero⟩
    have heq : A y + t * g y = 0 := (ju y hy).symm.trans hzero
    have hyA : A y = 0 := by
      rcases lt_trichotomy (A y) 0 with hlt | he | hgt
      · rw [hneg y hy hlt, mul_zero, add_zero] at heq
        exact heq
      · exact he
      · have hn := mul_nonneg ht.le (hg y hy)
        linarith
    have hgy : g y = 0 := by
      rw [hyA, zero_add] at heq
      exact (mul_eq_zero.mp heq).resolve_left ht.ne'
    rw [hfix y hy hgy]
    by_cases hyd : y ∈ d
    · exact Or.inr ⟨hyd, (bV4 y hyd).mp hgy⟩
    · exact Or.inl ⟨⟨hy, hyA⟩, hyd⟩
  · rintro (⟨⟨hxS, hxA⟩, hxd⟩ | ⟨hxd, hxq⟩)
    · exact ⟨⟨x, hxS, hfix x hxS (abZ x hxS hxA hxd)⟩, hxA⟩
    · exact ⟨⟨x, hdS hxd, hfix x (hdS hxd) ((bV4 x hxd).mpr hxq)⟩, aiW hxd⟩
end AffineMap
end
section
open Set AffineMap Module
namespace AffineSubspace
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem ac1n (A : Qs ℝ E) (hA : A ≠ ⊤) :
    Dense (A : Set E)ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  have htop := isOpen_interior.affineSpan_eq_top (Set.nonempty_iff_ne_empty.mpr h)
  have hle : affineSpan ℝ (interior (A : Set E)) ≤ A := affineSpan_le.mpr interior_subset
  exact hA (top_le_iff.mp (htop ▸ hle))
theorem rMX (A : Qs ℝ E)
    {x z : E} (hx : x ∉ A) (hz : z ∉ affineSpan ℝ (insert x (A : Set E))) :
    segment ℝ x z ⊆ (A : Set E)ᶜ := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, _, rfl⟩ htA
  change lineMap x z t ∈ A at htA
  by_cases ht : t = 0
  · exact hx (by simpa only [ht, lineMap_apply_zero] using htA)
  · apply hz
    have w8 := lineMap_mem (Q := affineSpan ℝ (insert x (A : Set E))) t⁻¹
      (subset_affineSpan ℝ _ (mem_insert x _))
      (subset_affineSpan ℝ _ (mem_insert_of_mem _ htA))
    simpa only [lineMap_lineMap_right, inv_mul_cancel₀ ht, lineMap_apply_one] using w8
variable [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem ac1o (A : Qs ℝ E)
    (hA : Module.finrank ℝ A.direction + 1 < Module.finrank ℝ E) (x : E) :
    affineSpan ℝ (insert x (A : Set E)) ≠ ⊤ := by
  intro he
  have h := finrank_vectorSpan_insert_le A x
  rw [← direction_affineSpan, he, direction_top, finrank_top] at h
  omega
theorem eg1 {ι : Type*} [Finite ι] (A : ι → Qs ℝ E)
    (hA : ∀ i, A i ≠ ⊤) : Dense (⋃ i, (A i : Set E))ᶜ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [compl_iUnion]
  exact dense_iInter_of_isOpen (fun i => (A i).closed_of_finiteDimensional.isOpen_compl)
    (fun i => (A i).ac1n (hA i))
theorem gRD {ι : Type*} [Finite ι]
    (A : ι → Qs ℝ E)
    (hA : ∀ i, Module.finrank ℝ (A i).direction + 1 < Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U) (hne : U.Nonempty) :
    Jd (U \ ⋃ i, (A i : Set E)) := by
  have kZ : ∀ i, A i ≠ ⊤ := by
    intro i he
    have hi := hA i
    rw [he, direction_top, finrank_top] at hi
    omega
  obtain ⟨x, hxU, hxA⟩ := (eg1 A kZ).inter_open_nonempty U hU hne
  refine ⟨x, ⟨hxU, hxA⟩, ?_⟩
  intro y hy
  let B : Bool × ι → Qs ℝ E := fun j =>
    affineSpan ℝ (insert (if j.1 then x else y) (A j.2 : Set E))
  have hB : ∀ j, B j ≠ ⊤ := fun j =>
    (A j.2).ac1o (hA j.2) _
  obtain ⟨z, hzU, hzB⟩ := (eg1 B hB).inter_open_nonempty U hU hne
  have hz (b : Bool) (i : ι) : z ∉ B (b, i) := fun hi => hzB (mem_iUnion.mpr ⟨(b, i), hi⟩)
  have ac1p : segment ℝ x z ⊆ U \ ⋃ i, (A i : Set E) := by
    intro w hw
    refine ⟨hconv.segment_subset hxU hzU hw, ?_⟩
    intro hwA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwA
    exact (A i).rMX
      (fun h => hxA (mem_iUnion.mpr ⟨i, h⟩)) (hz true i) hw hi
  have ac1q : segment ℝ y z ⊆ U \ ⋃ i, (A i : Set E) := by
    intro w hw
    refine ⟨hconv.segment_subset hy.1 hzU hw, ?_⟩
    intro hwA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwA
    exact (A i).rMX
      (fun h => hy.2 (mem_iUnion.mpr ⟨i, h⟩)) (hz false i) hw hi
  exact (JoinedIn.of_segment_subset ac1p).trans (JoinedIn.of_segment_subset ac1q).symm
end AffineSubspace
end
section
open Set
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem Convex.egv
    {C : Set E} (hC : Convex ℝ C) (A : E →ᵃ[ℝ] ℝ)
    {x z : E} (hx : x ∈ C) (hz : z ∈ C) (hlt : A z < A x) :
    x ∈ closure (C ∩ {y | A y < A x}) := by
  apply closure_mono _ (segment_subset_closure_openSegment (right_mem_segment ℝ z x))
  intro y hy
  refine ⟨hC.openSegment_subset hz hx hy, ?_⟩
  have hAy : A y ∈ openSegment ℝ (A z) (A x) := by
    rw [← image_openSegment ℝ A z x]
    exact mem_image_of_mem A hy
  exact (openSegment_subset_Ioo hlt hAy).2
theorem Convex.eB0
    {C : Set E} (hC : Convex ℝ C) (A : E →ᵃ[ℝ] ℝ)
    {x z : E} (hx : x ∈ C) (hz : z ∈ C) (hlt : A x < A z) :
    x ∈ closure (C ∩ {y | A x < A y}) := by
  simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using
    hC.egv (-A) hx hz (neg_lt_neg hlt)
namespace Homeomorph
variable {X Y : Type*} [Qa X] [Qa Y]
theorem rI8
    {S : Set X} {T : Set Y} (H : S ≃ₜ T) (A : X → ℝ) (B : Y → ℝ)
    (ju : ∀ y : S, B (H y) = A y) (x : S)
    (hlo : (x : X) ∈ closure (S ∩ {y | A y < A x})) :
    (H x : Y) ∈ closure (T ∩ {y | B y < B (H x)}) := by
  have a1i : x ∈ closure ((Subtype.val : S → X) ⁻¹' {y | A y < A x}) := by
    rwa [closure_subtype, Subtype.image_preimage_val]
  have hcont : Qg (fun y : S => (H y : Y)) :=
    continuous_subtype_val.comp H.continuous
  apply hcont.continuousWithinAt.mem_closure a1i
  intro y hy
  refine ⟨(H y).property, ?_⟩
  change B (H y) < B (H x)
  rw [ju y, ju x]
  exact hy
theorem acPO
    {S : Set X} {T : Set Y} (H : S ≃ₜ T) (A : X → ℝ) (B : Y → ℝ)
    (ju : ∀ y : S, B (H y) = A y) (x : S)
    (hhi : (x : X) ∈ closure (S ∩ {y | A x < A y})) :
    (H x : Y) ∈ closure (T ∩ {y | B (H x) < B y}) := by
  simpa only [neg_lt_neg_iff] using H.rI8
    (fun y => -A y) (fun y => -B y) (fun y => congrArg Neg.neg (ju y)) x
      (by simpa only [neg_lt_neg_iff] using hhi)
end Homeomorph
end
section
open Set Filter
open scoped Topology
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qa E]
  [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
theorem IsCompact.rHE {C U : Set E} (hC : Qf C)
    (hc : Convex ℝ C) (hi : (interior C).Nonempty) (hU : IsOpen U)
    (cW : frontier C ⊆ U) :
    ∃ D : Set E, Qf D ∧ Convex ℝ D ∧ (interior D).Nonempty ∧
      D ⊆ interior C ∧ C \ interior D ⊆ U := by
  obtain ⟨p, hp⟩ := hi
  let K := C \ U
  have hK : Qf K := hC.diff hU
  have hKi : K ⊆ interior C := by
    intro x hx
    by_contra hxi
    exact hx.2 (cW (by
      rw [frontier, hC.isClosed.closure_eq]
      exact ⟨hx.1, hxi⟩))
  have iJ : ∀ᶠ t : ℝ in 𝓝 1, ∀ x ∈ K, t⁻¹ • (x - p) + p ∈ interior C := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hcont : Qq (fun z : ℝ × E => z.1⁻¹ • (z.2 - p) + p) (1, x) :=
      ((continuousAt_fst.inv₀ one_ne_zero).smul
        (continuousAt_snd.sub continuousAt_const)).add continuousAt_const
    apply hcont.eventually_mem
    simpa only [inv_one, one_smul, sub_add_cancel] using
      isOpen_interior.mem_nhds (hKi hx)
  have u7 : ∀ᶠ t : ℝ in 𝓝[<] 1,
      0 < t ∧ t < 1 ∧ ∀ x ∈ K, t⁻¹ • (x - p) + p ∈ interior C := by
    filter_upwards [iJ.filter_mono nhdsWithin_le_nhds,
      (eventually_gt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hpos hlt
    exact ⟨hpos, hlt, ht⟩
  obtain ⟨t, ht0, ht1, htK⟩ := u7.exists
  let D := AffineMap.homothety p t '' C
  have hopen := AffineMap.homothety_isOpenMap p t ht0.ne'
  have hDi : AffineMap.homothety p t '' interior C ⊆ interior D :=
    hopen.image_interior_subset C
  have hKD : K ⊆ interior D := by
    intro x hx
    apply hDi
    refine ⟨AffineMap.homothety p t⁻¹ x, htK x hx, ?_⟩
    exact (AffineEquiv.homothetyUnitsMulHom p (Units.mk0 t ht0.ne')).apply_symm_apply x
  refine ⟨D, hC.image (AffineMap.homothety_continuous p t),
    hc.affine_image _, ⟨AffineMap.homothety p t p, hDi ⟨p, hp, rfl⟩⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hc.openSegment_interior_self_subset_interior hp hx
      (lineMap_mem_openSegment ℝ p x ⟨ht0, ht1⟩)
  · intro x hx
    by_contra hxu
    exact hx.2 (hKD ⟨hx.1, hxu⟩)
end
section
open Set
protected theorem Convex.intrinsicInterior
    {E : Type*} [Qb E] [Qd ℝ E]
    {S : Set E} (hS : Convex ℝ S) : Convex ℝ (intrinsicInterior ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [intrinsicInterior_empty]
    exact convex_empty
  let P := affineSpan ℝ S
  let pP : P := ⟨p, subset_affineSpan ℝ S hp⟩
  let : Nonempty P := ⟨pP⟩
  let e : P.direction ≃ᵃⁱ[ℝ] P := AffineIsometryEquiv.vaddConst ℝ pP
  let a : P.direction →ᵃⁱ[ℝ] E := P.subtypeₐᵢ.comp e.toAffineIsometry
  let B : Set P := Subtype.val ⁻¹' S
  let C : Set P.direction := a ⁻¹' S
  have hC : Convex ℝ C := hS.affine_preimage a.toAffineMap
  have himage : a '' interior C = intrinsicInterior ℝ S := by
    change (Subtype.val ∘ e.toHomeomorph) '' interior (e.toHomeomorph ⁻¹' B) =
      Subtype.val '' interior B
    rw [← e.toHomeomorph.preimage_interior]
    calc
      (Subtype.val ∘ e.toHomeomorph) '' (e.toHomeomorph ⁻¹' interior B) =
          Subtype.val '' (e.toHomeomorph '' (e.toHomeomorph ⁻¹' interior B)) := by
        rw [image_image]
        rfl
      _ = Subtype.val '' interior B := by
        rw [e.toHomeomorph.surjective.image_preimage]
  rw [← himage]
  exact hC.interior.affine_image a.toAffineMap
end
section
open Set
namespace Convex
variable {E : Type*} [AddCommGroup E] [Qa E]
  [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E]
theorem acWQ {C : Set E} (hcv : Convex ℝ C) (hC : IsClosed C)
    (A : E →ᵃ[ℝ] ℝ) (hA : ∀ x ∈ C, A x ≤ 0)
    (hne : (C ∩ {x | A x < 0}).Nonempty) :
    closure (C ∩ {x | A x < 0}) = C := by
  apply Subset.antisymm (closure_minimal inter_subset_left hC)
  obtain ⟨y, hyC, hyA⟩ := hne
  intro x hx
  have acW : openSegment ℝ x y ⊆ C ∩ {z | A z < 0} := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hcv hx hyC ha.le hb.le hab, ?_⟩
    change A (a • x + b • y) < 0
    rw [Convex.combo_affine_apply hab]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha.le (hA x hx))
      (mul_neg_of_pos_of_neg hb hyA)
  exact closure_mono acW (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
end Convex
end
section
open Set
open scoped unitInterval
namespace Path
variable {E : Type*} [Qb E] [Qd ℝ E]
noncomputable def cU9 (s : Set E) (a b : s)
    (acW : segment ℝ (a : E) (b : E) ⊆ s) : Path a b where
  toFun t := ⟨Path.segment (a : E) (b : E) t,
    acW (by rw [← Path.range_segment]; exact mem_range_self _)⟩
  continuous_toFun := (Path.segment (a : E) (b : E)).continuous.subtype_mk _
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp
theorem mDz (s : Set E) (a b : s)
    (acW : segment ℝ (a : E) (b : E) ⊆ s) (t : unitInterval) :
    (cU9 s a b acW t : E) = AffineMap.lineMap (a : E) (b : E) (t : ℝ) := rfl
theorem e2J {U s : Set E} (hs : Convex ℝ s) (hsub : s ⊆ U)
    {a b : U} (p q : Path a b)
    (hp : ∀ t, (p t : E) ∈ s) (hq : ∀ t, (q t : E) ∈ s) : p.Homotopic q := by
  refine ⟨{
    toFun := fun z => ⟨AffineMap.lineMap (p z.2 : E) (q z.2 : E) (z.1 : ℝ),
      hsub (hs.lineMap_mem (hp z.2) (hq z.2) z.1.property)⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · apply Continuous.subtype_mk
    dsimp [AffineMap.lineMap_apply]
    fun_prop
  · intro t
    apply Subtype.ext
    simp
  · intro t
    apply Subtype.ext
    simp
  · intro t x hx
    rcases hx with rfl | rfl <;> apply Subtype.ext <;> simp
theorem f6S {U s : Set E} (hs : Convex ℝ s)
    (a b : U) (acW : segment ℝ (a : E) (b : E) ⊆ U)
    (ha : (a : E) ∈ s) (hb : (b : E) ∈ s) (t : unitInterval) :
    (cU9 U a b acW t : E) ∈ s :=
  hs.lineMap_mem ha hb t.property
end Path
namespace Path.Homotopic
theorem acXa {X : Type*} [Qa X] {n : ℕ}
    (a : Fin (n + 1) → X) (y : X)
    (r : (i : Fin (n + 1)) → Path y (a i))
    (p : (i : Fin n) → Path (a i.castSucc) (a i.succ))
    (hp : ∀ i, (p i).Homotopic ((r i.castSucc).symm.trans (r i.succ))) :
    (Path.concat a p).Homotopic ((r 0).symm.trans (r (Fin.last n))) := by
  induction n with
  | zero =>
    simpa only [Path.concat_zero, Fin.reduceLast] using (symm_trans (r 0)).symm
  | succ n ih =>
    rw [Path.concat_succ]
    have h := (ih (a ∘ Fin.castSucc) (fun i => r i.castSucc)
      (fun i => p i.castSucc) (fun i => hp i.castSucc)).hcomp (hp (Fin.last n))
    refine h.trans ?_
    apply Path.Homotopic.Quotient.eq.mp
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (r (Fin.last n).castSucc)),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    rfl
end Path.Homotopic
end
section
open Set
namespace ContinuousOn
theorem ac0P
    {E ι : Type*} [Qb E] [Qd ℝ E] [Finite ι]
    {f : E → ℝ} {B : Set E} (hf : Qh f B) (hB : Convex ℝ B)
    (A : ι → E →ᴬ[ℝ] ℝ) (w : E)
    (hA : ∀ i, (A i).contLinear w = 1)
    (ao3 : ∀ y ∈ B, ∃ i, f y = A i y)
    {x : E} {t : ℝ} (hx : x ∈ B) (hxt : t • w + x ∈ B) :
    f (t • w + x) = f x + t := by
  let q : ℝ → E := fun u => (u * t) • w + x
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hqB : MapsTo q (Icc 0 1) B := by
    intro u hu
    have h := hB.lineMap_mem hx hxt hu
    simpa only [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul]
      using h
  let g : ℝ → ℝ := fun u => f (q u) - u * t
  have hgc : Qh g (Icc 0 1) :=
    (hf.comp hq.continuousOn hqB).sub (continuous_id.mul continuous_const).continuousOn
  have hfinite : (g '' Icc 0 1).Finite := by
    apply (finite_range (fun i => A i x)).subset
    rintro z ⟨u, hu, rfl⟩
    obtain ⟨i, hi⟩ := ao3 (q u) (hqB hu)
    refine ⟨i, ?_⟩
    dsimp [g]
    rw [hi]
    change A i x = A i ((u * t) • w +ᵥ x) - u * t
    rw [ContinuousAffineMap.map_vadd, map_smul, hA i]
    change A i x = (u * t) * 1 + A i x - u * t
    ring
  have hpre := isPreconnected_Icc.image g hgc
  have hzero : g 0 ∈ g '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hone : g 1 ∈ g '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have heq : g 1 = g 0 := by
    by_contra hne
    exact hpre.infinite_of_nontrivial ⟨g 1, hone, g 0, hzero, hne⟩ hfinite
  have hdiff : f (t • w + x) - t = f x := by
    simpa only [g, q, one_mul, zero_mul, zero_smul, zero_add, sub_zero] using heq
  exact sub_eq_iff_eq_add.mp hdiff
end ContinuousOn
end
section
open Set
namespace LinearMap
private theorem rMU (A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ)
    (x : (ℝ × ℝ) × ℝ) :
    A x = A ((1, 0), 0) * x.1.1 + A ((0, 1), 0) * x.1.2 +
      A ((0, 0), 1) * x.2 := by
  have hx : x = x.1.1 • (((1, 0), 0) : (ℝ × ℝ) × ℝ) +
      x.1.2 • (((0, 1), 0) : (ℝ × ℝ) × ℝ) +
      x.2 • (((0, 0), 1) : (ℝ × ℝ) × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  change x.1.1 * A ((1, 0), 0) + x.1.2 * A ((0, 1), 0) +
    x.2 * A ((0, 0), 1) = _
  ring
private theorem rMV
    (A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ) (ha : A ((1, 0), 0) ≠ 0) :
    ∃ e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ),
      (∀ x, A (e x) = x.1.1) ∧ ∀ x, (e x).2 = x.2 := by
  let a := A ((1, 0), 0)
  let b := A ((0, 1), 0)
  let c := A ((0, 0), 1)
  let X : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Y : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Z : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let F := ((a⁻¹ • (X - b • Y - c • Z)).prod Y).prod Z
  let G := ((a • X + b • Y + c • Z).prod Y).prod Z
  have hF (x : (ℝ × ℝ) × ℝ) :
      F x = ((a⁻¹ * (x.1.1 - b * x.1.2 - c * x.2), x.1.2), x.2) := rfl
  have hG (x : (ℝ × ℝ) × ℝ) :
      G x = ((a * x.1.1 + b * x.1.2 + c * x.2, x.1.2), x.2) := rfl
  let e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ) :=
    { F with
      invFun := G
      left_inv := by
        intro x
        change G (F x) = x
        rw [hG, hF]
        ext <;> dsimp
        field_simp [show a ≠ 0 from ha]
        <;> ring
      right_inv := by
        intro x
        change F (G x) = x
        rw [hF, hG]
        ext <;> dsimp
        field_simp [show a ≠ 0 from ha]
        <;> ring }
  refine ⟨e, ?_, fun _ => rfl⟩
  intro x
  rw [rMU]
  change a * (a⁻¹ * (x.1.1 - b * x.1.2 - c * x.2)) + b * x.1.2 + c * x.2 = x.1.1
  field_simp [show a ≠ 0 from ha]
  <;> ring
theorem rcn
    (A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ)
    (hA : ∃ x : (ℝ × ℝ) × ℝ, x.2 = 0 ∧ A x ≠ 0) :
    ∃ e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] ((ℝ × ℝ) × ℝ),
      (∀ x, A (e x) = x.1.1) ∧ ∀ x, (e x).2 = x.2 := by
  by_cases ha : A ((1, 0), 0) ≠ 0
  · exact rMV A ha
  have ha0 : A ((1, 0), 0) = 0 := not_ne_iff.mp ha
  have hb : A ((0, 1), 0) ≠ 0 := by
    intro hb
    obtain ⟨x, hx, hAx⟩ := hA
    apply hAx
    rw [rMU, ha0, hb, hx]
    ring
  let S := (LinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)
  let B := A.comp S.toLinearMap
  have hB : B ((1, 0), 0) ≠ 0 := hb
  obtain ⟨e, he, hz⟩ := rMV B hB
  exact ⟨e.trans S, he, hz⟩
end LinearMap
namespace Submodule
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem ac1m (L : Submodule ℝ E)
    (hdim : Module.finrank ℝ E = 3) (hL : Module.finrank ℝ L = 2)
    (A : E →ₗ[ℝ] ℝ) (hA : ∃ v ∈ L, A v ≠ 0) :
    ∃ e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] E,
      (∀ x, A (e x) = x.1.1) ∧ ∀ x, e x ∈ L ↔ x.2 = 0 := by
  classical
  obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
  have hW : Module.finrank ℝ W = 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hLW
    omega
  let eL : (ℝ × ℝ) ≃ₗ[ℝ] L := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod, hL])
  let eW : ℝ ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by simp [hW])
  let e0 := (eL.prodCongr eW).trans (L.prodEquivOfIsCompl W hLW)
  have he0 (x : (ℝ × ℝ) × ℝ) : e0 x ∈ L ↔ x.2 = 0 := by
    have h := (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero L W hLW
      (x := e0 x)).symm
    simpa only [e0, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, eW.map_eq_zero_iff] using h
  let B := A.comp e0.toLinearMap
  have hB : ∃ x : (ℝ × ℝ) × ℝ, x.2 = 0 ∧ B x ≠ 0 := by
    obtain ⟨v, hv, hAv⟩ := hA
    refine ⟨e0.symm v, (he0 _).mp ?_, ?_⟩
    · simpa only [e0.apply_symm_apply] using hv
    · change A (e0 (e0.symm v)) ≠ 0
      simpa only [e0.apply_symm_apply] using hAv
  obtain ⟨e, he, hz⟩ := B.rcn hB
  refine ⟨(e.trans e0).toContinuousLinearEquiv, he, ?_⟩
  intro x
  change e0 (e x) ∈ L ↔ x.2 = 0
  rw [he0, hz]
end Submodule
namespace AffineSubspace
variable {E : Type*} [Qb E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem eBV (P : Qs ℝ E)
    (hdim : Module.finrank ℝ E = 3) (hP : Module.finrank ℝ P.direction = 2)
    (A : E →ᵃ[ℝ] ℝ) (hA : ∃ u ∈ P, ∃ v ∈ P, A u ≠ A v)
    {p : E} (hp : p ∈ P) :
    ∃ f : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E,
      f 0 = p ∧ (∀ x, A (f x) = A p + x.1.1) ∧
      ∀ x, f x ∈ P ↔ x.2 = 0 := by
  have hdir : ∃ v ∈ P.direction, A.linear v ≠ 0 := by
    obtain ⟨u, hu, v, hv, huv⟩ := hA
    refine ⟨u - v, P.vsub_mem_direction hu hv, ?_⟩
    have h := A.linearMap_vsub u v
    change A.linear (u - v) = A u - A v at h
    rw [h]
    exact sub_ne_zero.mpr huv
  obtain ⟨e, he, adH⟩ := P.direction.ac1m hdim hP A.linear hdir
  let f := e.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ E p)
  have hf (x : (ℝ × ℝ) × ℝ) : f x = e x + p := add_comm _ _
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hf, map_zero, zero_add]
  · intro x
    rw [hf]
    change A (e x +ᵥ p) = A p + x.1.1
    rw [A.map_vadd, he, add_comm]
    rfl
  · intro x
    rw [hf]
    change e x +ᵥ p ∈ P ↔ x.2 = 0
    rw [P.vadd_mem_iff_mem_direction _ hp, adH]
end AffineSubspace
end
section
namespace ContinuousLinearEquiv
theorem ac1l {ι : Type*} [Finite ι]
    {v : ι → ℝ} (hv : v ≠ 0) :
    ∃ e : (ι → ℝ) ≃L[ℝ] (ι → ℝ), e v = fun _ => 1 := by
  let := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let w : ι → ℝ := fun j => 1 - v j
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.id + ((v i)⁻¹ • LinearMap.proj i).smulRight w
  let g : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.id - (LinearMap.proj i).smulRight w
  have hf (y : ι → ℝ) (j : ι) : f y j = y j + (v i)⁻¹ * y i * (1 - v j) := rfl
  have hg (z : ι → ℝ) (j : ι) : g z j = z j - z i * (1 - v j) := rfl
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { f with
      invFun := g
      left_inv := by
        intro y
        funext j
        change g (f y) j = y j
        simp only [hg, hf]
        field_simp [hi]
        ring
      right_inv := by
        intro z
        funext j
        change f (g z) j = z j
        simp only [hf, hg]
        field_simp [hi]
        ring }
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  funext j
  change f v j = 1
  rw [hf, inv_mul_cancel₀ hi, one_mul]
  ring
end ContinuousLinearEquiv
end
section
open Set
open scoped BigOperators
namespace Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rM8 (s : Finset E) (A : E →ᵃ[ℝ] ℝ)
    {c x : E}
    (hc : ∃ u : E → ℝ, (∀ v ∈ s, 0 < u v) ∧
      (∑ v ∈ s, u v) = 1 ∧ (∑ v ∈ s, u v • v) = c)
    (hx : x ∈ convexHull ℝ (s : Set E)) (hAx : A x < 0) (hAc : 0 < A c) :
    ∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = z) ∧ A z = 0 := by
  obtain ⟨u, hu, mxR, aw6⟩ := hc
  obtain ⟨w, hw, bDH, a94⟩ := mem_convexHull'.mp hx
  let r : ℝ := -A x / (A c - A x)
  have hden : 0 < A c - A x := by linarith
  have hr : 0 < r := div_pos (neg_pos.mpr hAx) hden
  have hr1 : r < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨AffineMap.lineMap x c r,
    ⟨fun v => (1 - r) * w v + r * u v, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hr1).le (hw v hv))
      (mul_pos hr (hu v hv))
  · simp only [sum_add_distrib, ← mul_sum, bDH, mxR, mul_one]
    ring
  · simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum, a94, aw6,
      AffineMap.lineMap_apply_module]
  · rw [A.apply_lineMap, AffineMap.lineMap_apply_ring']
    dsimp only [r]
    field_simp
    ring
theorem kvY {s t : Finset E} (hst : s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {x y : E}
    (hx : ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = x)
    (hy : ∃ w : E → ℝ, (∀ v ∈ t, 0 < w v) ∧
      (∑ v ∈ t, w v) = 1 ∧ (∑ v ∈ t, w v • v) = y)
    (hzero : (∃ z : E, (∃ w : E → ℝ, (∀ v ∈ t, 0 < w v) ∧
      (∑ v ∈ t, w v) = 1 ∧ (∑ v ∈ t, w v • v) = z) ∧ A z = 0) → A y = 0) :
    (A x ≤ 0 ∧ A y ≤ 0) ∨ (0 ≤ A x ∧ 0 ≤ A y) := by
  have hxt : x ∈ convexHull ℝ (t : Set E) := by
    obtain ⟨w, hw, hsum, hval⟩ := hx
    exact convexHull_mono hst
      (mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩)
  have ac14 : ¬(A x < 0 ∧ 0 < A y) := by
    rintro ⟨hAx, hAy⟩
    have he := hzero (t.rM8 A hy hxt hAx hAy)
    linarith
  have ac15 : ¬(0 < A x ∧ A y < 0) := by
    rintro ⟨hAx, hAy⟩
    obtain ⟨z, hz, hAz⟩ := t.rM8 (-A) hy hxt
      (by change -A x < 0; linarith) (by change 0 < -A y; linarith)
    change -(A z) = 0 at hAz
    have he := hzero ⟨z, hz, neg_eq_zero.mp hAz⟩
    linarith
  rcases le_total (A x) 0 with h | h
  · by_cases hy0 : A y ≤ 0
    · exact Or.inl ⟨h, hy0⟩
    · exact Or.inr ⟨by by_contra hx0; exact ac14 ⟨lt_of_not_ge hx0, lt_of_not_ge hy0⟩,
        (lt_of_not_ge hy0).le⟩
  · by_cases hy0 : 0 ≤ A y
    · exact Or.inr ⟨h, hy0⟩
    · exact Or.inl ⟨by by_contra hx0; exact ac15 ⟨lt_of_not_ge hx0, lt_of_not_ge hy0⟩,
        (lt_of_not_ge hy0).le⟩
end Finset
end
section
open Set
theorem AddCircle.kuf {p : ℝ} [Fact (0 < p)] (x : Qt p) :
    IsConnected ({x}ᶜ : Set (Qt p)) := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    let e := AddCircle.openPartialHomeomorphCoe p a
    change IsConnected e.target
    rw [← e.image_source_eq_target]
    exact (isConnected_Ioo (lt_add_of_pos_right a (Fact.out : 0 < p))).image
      e e.continuousOn
theorem Circle.kuf (q : Circle) :
    IsConnected ({q}ᶜ : Set Circle) := by
  let e : Qt (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have h := (AddCircle.kuf (e.symm q)).image e
    e.continuous.continuousOn
  rwa [e.image_compl, image_singleton, e.apply_symm_apply] at h
end
section
open Set AffineMap
variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]
theorem Wbtw.iMu {a b c : E} (h : Wbtw R a b c) :
    segment R a b ∪ segment R b c = segment R a c := by
  obtain ⟨t, ht, rfl⟩ := h
  have hsplit : segment R (0 : R) t ∪ segment R t 1 = Icc (0 : R) 1 := by
    rw [segment_eq_uIcc, segment_eq_uIcc, uIcc_of_le ht.1, uIcc_of_le ht.2]
    exact Icc_union_Icc_eq_Icc ht.1 ht.2
  calc
    segment R a (lineMap a c t) ∪ segment R (lineMap a c t) c =
        lineMap a c '' (segment R (0 : R) t ∪ segment R t 1) := by
      rw [image_union, image_segment, image_segment]
      simp
    _ = segment R a c := by rw [hsplit, segment_eq_image_lineMap]
theorem Collinear.rgH {a b c : E}
    (h : Collinear R ({a, b, c} : Set E)) (hab : a ≠ b) (hcb : c ≠ b)
    (hinter : segment R a b ∩ segment R b c ⊆ {b}) : Sbtw R a b c := by
  refine ⟨?_, hab.symm, hcb.symm⟩
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact h
  · exact (hcb (hinter ⟨h.symm.mem_segment, right_mem_segment R b c⟩)).elim
  · exact (hab (hinter ⟨left_mem_segment R a b, h.symm.mem_segment⟩)).elim
end
section
open Set
namespace Set
theorem IsPreconnected.rJ0 {X : Type*} [Qa X]
    {S s₀ s₁ : Set X} (hS : IsPreconnected S) (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (hcover : S ⊆ s₀ ∪ s₁) (hdisj : S ∩ (s₀ ∩ s₁) = ∅)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    (x ∈ s₀ ↔ y ∈ s₀) ∧ (x ∈ s₁ ↔ y ∈ s₁) := by
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS s₀ s₁ hs₀ hs₁ hcover hdisj
    with h | h
  · exact ⟨iff_of_true (h hx) (h hy), iff_of_false
      (fun hx₁ => (hdisj.subset ⟨hx, h hx, hx₁⟩).elim)
      (fun hy₁ => (hdisj.subset ⟨hy, h hy, hy₁⟩).elim)⟩
  · exact ⟨iff_of_false
      (fun hx₀ => (hdisj.subset ⟨hx, hx₀, h hx⟩).elim)
      (fun hy₀ => (hdisj.subset ⟨hy, hy₀, h hy⟩).elim), iff_of_true (h hx) (h hy)⟩
end Set
namespace Homeomorph
variable {E : Type*} [Qa E]
theorem fy7
    {B T b s₀ s₁ : Set E} {upper A : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁) (hcover : T ⊆ s₀ ∪ s₁)
    (hinter : s₀ ∩ s₁ ⊆ b) (aDA : b ⊆ {x | A x = 0})
    (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)})
    (hbase : (p : E × ℝ).1 ∉ b) :
    ((C p : E) ∈ s₀ ↔ (p : E × ℝ).1 ∈ s₀) ∧
      ((C p : E) ∈ s₁ ↔ (p : E × ℝ).1 ∈ s₁) := by
  let x := (p : E × ℝ).1
  let I := Icc (0 : ℝ) (upper x)
  let P : I → {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} :=
    fun z => ⟨(x, z), p.property.1, z.property⟩
  let f : I → E := fun z => C (P z)
  have hP : Qg P :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hf : Qg f := continuous_subtype_val.comp (C.continuous.comp hP)
  let : Qw I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hpre : IsPreconnected (range f) := isPreconnected_range hf
  have hcov : range f ⊆ s₀ ∪ s₁ := by
    rintro y ⟨z, rfl⟩
    exact hcover (C (P z)).property
  have hdisj : range f ∩ (s₀ ∩ s₁) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨z, rfl⟩, hy⟩
    have hfb : f z ∈ b := hinter hy
    have hz : (z : ℝ) = 0 := (ju (P z)).symm.trans (aDA hfb)
    exact hbase ((acR (P z) hz) ▸ hfb)
  have hmem : (C p : E) ∈ range f :=
    ⟨⟨(p : E × ℝ).2, p.property.2⟩, rfl⟩
  have hx : x ∈ range f := by
    let z : I := ⟨0, le_rfl, p.property.2.1.trans p.property.2.2⟩
    exact ⟨z, acR (P z) rfl⟩
  exact hpre.rJ0 hs₀ hs₁ hcov hdisj hmem hx
end Homeomorph
end
section
open Set
namespace Set
theorem acR4 {X : Type*}
    {B b k : Set X} {q : X} {upper g r : X → ℝ} {t a : ℝ}
    (hB : B = b ∪ k) (ayF : b ∩ k ⊆ {q}) (hzero : upper q = 0)
    (hgr : EqOn g r b) (hgk : ∀ x ∈ k, g x = 0)
    (ht : 0 < t) (hc : 0 < t * a) :
    {x : X | x ∈ B ∧ t * a ≤ upper x} =
        (b ∩ {x | t * a ≤ upper x}) ∪ (k ∩ {x | t * a ≤ upper x}) ∧
      {x : X | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)} =
        ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x}) ∪
          (k ∩ {x | t * a ≤ upper x}) ∧
      Disjoint (b ∩ {x | t * a ≤ upper x}) (k ∩ {x | t * a ≤ upper x}) ∧
      Disjoint ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x})
        (k ∩ {x | t * a ≤ upper x}) := by
  have hdisj : Disjoint (b ∩ {x | t * a ≤ upper x})
      (k ∩ {x | t * a ≤ upper x}) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hxq : x = q := ayF ⟨hx.1, hy.1⟩
    have hle : t * a ≤ 0 := by
      have hxu : t * a ≤ upper x := hx.2
      simpa only [hxq, hzero] using hxu
    exact (not_le_of_gt hc) hle
  have hsub : ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x}) ⊆
      b ∩ {x | t * a ≤ upper x} := fun _ hx => ⟨hx.1.1, hx.2⟩
  refine ⟨?_, ?_, hdisj, hdisj.mono hsub Subset.rfl⟩
  · ext x
    simp only [hB, mem_ofPred_eq, mem_union, mem_inter_iff]
    tauto
  · ext x
    constructor
    · intro hx
      rcases hB.subset hx.1 with hxb | hxk
      · apply Or.inl
        refine ⟨⟨hxb, ?_⟩, hx.2.2⟩
        have hmul : t * r x ≤ t * a := by
          simpa only [hgr hxb] using hx.2.1
        exact le_of_mul_le_mul_left hmul ht
      · exact Or.inr ⟨hxk, hx.2.2⟩
    · rintro (hx | hx)
      · refine ⟨hB.symm.subset (Or.inl hx.1.1), ?_, hx.2⟩
        rw [hgr hx.1.1]
        exact mul_le_mul_of_nonneg_left hx.1.2 ht.le
      · refine ⟨hB.symm.subset (Or.inr hx.1), ?_, hx.2⟩
        rw [hgk x hx.1, mul_zero]
        exact hc.le
end Set
end
section
open Set
namespace ContinuousMap
theorem rue
    {X Y : Type*} [Qa X] [Qa Y]
    (q : C(X, Y)) {A : Set Y}
    (h : frontier (q ⁻¹' A) = q ⁻¹' frontier A) :
    interior (q ⁻¹' A) = q ⁻¹' interior A := by
  rw [← self_sdiff_frontier, ← self_sdiff_frontier A, preimage_sdiff, h]
end ContinuousMap
end
