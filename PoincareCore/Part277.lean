/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Data.Int.Init
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import PoincareCore.Part274
import PoincareCore.Part275
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => IsCompact
local notation:max "Qk" => ContDiffAt
local notation:max "Ql" => TangentBundle
local notation:max "Qm" => Continuous
local notation:max "Qn" => ContDiffOn
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => IntervalIntegrable
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => ContDiff
local notation:max "Qs" => NormedAddCommGroup
local notation:max "Qt" => ConnectedSpace
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => IsContinuousRiemannianBundle
local notation:max "Qw" => HasCompactSupport
local notation:max "Qx" => TendstoUniformlyOn
local notation:max "Qy" => NormedSpace
local notation:max "Qz" => UniqueDiffOn
local notation:max "Ja" => DifferentiableOn
local notation:max "Jb" => ContMDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak q6
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem ova
    {K : Set Plane} (hK : MeasurableSet K) {f : ℕ → Plane → E} {u U : Plane → E}
    (heq : EqOn U u K)
    (hlim : Tendsto (fun j => eLpNorm (f j - U) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (f j - u) 2 (volume.restrict K)) atTop (𝓝 0) := by
  have hb (j : ℕ) : eLpNorm (f j - u) 2 (volume.restrict K) ≤ eLpNorm (f j - U) 2 volume := by
    calc
      _ = eLpNorm (f j - U) 2 (volume.restrict K) := eLpNorm_congr_ae (by
        filter_upwards [ae_restrict_mem hK] with x hx
        simp only [Pi.sub_apply, heq hx])
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hb
private theorem ovb
    {K : Set Plane} {f : ℕ → Plane → E} {u : Plane → E}
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict K)) (hu : MemLp u 2 (volume.restrict K))
    (hlim : Tendsto (fun j => eLpNorm (f j - u) 2 (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in K, ‖f j x - u x‖ ^ 2) atTop (𝓝 0) := by
  have hL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf u hu).mpr hlim
  have hs := (hL.sub_const (hu.toLp u)).norm.pow 2
  have heq (j : ℕ) : ‖(hf j).toLp (f j) - hu.toLp u‖ ^ 2 =
      ∫ x in K, ‖f j x - u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hf j).toLp (f j)) (hu.toLp u),
      (hf j).coeFn_toLp, hu.coeFn_toLp] with x hx hxf hxu
    simp only [hx, Pi.sub_apply, hxf, hxu]
  simpa only [heq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hs
theorem ou4
    {O K : Set Plane} (hO : IsOpen O) (hK : Qj K) (hKO : K ⊆ O)
    (u : Plane → E) (V : Fin 2 → Plane → E)
    (hu : MemLp u 2 (volume.restrict O)) (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i b, aaK i (fun p => V i p b) (fun p => u p b) O) :
    ∃ f : ℕ → Plane → E, (∀ j, Qr ℝ ∞ (f j)) ∧
      Tendsto (fun j => ∫ p in K, ‖f j p - u p‖ ^ 2) atTop (𝓝 0) ∧
      ∀ i : Fin 2, Tendsto (fun j => ∫ p in K,
        ‖fderiv ℝ (f j) p (EuclideanSpace.single i 1) - V i p‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨delta, hdelta, adr⟩ := hK.exists_cthickening_subset_open hO hKO
  let U := O.indicator u
  let W := fun i => O.indicator (V i)
  have hU : MemLp U 2 volume := (memLp_indicator_iff_restrict hO.measurableSet).mpr hu
  have hW (i : Fin 2) : MemLp (W i) 2 volume :=
    (memLp_indicator_iff_restrict hO.measurableSet).mpr (hV i)
  let r := fun j : ℕ => delta * (1 / 2 : ℝ) ^ (j + 1)
  have hr (j : ℕ) : 0 < r j := mul_pos hdelta (pow_pos (by norm_num) _)
  have hrb (j : ℕ) : r j ≤ delta := mul_le_of_le_one_right hdelta.le
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hrz : Tendsto r atTop (𝓝 0) := by
    simpa only [r, pow_succ, mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 / 2)).const_mul delta
  let f := fun j => azq (hr j) ⋆[lsmul ℝ ℝ, volume] U
  let D := fun j i => azq (hr j) ⋆[lsmul ℝ ℝ, volume] W i
  have hf (j : ℕ) : Qr ℝ ∞ (f j) :=
    (bOg (hr j)).contDiff_convolution_left (lsmul ℝ ℝ)
      (crc (hr j)) (hU.locallyIntegrable (by norm_num))
  have hD (j : ℕ) (i : Fin 2) : Qr ℝ ∞ (D j i) :=
    (bOg (hr j)).contDiff_convolution_left (lsmul ℝ ℝ)
      (crc (hr j)) ((hW i).locallyIntegrable (by norm_num))
  have hdf (j : ℕ) (i : Fin 2) (p : Plane) (hp : p ∈ K) :
      fderiv ℝ (f j) p (EuclideanSpace.single i 1) = D j i p := by
    apply gmy hO.measurableSet (hw i)
      (hU.locallyIntegrable (by norm_num)) ((hW i).locallyIntegrable (by norm_num))
      (crc (hr j)) (bOg (hr j))
    rw [g8O]
    intro q hq
    exact adr (Metric.mem_cthickening_of_dist_le q p delta K hp
      ((Metric.mem_closedBall.mp hq).trans (hrb j)))
  have hfl (j : ℕ) : MemLp (f j) 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq_norm (hf j).continuous.aestronglyMeasurable).mpr
    exact ((hf j).continuous.norm.pow 2).continuousOn.integrableOn_compact hK
  have hDl (j : ℕ) (i : Fin 2) : MemLp (D j i) 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq_norm (hD j i).continuous.aestronglyMeasurable).mpr
    exact ((hD j i).continuous.norm.pow 2).continuousOn.integrableOn_compact hK
  have hval : Tendsto (fun j => eLpNorm (f j - u) 2 (volume.restrict K)) atTop (𝓝 0) :=
    ova hK.measurableSet (fun p hp => indicator_of_mem (hKO hp) u)
      (jhk (by norm_num) (by norm_num) hU hr hrz)
  have hcol (i : Fin 2) : Tendsto (fun j => eLpNorm (D j i - V i) 2 (volume.restrict K))
      atTop (𝓝 0) :=
    ova hK.measurableSet (fun p hp => indicator_of_mem (hKO hp) (V i))
      (jhk (by norm_num) (by norm_num) (hW i) hr hrz)
  refine ⟨f, hf, ovb hfl
    (hu.mono_measure (Measure.restrict_mono hKO le_rfl)) hval, ?_⟩
  intro i
  have hlim := ovb (fun j => hDl j i)
    ((hV i).mono_measure (Measure.restrict_mono hKO le_rfl)) (hcol i)
  have heq (j : ℕ) : (∫ p in K,
      ‖fderiv ℝ (f j) p (EuclideanSpace.single i 1) - V i p‖ ^ 2) =
        ∫ p in K, ‖D j i p - V i p‖ ^ 2 := by
    apply setIntegral_congr_fun hK.measurableSet
    intro p hp
    exact congrArg (fun z : E => ‖z - V i p‖ ^ 2) (hdf j i p hp)
  simpa only [heq] using hlim
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution
namespace PoincareMT
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak q6
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem uod {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {p : Fin 2 → Plane → Qa ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict (Metric.ball 0 2)))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2)))
    (hw : ∀ i b, aaK i (fun y => p i y b) (fun y => u y b)
      (Metric.ball 0 2)) {K beta : ℝ} (hK : 0 ≤ K)
    (zQ : ∀ i : Fin 2, ∀ a ∈ Metric.closedBall (0 : Plane) 1,
      ∀ r ∈ Ioc (0 : ℝ) 1,
        (∫ y in Metric.ball a r, ‖p i y‖ ^ 2) ≤ K * r ^ beta)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 16)
    (x : Plane) (hx : x ∈ Metric.closedBall (0 : Plane) (3 / 4)) :
    ‖fderiv ℝ (azq hr ⋆[lsmul ℝ ℝ, volume]
        (Metric.ball (0 : Plane) 2).indicator u) x‖ ≤
      (8 * Real.sqrt Real.pi * Real.sqrt K / Real.pi) * r ^ (beta / 2) / r := by
  have hsub : Metric.closedBall x r ⊆ Metric.ball (0 : Plane) 2 := by
    intro y hy
    have hy' := Metric.mem_closedBall.mp hy
    have hx' := Metric.mem_closedBall.mp hx
    exact Metric.mem_ball.mpr (by linarith [dist_triangle y x (0 : Plane)])
  have hx1 : x ∈ Metric.closedBall (0 : Plane) 1 :=
    Metric.closedBall_subset_closedBall (by norm_num) hx
  have huI := e90 hu
  have hpI (i : Fin 2) := e90 (hp i)
  have aoK : Real.sqrt (r ^ beta) = r ^ (beta / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hcol (i : Fin 2) :
      ‖fderiv ℝ (azq hr ⋆[lsmul ℝ ℝ, volume]
          (Metric.ball (0 : Plane) 2).indicator u) x (EuclideanSpace.single i 1)‖ ≤
        (4 * Real.sqrt Real.pi * Real.sqrt K / Real.pi) * r ^ (beta / 2) / r := by
    rw [gmy Metric.isOpen_ball.measurableSet (hw i) huI (hpI i)
      (crc hr) (bOg hr) x
      (by rw [g8O]; exact hsub)]
    have hpi := (hp i).mono_measure
      (Measure.restrict_mono (Metric.ball_subset_closedBall.trans hsub) le_rfl)
    have hind : ∀ᵐ y ∂volume.restrict (Metric.ball x r),
        (Metric.ball (0 : Plane) 2).indicator (p i) y = p i y := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      exact indicator_of_mem (hsub (Metric.ball_subset_closedBall hy)) (p i)
    have hint : (∫ y in Metric.ball x r,
        ‖(Metric.ball (0 : Plane) 2).indicator (p i) y‖) =
        ∫ y in Metric.ball x r, ‖p i y‖ :=
      integral_congr_ae (hind.mono fun y hy => congrArg norm hy)
    have hn := nT7 hr (hpI i) x
    rw [hint] at hn
    have he := zQ i x hx1 r ⟨hr, by linarith⟩
    calc
      _ ≤ 4 / (r ^ 2 * Real.pi) * ∫ y in Metric.ball x r, ‖p i y‖ := hn
      _ ≤ 4 / (r ^ 2 * Real.pi) *
          (Real.sqrt Real.pi * r * Real.sqrt (∫ y in Metric.ball x r, ‖p i y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (nT8 x hr hpi) (by positivity)
      _ ≤ 4 / (r ^ 2 * Real.pi) *
          (Real.sqrt Real.pi * r * Real.sqrt (K * r ^ beta)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt he) (by positivity)) (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul hK, aoK]
        field_simp
  have hb := kLD _ (by positivity) hcol
  exact hb.trans_eq (by ring)
end PoincareMT
end
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH
  (cz7 fHR contMDiffOn_flow_curvatureDerivativeEnergy dzv contMDiffOn_flow_ricciEvaluation epW kYh aHm bWh fdg hY7 aBA cG3 isSmoothCovariantTensor_riemannEvaluation gsl ricci_symm d5L)
end PoincareMT.M04
namespace PoincareMT.Proofs.M09
export PoincareMT.xT
  (kWS kWT aO4 fII eLR bsW jrb d6G guW jv4 epy)
export PoincareMT.aaE.Variation.Geometry
  (cZw dy6 fcA hP9)
end PoincareMT.Proofs.M09
namespace PoincareMT.M40
export PoincareMT.au6.Transport
  (b9c eIE c7K faz aVn faA ov9 ov8 k7W fEk fah bzT gmW)
export PoincareMT.au6.Topology (eIF)
end PoincareMT.M40
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem caC
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (cW : frontier U = frontier V) :
    interior (closure U) = U ∧ frontier (closure U) = frontier U := by
  have hiV : Disjoint (interior (closure U)) (closure V) :=
    ((hdisj.closure_left hV).mono_left interior_subset).closure_right isOpen_interior
  have hi : interior (closure U) = U := by
    apply Subset.antisymm _ hU.subset_interior_closure
    intro p hp
    by_contra hn
    have ah0 : p ∈ frontier U := ⟨interior_subset hp, by simpa [hU.interior_eq] using hn⟩
    rw [cW] at ah0
    exact disjoint_left.mp hiV hp ah0.1
  refine ⟨hi, ?_⟩
  rw [frontier, closure_closure, hi, frontier, hU.interior_eq]
theorem lbZ
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (cW : frontier U = frontier V)
    (H : OpenPartialHomeomorph d6 d6)
    (c : AffineBasis (Fin 3) ℝ d6)
    (hc : c 0 ∈ H.source) (hp : H (c 0) ∈ frontier U)
    (bAh : ∀ᶠ z in 𝓝 (c 0), H z ∈ frontier U ↔
      (c.coord 1 z = 0 ∧ 0 ≤ c.coord 2 z) ∨
        (0 ≤ c.coord 1 z ∧ c.coord 2 z = 0)) :
    (∀ᶠ z in 𝓝 (c 0), H z ∈ closure U ↔
      0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z) ∨
    (∀ᶠ z in 𝓝 (c 0), H z ∈ closure U ↔
      c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0) := by
  let S := H.source ∩ H ⁻¹' U
  let K := closure S
  have hS : IsOpen S := H.isOpen_inter_preimage hU
  have himage : H.IsImage S U := by
    intro z hz
    exact ⟨fun hu => ⟨hz, hu⟩, fun hu => hu.2⟩
  have l7 : closure (interior K) = K := by
    apply Subset.antisymm isClosed_closure.closure_interior_subset
    exact closure_mono hS.subset_interior_closure
  have hfcl := (caC hU hV hdisj cW).2
  have aUt : c 0 ∈ frontier K := by
    apply (himage.closure.frontier hc).mp
    rwa [hfcl]
  have uCD : frontier K =ᶠ[𝓝 (c 0)]
      {z | (c.coord 1 z = 0 ∧ 0 ≤ c.coord 2 z) ∨
        (0 ≤ c.coord 1 z ∧ c.coord 2 z = 0)} := by
    filter_upwards [H.open_source.mem_nhds hc, bAh] with z hz hr
    apply propext
    change z ∈ frontier K ↔
      (c.coord 1 z = 0 ∧ 0 ≤ c.coord 2 z) ∨
        (0 ≤ c.coord 1 z ∧ c.coord 2 z = 0)
    rw [← himage.closure.frontier hz, hfcl]
    exact hr
  rcases Topology.Surface.n51 c
    isClosed_closure l7 aUt uCD with h | h
  · left
    filter_upwards [H.open_source.mem_nhds hc, h] with z hz heq
    exact (himage.closure hz).trans (propext_iff.mp heq)
  · right
    filter_upwards [H.open_source.mem_nhds hc, h] with z hz heq
    exact (himage.closure hz).trans (propext_iff.mp heq)
end PoincareMT
end
end
section
noncomputable section
open MeasureTheory FourierTransform Filter LineDeriv
open scoped Topology SchwartzMap ContDiff ComplexConjugate LineDeriv
namespace Complex
open PoincareMT.k5H
open PoincareMT.gtD
private def dz7 (h : 𝓢(ℂ, ℂ)) : 𝓢(Qa ℝ (Fin 2), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv h
private theorem t6D (h : 𝓢(ℂ, ℂ)) :
    ‖(dz7 h).toLp 2 volume‖ = ‖h.toLp 2 volume‖ := by
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
  congr 1
  exact eLpNorm_comp_measurePreserving h.continuous.aestronglyMeasurable
    orthonormalBasisOneI.measurePreserving_repr_symm
private theorem t6E (h : 𝓢(ℂ, ℂ)) (i : Fin 2) :
    ∂_{EuclideanSpace.single i (1 : ℝ)} (dz7 h) =
      dz7 (∂_{orthonormalBasisOneI i} h) := by
  unfold dz7
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  congr 2
  exact orthonormalBasisOneI.repr_symm_single i
private theorem t6F (h : 𝓢(ℂ, ℂ)) (i : Fin 2) :
    dz8 i (dz7 h) =
      dz7 (∂_{orthonormalBasisOneI i} (∂_{orthonormalBasisOneI i} h)) := by
  simp only [dz8, t6E]
private theorem t6G (m : ℕ) (h : 𝓢(ℂ, ℂ)) (i : Fin 2) :
    aKc (2 * m)
      (∂_{orthonormalBasisOneI i} (∂_{orthonormalBasisOneI i} h)) ≤
        aKc (2 * (m + 1)) h := by
  calc
    _ ≤ aKc (2 * m + 1) (∂_{orthonormalBasisOneI i} h) :=
      orm _ _ i
    _ ≤ aKc (2 * m + 1 + 1) h :=
      orm _ _ i
    _ = _ := by congr 1
private theorem t6H (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : 𝓢(ℂ, ℂ),
      dz9 m (dz7 h) ≤ C * aKc (2 * m) h := by
  induction m with
  | zero =>
      refine ⟨1, zero_le_one, fun h => ?_⟩
      simp only [dz9, aKc,
        t6D, one_mul, le_refl]
  | succ m ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      refine ⟨C * (1 + 2 * cQl), mul_nonneg hC
        (add_nonneg zero_le_one (mul_nonneg (by norm_num) jtR)), fun h => ?_⟩
      have h0 := (hbound h).trans (mul_le_mul_of_nonneg_left
        (t6I (by omega : 2 * m ≤ 2 * (m + 1)) h) hC)
      have h2 (i : Fin 2) : dz9 m (dz8 i (dz7 h)) ≤
          C * aKc (2 * (m + 1)) h := by
        rw [t6F]
        exact (hbound _).trans (mul_le_mul_of_nonneg_left (t6G m h i) hC)
      change dz9 m (dz7 h) +
          cQl *
            ∑ i : Fin 2, dz9 m (dz8 i (dz7 h))
        ≤ _
      rw [Fin.sum_univ_two]
      calc
        _ ≤ C * aKc (2 * (m + 1)) h + cQl *
            (C * aKc (2 * (m + 1)) h +
              C * aKc (2 * (m + 1)) h) :=
          _root_.add_le_add h0 (mul_le_mul_of_nonneg_left
            (_root_.add_le_add (h2 0) (h2 1)) jtR)
        _ = _ := by ring
theorem t6J (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : 𝓢(ℂ, ℂ)) (z : ℂ),
      ‖iteratedFDeriv ℝ j (h : ℂ → ℂ) z‖ ≤
        C * aKc (2 * (j + 1)) h := by
  obtain ⟨C, hC, hbound⟩ := t6H (j + 1)
  have hdim : (2 : ℝ) < 2 * (2 * ((j + 1 : ℕ) : ℝ) - (j : ℝ)) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  let K := (2 * Real.pi * ‖(-innerSL ℝ :
      Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 2) →L[ℝ] ℝ)‖) ^ j *
        ‖fd5 j hdim‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K * C, mul_nonneg hK hC, fun h z => ?_⟩
  have eoq := t6K (j + 1) j hdim
    (dz7 h) (orthonormalBasisOneI.repr z)
  have heq : ‖iteratedFDeriv ℝ j (dz7 h : Qa ℝ (Fin 2) → ℂ)
      (orthonormalBasisOneI.repr z)‖ = ‖iteratedFDeriv ℝ j (h : ℂ → ℂ) z‖ := by
    change ‖iteratedFDeriv ℝ j ((h : ℂ → ℂ) ∘ orthonormalBasisOneI.repr.symm)
      (orthonormalBasisOneI.repr z)‖ = _
    rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
    simp
  calc
    _ = _ := heq.symm
    _ ≤ K * dz9 (j + 1) (dz7 h) := eoq
    _ ≤ K * (C * aKc (2 * (j + 1)) h) :=
      mul_le_mul_of_nonneg_left (hbound h) hK
    _ = _ := by ring
end Complex
end
end
section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators
namespace PoincareMT.h5O
open bOV b99 jtN
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
abbrev jtM (n : ℕ) := ahl n × (Fin n → ahl n)
def fJP (K : Set E) : Set (jtM n) :=
  {u | ∃ f : E → ℝ, ∃ hf : Qr ℝ 1 f, ∃ aCX : MemLp f 2 volume,
    ∃ jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume,
      (∀ x ∉ K, f x = 0) ∧ u.1 = aCX.toLp f ∧
        ∀ i, u.2 i = (jU i).toLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1))}
theorem t6r {f : E → ℝ}
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume) :
    aIA f =
      ∑ i, ‖(jU i).toLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1))‖ ^ 2 := by
  unfold aIA
  apply Finset.sum_congr rfl
  intro i _
  exact (eqI (jU i)).symm
theorem t6s {u : jtM n}
    {f : E → ℝ}
    (jU : ∀ i : Fin n,
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2 volume)
    (hu : ∀ i, u.2 i = (jU i).toLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)))
    {R : ℝ} (hR : 0 ≤ R) (huR : ‖u‖ ≤ R) :
    aIA f ≤ (((n : ℝ) + 1) * R) ^ 2 := by
  rw [t6r jU]
  calc
    _ = ∑ i : Fin n, ‖u.2 i‖ ^ 2 := by simp only [hu]
    _ ≤ ∑ _i : Fin n, R ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (sq_le_sq₀ (norm_nonneg _) hR).mpr
        (((norm_le_pi_norm u.2 i).trans (norm_snd_le u)).trans huR)
    _ = (n : ℝ) * R ^ 2 := by simp
    _ ≤ ((n : ℝ) + 1) ^ 2 * R ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [sq_nonneg (n : ℝ)]
    _ = _ := (mul_pow ((n : ℝ) + 1) R 2).symm
theorem t6t {K : Set E} (hK : Qj K)
    {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded (Prod.fst '' (fJP K ∩ Metric.ball 0 R)) := by
  apply ori hK (D := ((n : ℝ) + 1) * R)
    (mul_nonneg (by positivity) hR) (R := R)
  · rintro _ ⟨u, ⟨_, huR⟩, rfl⟩
    exact (norm_fst_le u).trans
      (show ‖u‖ < R by simpa only [Metric.mem_ball, dist_zero_right] using huR).le
  · rintro _ ⟨u, ⟨hu, huR⟩, rfl⟩
    obtain ⟨f, hf, aCX, jU, hsupp, hvalue, hderiv⟩ := hu
    refine ⟨f, hf, aCX, jU, hsupp, hvalue, ?_⟩
    apply t6s jU hderiv hR
    exact (show ‖u‖ < R by simpa only [Metric.mem_ball, dist_zero_right] using huR).le
theorem orh {K : Set E} (hK : Qj K)
    {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded (Prod.fst '' (closure (fJP K) ∩ Metric.closedBall 0 R)) :=
  orj Prod.fst continuous_fst
    (t6t hK (by linarith : 0 ≤ R + 1))
theorem t6u {K : Set E} (hK : Qj K)
    {R : ℝ} (hR : 0 ≤ R) :
    Qj (closure
      (Prod.fst '' (closure (fJP K) ∩ Metric.closedBall 0 R))) :=
  (orh hK hR).closure.isCompact_of_isClosed isClosed_closure
end PoincareMT.h5O
end
end
section
open Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Proofs.lT
theorem onn (x : ℝ) :
    Qu lO (bdp ⟨lO x, amC x⟩) x := by
  have h : Qu (fun r : ℝ => ![Real.cos r, Real.sin r])
      ![-Real.sin x, Real.cos x] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact Real.hasDerivAt_cos x
    · exact Real.hasDerivAt_sin x
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt x h
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem jss (gamma : yW (M := M)) (x : ℝ) :
    (⟨qo gamma x, jV (qo gamma) x⟩ :
      Ql (𝓡 3) M) =
        aSw gamma ⟨lO x, amC x⟩ := by
  let z : q9 := ⟨lO x, amC x⟩
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) lO x 1 = bdp z := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
      (onn x).deriv
  have hchain := mfderiv_comp_apply (f := lO) (g := gamma.extension) x
    ((dxP gamma.regularity z).mdifferentiableAt one_ne_zero)
    (onn x).differentiableAt.mdifferentiableAt (1 : ℝ)
  erw [hd] at hchain
  apply TotalSpace.ext
  · exact gamma.boundary z
  · exact heq_of_eq hchain
theorem ono :
    Qm (fun p : yW (M := M) × ℝ =>
      (⟨qo p.1 p.2, jV (qo p.1) p.2⟩ :
        Ql (𝓡 3) M)) := by
  simp_rw [jss]
  exact e9G.comp
    (continuous_fst.prodMk ((aDi.continuous.comp continuous_snd).subtype_mk _))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem t9V (c : ℝ → ℝ → M) (hc : aeE F c)
    {K0 K1 K2 H : ℝ} (bounds : awg F K0 K1 K2)
    {I : Set ℝ} (hI : Convex ℝ I) (hsub : I ⊆ Ioo a b)
    (kq : ∀ t ∈ I, ∀ x, abB F c t x ≤ H)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    Real.exp (-(K2 + H) * |t - s|) * aik F c s ≤ aik F c t ∧
      aik F c t ≤ Real.exp ((K2 + H) * |t - s|) * aik F c s := by
  have p8 : 0 ≤ c9 := by unfold c9; positivity
  have his := oY.fdw F c hc (Ioo_subset_Icc_self (hsub hs))
  have hit := oY.fdw F c hc (Ioo_subset_Icc_self (hsub ht))
  have hpoint := osC c hc bounds hI hsub kq hs ht
  constructor
  · have hi := intervalIntegral.integral_mono_on p8
      (his.const_mul (Real.exp (-(K2 + H) * |t - s|))) hit
      (fun x _ => (hpoint x).1)
    simpa only [intervalIntegral.integral_const_mul, aik] using hi
  · have hi := intervalIntegral.integral_mono_on p8 hit
      (his.const_mul (Real.exp ((K2 + H) * |t - s|)))
      (fun x _ => (hpoint x).2)
    simpa only [intervalIntegral.integral_const_mul, aik] using hi
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ua9 {g : RiemannianMetric n M}
    (D : aO g) (p : M) {gamma : ℝ → M}
    {Y : ∀ y, TangentSpace (𝓡 n) (gamma y)}
    (kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma)
    (hY : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun y => (⟨gamma y, Y y⟩ : TangentBundle (𝓡 n) M)))
    {x : ℝ} (hx : gamma x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    HasDerivAt (F := EuclideanSpace ℝ (Fin n)) (fun y => mfderiv (𝓡 n) (𝓡 n)
      (chartAt (EuclideanSpace ℝ (Fin n)) p) (gamma y) (Y y))
      (let L : TangentSpace (𝓡 n) (gamma x) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) p) (gamma x)
       L (adf D gamma Y x) -
        M04.axl D (chartAt (EuclideanSpace ℝ (Fin n)) p)
          ((chartAt (EuclideanSpace ℝ (Fin n)) p) (gamma x))
          (L (jV (n := n) gamma x)) (L (Y x))) x := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := chartAt E p
  let U := gamma ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage kN.continuous
  let v : ℝ → E := fun y => mfderiv (𝓡 n) (𝓡 n) e (gamma y) (Y y)
  have hv : ContDiffOn ℝ ∞ v U :=
    ((Proofs.M09.cP9 p).comp hY.contMDiffOn
      (fun y (hy : y ∈ U) => hy)).contDiffOn.snd
  have hcongr : adf D gamma Y x =
      adf D gamma
        (fun y => Proofs.M09.aaf p (v y) (gamma y)) x := by
    apply oY.bsN
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (Proofs.M09.bms p (gamma y) (Y y) hy).symm
  have jU := oY.fIH D p
    (kN.mdifferentiableAt (by simp)) hx hU hx v hv
  rw [← hcongr] at jU
  apply ((hv.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt.congr_deriv
  exact eq_sub_of_add_eq jU.symm
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ubG (P : oY.ac5 F circumference)
    (t : ℝ) (p : M) (w : Qa ℝ (Fin n)) (q : P.charts.Point)
    (hq : q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (V : Qc (𝓡 (n + 1)) q) :
    P.charts.split q ((P.flow.connection t).connection
      (P.charts.aHO p w 0) q V) =
      ((F.connection t).connection (Proofs.M09.aaf p w)
        q.1 (P.charts.split q V).1, 0) := by
  obtain ⟨v, r, hv⟩ := P.charts.dy7 p q hq V
  rw [← hv, P.charts.bor]
  exact oY.fHI (F.metric t) (F.connection t)
    P.circle P.charts (P.flow.metric t) (P.flow.connection t) (P.ahN t)
    p v w r 0 q hq
theorem ubH (P : oY.ac5 F circumference)
    {gamma : ℝ → P.charts.Point}
    {Y : ∀ y, Qc (𝓡 (n + 1)) (gamma y)} {x : ℝ}
    (hY : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent
      (fun y => (⟨gamma y, Y y⟩ : Ql (𝓡 (n + 1)) P.charts.Point)) x) :
    Qi 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨(gamma y).1, (P.charts.split (gamma y) (Y y)).1⟩ :
        Ql (𝓡 n) M)) x := by
  let := P.charts.chartedSpace
  have hfst : Qo (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have h := ((hfst.contMDiff_tangentMap (m := ∞) (by simp)).mdifferentiableAt
    (by simp)).comp x hY
  apply h.congr_of_eventuallyEq
  filter_upwards [] with y
  dsimp only [Function.comp_apply, tangentMap]
  rw [TotalSpace.mk_inj, ← P.charts.bmo]
theorem ua8 (P : oY.ac5 F circumference)
    (t : ℝ) {gamma : ℝ → P.charts.Point}
    {Y : ∀ y, Qc (𝓡 (n + 1)) (gamma y)} {x : ℝ}
    (hY : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent
      (fun y => (⟨gamma y, Y y⟩ : Ql (𝓡 (n + 1)) P.charts.Point)) x) :
    (P.charts.split (gamma x)
      (adf (P.flow.connection t) gamma Y x)).1 =
      adf (F.connection t) (fun y => (gamma y).1)
        (fun y => (P.charts.split (gamma y) (Y y)).1) x := by
  let := P.charts.chartedSpace
  let E := Qa ℝ (Fin n)
  let p := (gamma x).1
  let Yh := fun y => (P.charts.split (gamma y) (Y y)).1
  let A := (P.charts.split (gamma x)
    (adf (P.flow.connection t) gamma Y x)).1
  let B := adf (F.connection t)
    (fun y => (gamma y).1) Yh x
  have hP7 := hY
  rw [mdifferentiableAt_totalSpace] at hP7
  have kN : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)) gamma x := hP7.1
  have hfst : Qo (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have k6n : Qi 𝓘(ℝ, ℝ) (𝓡 n) (fun y => (gamma y).1) x :=
    (hfst.mdifferentiableAt (by simp)).comp x kN
  have hYh := ubH P hY
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  have aev := mfderiv_comp_apply (f := gamma)
    (g := (Prod.fst : P.charts.Point → M)) x
    (hfst.mdifferentiableAt (by simp)) kN (1 : ℝ)
  change jV (n := n) (fun y => (gamma y).1) x = _ at aev
  rw [← P.charts.bmo] at aev
  change jV (n := n) (fun y => (gamma y).1) x =
    (P.charts.split (gamma x) (jV (n := n + 1) gamma x)).1 at aev
  have hpair (w : E) : (F.metric t).inner p A (Proofs.M09.aaf p w p) =
      (F.metric t).inner p B (Proofs.M09.aaf p w p) := by
    let Z := Proofs.M09.aaf p w
    let Zp := P.charts.aHO p w 0
    have hZ : Qi (𝓡 n) (𝓡 n).tangent
        (fun q => (⟨q, Z q⟩ : Ql (𝓡 n) M)) p :=
      ((Proofs.M09.biP p w).contMDiffAt
        ((chartAt E p).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
    have hopen : IsOpen {q : P.charts.Point | q.1 ∈ (chartAt E p).source} :=
      (chartAt E p).open_source.preimage hfst.continuous
    have hZp : Qi (𝓡 (n + 1)) (𝓡 (n + 1)).tangent
        (fun q => (⟨q, Zp q⟩ : Ql (𝓡 (n + 1)) P.charts.Point)) (gamma x) :=
      ((P.charts.c9p p w 0).contMDiffAt
        (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
    have hprod := oY.bSs (P.flow.connection t) kN hY
      (hZp.comp x kN)
    have hbase := oY.bSs (F.connection t) k6n hYh
      (hZ.comp x k6n)
    have hfun : (fun y => (P.flow.metric t).inner (gamma y) (Y y) (Zp (gamma y))) =
        fun y => (F.metric t).inner (gamma y).1 (Yh y) (Z (gamma y).1) := by
      funext y
      rw [P.ahN]
      dsimp only [Zp]
      rw [P.charts.bor]
      simp only [zero_smul, map_zero, add_zero]
      rfl
    rw [hfun] at hprod
    have heq := hprod.unique hbase
    rw [oY.dOt (P.flow.connection t) kN Zp hZp,
      oY.dOt (F.connection t) k6n Z hZ] at heq
    dsimp only [Zp] at heq
    simp only [P.ahN, P.charts.bor,
      ubG P t p w (gamma x) hp,
      zero_smul, map_zero, add_zero] at heq
    rw [aev] at heq
    exact add_right_cancel heq
  change A = B
  by_contra hne
  let L := (mdifferentiable_chart (I := 𝓡 n) p).mfderiv hp
  have hi : (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) p).IsInvertible := ⟨L, rfl⟩
  have af3 : Proofs.M09.aaf p (L (A - B)) p = A - B :=
    hi.inverse_apply_self (A - B)
  have heq := hpair (L (A - B))
  rw [af3] at heq
  have hzero : (F.metric t).inner p (A - B) (A - B) = 0 := by
    rw [((F.metric t).inner p).map_sub A B]
    change (F.metric t).inner p A (A - B) - (F.metric t).inner p B (A - B) = 0
    exact sub_eq_zero.mpr heq
  exact (F.metric t).pos p (A - B) (sub_ne_zero.mpr hne) |>.ne' hzero
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ak2
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {gE : RiemannianMetric n (Qa ℝ (Fin n))}
theorem olk
    (D : aO g) (DE : aO gE) (p : M)
    {q : Qa ℝ (Fin n)}
    (hq : q ∈ (chartAt (Qa ℝ (Fin n)) p).target)
    (d7 : ∀ᶠ y in 𝓝 q, ∀ a b : Qa ℝ (Fin n),
      gE.inner y a b = g.inner ((chartAt (Qa ℝ (Fin n)) p).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm y a)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm y b))
    (a b : Qa ℝ (Fin n)) :
    D.connection (aaf p b) ((chartAt (Qa ℝ (Fin n)) p).symm q)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm q a) =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm q
        (ajw DE q a b) := by
  let c := chartAt (Qa ℝ (Fin n)) p
  have hψ : Jb (𝓡 n) (𝓡 n) ∞ c.symm q :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hq)
  have hinv (y : Qa ℝ (Fin n)) (hy : y ∈ c.target) :
      (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).symm.mfderiv hy, rfl⟩
  have hinv' : ∀ᶠ y in 𝓝 q, (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
    filter_upwards [c.open_target.mem_nhds hq] with y hy
    exact hinv y hy
  have hW : Qi (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (T% (aaf p b)) (c.symm q) :=
    ((biP p b).contMDiffAt
      (c.open_source.mem_nhds (c.map_target hq))).mdifferentiableAt (by simp)
  have heq : mpullback (𝓡 n) (𝓡 n) c.symm (aaf p b) =ᶠ[𝓝 q]
      (fun _ => b) := by
    filter_upwards [c.open_target.mem_nhds hq] with y hy
    rw [mpullback_apply, aUn p b y hy]
    exact (hinv y hy).inverse_apply_self b
  have hP : DifferentiableAt ℝ
      (mpullback (𝓡 n) (𝓡 n) c.symm (aaf p b)) q :=
    (differentiableAt_const b).congr_of_eventuallyEq heq
  have hleft : DE.connection (mpullback (𝓡 n) (𝓡 n) c.symm (aaf p b)) q a =
      ajw DE q a b := by
    rw [DE.buP hP, heq.fderiv_eq]
    simp only [fderiv_const_apply, zero_apply, zero_add, heq.self_of_nhds,
      e84]
  have h := DE.bZP D hψ hinv' d7 hW a
  rw [hleft] at h
  have hpush := congrArg (mfderiv (𝓡 n) (𝓡 n) c.symm q) h
  simpa only [(hinv q hq).self_apply_inverse] using hpush.symm
end PoincareMT.ak2
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tRk (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) :
    abV g f z ≤ agl g f z := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let x := mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let y := mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hdet : (xZ g f z).det =
      inner ℝ x x * inner ℝ y y - (inner ℝ x y) ^ 2 := by
    rw [Matrix.det_fin_two]
    change inner ℝ x x * inner ℝ y y - inner ℝ x y * inner ℝ y x = _
    rw [real_inner_comm x y]
    ring
  have aeW : abV g f z = Proofs.lT.bOf x y := by
    simp only [abV, hdet, Proofs.lT.bOf]
  have zQ : agl g f z = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    simp only [agl, Matrix.trace, Fin.sum_univ_two]
    change (1 / 2 : ℝ) * (inner ℝ x x + inner ℝ y y) = _
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [aeW, zQ]
  exact (Proofs.lT.g8l x y).trans (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])
theorem tRl (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) (c : ℝ)
    (abP : xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    abV g f z = agl g f z := by
  rw [h4B g f z c abP, agl, abP,
    Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  ring
end PoincareMT
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem tRm (g : RiemannianMetric 3 M) (f : aW → M)
    (aeW : IntegrableOn (bxx g f) n7 volume)
    (zQ : IntegrableOn (agl g f) n7 volume) :
    dxr g f ≤ ∫ z in n7, agl g f z := by
  exact integral_mono aeW zQ (tRk g f)
theorem tRn
    (g : RiemannianMetric 3 M) (f : aW → M)
    (abP : ∀ᵐ z ∂volume.restrict n7,
      ∃ c : ℝ, xZ g f z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    dxr g f = ∫ z in n7, agl g f z := by
  apply integral_congr_ae
  filter_upwards [abP] with z hz
  obtain ⟨c, hc⟩ := hz
  exact tRl g f z c hc
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace PoincareMT.ak2
open amO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def cZH (D : aO g)
    (F : aW → Qa ℝ (Fin n)) (x u v : aW) :
    Qa ℝ (Fin n) :=
  a5a D F x u v -
    cfG g F x (a5a D F x u v)
theorem tSV (D : aO g)
    {F : aW → Qa ℝ (Fin n)} {x : aW}
    (hF : Qk ℝ ∞ F x)
    (abP : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, 0 < c ∧
      xZ g F y = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (u v : aW) :
    cZH D F x u v =
      fderiv ℝ (cfG g F) x u (fderiv ℝ F x v) +
        ajw D (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) -
          cfG g F x
            (ajw D (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)) := by
  obtain ⟨c, hc, hx⟩ := abP.self_of_nhds
  have h00 : g.inner (F x) (fderiv ℝ F x (EuclideanSpace.basisFun (Fin 2) ℝ 0))
      (fderiv ℝ F x (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = c := by
    have hh := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G 0 0) hx
    simpa +instances only [xZ, mfderiv_eq_fderiv, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] using! hh
  have hP := ol5 hF (h00.trans_ne hc.ne')
  have hfix : ∀ᶠ y in 𝓝 x,
      cfG g F y (fderiv ℝ F y v) = fderiv ℝ F y v := by
    filter_upwards [abP] with y hy
    obtain ⟨d, hd, hy⟩ := hy
    exact ol4 hd hy v
  have hn := tSJ hP
    (show ContDiffAt ℝ 2 F x from hF.of_le (WithTop.coe_le_coe.mpr le_top)) u v hfix
  rw [cZH, a5a, map_add, ← hn]
  abel
theorem tSW (D : aO g)
    {F : aW → Qa ℝ (Fin n)} {x : aW}
    (hF : Qk ℝ ∞ F x)
    (abP : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, 0 < c ∧
      xZ g F y = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (u v : aW) :
    ‖cZH D F x u v‖ ≤
      ‖fderiv ℝ (cfG g F) x u‖ * ‖fderiv ℝ F x v‖ +
        (1 + ‖cfG g F x‖) * ‖ajw D (F x)‖ *
          ‖fderiv ℝ F x u‖ * ‖fderiv ℝ F x v‖ := by
  let P := cfG g F x
  let Q := fderiv ℝ (cfG g F) x u
  let C := ajw D (F x)
  let a := fderiv ℝ F x u
  let b := fderiv ℝ F x v
  rw [tSV D hF abP]
  change ‖Q b + C a b - P (C a b)‖ ≤
    ‖Q‖ * ‖b‖ + (1 + ‖P‖) * ‖C‖ * ‖a‖ * ‖b‖
  calc
    _ ≤ ‖Q b‖ + ‖C a b‖ + ‖P (C a b)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖Q‖ * ‖b‖ + ‖C‖ * ‖a‖ * ‖b‖ + ‖P‖ * (‖C‖ * ‖a‖ * ‖b‖) := by
      apply add_le_add
      · exact add_le_add (Q.le_opNorm b) (C.le_opNorm₂ a b)
      · exact (P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (C.le_opNorm₂ a b) (norm_nonneg _))
    _ = _ := by ring
theorem tSX (D : aO g)
    {F : aW → EuclideanSpace ℝ (Fin n)} {x : aW}
    (hF : ContDiffAt ℝ ∞ F x)
    (abP : ∀ᶠ y in 𝓝 x, ∃ c : ℝ, 0 < c ∧
      xZ g F y = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    {lam c C : ℝ} (aq3 : 0 < lam) (hc : 0 < c) (hC : 0 ≤ C)
    (hx : xZ g F x = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (d7 : ∀ v : EuclideanSpace ℝ (Fin n), c * ‖v‖ ^ 2 ≤ g.inner (F x) v v ∧
      g.inner (F x) v v ≤ C * ‖v‖ ^ 2)
    (i j : Fin 2) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let B := cZH D F x (e i) (e j)
    g.inner (F x) B B / lam ≤
      (2 * C / c) * ‖fderiv ℝ (cfG g F) x (e i)‖ ^ 2 +
        (2 * C / c ^ 2) * (1 + ‖cfG g F x‖) ^ 2 *
          ‖ajw D (F x)‖ ^ 2 * lam := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let a := ‖fderiv ℝ F x (e i)‖
  let b := ‖fderiv ℝ F x (e j)‖
  let q := ‖fderiv ℝ (cfG g F) x (e i)‖
  let k := (1 + ‖cfG g F x‖) * ‖ajw D (F x)‖
  let B := cZH D F x (e i) (e j)
  have hcol (l : Fin 2) : g.inner (F x) (fderiv ℝ F x (e l))
      (fderiv ℝ F x (e l)) = lam := by
    have hh := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G l l) hx
    simpa +instances only [xZ, mfderiv_eq_fderiv, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, e] using! hh
  have ha : a ^ 2 ≤ lam / c := (le_div_iff₀ hc).mpr (by
    simpa only [mul_comm c, ← hcol i] using (d7 (fderiv ℝ F x (e i))).1)
  have hb : b ^ 2 ≤ lam / c := (le_div_iff₀ hc).mpr (by
    simpa only [mul_comm c, ← hcol j] using (d7 (fderiv ℝ F x (e j))).1)
  have han : 0 ≤ a := norm_nonneg _
  have hbn : 0 ≤ b := norm_nonneg _
  have hqn : 0 ≤ q := norm_nonneg _
  have hkn : 0 ≤ k := by dsimp only [k]; positivity
  have hB := tSW D hF abP (e i) (e j)
  change ‖B‖ ≤ q * b + k * a * b at hB
  have hB2 : ‖B‖ ^ 2 ≤ 2 * q ^ 2 * b ^ 2 + 2 * k ^ 2 * a ^ 2 * b ^ 2 := by
    have hs := sq_le_sq₀ (norm_nonneg B) (by positivity : 0 ≤ q * b + k * a * b) |>.mpr hB
    nlinarith [sq_nonneg (q * b - k * a * b)]
  have hab : a ^ 2 * b ^ 2 ≤ (lam / c) ^ 2 := by
    calc
      _ ≤ (lam / c) * (lam / c) := mul_le_mul ha hb (sq_nonneg b) (by positivity)
      _ = _ := by ring
  have hB3 : ‖B‖ ^ 2 ≤ 2 * q ^ 2 * (lam / c) + 2 * k ^ 2 * (lam / c) ^ 2 := by
    apply hB2.trans
    exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
      (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hab
          (by positivity : 0 ≤ 2 * k ^ 2))
  change g.inner (F x) B B / lam ≤ _
  calc
    _ ≤ (C * ‖B‖ ^ 2) / lam := div_le_div_of_nonneg_right (d7 B).2 aq3.le
    _ ≤ (C * (2 * q ^ 2 * (lam / c) + 2 * k ^ 2 * (lam / c) ^ 2)) / lam :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB3 hC) aq3.le
    _ = _ := by
      dsimp only [q, k, e]
      field_simp [hc.ne', aq3.ne']
theorem olZ (D : aO g)
    {F : aW → EuclideanSpace ℝ (Fin n)} {K U : Set aW}
    {lam : aW → ℝ}
    {P : aW → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hK : IsCompact K) (hU : IsOpen U) (hF : ContinuousOn F K)
    (hFs : ContDiffOn ℝ ∞ F U) (aq3 : ContinuousOn lam K)
    (abP : ∀ x ∈ U, 0 < lam x ∧
      xZ g F x = lam x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hP : ContinuousOn P K) (aQg : ∀ x ∈ U, P x = cfG g F x)
    (i j : Fin 2)
    (hDP : MemLp (fun x => fderiv ℝ P x (EuclideanSpace.basisFun (Fin 2) ℝ i))
      2 (volume.restrict (K ∩ U))) :
    IntegrableOn (fun x =>
      let B := cZH D F x (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)
      g.inner (F x) B B / lam x) (K ∩ U) volume := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let N := fun x => cZH D F x (e i) (e j)
  have hG : ContinuousOn (fun x => g.jd (F x)) K :=
    (contDiff_iff_contDiffAt.mpr g.afL).continuous.comp_continuousOn hF
  obtain ⟨c, C, hc, hC, d7⟩ := Proofs.M03.fI5 hK hG
    (fun x _ v hv => g.pos (F x) v hv)
  have hlocal (x : aW) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, ∃ d : ℝ, 0 < d ∧
      xZ g F y = d • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ⟨lam y, abP y hy⟩
  have hN : ContinuousOn N U := by
    intro x hx
    have hs := hFs.contDiffAt (hU.mem_nhds hx)
    have hd := hs.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
    have hdd := hd.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
    have h00 : g.inner (F x) (fderiv ℝ F x (e 0)) (fderiv ℝ F x (e 0)) = lam x := by
      have hh := congrArg (fun G : Matrix (Fin 2) (Fin 2) ℝ => G 0 0) (abP x hx).2
      simpa +instances only [xZ, mfderiv_eq_fderiv, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, e] using! hh
    have hp := (ol5 hs
      (h00.trans_ne (abP x hx).1.ne')).continuousAt
    have hh : ContinuousAt (fun y => a5a D F y (e i) (e j)) x :=
      ((hdd.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const).add
        ((((bEz D).continuous.continuousAt.comp
          hs.continuousAt).clm_apply
          (hd.continuousAt.clm_apply continuousAt_const)).clm_apply
            (hd.continuousAt.clm_apply continuousAt_const))
    exact (hh.sub (hp.clm_apply hh)).continuousWithinAt
  have hKU : MeasurableSet (K ∩ U) := hK.measurableSet.inter hU.measurableSet
  have hmeas : AEStronglyMeasurable (fun x => g.inner (F x) (N x) (N x) / lam x)
      (volume.restrict (K ∩ U)) :=
    ((((hG.mono inter_subset_left).clm_apply (hN.mono inter_subset_right)).clm_apply
      (hN.mono inter_subset_right)).div (aq3.mono inter_subset_left)
        (fun x hx => (abP x hx.2).1.ne')).aestronglyMeasurable hKU
  have ahj : ContinuousOn (fun x => ajw D (F x)) K :=
    (bEz D).continuous.comp_continuousOn hF
  obtain ⟨CP, hCP⟩ := hK.exists_bound_of_continuousOn hP
  obtain ⟨CG, hCG⟩ := hK.exists_bound_of_continuousOn
    (E := EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ahj
  let weight : aW → ℝ := fun x =>
    ((2 * C / c ^ 2) * (1 + max CP 0) ^ 2 * (max CG 0) ^ 2) * lam x
  have hw : IntegrableOn weight K volume :=
    (aq3.const_mul _).integrableOn_compact hK
  have arJ : Integrable (fun x => (2 * C / c) * ‖fderiv ℝ P x (e i)‖ ^ 2 + weight x)
      (volume.restrict (K ∩ U)) :=
    ((hDP.integrable_norm_pow (p := 2) (by norm_num)).const_mul _).add
      (hw.mono_set inter_subset_left)
  apply arJ.mono' hmeas
  filter_upwards [ae_restrict_mem hKU] with x hx
  have hnonneg : 0 ≤ g.inner (F x) (N x) (N x) / lam x :=
    div_nonneg ((mul_nonneg hc.le (sq_nonneg _)).trans (d7 x hx.1 (N x)).1)
      (abP x hx.2).1.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hbound := tSX D (hFs.contDiffAt (hU.mem_nhds hx.2))
    (hlocal x hx.2) (abP x hx.2).1 hc hC.le (abP x hx.2).2 (d7 x hx.1) i j
  have heq : P =ᶠ[𝓝 x] cfG g F := by
    filter_upwards [hU.mem_nhds hx.2] with y hy
    exact aQg y hy
  rw [← heq.fderiv_eq (𝕜 := ℝ), ← aQg x hx.2] at hbound
  apply hbound.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (abP x hx.2).1.le
  apply mul_le_mul
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
      ((hCP x hx.1).trans (le_max_left CP 0))) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) ((hCG x hx.1).trans (le_max_left _ _)) 2
  · positivity
  · positivity
end PoincareMT.ak2
end
end
section
open Set MeasureTheory Real
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
noncomputable def c9t (X : aW → aW)
    (r t : ℝ) : ℝ :=
  r * inner ℝ (X (r • Proofs.lT.lO t)) (Proofs.lT.lO t)
noncomputable def cHk (X : aW → aW)
    (r t : ℝ) : ℝ :=
  inner ℝ (X (r • Proofs.lT.lO t)) (Proofs.lT.aoc t)
theorem k2j (t : ℝ) :
    Qu Proofs.lT.aoc (-Proofs.lT.lO t) t := by
  have h : Qu (fun s : ℝ => ![-sin s, cos s]) ![-cos t, -sin t] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hasDerivAt_sin t).neg
    · exact hasDerivAt_cos t
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  convert! L.hasFDerivAt.comp_hasDerivAt t h using 1
  ext i
  fin_cases i <;> rfl
theorem jrV
    (X : aW → aW) {r t : ℝ}
    (hX : Qk ℝ 1 X (r • Proofs.lT.lO t)) :
    deriv (fun s : ℝ => c9t X s t) r +
        deriv (fun θ : ℝ => cHk X r θ) t =
      r * (inner ℝ
        ((fderiv ℝ X (r • Proofs.lT.lO t))
          (Proofs.lT.lO t)) (Proofs.lT.lO t) +
        inner ℝ
          ((fderiv ℝ X (r • Proofs.lT.lO t))
            (Proofs.lT.aoc t)) (Proofs.lT.aoc t)) := by
  let e : aW := Proofs.lT.lO t
  let τ : aW := Proofs.lT.aoc t
  let p : aW := r • e
  have he : Qu (fun s : ℝ => s • e) e r := by
    simpa +instances only [one_smul] using! (hasDerivAt_id r).smul_const e
  have hθ : Qu (fun s : ℝ => r • Proofs.lT.lO s)
      (r • τ) t :=
    (Proofs.lT.b4w t).const_smul r
  have hXp : HasFDerivAt X (fderiv ℝ X p) p :=
    (hX.differentiableAt (by simp)).hasFDerivAt
  have hXr : Qu (fun s : ℝ => X (s • e))
      ((fderiv ℝ X p) e) r := by
    simpa +instances only [p, Function.comp_def] using! hXp.comp_hasDerivAt r he
  have hXt : Qu (fun s : ℝ => X (r • Proofs.lT.lO s))
      ((fderiv ℝ X p) (r • τ)) t := by
    simpa +instances only [p, Function.comp_def] using! hXp.comp_hasDerivAt t hθ
  have hrad : Qu
      (fun s : ℝ => c9t X s t)
      (inner ℝ (X p) e + r * inner ℝ ((fderiv ℝ X p) e) e) r := by
    simpa +instances only [c9t, e, p, inner_zero_right, zero_add, one_mul,
      id_eq, Pi.mul_apply] using!
      (hasDerivAt_id r).mul (hXr.inner ℝ (hasDerivAt_const r e))
  have hang : Qu
      (fun s : ℝ => cHk X r s)
      (inner ℝ ((fderiv ℝ X p) (r • τ)) τ +
        inner ℝ (X p) (-e)) t := by
    simpa only [cHk, τ, e, p, add_comm] using
      hXt.inner ℝ (k2j t)
  rw [hrad.deriv, hang.deriv]
  simp only [map_smul, real_inner_smul_left, inner_neg_right]
  change inner ℝ (X p) e + r * inner ℝ ((fderiv ℝ X p) e) e +
      (r * inner ℝ ((fderiv ℝ X p) τ) τ - inner ℝ (X p) e) = _
  ring
theorem jrW (A : aW →L[ℝ] aW) (t : ℝ) :
    inner ℝ (A (Proofs.lT.lO t)) (Proofs.lT.lO t) +
      inner ℝ (A (Proofs.lT.aoc t)) (Proofs.lT.aoc t) =
        ∑ i : Fin 2, inner ℝ (A (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  let b : Fin 2 → aW := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : Proofs.lT.lO t = cos t • b 0 + sin t • b 1 := by
    ext i
    fin_cases i <;> simp [b, Proofs.lT.lO, EuclideanSpace.single]
  have hτ : Proofs.lT.aoc t = (-sin t) • b 0 + cos t • b 1 := by
    ext i
    fin_cases i <;> simp [b, Proofs.lT.aoc, EuclideanSpace.single]
  rw [he, hτ]
  simp only [map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, Fin.sum_univ_two]
  change _ = inner ℝ (A (b 0)) (b 0) + inner ℝ (A (b 1)) (b 1)
  calc
    _ = (cos t ^ 2 + sin t ^ 2) *
        (inner ℝ (A (b 0)) (b 0) + inner ℝ (A (b 1)) (b 1)) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq, one_mul]
end PoincareMT
end
section
open MeasureTheory Set Filter Metric
open scoped Topology SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.avb
open bOV b99 bFo
local notation "E" => EuclideanSpace ℝ (Fin 2)
theorem t14 {ε : ℝ} (hε : 0 < ε)
    (u : ahl 2) {B : ℝ} (hbound : ∀ᵐ z ∂volume, ‖u z‖ ≤ B) (x : E) :
    ‖aW5 hε u x‖ ≤ B := by
  have hshift := (Lp.memLp u).comp_measurePreserving
    (Measure.measurePreserving_sub_left volume x)
  have hi : Integrable (fun y => aKO hε y * u (x - y)) volume := by
    convert! (eqx hε).integrable_mul hshift using 1
  have hb := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hbound
  rw [jtg]
  calc
    _ ≤ ∫ y, ‖aKO hε y * u (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, aKO hε y * B := by
      apply integral_mono_ae hi.norm ((d58 hε).mul_const B)
      filter_upwards [hb] with y hy
      change ‖aKO hε y * u (x - y)‖ ≤ aKO hε y * B
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (d57 hε y)]
      exact mul_le_mul_of_nonneg_left hy (d57 hε y)
    _ = B := by rw [integral_mul_const, eMf, one_mul]
theorem t15 (A : Fin 2 → ahl 2) (f : E → ℝ)
    (hf : Integrable f volume) {U : Set E} (hU : IsOpen U)
    (heq : ∀ φ : 𝓢(E, ℝ), Qw φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪A i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f z * φ z))
    (u : ahl 2) (d : Fin 2 → ahl 2)
    {K : Set E} (hK : Qj K) (hKU : K ⊆ U)
    (huK : ∀ᵐ z ∂volume, z ∉ K → u z = 0)
    (aaj : ∀ i (φ : 𝓢(E, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    {B : ℝ} (hbound : ∀ᵐ z ∂volume, ‖u z‖ ≤ B) :
    (∑ i : Fin 2, ⟪A i, d i⟫_ℝ) = -(∫ z, f z * u z) := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  let eps (n : ℕ) : ℝ := r / ((n : ℝ) + 1)
  have oQ (n : ℕ) : 0 < eps n := div_pos hr (by positivity)
  have bxZ (n : ℕ) : eps n ≤ r := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have bfj : Tendsto eps atTop (𝓝 0) := by
    simpa only [eps, mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := r)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let S (n : ℕ) : 𝓢(E, ℝ) := dzX (oQ n) u hK huK
  have hconv (w : ahl 2) := dzU eps oQ bfj w
  obtain ⟨σ, hσ, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hconv u)).exists_seq_tendsto_ae
  have adD : ∀ᵐ z ∂volume, Tendsto (fun n => S (σ n) z) atTop (𝓝 (u z)) := by
    filter_upwards [hpoint, ae_all_iff.mpr (fun n => c9H (oQ n) u)]
      with z hz dPz
    exact hz.congr (fun n => dPz (σ n))
  have cYx (n : ℕ) (z : E) : ‖S n z‖ ≤ B :=
    t14 (oQ n) u hbound z
  have hright : Tendsto (fun n => ∫ z, f z * S (σ n) z) atTop
      (𝓝 (∫ z, f z * u z)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖ * B)
    · intro n
      exact hf.aestronglyMeasurable.mul (S (σ n)).continuous.aestronglyMeasurable
    · exact hf.norm.mul_const B
    · intro n
      exact Eventually.of_forall (fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (cYx (σ n) z) (norm_nonneg _))
    · filter_upwards [adD] with z hz
      exact tendsto_const_nhds.mul hz
  have hderiv (i : Fin 2) (n : ℕ) :
      (∂_{EuclideanSpace.single i (1 : ℝ)} (S n)).toLp 2 volume =
        bCt (oQ n) (d i) :=
    k36 (oQ n) u (d i) hK huK
      (EuclideanSpace.single i 1) (aaj i)
  have hleft : Tendsto
      (fun n => ∑ i : Fin 2,
        ⟪A i, (∂_{EuclideanSpace.single i (1 : ℝ)} (S (σ n))).toLp 2 volume⟫_ℝ)
      atTop (𝓝 (∑ i : Fin 2, ⟪A i, d i⟫_ℝ)) := by
    apply tendsto_finsetSum
    intro i _
    simp_rw [hderiv]
    exact tendsto_const_nhds.inner ((hconv (d i)).comp hσ.tendsto_atTop)
  apply tendsto_nhds_unique hleft
  apply hright.neg.congr
  intro n
  exact (heq (S (σ n)) (jth (oQ (σ n)) u hK huK)
    ((jti (oQ (σ n)) u huK).trans
      ((cthickening_mono (bxZ (σ n)) K).trans hrU))).symm
end PoincareMT.avb
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem tYq (g : RiemannianMetric 3 M)
    (f : aW → M) (φ : aW → aW) (z : aW)
    (hf : Qi (𝓡 2) (𝓡 3) f (φ z))
    (hφ : DifferentiableAt ℝ φ z) :
    bxx g (f ∘ φ) z =
      |(fderiv ℝ φ z).det| * bxx g f (φ z) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  let D : aW →L[ℝ] Qc (𝓡 3) (f (φ z)) :=
    mfderiv (𝓡 2) (𝓡 3) f (φ z)
  let A := fderiv ℝ φ z
  have aeW (F : aW → M) (w : aW) :
      bxx g F w =
        bOf (mfderiv (𝓡 2) (𝓡 3) F w (B 0))
          (mfderiv (𝓡 2) (𝓡 3) F w (B 1)) := by
    unfold bxx bOf
    dsimp only
    erw [Matrix.det_fin_two]
    let u := mfderiv (𝓡 2) (𝓡 3) F w (B 0)
    let v := mfderiv (𝓡 2) (𝓡 3) F w (B 1)
    change Real.sqrt (max 0 (inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ v u)) = _
    rw [real_inner_comm (mfderiv (𝓡 2) (𝓡 3) F w (B 1))
      (mfderiv (𝓡 2) (𝓡 3) F w (B 0)), pow_two]
  have hrep (w : aW) : D w = w 0 • D (B 0) + w 1 • D (B 1) := by
    have hw : w = w 0 • B 0 + w 1 • B 1 := by
      simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w).symm
    calc
      D w = D (w 0 • B 0 + w 1 • B 1) := congrArg D hw
      _ = _ := by erw [map_add, map_smul, map_smul]
  have hdet : A.det = (A (B 0)) 0 * (A (B 1)) 1 - (A (B 0)) 1 * (A (B 1)) 0 := by
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix B.toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, B, EuclideanSpace.basisFun_repr]
    change (A (B 0)) 0 * (A (B 1)) 1 - (A (B 1)) 0 * (A (B 0)) 1 = _
    ring
  rw [aeW, aeW]
  simp only [mfderiv_comp z hf hφ.mdifferentiableAt, mfderiv_eq_fderiv]
  change bOf (D (A (B 0))) (D (A (B 1))) =
    |A.det| * bOf (D (B 0)) (D (B 1))
  rw [hrep (A (B 0)), hrep (A (B 1)), gl6, hdet]
end PoincareMT
end
section
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
noncomputable abbrev dmf : aW → ℝ :=
  b99.aKO (by norm_num : (0 : ℝ) < 1)
noncomputable def a2Q (r : ℝ) (z : aW) : ℝ :=
  r⁻¹ ^ 2 * dmf (r⁻¹ • z)
theorem jsG (r : ℝ) (z : aW) : 0 ≤ a2Q r z := by
  exact mul_nonneg (sq_nonneg _) (b99.d57 _ _)
theorem eqf (r : ℝ) : Qr ℝ ∞ (a2Q r) := by
  exact contDiff_const.mul ((b99.gtb _).comp
    (by fun_prop))
theorem gs3 {r : ℝ} (hr : 0 < r) :
    Function.support (a2Q r) ⊆ closedBall 0 r := by
  intro z hz
  have hρ : dmf (r⁻¹ • z) ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have h := b99.h5A
    (by norm_num : (0 : ℝ) < 1) hρ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)] at h
  have hh := mul_le_mul_of_nonneg_left h hr.le
  rw [mem_closedBall_zero_iff]
  simpa only [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] using hh
theorem h5v {r : ℝ} (hr : 0 < r) :
    Qw (a2Q r) :=
  (isCompact_closedBall (0 : aW) r).of_isClosed_subset isClosed_closure
    (closure_minimal (gs3 hr) isClosed_closedBall)
theorem k3v {r : ℝ} (hr : 0 < r) :
    (∫ z, a2Q r z) = 1 := by
  have jg : (∫ z : aW, dmf (r⁻¹ • z)) = (r⁻¹ ^ 2)⁻¹ := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
      b99.eMf, mul_one] using
      (Measure.integral_comp_smul_of_nonneg volume dmf r⁻¹
        (hR := inv_nonneg.mpr hr.le))
  simp only [a2Q, integral_const_mul, jg]
  exact mul_inv_cancel₀ (pow_ne_zero 2 (inv_ne_zero hr.ne'))
theorem ooc {p : ℝ × aW} (hp : p.1 ≠ 0) :
    Qk ℝ ∞ (fun q : ℝ × aW => a2Q q.1 q.2) p := by
  have hInv : Qk ℝ ∞ (fun q : ℝ × aW => q.1⁻¹) p :=
    contDiffAt_fst.inv hp
  exact (hInv.pow 2).mul ((b99.gtb _).contDiffAt.comp p
    (hInv.smul contDiffAt_snd))
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology SchwartzMap LineDeriv InnerProductSpace ContDiff
universe u
namespace PoincareMT.atO
private theorem k3Z (θ : 𝓢(aW, ℝ)) {f : aW → ℝ}
    {K : Set aW} (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (fun z => θ z * f z) 2 (volume.restrict K) := by
  apply hf.of_le_mul (c := SchwartzMap.seminorm ℝ 0 0 θ)
    (θ.continuous.aestronglyMeasurable.mul hf.1)
  exact ae_of_all _ (fun z => by
    change ‖θ z * f z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (θ.norm_le_seminorm ℝ z) (norm_nonneg _))
theorem fJi {M : Type u} {N : ℕ} {e : M → Qa ℝ (Fin N)}
    {U : Set aW} (F : atO e U) (j : Fin N)
    (θ : 𝓢(aW, ℝ)) (hc : Qw θ) (hs : tsupport θ ⊆ U) :
    ∃ (u : Lp ℝ 2 (volume : Measure aW))
      (d : Fin 2 → Lp ℝ 2 (volume : Measure aW)),
      (u =ᵐ[volume] fun z => θ z * e (F.value z) j) ∧
      (∀ i, d i =ᵐ[volume] fun z => θ z * F.derivative i z j +
        fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (F.value z) j) ∧
      ∀ i (φ : 𝓢(aW, ℝ)),
        ⟪d i, φ.toLp 2 volume⟫_ℝ =
          -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  let K := tsupport θ
  let W := fun z => θ z * e (F.value z) j
  let G := fun i z => θ z * F.derivative i z j +
    fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (F.value z) j
  have hK : MeasurableSet K := isClosed_closure.measurableSet
  have hW : MemLp W 2 (volume.restrict K) :=
    k3Z θ ((F.bmw K hc hs).eval_piLp j)
  have hG (i : Fin 2) : MemLp (G i) 2 (volume.restrict K) :=
    (k3Z θ ((F.a0B i K hc hs).eval_piLp j)).add
      (k3Z (∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} θ)
        ((F.bmw K hc hs).eval_piLp j))
  have aRb (z : aW) (hz : z ∉ K) : W z = 0 := by
    dsimp only [W]
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have aoQ (i : Fin 2) (z : aW) (hz : z ∉ K) : G i z = 0 := by
    dsimp only [G]
    rw [image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz]
    simp only [zero_mul, zero_apply, add_zero]
  have ahv {f : aW → ℝ} (hf : MemLp f 2 (volume.restrict K))
      (hz : ∀ z, z ∉ K → f z = 0) : MemLp f 2 volume := by
    have hi := (memLp_indicator_iff_restrict hK).mpr hf
    have heq : K.indicator f = f := by
      funext z
      by_cases hzk : z ∈ K
      · rw [indicator_of_mem hzk]
      · rw [indicator_of_notMem hzk, hz z hzk]
    simpa only [heq] using hi
  have hWG := ahv hW aRb
  have hGG (i : Fin 2) := ahv (hG i) (aoQ i)
  let u := hWG.toLp W
  let d (i : Fin 2) := (hGG i).toLp (G i)
  refine ⟨u, d, hWG.coeFn_toLp, fun i => (hGG i).coeFn_toLp, ?_⟩
  intro i φ
  let b := EuclideanSpace.basisFun (Fin 2) ℝ i
  let p := SchwartzMap.smulLeftCLM ℝ θ φ
  have hp : (p : aW → ℝ) = fun z => θ z * φ z :=
    SchwartzMap.smulLeftCLM_apply θ.hasTemperateGrowth φ
  have hpK : tsupport p ⊆ K :=
    (SchwartzMap.tsupport_smulLeftCLM_subset θ φ).trans inter_subset_right
  have hpc : Qw p := hc.of_isClosed_subset isClosed_closure hpK
  have hpU : tsupport p ⊆ U := hpK.trans hs
  have hpD (z : aW) : fderiv ℝ p z b =
      θ z * fderiv ℝ φ z b + fderiv ℝ θ z b * φ z := by
    rw [hp]
    change fderiv ℝ ((θ : aW → ℝ) * (φ : aW → ℝ)) z b = _
    rw [fderiv_mul θ.differentiableAt φ.differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum : (∫ z in U, G i z * φ z) + (∫ z in U, W z * fderiv ℝ φ z b) =
      (∫ z in U, p z * F.derivative i z j) +
        (∫ z in U, fderiv ℝ p z b * e (F.value z) j) := by
    have hl := integral_add (μ := volume.restrict U)
      ((hGG i).integrable_mul (φ.memLp 2 volume)).integrableOn
      (hWG.integrable_mul ((∂_{b} φ).memLp 2 volume)).integrableOn
    have hr := integral_add (F.eL6 p hpc hpU i j)
      (F.fJd p hpc hpU i j)
    simp only [Pi.mul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv] at hl
    rw [← hl, ← hr]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by
      change G i z * φ z + W z * fderiv ℝ φ z b =
        p z * F.derivative i z j + fderiv ℝ p z b * e (F.value z) j
      rw [hpD, hp]
      dsimp only [W, G, b]
      ring)
  have aaj := F.aUg p hpc hpU i j
  have hzero : (∫ z in U, G i z * φ z) = -(∫ z in U, W z * fderiv ℝ φ z b) := by
    linarith only [hsum, aaj]
  have hleft : (∫ z in U, G i z * φ z) = ∫ z, G i z * φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [aoQ i z (fun hk => hz (hs hk)), zero_mul])
  have hright : (∫ z in U, W z * fderiv ℝ φ z b) = ∫ z, W z * fderiv ℝ φ z b :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [aRb z (fun hk => hz (hs hk)), zero_mul])
  rw [hleft, hright] at hzero
  rw [bFo.bLz]
  have god : (∫ z, d i z * φ z) = ∫ z, G i z * φ z :=
    integral_congr_ae (by
      filter_upwards [(hGG i).coeFn_toLp] with z hz
      rw [hz])
  have cyu : (∫ z, u z * fderiv ℝ φ z b) = ∫ z, W z * fderiv ℝ φ z b :=
    integral_congr_ae (by
      filter_upwards [hWG.coeFn_toLp] with z hz
      rw [hz])
  rw [god, cyu]
  exact hzero
end PoincareMT.atO
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PoincareMT.aqW
def b95 : Measure (ℝ × ℝ) :=
  (volume.restrict polarCoord.target).withDensity (fun p => ENNReal.ofReal p.1)
theorem tYU :
    MeasurePreserving polarCoord.symm b95 volume := by
  refine ⟨continuous_polarCoord_symm.measurable, ?_⟩
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar volume
    polarCoord.open_target.measurableSet.nullMeasurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn
  have aiL : (volume.restrict polarCoord.target).withDensity
      (fun p => ENNReal.ofReal |(fderivPolarCoordSymm p).det|) = b95 := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  rw [aiL, polarCoord.symm_image_target_eq_source,
    Measure.restrict_congr_set polarCoord_source_ae_eq_univ, Measure.restrict_univ] at hmap
  exact hmap
theorem tYV {ε R : ℝ} (hε : 0 < ε) :
    (volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi)) ≤
      (ENNReal.ofReal ε)⁻¹ • b95 := by
  let K := Icc ε R ×ˢ Ioo (-Real.pi) Real.pi
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Ioo
  have hKU : K ⊆ polarCoord.target := fun p hp => ⟨hε.trans_le hp.1.1, hp.2⟩
  have aa9 :
      (volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi)) =
        volume.restrict K := by
    rw [Measure.prod_restrict]
    exact Measure.restrict_congr_set
      (Measure.set_prod_ae_eq (Filter.EventuallyEq.refl _ _)
        (Ioo_ae_eq_Icc (α := ℝ) (μ := volume)).symm)
  rw [aa9]
  apply bg2.k33
    (ne_of_gt (ENNReal.ofReal_pos.mpr hε)) ENNReal.ofReal_ne_top
  calc
    _ = (volume.restrict K).withDensity (fun _ => ENNReal.ofReal ε) :=
      (withDensity_const _).symm
    _ ≤ (volume.restrict K).withDensity (fun p => ENNReal.ofReal p.1) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hK] with p hp
      exact ENNReal.ofReal_le_ofReal hp.1.1
    _ = b95.restrict K := by
      rw [b95, restrict_withDensity hK, Measure.restrict_restrict hK,
        inter_eq_left.mpr hKU]
    _ ≤ b95 := Measure.restrict_le_self
def ad2 (x : aW) (p : ℝ × ℝ) : aW :=
  x + p.1 • Proofs.lT.lO p.2
theorem csr (x : aW) :
    MeasurePreserving (ad2 x) b95 volume := by
  change MeasurePreserving (fun p : ℝ × ℝ => x + p.1 • Proofs.lT.lO p.2)
    b95 volume
  have h := (measurePreserving_add_left volume x).comp
    (Proofs.lT.d3n.symm.comp tYU)
  simpa only [Function.comp_def, Proofs.lT.d3o] using h
theorem eL8 (x : aW) {ε R : ℝ} (hε : 0 < ε) :
    Measure.map (ad2 x)
      ((volume.restrict (Icc ε R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) ≤
        (ENNReal.ofReal ε)⁻¹ • (volume : Measure aW) := by
  have h := Measure.map_mono (tYV (R := R) hε)
    (csr x).measurable
  rwa [Measure.map_smul, (csr x).map_eq] at h
end PoincareMT.aqW
end
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
  {t₀ t₁ : ℝ} (F : bY 3 M (Set.Icc t₀ t₁))
theorem k3l
    (compact : Qj (Set.univ : Set M)) :
    Qg (aSJ F) (Set.Icc t₀ t₁) := by
  have l7 : Qg
      (fun p : ℝ × M => (F.connection p.1).aF p.2)
      (Set.Icc t₀ t₁ ×ˢ Set.univ) :=
    F.bAa.continuousOn
  have hscalar : Qm (fun p : Set.Icc t₀ t₁ × M =>
      (F.connection p.1.1).aF p.2) :=
    l7.comp_continuous (f := fun p : Set.Icc t₀ t₁ × M => (p.1.1, p.2))
      (continuous_subtype_val.prodMap continuous_id)
      (fun p => ⟨p.1.2, Set.mem_univ _⟩)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun t : Set.Icc t₀ t₁ =>
    sInf (Set.range (fun x : M => (F.connection t.1).aF x)))
  simpa only [Set.image_univ] using
    compact.continuous_sInf (f := fun t : Set.Icc t₀ t₁ =>
      fun x : M => (F.connection t.1).aF x) hscalar
theorem tWs
    (compact : Qj (Set.univ : Set M))
    {s t : ℝ} (hs : s ∈ Set.Icc t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁) :
    Qp (fun v => aSJ F v / 2)
      MeasureTheory.volume s t :=
  (((k3l F compact).div_const 2).mono
    (Set.uIcc_subset_Icc hs ht)).intervalIntegrable
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) {K0 K1 K2 : ℝ}
theorem tWj (bounds : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (x : M) (v : Qc (𝓡 n) x) :
    |(F.connection t).e4 x v v| ≤ K2 * (F.metric t).inner x v v := by
  have h := oY.bz6 (F.metric t) (F.connection t).v9
    (M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t)) x (K := K2)
    (fun w hw => bounds.e4 t ht x (w 0) (w 1) (hw 0) (hw 1)) ![v, v]
  have hnonneg := ((F.metric t).toRiemannianMetric.toCore x).re_inner_nonneg v
  change 0 ≤ (F.metric t).inner x v v at hnonneg
  simpa only [aO.v9, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RiemannianMetric.cV,
    Real.mul_self_sqrt hnonneg] using h
theorem k3f (bounds : awg F K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (x : M) (v : Qc (𝓡 n) x) :
    (F.metric t).inner x v v ≤
      Real.exp ((2 * K2) * |t - s|) * (F.metric s).inner x v v :=
  (F.cHo (convex_Icc a b) Set.Subset.rfl x v K2
    (fun _ hr => tWj F bounds hr x v) hs ht).2
theorem onu (bounds : awg F K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (f : aW → M) (z : aW) :
    abV (F.metric t) f z ≤
      Real.exp ((2 * K2) * |t - s|) * abV (F.metric s) f z :=
  onB (F.metric s) (F.metric t)
    (Real.exp_nonneg _) (k3f F bounds hs ht) f z
theorem tV7 (bounds : awg F K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (f : aW → M) (domain : Set aW)
    (hsint : IntegrableOn (abV (F.metric s) f) domain volume)
    (tWk : IntegrableOn (abV (F.metric t) f) domain volume) :
    (∫ z in domain, abV (F.metric t) f z) ≤
      Real.exp ((2 * K2) * |t - s|) * ∫ z in domain, abV (F.metric s) f z :=
  tWf (F.metric s) (F.metric t) (Real.exp_nonneg _)
    (k3f F bounds hs ht) f domain hsint tWk
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jsu {f : aW → M}
    (hf : Qo (𝓡 2) (𝓡 n) 1 f) (i : Fin 2) :
    Qm (fun z : aW =>
      (⟨f z, mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩ :
        Ql (𝓡 n) M)) :=
  (hf.continuous_tangentMap le_rfl).comp
    ((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
      (continuous_id.prodMk continuous_const))
theorem tV3 (g : RiemannianMetric n M)
    {f : aW → M} (hf : Qo (𝓡 2) (𝓡 n) 1 f) :
    Qm (abV g f) := by
  let : RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Qv (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have acN : Qm (fun z : aW => xZ g f z) :=
    continuous_pi fun i => continuous_pi fun j =>
      (jsu hf i).inner_bundle (jsu hf j)
  exact (continuous_const.max acN.matrix_det).sqrt
theorem onv (g : RiemannianMetric n M)
    {f : aW → M} (hf : Qo (𝓡 2) (𝓡 n) 1 f) (i : Fin 2) :
    Qm (fun z => g.cV (f z)
      (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i))) := by
  let : RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Qv (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact ((jsu hf i).inner_bundle
    (jsu hf i)).sqrt
theorem tV4 (g : RiemannianMetric n M)
    {f : aW → M} (hf : Qo (𝓡 2) (𝓡 n) 1 f)
    {domain : Set aW} (hcompact : Qj domain) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ domain, ∀ v : aW,
      g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z v) ≤ K * ‖v‖ := by
  let : RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let S : aW → ℝ := fun z =>
    g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
    g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have hS : Qm S := (onv g hf 0).add
    (onv g hf 1)
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hS.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z hz v
  have hsum : S z ≤ max B 0 :=
    (le_abs_self _).trans ((hB z hz).trans (le_max_left _ _))
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
  let D := mfderiv (𝓡 2) (𝓡 n) f z
  have hD : D v = v 0 • D (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      v 1 • D (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    calc
      D v = D (v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1) := congrArg D hv
      _ = _ := by erw [map_add, map_smul, map_smul]
  change ‖D v‖ ≤ max B 0 * ‖v‖
  rw [hD]
  calc
    _ ≤ ‖v 0 • D (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ +
        ‖v 1 • D (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ := norm_add_le _ _
    _ = ‖v 0‖ * ‖D (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ +
        ‖v 1‖ * ‖D (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ := by rw [norm_smul, norm_smul]
    _ ≤ ‖v‖ * (‖D (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ +
        ‖D (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖) := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 1) (norm_nonneg _))
    _ ≤ ‖v‖ * max B 0 := mul_le_mul_of_nonneg_left hsum (norm_nonneg v)
    _ = max B 0 * ‖v‖ := mul_comm _ _
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT
theorem tV8 {f : aW → ℝ} (hf : Qm f) :
    (∫ p in pJ, f p) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..c9, f (g8 x y) := by
  let e := Proofs.lT.bl5
  have hset : e.symm ⁻¹' pJ = Icc 0 c9 ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    change (0 ≤ p.1 ∧ p.1 ≤ c9 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ↔
      (0 ≤ p.1 ∧ p.1 ≤ c9) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1)
    tauto
  have hcont : Qm (fun p : ℝ × ℝ => f (g8 p.2 p.1)) := by
    apply hf.comp
    unfold g8
    fun_prop
  calc
    _ = ∫ p in Icc 0 c9 ×ˢ Icc (0 : ℝ) 1, f (g8 p.1 p.2) := by
      have h := Proofs.lT.d3n.symm.setIntegral_preimage_emb
        e.symm.measurableEmbedding f pJ
      rw [hset] at h
      exact h.symm
    _ = ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc 0 c9, f (g8 p.2 p.1) :=
      (setIntegral_prod_swap _ _ _).symm
    _ = ∫ y in Icc (0 : ℝ) 1, ∫ x in Icc 0 c9, f (g8 x y) :=
      setIntegral_prod _ (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc))
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by unfold c9; positivity)]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)} {circumference : ℝ}
theorem jud₉₉ (P : oY.ac5 F circumference)
    (t : ℝ) (q : P.charts.Point) (v : Qc (𝓡 (n + 1)) q) :
    (F.metric t).cV q.1 (P.charts.split q v).1 ≤
      (P.flow.metric t).cV q v := by
  unfold RiemannianMetric.cV
  apply Real.sqrt_le_sqrt
  rw [P.ahN]
  exact le_add_of_nonneg_right
    ((P.circle.abN.toRiemannianMetric.toCore q.2).re_inner_nonneg _)
theorem t9n (P : oY.ac5 F circumference)
    (gamma : ℝ → P.charts.Point) {x : ℝ}
    (kN : Qi 𝓘(ℝ, ℝ) (𝓡 (n + 1)) gamma x) (t : ℝ) :
    (F.metric t).cV (gamma x).1
        (jV (fun y => (gamma y).1) x) ≤
      (P.flow.metric t).cV (gamma x) (jV gamma x) := by
  let := P.charts.chartedSpace
  have hfst : Qo (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have hchain := mfderiv_comp_apply (f := gamma) (g := (Prod.fst : P.charts.Point → M))
    x (hfst.mdifferentiableAt (by simp)) kN (1 : ℝ)
  change jV (fun y => (gamma y).1) x =
    mfderiv (𝓡 (n + 1)) (𝓡 n) (Prod.fst : P.charts.Point → M)
      (gamma x) (jV gamma x) at hchain
  rw [← P.charts.bmo] at hchain
  rw [hchain]
  exact jud₉₉ P t (gamma x) (jV gamma x)
theorem t8y
    {M : Type u} [Qb M] [Qd lQ M]
    [Qe (𝓡 3) ∞ M] {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
    {Gamma : ContinuousMap abk (yW (M := M))}
    {zeta circumference : ℝ} {P : oY.ac5 F circumference}
    {approximation : cGY F Gamma zeta}
    (S : ept P approximation) (t : Set.Icc a b) (z : abk) :
    ayZ (F.metric t) (S.projected t z) ≤ aik P.flow (S.curve z) t := by
  unfold ayZ aik
  apply intervalIntegral.integral_mono_on (by unfold c9; positivity)
    ((Proofs.lT.dxo (F.metric t) (S.projected t z)).intervalIntegrable _ _)
    (oY.fdw P.flow (S.curve z) (S.shrinking z) t.2)
  intro x _
  rw [funext (S.fHl t z)]
  exact t9n P (fun y => S.curve z y t)
    ((S.shrinking z).wA_regular t t.2 |>.mdifferentiableAt (by simp)) t
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t3Space d5.abd
theorem yRH
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) {t : ℝ} (ht : t ∈ J)
    (N : ℕ) (hNt : ∀ k : ℕ, t ∈ Icc (-G.exhaustion.time (k + N)) 0)
    (p : G.limit.carrier.carrier) {r : ℝ} (hr : 0 < r) (kappa : ℝ)
    (z9 : ∀ rho : ℝ, 0 < rho → rho < r → ∀ᶠ k in atTop,
      let h := b69 S (G.subsequence (k + N)) t
      let e := bX8 G (k + N) t (hNt k)
      ENNReal.ofReal (kappa * rho ^ 3) ≤ m7 h (h.ball (e p) rho)) :
    ENNReal.ofReal (kappa * r ^ 3) ≤
      m7 (G.limit.flow.metric t) ((G.limit.flow.metric t).ball p r) := by
  let g := G.limit.flow.metric t
  let h (k : ℕ) := b69 S (G.subsequence (k + N)) t
  let e (k : ℕ) := bX8 G (k + N) t (hNt k)
  have hcomplete : mC g := G.limit.complete t ht
  rw [auP]
  apply RiemannianMetric.yN5
    g h e hcomplete p hr kappa
  · intro k x hx
    exact (dGb G (k + N) t (hNt k) hx).of_le
      (by simp)
  · intro k y hy
    exact (fpI G (k + N) t (hNt k) hy).of_le
      (by simp)
  · intro K hK C hC
    exact iDz G ht N hNt hK hC
  · intro rho jD bQk
    simpa only [auP] using z9 rho jD bQk
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem mgO
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J)
    {K : Set G.limit.carrier.carrier} (hK : Qj K) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k in atTop,
      ∀ x ∈ K, ∃ y : ((S.flow (G.subsequence k)).slice
          (S.base (G.subsequence k)).1).carrier,
        y ∈ S.aj2 (G.subsequence k) R ∧
        ∀ h0 : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0,
          (G.embedding k).aaF 0 h0 x =
            (⟨(S.base (G.subsequence k)).1, y⟩ : (S.flow (G.subsequence k)).point) := by
  let g := G.limit.flow.metric 0
  let : MetricSpace G.limit.carrier.carrier := G.limit.carrier.aTE g
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 G.limit.base
  have iCE : K ⊆ g.ball G.limit.base r := by
    simpa only [d5.dDV, d5.bXB] using hKr
  have hcompact : Qj (closure (g.ball G.limit.base r)) := by
    apply IsCompact.of_isClosed_subset
      (g.aEl
        (G.limit.complete 0 G.limit.zero_mem) G.limit.base r) isClosed_closure
    apply closure_minimal
      (fun x (hx : g.edist G.limit.base x < ENNReal.ofReal r) => hx.le)
    exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  have h0 (k : ℕ) : (0 : ℝ) ∈ Icc (-G.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩
  have aeF (k : ℕ) (b : ℝ) (hb : b = (S.base k).1)
      (z x : ((S.flow k).slice b).carrier)
      (hz : (⟨b, z⟩ : (S.flow k).point) = S.base k)
      (hx : x ∈ RiemannianMetric.ball
        (M13.ado ((S.flow k).metric b)
          (S.scale k) (S.aez k)) z (2 * r)) :
      ∃ y : ((S.flow k).slice (S.base k).1).carrier,
        y ∈ S.aj2 k (2 * r) ∧
          (⟨b, x⟩ : (S.flow k).point) = ⟨(S.base k).1, y⟩ := by
    subst b
    have hz' : z = (S.base k).2 := eq_of_heq (Sigma.mk.inj_iff.mp hz).2
    refine ⟨x, ?_, rfl⟩
    rw [← c3A]
    simpa only [hz'] using hx
  refine ⟨2 * r, by positivity, ?_⟩
  filter_upwards [iDz G G.limit.zero_mem
    0 (fun k => h0 (k + 0)) hcompact (by norm_num : (1 : ℝ) < 2)] with k hk
  let e := bX8 G k 0 (h0 k)
  let h := b69 S (G.subsequence k) 0
  have hsource : g.ball G.limit.base r ⊆ e.source := subset_closure.trans hk.1
  have himage := g.evj h e G.limit.base
    (by norm_num : (0 : ℝ) < 2) hsource
    (fun x hx => (dGb G k 0 (h0 k) hx).of_le
      (by simp))
    (fun x hx v => (hk.2 x (subset_closure hx) v).1)
  intro x hx
  obtain ⟨y, hy, hxy⟩ := aeF (G.subsequence k)
    ((S.base (G.subsequence k)).1 + 0 / S.scale (G.subsequence k)) (by simp)
    (e G.limit.base) (e x) (G.ay7 k (h0 k))
    (himage (mem_image_of_mem e (iCE hx)))
  exact ⟨y, hy, fun _ => hxy⟩
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30.bep
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qd (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qe (𝓡 3) ∞ (M k)]
  {g : ∀ k, RiemannianMetric 3 (M k)} {p : ∀ k, M k} {A : ℝ}
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 1800000 in
theorem yMf
    (G : bep g p A) (j N : ℕ)
    {tau : ℝ} (kB : 0 < tau) :
    let Y : TopologicalSpace.Opens G.f9.carrier :=
      ⟨G.exhaustion j, G.ae9 j⟩
    ∀ P : ℕ → bY 3 Y (Icc (-tau) 0),
      (∀ (k : ℕ) (x : Y) (v w : TangentSpace (𝓡 3) x),
        ((P k).metric 0).inner x v w = (g (G.subsequence (k + N))).inner
          (G.embedding (k + N) x.val)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => G.embedding (k + N) y.val) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun y : Y => G.embedding (k + N) y.val) x w)) →
      (∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ k t, t ∈ Icc (-tau) 0 → ∀ x : Y,
        ((P k).connection t).aah m x ≤ D) →
      ∀ (q : G.f9.carrier) (U : Set (EuclideanSpace ℝ (Fin 3))),
        IsOpen U → U ⊆ (extChartAt (𝓡 3) q).target →
        ∀ ψ : EuclideanSpace ℝ (Fin 3) → Y,
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ U →
          (∀ x ∈ U, (ψ x).val = (extChartAt (𝓡 3) q).symm x) →
          (∀ x ∈ U, (mfderiv (𝓡 3) (𝓡 3) ψ x).IsInvertible) →
          ∀ K, IsCompact K → K ⊆ U →
            ∃ alpha beta : ℝ, 0 < alpha ∧ 0 ≤ beta ∧
              (∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ K, ∀ v,
                alpha * ‖v‖ ^ 2 ≤ ((P k).metric t).c7 ψ x v v ∧
                  ((P k).metric t).c7 ψ x v v ≤ beta * ‖v‖ ^ 2) ∧
              ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
                ∀ z ∈ Icc (-tau) 0 ×ˢ K,
                  ‖iteratedFDerivWithin ℝ m
                    (fun z => ((P k).metric z.1).c7 ψ z.2)
                    (Icc (-tau) 0 ×ˢ U) z‖ ≤ B := by
  intro Y P yP kq q U hU hUc ψ hψ mfk hi K hK hKU
  let E := EuclideanSpace ℝ (Fin 3)
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let c := extChartAt (𝓡 3) q
  let B0 := G.adP.c7 c.symm
  have lC {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ K) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm x :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q (hUc (hKU hx))).contMDiffAt
      (extChartAt_target_mem_nhds' (hUc (hKU hx)))
  have eIS {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ K) :
      ContDiffAt ℝ ∞ B0 x := G.adP.aii (lC hx)
  have bka : ContinuousOn B0 K :=
    fun _ hx => (eIS hx).continuousAt.continuousWithinAt
  have hpos : ∀ x ∈ K, ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → 0 < B0 x v v := by
    intro x hx v hv
    apply G.adP.pos
    have hinv : (mfderiv (𝓡 3) (𝓡 3) c.symm x).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (hUc (hKU hx))
    intro hz
    apply hv
    apply hinv.injective
    rw [map_zero]
    convert! hz using 1
  have qO (m : ℕ) := G.mfj j N
    (fun k => (P k).metric 0) yP q U hU hUc ψ hψ mfk m K hK hKU
  have hcoeff : TendstoUniformlyOn
      (fun k => ((P k).metric 0).c7 ψ) B0 atTop K := by
    have h := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → EuclideanSpace ℝ (Fin 3))).comp_tendstoUniformlyOn (qO 0)
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using! h
  obtain ⟨a, ha, jG⟩ := b4G hK bka hpos
  obtain ⟨b, hb, hnorm⟩ := hcoeff.fNW hK bka
  have hterm : ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ∀ v,
      (a / 2) * ‖v‖ ^ 2 ≤ ((P k).metric 0).c7 ψ x v v ∧
        ((P k).metric 0).c7 ψ x v v ≤ b * ‖v‖ ^ 2 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcoeff (a / 2) (by positivity), hnorm]
      with k hk hkn x hx v
    let Bk := ((P k).metric 0).c7 ψ
    have hdelta : ‖Bk x - B0 x‖ ≤ a / 2 := by
      simpa only [dist_eq_norm, norm_sub_rev] using (hk x hx).le
    have zL : |Bk x v v - B0 x v v| ≤ (a / 2) * ‖v‖ ^ 2 := by
      calc
        |Bk x v v - B0 x v v| ≤ ‖Bk x - B0 x‖ * (‖v‖ * ‖v‖) := by
          simpa only [sub_apply, Real.norm_eq_abs, mul_assoc] using
            (Bk x - B0 x).le_opNorm₂ v v
        _ ≤ (a / 2) * ‖v‖ ^ 2 := by
          simpa only [pow_two] using
            mul_le_mul_of_nonneg_right hdelta (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    constructor
    · nlinarith [jG x hx v, (abs_le.mp zL).1]
    · apply (le_abs_self _).trans
      calc
        |Bk x v v| ≤ ‖Bk x‖ * (‖v‖ * ‖v‖) := by
          simpa only [Real.norm_eq_abs, mul_assoc] using (Bk x).le_opNorm₂ v v
        _ ≤ b * ‖v‖ ^ 2 := by
          simpa only [pow_two] using
            mul_le_mul_of_nonneg_right (hkn x hx) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  obtain ⟨D, hD, mfI⟩ := kq 0
  let alpha := Real.exp (-2 * (3 : ℝ) * D * tau) * (a / 2)
  let beta := Real.exp (2 * (3 : ℝ) * D * tau) * b
  have aal : 0 < alpha := by dsimp [alpha]; positivity
  have aam : 0 ≤ beta := mul_nonneg (Real.exp_pos _).le (by linarith)
  have hell : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ K, ∀ v,
      alpha * ‖v‖ ^ 2 ≤ ((P k).metric t).c7 ψ x v v ∧
        ((P k).metric t).c7 ψ x v v ≤ beta * ‖v‖ ^ 2 := by
    filter_upwards [hterm] with k hk t ht x hx v
    exact nF.jBd (P k) kB hD ψ x
      (fun s hs => by
        simpa only [aO.aXU] using mfI k s hs (ψ x))
      (hk x hx) ht v
  refine ⟨alpha, beta, aal, aam, hell, ?_⟩
  apply nF.jBe atTop kB P
    (fun _ => U) (fun _ => K) (fun _ => ψ) (fun _ => hU) (fun _ => hKU)
    (fun _ => hψ) (fun _ => hi) aal aam hell
  · intro m
    obtain ⟨D, hD, hbound⟩ := kq m
    exact ⟨D, hD, Eventually.of_forall fun k t ht x _ =>
      hbound k t (Ioo_subset_Icc_self ht) (ψ x)⟩
  · intro m
    have hcont : ContinuousOn (iteratedFDeriv ℝ m B0) K := fun x hx =>
      ((eIS hx).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).continuousWithinAt
    obtain ⟨Z, hZ, hbound⟩ := (qO m).fNW hK hcont
    exact ⟨Z, by linarith, hbound⟩
end PoincareMT.M30.bep
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology intervalIntegral
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem czl
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Function.Periodic (oc F c t) c9 := by
  intro x
  have aak : (fun y => c (y + c9) t) = (fun y => c y t) :=
    funext (hc.periodic t ht)
  have hshift : Qu (fun y : ℝ => y + c9) 1 x :=
    (hasDerivAt_id x).add_const c9
  have hvalue : mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ))
      (fun y : ℝ => y + c9) x 1 = 1 := by
    rw [mfderiv_eq_fderiv, hshift.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ 1
  have hcomp := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin n) => L 1)
    (mfderiv_comp (f := fun y : ℝ => y + c9) (g := fun y => c y t) x
      ((hc.wA_regular t ht (x + c9)).mdifferentiableAt (by norm_num))
      hshift.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c (y + c9) t) x 1 =
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y t) (x + c9)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => y + c9) x 1) at hcomp
  rw [hvalue] at hcomp
  change (jV (fun y => c (y + c9) t) x :
    Qa ℝ (Fin n)) = jV (fun y => c y t) (x + c9) at hcomp
  rw [aak] at hcomp
  change (F.metric t).cV (c (x + c9) t)
      (jV (fun y => c y t) (x + c9)) =
    (F.metric t).cV (c x t) (jV (fun y => c y t) x)
  rw [← hcomp, hc.periodic t ht x]
theorem fcY
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Function.Periodic (abB F c t) c9 := by
  intro x
  have heq : (fun s => c (x + c9) s) =ᶠ[𝓝 t] (fun s => c x s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hc.periodic s (Set.Ioo_subset_Icc_self hs) x
  have abx := PoincareMT.aaE.Variation.Geometry.iDM (n := n) heq
  rw [hc.equation t ht (x + c9), hc.equation t ht x] at abx
  dsimp only [abB]
  rw [abx, hc.periodic t (Set.Ioo_subset_Icc_self ht) x]
theorem yTu
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {ε t : ℝ}
    (hε : 0 < ε) (ht : t ∈ Set.Ioo a b) :
    (∫ x in (0 : ℝ)..c9,
      am2 F c t (ati F c ε t) x *
        oc F c t x) = 0 := by
  let h := ati F c ε t
  have hh : Qr ℝ ∞ h :=
    (dPa F c hε (cG9 F c hc)).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  have hv : Qr ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  have hL : Qr ℝ ∞ (ab4 F c t h) :=
    (hv.inv (fun y => (aDl F c hc (Set.Ioo_subset_Icc_self ht) y).ne')).mul
      (contDiff_infty_iff_deriv.mp hh).2
  have hp : Function.Periodic h c9 := by
    intro y
    dsimp only [h, ati]
    rw [fcY F c hc ht y]
  have hdp : Function.Periodic (deriv h) c9 := by
    intro y
    rw [← deriv_comp_add_const]
    congr 1
    exact funext hp
  have hLp : Function.Periodic (ab4 F c t h) c9 := by
    intro y
    dsimp only [ab4]
    rw [czl F c hc (Set.Ioo_subset_Icc_self ht) y, hdp y]
  calc
    _ = ∫ x in (0 : ℝ)..c9, deriv (ab4 F c t h) x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [am2, ab4]
      have oM := (aDl F c hc (Set.Ioo_subset_Icc_self ht) x).ne'
      field_simp
      rfl
    _ = ab4 F c t h c9 - ab4 F c t h 0 :=
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (hL.differentiable (by simp)) x)
        ((contDiff_infty_iff_deriv.mp hL).2.continuous.intervalIntegrable _ _)
    _ = 0 := by
      have he := hLp 0
      rw [zero_add] at he
      rw [he, sub_self]
end PoincareMT.oY
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing PoincareMT.adN
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qe (𝓡 n) ∞ (M k)]
  {tau : ℝ} (F : ∀ k, bY n (M k) (Icc (-tau) 0))
  (V : Set (Qa ℝ (Fin n))) (hV : IsOpen V) [Nonempty V]
  (e : ∀ k, V → M k)
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
structure cge where
  subsequence : ℕ → ℕ
  ahP : StrictMono subsequence
  coefficients : ℝ × Qa ℝ (Fin n) →
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ
  dnu : Qn ℝ ∞ coefficients (Icc (-tau) 0 ×ˢ V)
  aX1 : ∀ m K, Qj K → K ⊆ Icc (-tau) 0 ×ˢ V →
    Qx
      (fun k => iteratedFDerivWithin ℝ m
        (fun z => ((F (subsequence k)).metric z.1).c7
          (aeT (fun _ : Unit => V) (fun _ => hV)
            (i := ()) (e (subsequence k))) z.2) (Icc (-tau) 0 ×ˢ V))
      (iteratedFDerivWithin ℝ m coefficients (Icc (-tau) 0 ×ˢ V)) atTop K
  flow : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    bY n V (Icc (-tau) 0)
  dnv :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ t ∈ Icc (-tau) 0, ∀ (x : V) v w,
      (flow.metric t).inner x v w = coefficients (t, x) v w
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem u77
    (kB : 0 < tau) (hconv : Convex ℝ V)
    (he : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k))
    {alpha : ℝ} (aal : 0 < alpha)
    (hell : ∀ᶠ k in atTop, ∀ t ∈ Icc (-tau) 0, ∀ x ∈ V, ∀ v,
      alpha * ‖v‖ ^ 2 ≤ ((F k).metric t).c7
        (aeT (fun _ : Unit => V) (fun _ => hV) (i := ()) (e k)) x v v)
    (hbound : ∀ K, IsCompact K → K ⊆ Icc (-tau) 0 ×ˢ V → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDerivWithin ℝ m
          (fun z => ((F k).metric z.1).c7
            (aeT (fun _ : Unit => V) (fun _ => hV) (i := ()) (e k))
            z.2) (Icc (-tau) 0 ×ˢ V) z‖ ≤ B) :
    Nonempty (cge F V hV e) := by
  classical
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let U : Unit → Set (EuclideanSpace ℝ (Fin n)) := fun _ => V
  let hU : ∀ i, IsOpen (U i) := fun _ => hV
  let J := Icc (-tau) 0
  let f := fun k (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
    ((F k).metric z.1).c7
      (aeT U hU (i := ()) (e k)) z.2
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith)
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith, le_rfl⟩
  let : LocallyCompactSpace J := isClosed_Icc.locallyCompactSpace
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let : ∀ _ : ℕ, LocallyCompactSpace (J ×ˢ V) := fun _ =>
    (Homeomorph.Set.prod J V).isOpenEmbedding.locallyCompactSpace
  have hsmooth (k : ℕ) : ContDiffOn ℝ ∞ (f k) (J ×ˢ V) :=
    (F k).smooth.c0S hV
      (caY U hU (i := ()) (he k).contMDiff)
  obtain ⟨eta, jh, B, hB, qO⟩ :=
    llB
      (fun _ : ℕ => J ×ˢ V)
      (fun _ => (convex_Icc (-tau) 0).prod hconv)
      (fun _ => hJ.prod hV.uniqueDiffOn)
      (fun _ : ℕ => f) (fun _ => hsmooth) (fun _ => hbound)
  have hpoint (t : ℝ) (ht : t ∈ J) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ V) :
      Tendsto (fun k => f (eta k) (t, x)) atTop (𝓝 (B 0 (t, x))) := by
    have nQ := qO 0 0 {(t, x)} isCompact_singleton
      (singleton_subset_iff.mpr ⟨ht, hx⟩)
    have hcoeff := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn nQ
    simpa only [Function.comp_apply, iteratedFDerivWithin_zero_apply] using
      hcoeff.tendsto_at (mem_singleton (t, x))
  have hex : ∀ t : J, ∃ g : a7w U hU (),
      ∀ (x : V) v w, g.inner x v w = B 0 (t, x) v w := by
    intro t
    apply gxE U hU
      (fun k => ((F (eta k)).metric t).c7
        (aeT U hU (i := ()) (e (eta k)))) (fun x => B 0 (t, x)) ()
    · exact (hB 0).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x hx => ⟨t.property, hx⟩)
    · intro k x _ v w
      exact ((F (eta k)).metric t).symm _ _ _
    · intro x hx v w
      exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp
          (hpoint t t.property x hx))
    · intro x hx
      exact ⟨alpha, aal, (jh.tendsto_atTop.eventually hell).mono
        fun k hk v => hk t t.property x hx v⟩
  choose cRp idN using hex
  let g : ℝ → a7w U hU () := fun t =>
    if ht : t ∈ J then cRp ⟨t, ht⟩ else cRp ⟨0, hzero⟩
  have hcoeff : ∀ t ∈ J, ∀ (x : V) v w, (g t).inner x v w = B 0 (t, x) v w := by
    intro t ht x v w
    simpa only [g, dif_pos ht] using idN ⟨t, ht⟩ x v w
  have hg : RiemannianMetric.ahF g J :=
    idO U hU () g (B 0) (hB 0) hcoeff
  obtain ⟨F0, hF0⟩ := llC U hU hJ
    (fun k => F (eta k)) () (fun k => e (eta k)) (fun k => he (eta k))
    g hg (B 0) hcoeff (qO 0)
  refine ⟨{
    subsequence := eta
    ahP := jh
    coefficients := B 0
    dnu := hB 0
    aX1 := qO 0
    flow := F0
    dnv := ?_ }⟩
  simpa only [hF0] using hcoeff
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nF
variable {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem u87
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p : U)
    {delta : ℝ} (hdelta : 0 < delta)
    (hcompact : IsCompact (closure (g.ball (p : M) delta)))
    (hball : g.ball (p : M) (2 * delta) ⊆ (U : Set M)) :
    p ∈ baB (ag0 g U) delta := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qv (Qa ℝ (Fin 3))
      (Qc (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have hclosed : IsClosed {x : M | g.edist (p : M) x ≤ ENNReal.ofReal delta} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hsub : g.ball (p : M) delta ⊆
      {x : M | g.edist (p : M) x ≤ ENNReal.ofReal delta} := by
    intro x hx
    change g.edist (p : M) x < ENNReal.ofReal delta at hx
    exact hx.le
  have hclosure : closure (g.ball (p : M) delta) ⊆ (U : Set M) := by
    intro x hx
    have hle : g.edist (p : M) x ≤ ENNReal.ofReal delta :=
      closure_minimal hsub hclosed hx
    apply hball
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have llO := jBm g U p hcompact hclosure
  intro r hr
  apply llO.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  exact hx.trans_le (ENNReal.ofReal_le_ofReal hr.le)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.nF.bS0
variable {n : ℕ} {M : Type u} [MetricSpace M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {p : M} {δ R ρ : ℝ} {N : ℕ}
theorem u9c (C : bS0 g p δ R ρ N)
    (hdist : ∀ x y : M, edist x y = g.edist x y)
    (hρ : 0 < ρ) (hρR : 2 * ρ < R)
    {x : M} (hx : x ∈ aYY g p (4 * δ)) :
    dist p x ≤ (ρ / 2) * (N + 1 : ℕ) := by
  classical
  have hp : p ∈ aYY g p (4 * δ) := by
    simpa only [C.dRd] using C.cRo 0
  have hcover : ∀ y ∈ aYY g p (4 * δ),
      ∃ i : Fin (N + 1), dist y (C.centre i) ≤ ρ / 8 := by
    intro y hy
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.mp (C.cover hy)
    refine ⟨i, ?_⟩
    have hwR : w ∈ ball 0 R :=
      closedBall_subset_ball (by linarith : ρ / 8 < R) hw
    rw [dist_comm, dist_edist, hdist, C.fNR i w hwR,
      ENNReal.toReal_ofReal (norm_nonneg _)]
    exact mem_closedBall_zero_iff.mp hw
  by_contra hbound
  have acH : (ρ / 2) * (N + 1 : ℕ) < dist p x := lt_of_not_ge hbound
  have ao2 (i : Fin (N + 2)) : ∃ y ∈ aYY g p (4 * δ),
      dist p y = (ρ / 2) * (i : ℕ) := by
    apply (oPA g p (4 * δ)).intermediate_value hp hx
      (continuous_const.dist continuous_id).continuousOn
    constructor
    · simp only [id_eq, dist_self]
      positivity
    · have hi : (i : ℕ) ≤ N + 1 := by omega
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hi)
        (by positivity : 0 ≤ ρ / 2)).trans acH.le
  choose y hy oW using ao2
  choose f hf using fun i : Fin (N + 2) => hcover (y i) (hy i)
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    by_contra hne
    have cQ : dist (y i) (y j) ≤ ρ / 4 := by
      have hi := hf i
      have hj := hf j
      rw [← hij] at hj
      have htri := dist_triangle (y i) (C.centre (f i)) (y j)
      rw [dist_comm (C.centre (f i)) (y j)] at htri
      linarith
    have hcases : (i : ℕ) + 1 ≤ j ∨ (j : ℕ) + 1 ≤ i := by omega
    rcases hcases with hlt | hlt
    · have hlt' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have htri := dist_triangle p (y i) (y j)
      rw [oW i, oW j] at htri
      nlinarith
    · have hlt' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
      have htri := dist_triangle p (y j) (y i)
      rw [oW i, oW j, dist_comm (y j) (y i)] at htri
      nlinarith
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega
theorem u88 (C : bS0 g p δ R ρ N)
    (hdist : ∀ x y : M, edist x y = g.edist x y)
    (hρ : 0 < ρ) (hρR : 2 * ρ < R)
    (i : Fin (N + 1)) {w : Qa ℝ (Fin n)}
    (hw : w ∈ ball 0 (ρ / 2)) :
    dist p (C.chart i w) ≤ (ρ / 2) * (N + 1 : ℕ) + ρ / 2 := by
  have bS1 := C.u9c hdist hρ hρR (C.cRo i)
  have hwR : w ∈ ball 0 R := ball_subset_ball (by linarith : ρ / 2 ≤ R) hw
  have ads : dist (C.centre i) (C.chart i w) = ‖w‖ := by
    rw [dist_edist, hdist, C.fNR i w hwR,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  exact (dist_triangle p (C.centre i) (C.chart i w)).trans
    (add_le_add bS1 (ads.le.trans (mem_ball_zero_iff.mp hw).le))
end PoincareMT.nF.bS0
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
set_option synthInstance.maxHeartbeats 400000 in
theorem u89
    {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    (D : ∀ k, aO (g k)) {δ R ρ : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hρR : ρ < R)
    (kq : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ x ∈ aYY (g k) (p k) (2 * δ),
        (D k).aah l x ≤ C)
    (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ C : bS0 (g k) (p k) δ R ρ N,
        ∀ i : Fin (N + 1), ∀ x ∈ Metric.closedBall 0 ρ,
          ‖iteratedFDeriv ℝ m ((g k).c7 (C.chart i)) x‖ ≤ B := by
  have hR : 0 < R := hρ.trans hρR
  choose B hB hbound using kq
  obtain ⟨C, hC, nQ⟩ := abq.fFi
    n m hρ hρR B hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [(eventually_all_finite (Set.finite_Iic m)).mpr
    (fun l _ => hbound l)] with k hk
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M k → Type _) :=
    ⟨(g k).toRiemannianMetric⟩
  intro C i x hx
  obtain ⟨L, hL, hderiv⟩ := C.normalized i
  have he : Qf (𝓡 n) (𝓡 n) ∞ (C.chart i) (Metric.ball 0 R) := by
    simpa only [C.source] using (C.chart i).contMDiffOn
  have hnorm := (g k).bZM (C.centre i)
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)))
    (C.map_zero i) hderiv hL
  apply nQ (g k) (D k) (C.chart i) he
  · intro y hy
    exact ⟨((C.chart i).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      ((C.source i).symm ▸ hy)).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  · exact hnorm
  · exact abq.eon (g k) he
      (C.esT i) (fun v hv t ht =>
        (g k).esR (C.centre i) L
          (C.map_zero i) hL hderiv (C.esT i) hv ht)
  · intro l hl y hy
    apply hk l hl (C.chart i y)
    exact C.llG i ((C.chart i).map_source ((C.source i).symm ▸ hy))
  · exact hx
end PoincareMT.nF
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.nF.asG
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qe (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
theorem llH (G : asG g p)
    (j : ℕ) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    ∃ s : Finset G.f9.carrier, ∃ C : G.f9.carrier → Set G.f9.carrier,
      (∀ q ∈ s, q ∈ closure (G.exhaustion j) ∧ IsCompact (C q) ∧
        q ∈ interior (C q) ∧ C q ⊆ (extChartAt (𝓡 n) q).source ∩ G.exhaustion (j + 1) ∧
        IsCompact ((extChartAt (𝓡 n) q) '' C q) ∧
        (extChartAt (𝓡 n) q) '' C q ⊆ (extChartAt (𝓡 n) q).target) ∧
      closure (G.exhaustion j) ⊆ ⋃ q ∈ s, interior (C q) := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let : LocallyCompactSpace G.f9.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier
  exact (G.aWt j).fNT (𝓡 n)
    (G.ae9 (j + 1)) (G.bkG j)
variable {ι : Type*} [Finite ι]
theorem oPn (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : ι → G.f9.carrier) (K : ι → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ (extChartAt (𝓡 n) (q i)).target) →
      ∀ m : ℕ, ∃ a b B : ℝ, 0 < a ∧ 0 < b ∧ 1 ≤ B ∧
        ∀ᶠ k in atTop, ∀ i x, x ∈ K i →
          (∀ v : EuclideanSpace ℝ (Fin n),
            a * ‖v‖ ^ 2 ≤ (g (G.subsequence k)).c7
              (G.embedding k ∘ (extChartAt (𝓡 n) (q i)).symm) x v v ∧
            (g (G.subsequence k)).c7
              (G.embedding k ∘ (extChartAt (𝓡 n) (q i)).symm) x v v ≤ b * ‖v‖ ^ 2) ∧
          ∀ r ≤ m, ‖iteratedFDeriv ℝ r ((g (G.subsequence k)).c7
            (G.embedding k ∘ (extChartAt (𝓡 n) (q i)).symm)) x‖ ≤ B := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q K hK htarget m
  choose a b ha hb he using fun i =>
    G.oPo (q i) (K i) (hK i) (htarget i)
  choose c hc hj using fun i : ι × Fin (m + 1) =>
    G.oPp (q i.1) i.2 (K i.1) (hK i.1) (htarget i.1)
  let lower : Option ι → ℝ := fun i => i.elim 1 a
  let a₀ := Finset.univ.inf' Finset.univ_nonempty lower
  let b₀ := 1 + ∑ i, b i
  let B := 1 + ∑ i, c i
  have jG : ∀ i, 0 < lower i := by
    intro i
    cases i with
    | none => exact zero_lt_one
    | some i => exact ha i
  have ha₀ : 0 < a₀ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => jG i)
  have idT (i : ι) : a₀ ≤ a i := Finset.inf'_le lower (Finset.mem_univ (some i))
  have ae2a : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => (hb i).le)
  have hc_sum : 0 ≤ ∑ i, c i :=
    Finset.sum_nonneg (fun i _ => (by norm_num : (0 : ℝ) ≤ 1).trans (hc i))
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; linarith
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have hb_le (i : ι) : b i ≤ b₀ := by
    have h := Finset.single_le_sum (fun j _ => (hb j).le) (Finset.mem_univ i)
    dsimp only [b₀]
    linarith
  have hc_le (i : ι × Fin (m + 1)) : c i ≤ B := by
    have h := Finset.single_le_sum
      (fun j _ => (by norm_num : (0 : ℝ) ≤ 1).trans (hc j)) (Finset.mem_univ i)
    dsimp only [B]
    linarith
  refine ⟨a₀, b₀, B, ha₀, hb₀, hB, ?_⟩
  filter_upwards [Filter.eventually_all.mpr he, Filter.eventually_all.mpr hj] with k hk hkj
  intro i x hx
  constructor
  · intro v
    exact ⟨(mul_le_mul_of_nonneg_right (idT i) (sq_nonneg ‖v‖)).trans
      (hk i x hx v).1, (hk i x hx v).2.trans
        (mul_le_mul_of_nonneg_right (hb_le i) (sq_nonneg ‖v‖))⟩
  · intro r hr
    let j : ι × Fin (m + 1) := (i, ⟨r, Nat.lt_succ_of_le hr⟩)
    exact (hkj j x hx).trans (hc_le j)
theorem u8t (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : ι → G.f9.carrier) (K : ι → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, IsCompact (K i)) → (∀ i, K i ⊆ (extChartAt (𝓡 n) (q i)).target) →
      ∀ (m : ℕ) (delta : ℝ), 0 < delta →
        ∀ᶠ k in atTop, ∀ i x, x ∈ K i → ∀ r ≤ m,
          ‖iteratedFDeriv ℝ r ((g (G.subsequence k)).c7
              (G.embedding k ∘ (extChartAt (𝓡 n) (q i)).symm)) x -
            iteratedFDeriv ℝ r (G.adP.c7
              (extChartAt (𝓡 n) (q i)).symm) x‖ ≤ delta := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q K hK htarget m delta hdelta
  have he := Filter.eventually_all.mpr (fun i : ι × Fin (m + 1) =>
    Metric.tendstoUniformlyOn_iff.mp
      (G.cRq (q i.1) i.2 (K i.1) (hK i.1) (htarget i.1)) delta hdelta)
  filter_upwards [he] with k hk
  intro i x hx r hr
  have h := hk (i, ⟨r, Nat.lt_succ_of_le hr⟩) x hx
  exact le_of_lt (by simpa only [dist_eq_norm, norm_sub_rev] using h)
end PoincareMT.nF.asG
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace PoincareMT.nF.bS0
variable {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {p : M} {δ R ρ : ℝ} {N : ℕ}
noncomputable def a6I (C : bS0 g p δ R ρ N)
    (i : Fin (N + 1)) (x : ball (0 : Qa ℝ (Fin n)) 1) : M :=
  C.chart i ((ρ / 2) • (x : Qa ℝ (Fin n)))
theorem fNS (C : bS0 g p δ R ρ N)
    (hρ : 0 < ρ) (i : Fin (N + 1))
    (x y : ball (0 : Qa ℝ (Fin n)) 1) :
    (Real.sqrt (1 / 4 : ℝ) * (ρ / 2)) * dist x y ≤
        (g.edist (C.a6I i x) (C.a6I i y)).toReal ∧
      (g.edist (C.a6I i x) (C.a6I i y)).toReal ≤
        (Real.sqrt (9 / 4 : ℝ) * (ρ / 2)) * dist x y := by
  have h := C.distances i _ (axo.b1f hρ x)
    _ (axo.b1f hρ y)
  simpa only [a6I, dist_smul₀, Real.norm_eq_abs, abs_of_pos (half_pos hρ),
    mul_assoc, Subtype.dist_eq] using h
theorem gxD
    (C : bS0 g p δ R ρ N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1)) :
    letI : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
    letI : ChartedSpace (EuclideanSpace ℝ (Fin n))
        (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (C.a6I i) := by
  let : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin n))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let L := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin n))
    (ρ / 2) (ne_of_gt (half_pos hρ))).toContinuousLinearEquiv.toDiffeomorph
  intro x
  have hsub := Poincare.bHw (𝓡 n)
    (ball (0 : EuclideanSpace ℝ (Fin n)) 1) isOpen_ball ∞ x
  have hL := hsub.comp (𝓡 n) _ (L.isLocalDiffeomorph (x : EuclideanSpace ℝ (Fin n)))
  have hx : (ρ / 2) • (x : EuclideanSpace ℝ (Fin n)) ∈ (C.chart i).source := by
    rw [C.source]
    exact (ball_subset_ball hρR) (axo.b1f hρ x)
  exact hL.comp (𝓡 n) M ((C.chart i).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hx)
theorem jA9
    (C : bS0 g p δ R ρ N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1)) :
    Topology.IsOpenEmbedding (C.a6I i) := by
  let : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
  let : Qd (Qa ℝ (Fin n))
      (ball (0 : Qa ℝ (Fin n)) 1) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.singletonChartedSpace
  have hd := C.gxD hρ hρR i
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    hd.contMDiff.continuous _ hd.isOpenMap
  intro x y hxy
  have hx : (ρ / 2) • (x : Qa ℝ (Fin n)) ∈ (C.chart i).source := by
    rw [C.source]
    exact (ball_subset_ball hρR) (axo.b1f hρ x)
  have hy : (ρ / 2) • (y : Qa ℝ (Fin n)) ∈ (C.chart i).source := by
    rw [C.source]
    exact (ball_subset_ball hρR) (axo.b1f hρ y)
  apply Subtype.ext
  exact (smul_right_injective _ (ne_of_gt (half_pos hρ)))
    ((C.chart i).injOn hx hy hxy)
theorem idL (C : bS0 g p δ R ρ N)
    (hρ : 0 < ρ) :
    aYY g p (4 * δ) ⊆ ⋃ i, C.a6I i ''
      {x : ball (0 : Qa ℝ (Fin n)) 1 |
        ‖(x : Qa ℝ (Fin n))‖ ≤ 1 / 4} := by
  intro q hq
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp (C.cover hq)
  have hy' : ‖y‖ ≤ ρ / 8 := mem_closedBall_zero_iff.mp hy
  let x := (ρ / 2)⁻¹ • y
  have hx : ‖x‖ ≤ 1 / 4 := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (half_pos hρ))]
    apply (inv_mul_le_iff₀ (half_pos hρ)).mpr
    nlinarith
  refine mem_iUnion.mpr ⟨i, ⟨⟨x, mem_ball_zero_iff.mpr (hx.trans_lt (by norm_num))⟩,
    hx, ?_⟩⟩
  dsimp [a6I, x]
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (half_pos hρ)), one_smul]
theorem u8p
    (C : bS0 g p δ R ρ N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1))
    (x : ball (0 : Qa ℝ (Fin n)) 1) :
    C.a6I i x ∈ aYY g p (2 * δ) := by
  apply C.llG i
  apply (C.chart i).map_source
  rw [C.source]
  exact (ball_subset_ball hρR) (axo.b1f hρ x)
end PoincareMT.nF.bS0
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.nF
open aaI Poincare.Analysis.Calculus
theorem oPl
    {n : ℕ} {B : ℕ → Qa ℝ (Fin n) → aaT n}
    {B0 : Qa ℝ (Fin n) → aaT n}
    {K : Set (Qa ℝ (Fin n))}
    (h : ∀ m ≤ 2, Qx (fun k => iteratedFDeriv ℝ m (B k))
      (iteratedFDeriv ℝ m B0) atTop K) :
    Qx (fun k => aax (B k)) (aax B0) atTop K := by
  have h0 := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn (h 0 (by omega))
  have h1 := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn
      (dj5 0 (h 1 (by omega)))
  have h2 := (ContinuousMultilinearMap.uniformContinuous_eval_const
    (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn
      (dj5 0
        (dj5 1 (h 2 (by omega))))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h0 delta hdelta,
    Metric.tendstoUniformlyOn_iff.mp h1 delta hdelta,
    Metric.tendstoUniformlyOn_iff.mp h2 delta hdelta] with k hk0 hk1 hk2
  intro x hx
  exact max_lt (hk0 x hx) (max_lt (hk1 x hx) (hk2 x hx))
theorem oPm
    {B : ℕ → Qa ℝ (Fin 3) → aaT 3}
    {B0 : Qa ℝ (Fin 3) → aaT 3}
    {K : Set (Qa ℝ (Fin 3))}
    (hK : Qj K) (afe : Qg (aax B0) K)
    (bEO : ∀ x ∈ K, (B0 x).IsInvertible)
    (qO : Qx (fun k => aax (B k))
      (aax B0) atTop K) :
    Qx (fun k x => iG.aFc (aax (B k) x))
      (fun x => iG.aFc (aax B0 x)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  have hcompact : Qj (aax B0 '' K) := hK.image_of_continuousOn afe
  obtain ⟨eta, jh, aYI⟩ := iG.llF hcompact
    (by rintro _ ⟨x, hx, rfl⟩; exact bEO x hx) hdelta
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp qO eta jh] with k hk
  intro x hx
  have hdist : dist (aax (B k) x) (aax B0 x) < eta := by
    simpa only [dist_comm] using hk x hx
  simpa only [Real.dist_eq, abs_sub_comm] using
    aYI (aax B0 x) (mem_image_of_mem _ hx) (aax (B k) x) hdist
end PoincareMT.nF
end
section
open Set Function MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u v
namespace PoincareMT.oSc
variable {M : Type u} {M' : Type v} [Qb M] [Qb M']
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) M']
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ M']
theorem veW
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 M')
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M M' ∞)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x ∈ e.source, ∀ w : Qc (𝓡 3) x,
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤
        L * g.cV x w)
    {γ : ℝ → M} (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc 0 1))
    (himage : γ '' Icc 0 1 ⊆ e.source) :
    h.pathELength (e ∘ γ) 0 1 ≤ ENNReal.ofReal L * g.pathELength γ 0 1 := by
  rw [RiemannianMetric.aUb,
    RiemannianMetric.aUb,
    ← restrict_Ioo_eq_restrict_Icc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hx : γ t ∈ e.source := himage ⟨t, ht', rfl⟩
  have he := (e.contMDiffOn_toFun.contMDiffAt
    (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hg := (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
    one_ne_zero
  rw [mfderiv_comp t he hg, ContinuousLinearMap.comp_apply]
  exact (ENNReal.ofReal_le_ofReal (hbound (γ t) hx _)).trans_eq
    (ENNReal.ofReal_mul hL)
theorem veX
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 M')
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M M' ∞)
    {L : ℝ} (hL : 0 < L)
    (hbound : ∀ x ∈ e.source, ∀ w : Qc (𝓡 3) x,
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤
        L * g.cV x w)
    (x y : M) :
    adk h e.target (e x) (e y) ≤
      ENNReal.ofReal L * adk g e.source x y := by
  have bZW : ENNReal.ofReal L ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hL)
  have hdiv : adk h e.target (e x) (e y) / ENNReal.ofReal L ≤
      adk g e.source x y := by
    apply le_sInf
    rintro _ ⟨γ, hγ, hγ0, hγ1, himage, rfl⟩
    apply (ENNReal.div_le_iff bZW ENNReal.ofReal_ne_top).mpr
    rw [mul_comm _ (ENNReal.ofReal L)]
    have hsmooth : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 (e ∘ γ) (Icc 0 1) :=
      (e.contMDiffOn_toFun.of_le (by simp)).comp hγ
        (fun t ht => himage ⟨t, ht, rfl⟩)
    have htarget : (e ∘ γ) '' Icc 0 1 ⊆ e.target := by
      rintro _ ⟨t, ht, rfl⟩
      exact e.map_source (himage ⟨t, ht, rfl⟩)
    have hd : adk h e.target (e x) (e y) ≤
        h.pathELength (e ∘ γ) 0 1 :=
      sInf_le ⟨e ∘ γ, hsmooth, by simp [hγ0], by simp [hγ1], htarget, rfl⟩
    exact hd.trans (veW
      g h e hL.le hbound hγ himage)
  simpa only [mul_comm] using
    (ENNReal.div_le_iff bZW ENNReal.ofReal_ne_top).mp hdiv
end PoincareMT.oSc
namespace PoincareMT.nJ
end PoincareMT.nJ
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qq M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem oSa (N : nJ g)
    {K : Set M} (hK : Qj K) (hKN : K ⊆ N.carrier) :
    ∃ q : ℝ, 0 < q ∧ q < N.epsilon⁻¹ ∧
      K ⊆ N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q := by
  have hA : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let W := N.vQ ∪ N.j9.region (-N.epsilon⁻¹) 0
  have hW : IsOpen W := N.ifg (neg_neg_of_pos hA) hA
  have hD : Qj (K \ W) := hK.diff hW
  have hDE : K \ W ⊆ N.j9.carrier := by
    intro x hx
    by_contra hxE
    apply hx.2
    apply Or.inl
    rw [N.al8]
    exact ⟨hKN hx.1, hxE⟩
  have hcont : Qg (fun x => (N.j9.dD x).2)
      (K \ W) :=
    (continuous_snd.comp_continuousOn
      N.j9.afX.continuousOn).mono hDE
  have j4 : ∀ x ∈ K \ W,
      (N.j9.dD x).2 < N.epsilon⁻¹ := by
    intro x hx
    simpa only [N.afa] using
      (N.j9.aa3 x (hDE hx)).2.2
  have hbounded : ∃ b : ℝ, b < N.epsilon⁻¹ ∧
      ∀ x ∈ K \ W, (N.j9.dD x).2 ≤ b :=
    hD.exists_forall_le' (α := OrderDual ℝ) hcont j4
  obtain ⟨b, hb, hbound⟩ := hbounded
  obtain ⟨q, hq, hqA⟩ := exists_between (max_lt hA hb)
  have hq0 : 0 < q := (le_max_left _ _).trans_lt hq
  have hbq : (b : ℝ) < q := (le_max_right (0 : ℝ) (b : ℝ)).trans_lt hq
  refine ⟨q, hq0, hqA, ?_⟩
  intro x hx
  by_cases hxW : x ∈ W
  · rcases hxW with hxY | hxE
    · exact Or.inl hxY
    · exact Or.inr ⟨hxE.1, hxE.2.1, hxE.2.2.trans hq0⟩
  · have hxD : x ∈ K \ W := ⟨hx, hxW⟩
    refine Or.inr ⟨hDE hxD, ?_, (hbound x hxD).trans_lt hbq⟩
    simpa only [N.afa] using
      (N.j9.aa3 x (hDE hxD)).2.1
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace Topology
namespace PoincareMT.Proofs.nF.aUz
theorem bqS {u : ℝ} (hu : u < 1)
    (q : aZ) (a b d : Fin 3) :
    Qr ℝ ∞ (fun p => akc u
      (chartAt (Qa ℝ (Fin 2)) q) p a b d) := by
  simp_rw [ifk hu]
  exact vfE a b d
theorem a22 (u : ℝ) (q : aZ)
    (a b : Fin 3) :
    Qr ℝ ∞ (fun p => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) p a b) := by
  have hf : Qr ℝ ∞ (fun p : n6 =>
      2 * (1-u) * bkL p.1) :=
    by
      convert ((contDiff_const : Qr ℝ ∞
        (fun _ : n6 => 2 * (1-u))).smul
          (lok.comp contDiff_fst)) using 1
      funext p
      simp [smul_eq_mul]
  simp_rw [fOv]
  fin_cases a <;> fin_cases b <;> dsimp [Matrix.diagonal] <;>
    first | exact hf | exact contDiff_const
theorem vfI {u : ℝ} (hu : u < 1)
    (q : aZ) {S : Set n6} (hS : IsOpen S)
    {r : ℕ} {T : n6 → (Fin r → Fin 3) → ℝ}
    (hT : ∀ a, Qn ℝ ∞ (fun p => T p a) S) :
    ∀ a, Qn ℝ ∞ (fun p => awk u
      (chartAt (Qa ℝ (Fin 2)) q) T p a) S := by
  intro a p hp
  have ht (b : Fin r → Fin 3) : Qk ℝ ∞ (fun y => T y b) p :=
    (hT b).contDiffAt (hS.mem_nhds hp)
  have hd := ((ht (fun i => a i.succ)).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := oK (a 0)))
  have hc : Qk ℝ ∞ (fun y => ∑ i : Fin r, ∑ j : Fin 3,
      akc u (chartAt (Qa ℝ (Fin 2)) q) y
        j (a 0) (a i.succ) * T y (Function.update (fun k => a k.succ) i j)) p := by
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact (bqS hu q j (a 0) (a i.succ)).contDiffAt.mul
      (ht _)
  exact (hd.sub hc).contDiffWithinAt
theorem fhe {epsilon u : ℝ} (hu : u < 1)
    {B : abl} (hB : akJ epsilon B)
    (q : aZ) (k : ℕ) :
    ∀ a, Qn ℝ ∞ (fun p => abt u
      (chartAt (Qa ℝ (Fin 2)) q) B k p a)
      ((chartAt (Qa ℝ (Fin 2)) q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) := by
  induction k with
  | zero =>
      intro a
      exact (hB q (a 0) (a 1)).sub
        (a22 u q (a 0) (a 1)).contDiffOn
  | succ k ih =>
      exact vfI hu q
        ((chartAt (Qa ℝ (Fin 2)) q).open_target.prod isOpen_Ioo) ih
end PoincareMT.Proofs.nF.aUz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.Proofs.nF.bFS
open PoincareMT.nF.iG bvM
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem lob
    {X : Type v} [Qb X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    {h : RiemannianMetric 3 X} (gX : RiemannianMetric 3 X)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞) (N : d9 h)
    (w7 : N.carrier ⊆ e.target) (q : aZ) (s : ℝ) (p : M)
    {x : Qa ℝ (Fin 3)} (hx : x ∈ fha e N q s p) :
    Qk ℝ ∞ (gX.c7 (e ∘ (extChartAt (𝓡 3) p).symm))
        (bTe e N q s p x) ∧
      (gX.c7 (e ∘ (extChartAt (𝓡 3) p).symm)
        (bTe e N q s p x)).IsInvertible := by
  let c := extChartAt (𝓡 3) p
  let y := bTe e N q s p x
  have hy : y ∈ c.target := c.map_source hx.2
  have hs : c.symm y ∈ e.source := by
    rw [show c.symm y = cIo e N q s x from c.left_inv hx.2]
    exact oSi e N w7 q s hx.1
  have a6y : Jb (𝓡 3) (𝓡 3) ∞ c.symm y :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy)
  have he := e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hs)
  refine ⟨gX.aii (he.comp y a6y), ?_⟩
  apply gX.aVi
  rw [mfderiv_comp y (he.mdifferentiableAt (by simp))
    (a6y.mdifferentiableAt (by simp))]
  have loh : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e (c.symm y) :=
    ⟨e, hs, fun _ _ => rfl⟩
  have cqH : Function.Injective (mfderiv (𝓡 3) (𝓡 3) e (c.symm y)) :=
    (loh.mfderivToContinuousLinearEquiv (by simp)).injective
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hy
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  exact cqH.comp hi.injective
theorem jCD
    {ι : Type*} {X : ι → Type v} [∀ i, Qb (X i)]
    [∀ i, Qd (Qa ℝ (Fin 3)) (X i)]
    [∀ i, Qe (𝓡 3) ∞ (X i)]
    {h : ∀ i, RiemannianMetric 3 (X i)} (gX : ∀ i, RiemannianMetric 3 (X i))
    (e : ∀ i, PartialDiffeomorph (𝓡 3) (𝓡 3) M (X i) ∞)
    (N : ∀ i, d9 (h i)) (w7 : ∀ i, (N i).carrier ⊆ (e i).target)
    (q : ι → aZ) (s : ι → ℝ) (p : ι → M)
    (hs : ∀ i, s i ∈ Ioo (-(N i).epsilon⁻¹) (N i).epsilon⁻¹)
    (hp : ∀ i, (e i).symm ((N i).cO (q i, s i)) ∈
      (extChartAt (𝓡 3) (p i)).source) (n : ℕ)
    (hAj : akd (n + 1)
      (fun i => (gX i).c7 (aqY (N i) (q i) (s i)))
      (fun _ => 0))
    (hBj : akd (n + 1)
      (fun i => (gX i).c7 ((e i) ∘ (extChartAt (𝓡 3) (p i)).symm))
      (fun i => bTe (e i) (N i) (q i) (s i) (p i) 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hAe : ∀ i v, a * ‖v‖ ^ 2 ≤
      (gX i).c7 (aqY (N i) (q i) (s i)) 0 v v)
    (hBe : ∀ i v, b * ‖v‖ ^ 2 ≤
      (gX i).c7 ((e i) ∘ (extChartAt (𝓡 3) (p i)).symm)
        (bTe (e i) (N i) (q i) (s i) (p i) 0) v v) :
    akd (n + 1)
      (fun i => fderiv ℝ (bTe (e i) (N i) (q i) (s i) (p i)))
      (fun _ => 0) := by
  refine vdR n
    (U := fun i => fha (e i) (N i) (q i) (s i) (p i))
    (fun i => fOt (e i) (N i) (w7 i) (q i) (s i) (p i))
    (fun i => ifh (e i) (N i) (q i) (hs i) (p i) (hp i))
    (fun i => ifi
      (e i) (N i) (w7 i) (q i) (s i) (p i))
    ?_ ?_ ?_ ?_ ?_ ?_ hAj hBj ha hb hAe hBe
  · intro i y hy
    exact ((gX i).aii
      ((dBS (N i) (q i) (s i)).contMDiffAt
        ((bTf (N i) (q i) (s i)).mem_nhds hy.1))).contDiffWithinAt
  · intro i y hy
    exact (lob
      (gX i) (e i) (N i) (w7 i) (q i) (s i) (p i) hy).1
  · intro i y hy
    exact (gX i).aVi
      (fhc (N i) (q i) (s i) hy.1).injective
  · intro i y hy
    exact (lob
      (gX i) (e i) (N i) (w7 i) (q i) (s i) (p i) hy).2
  · intro i y _ v w
    exact (gX i).symm _ _ _
  · intro i y hy v w
    exact congrArg (fun B : Qa ℝ (Fin 3) →L[ℝ]
        Qa ℝ (Fin 3) →L[ℝ] ℝ => B v w)
      (oSg
        (gX i) (e i) (N i) (w7 i) (q i) (s i) (p i) hy)
end PoincareMT.Proofs.nF.bFS
end
section
set_option linter.style.haveILetI false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.Proofs.nF.bFS
open PoincareMT.Proofs.nF.bvM
open PoincareMT.Proofs.nF.aUz
open PoincareMT.nF
structure cgp
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (epsilon : ℝ) where
  epsilon_pos : 0 < epsilon
  aiJ : epsilon < 1 / 2
  scale : ℝ
  iO : 0 < scale
  center : M
  connection : aO g
  aiy : 0 < connection.aF center
  aye : scale = (connection.aF center) ^ (-1 / 2 : ℝ)
  carrier : Set M
  rO : IsOpen carrier
  coordinate : axX epsilon ≃ₜ carrier
  cO : aZ × ℝ → M
  cO_eq : ∀ z : axX epsilon,
    coordinate z = cO (z.1, (z.2 : ℝ))
  acz :
    Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ cO
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹)
  dD : M → aZ × ℝ
  aa3 : ∀ x ∈ carrier,
    dD x ∈ univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹
  dD_left : ∀ z : axX epsilon,
    dD (coordinate z) = (z.1, (z.2 : ℝ))
  dD_right : ∀ x hx,
    coordinate ((dD x).1,
      ⟨(dD x).2, (aa3 x hx).2⟩) = ⟨x, hx⟩
  afX :
    Qf (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ dD carrier
  lK : Set M
  amF : lK = cO '' (univ ×ˢ ({0} : Set ℝ))
  aay : center ∈ lK
  abQ : lK ⊆ carrier
noncomputable def cgp.tensor
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (C : cgp g epsilon) : abl :=
  fun z v w => C.scale⁻¹ ^ 2 * oP g C.cO z v w
theorem cgp.fhd
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (C : cgp g epsilon) :
    akJ epsilon C.tensor := by
  intro q a b
  have h := vff (g := g) (f := C.cO)
    C.acz q a b
  simpa [cgp.tensor, vh, smul_eq_mul]
    using (contDiffOn_const.mul h)
noncomputable def cgp.tod9
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (C : cgp g epsilon)
    (lZ : acF epsilon 0 C.tensor) : d9 g where
  epsilon := epsilon
  epsilon_pos := C.epsilon_pos
  aiJ := C.aiJ
  scale := C.scale
  iO := C.iO
  center := C.center
  connection := C.connection
  aiy := C.aiy
  aye := C.aye
  carrier := C.carrier
  rO := C.rO
  coordinate := C.coordinate
  cO := C.cO
  cO_eq := C.cO_eq
  acz := C.acz
  dD := C.dD
  aa3 := C.aa3
  dD_left := C.dD_left
  dD_right := C.dD_right
  afX := C.afX
  lK := C.lK
  amF := C.amF
  aay := C.aay
  abQ := C.abQ
  aj0 := ⟨lZ⟩
end PoincareMT.Proofs.nF.bFS
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
noncomputable def ctH
    (x : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  RiemannianMetric.bCb (RiemannianMetric.alu 2).symm
    (bFQ ((RiemannianMetric.alu 2).symm x))
theorem oQN :
    Qr ℝ ∞ ctH := by
  let T := (RiemannianMetric.alu 2).symm
  let P : (n6 →L[ℝ] n6 →L[ℝ] ℝ) →L[ℝ]
      (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
    (RiemannianMetric.bCb T).toContinuousLinearMap
  have hP : Qr ℝ ∞ (P :
      (n6 →L[ℝ] n6 →L[ℝ] ℝ) →
      (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := n6 →L[ℝ] n6 →L[ℝ] ℝ)
      (F := Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) P
  exact hP.comp (fOg.comp T.contDiff)
theorem vb8
    (q : aZ) (s : ℝ) (x : Qa ℝ (Fin 3)) (i j : Fin 3) :
    ctH x
        (baC i) (baC j) =
      ab6 0 (chartAt (Qa ℝ (Fin 2)) q)
        ((0, s) + (RiemannianMetric.alu 2).symm x) i j := by
  simp only [ctH,
    RiemannianMetric.dkD,
    jB2,
    ctI, bS4,
    sub_zero, mul_one, Prod.fst_add, zero_add]
namespace d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
noncomputable def b51 (N : d9 g)
    (q : aZ) (s : ℝ) (x : Qa ℝ (Fin 3)) :
    Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
  RiemannianMetric.bCb (RiemannianMetric.alu 2).symm
    (N.bmK q
      ((0, s) + (RiemannianMetric.alu 2).symm x))
theorem oQY (N : d9 g)
    (q : aZ) (s : ℝ) {x : Qa ℝ (Fin 3)}
    (hx : ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qk ℝ ∞ (N.b51 q s) x := by
  let T := (RiemannianMetric.alu 2).symm
  have hN : Qk ℝ ∞ (N.bmK q)
      ((0, s) + T x) := N.fgR q hx
  have jw : Qk ℝ ∞
      (fun y : Qa ℝ (Fin 3) => (0, s) + T y) x :=
    contDiffAt_const.add T.contDiff.contDiffAt
  let P : (n6 →L[ℝ] n6 →L[ℝ] ℝ) →L[ℝ]
      (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) :=
    (RiemannianMetric.bCb T).toContinuousLinearMap
  have hP : Qr ℝ ∞ (P :
      (n6 →L[ℝ] n6 →L[ℝ] ℝ) →
      (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ)
      (E := n6 →L[ℝ] n6 →L[ℝ] ℝ)
      (F := Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ) P
  exact hP.contDiffAt.comp x
    (hN.comp (f := fun y : Qa ℝ (Fin 3) => (0, s) + T y) x jw)
theorem vb9 (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (i j : Fin 3) :
    (fun x => N.b51 q s x
      (baC i) (baC j)) =ᶠ[𝓝 0]
    (fun x : Qa ℝ (Fin 3) => vh
      N.azh (chartAt (Qa ℝ (Fin 2)) q)
        ((0, s) + (RiemannianMetric.alu 2).symm x) i j) := by
  let T := (RiemannianMetric.alu 2).symm
  have hc : Qm (fun x : Qa ℝ (Fin 3) => (0, s) + T x) :=
    continuous_const.add T.continuous
  have jw : Tendsto (fun x => (0, s) + T x) (𝓝 0) (𝓝 (0, s)) := by
    simpa only [map_zero, add_zero] using hc.tendsto 0
  have h := (N.fgQ q
    (y := (0, s)) hs i j).comp_tendsto jw
  simpa only [Function.comp_def, b51,
    RiemannianMetric.dkD,
    jB2, T] using h.symm
theorem vb3 :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : Type u} [Qb M]
      [Qd (Qa ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qh M] [Qq M]
      [T2Space M] [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N : d9 g) (q : aZ) {s : ℝ},
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ r : ℕ, r ≤ 2 → ∀ i j : Fin 3,
      ‖iteratedFDeriv ℝ r (fun x => N.b51 q s x
          (baC i) (baC j)) 0 -
        iteratedFDeriv ℝ r (fun x => ctH x
          (baC i) (baC j)) 0‖ ≤
        C * N.epsilon := by
  obtain ⟨C, hC, hbound⟩ := vca.{u}
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ _ _ g N q s hs r hr i j
  have hA := ((N.oQY q s (x := 0)
    (by simpa only [map_zero, add_zero] using hs)).clm_apply
    (contDiffAt_const (c := baC i))).clm_apply
      (contDiffAt_const (c := baC j))
  have hB := ((oQN.contDiffAt
    (x := 0)).clm_apply
    (contDiffAt_const (c := baC i))).clm_apply
      (contDiffAt_const (c := baC j))
  have heq := (N.vb9 q hs i j).sub
    (Eventually.of_forall (fun x =>
      vb8 q s x i j))
  rw [← iteratedFDeriv_sub_apply (hA.of_le (by exact_mod_cast le_top))
    (hB.of_le (by exact_mod_cast le_top)), (heq.iteratedFDeriv ℝ r).self_of_nhds]
  exact hbound N q hs r hr i j
end d9
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.aaz
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qq M]
  [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ}
theorem fgI
    (C : aaz g epsilon)
    (hsep : ∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) :
    let L := epsilon⁻¹
    let K : ℤ → Set M := fun i => connectedComponent (C.b9 i).center
    let q : ℤ → aZ := fun i =>
      ((C.b9 i).dD (C.b9 i).center).1
    let S : ℤ → ℝ → Set M := fun i t =>
      range (fun v : aZ => (C.b9 i).cO (v, t))
    let A : ℤ → ℝ → Set M := fun i t =>
      connectedComponentIn (S i t)ᶜ
        ((C.b9 i).cO (q i, (t - L) / 2))
    let B : ℤ → ℝ → Set M := fun i t =>
      connectedComponentIn (S i t)ᶜ
        ((C.b9 i).cO (q i, (t + L) / 2))
    ∃ H : ℤ → M → ℝ,
      (∀ i, i ∉ C.shape.active → ∀ x, H i x = 0) ∧
      (∀ i ∈ C.shape.active,
        Continuous (H i) ∧
        (∀ x ∈ (C.b9 i).carrier,
          H i x = ((C.b9 i).dD x).2) ∧
        (∀ x ∈ K i \ (C.b9 i).carrier, H i x = -L ∨ H i x = L) ∧
        (∀ x y : M,
          ENNReal.ofReal ((C.b9 i).scale * Real.sqrt (1 - epsilon) *
            |H i x - H i y|) ≤ g.edist x y)) ∧
      (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, K i = K j) ∧
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        (∀ x ∈ (C.b9 (i + 1)).carrier, -L / 2 < H i x) ∧
        (∀ x ∈ (C.b9 (i + 1)).carrier \ (C.b9 i).carrier,
          H i x = L)) ∧
      (∀ i ∈ C.shape.active, ∀ t ∈ Ioo (-L) L,
        A i t = K i ∩ (H i) ⁻¹' Iio t ∧
        B i t = K i ∩ (H i) ⁻¹' Ioi t ∧
        frontier (A i t) = S i t ∧ frontier (B i t) = S i t ∧
        A i t ∪ S i t ∪ B i t = K i) ∧
      (∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i < j →
        ∀ s ∈ Ioo (L / 2) L, ∀ t ∈ Ioo (L / 2) L,
          closure (A i s) ⊆ A j t ∧ closure (B j t) ⊆ B i s) := by
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let L := epsilon⁻¹
  let K : ℤ → Set M := fun i => connectedComponent (C.b9 i).center
  let q : ℤ → aZ := fun i =>
    ((C.b9 i).dD (C.b9 i).center).1
  let S : ℤ → ℝ → Set M := fun i t =>
    range (fun v : aZ => (C.b9 i).cO (v, t))
  let A : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (S i t)ᶜ ((C.b9 i).cO (q i, (t - L) / 2))
  let B : ℤ → ℝ → Set M := fun i t =>
    connectedComponentIn (S i t)ᶜ ((C.b9 i).cO (q i, (t + L) / 2))
  obtain ⟨i₀, hi₀⟩ := C.aBj
  have aqp : 0 < epsilon := C.aaX i₀ hi₀ ▸ (C.b9 i₀).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have aAb {i j k : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hik : i ≤ k) (hkj : k ≤ j) : k ∈ C.shape.active := by
    cases hs : C.shape <;>
      simp only [hs, ae6.active, mem_Icc, mem_Ici, mem_Iic, mem_univ] at * <;> omega
  have hchoose (i : ℤ) : ∃ H : M → ℝ,
      (i ∉ C.shape.active → ∀ x, H x = 0) ∧
      (i ∈ C.shape.active → Continuous H ∧
        (∀ x ∈ (C.b9 i).carrier, H x = ((C.b9 i).dD x).2) ∧
        (∀ x ∈ K i \ (C.b9 i).carrier, H x = -L ∨ H x = L) ∧
        (∀ x y : M, ENNReal.ofReal ((C.b9 i).scale * Real.sqrt (1 - epsilon) *
          |H x - H y|) ≤ g.edist x y)) ∧
      (i ∈ C.shape.active → i + 1 ∈ C.shape.active →
        (∀ x ∈ (C.b9 (i + 1)).carrier, -L / 2 < H x) ∧
        (∀ x ∈ (C.b9 (i + 1)).carrier \ (C.b9 i).carrier, H x = L)) := by
    by_cases hi : i ∈ C.shape.active
    · have hei := C.aaX i hi
      by_cases hn : i + 1 ∈ C.shape.active
      · obtain ⟨H, hH, hins, hout, hsign, hnext, hdist, _⟩ :=
          (C.b9 i).oQI (C.b9 (i + 1)) (hsep i hi)
            (by simpa only [hei] using (C.aBY i hi hn).1)
            (fun _ hx => by
              simpa only [hei] using (C.aGi i hi hn hx).1)
        refine ⟨H, fun h => False.elim (h hi), fun _ => ?_, fun _ _ => ?_⟩
        · exact ⟨hH, hins, by simpa only [K, L, hei] using hout,
            by simpa only [hei] using hdist⟩
        · exact ⟨by simpa only [L, hei] using hsign, by simpa only [L, hei] using hnext⟩
      · obtain ⟨a₀, b₀, ha₀, hb₀, _, _, _, _, _, hcover⟩ :=
          (C.b9 i).es2 (hsep i hi)
        obtain ⟨H, hH, hins, aec, aeB, _, hdist⟩ :=
          (C.b9 i).ePm (hsep i hi) a₀ b₀ ha₀ hb₀
        refine ⟨H, fun h => False.elim (h hi), fun _ => ⟨hH, hins, ?_, ?_⟩,
          fun _ h => False.elim (hn h)⟩
        · intro x hx
          have hxK := hx.1
          change x ∈ connectedComponent (C.b9 i).center at hxK
          rw [← hcover] at hxK
          rcases hxK with (hxA | hxS) | hxB
          · exact Or.inl (by simpa only [L, hei] using aec x ⟨hxA, hx.2⟩)
          · exact False.elim (hx.2 ((C.b9 i).abQ hxS))
          · exact Or.inr (by simpa only [L, hei] using aeB x ⟨hxB, hx.2⟩)
        · simpa only [hei] using hdist
    · exact ⟨fun _ => 0, fun _ _ => rfl, fun h => False.elim (hi h),
        fun h => False.elim (hi h)⟩
  choose H hzero hH hnext using hchoose
  have ieE {i : ℤ} (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active) :
      K i = K (i + 1) := by
    obtain ⟨x, hx, hxn⟩ := C.aX5 i hi hn
    exact (connectedComponent_eq ((C.b9 i).a86 hx)).trans
      (connectedComponent_eq ((C.b9 (i + 1)).a86 hxn)).symm
  have oQT {i j : ℤ} (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hij : i ≤ j) : K i = K j := by
    refine Int.leInduction (motive := fun k _ => k ∈ C.shape.active → K i = K k)
      (fun _ => rfl) ?_ j hij hj
    intro k hik ih hk
    have hk₀ := aAb hi hk hik (by omega)
    exact (ih hk₀).trans (ieE hk₀ hk)
  have vbY (i : ℤ) (hi : i ∈ C.shape.active) (j : ℤ) (hj : j ∈ C.shape.active) :
      K i = K j := (le_total i j).elim (oQT hi hj) (fun h => (oQT hj hi h).symm)
  have hdom (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      t ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
    simpa only [C.aaX i hi] using ht
  have hpoint (i : ℤ) (hi : i ∈ C.shape.active) (v : aZ)
      {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      H i ((C.b9 i).cO (v, t)) = t := by
    rw [(hH i hi).2.1 _ ((C.b9 i).acj ⟨mem_univ _, hdom i hi ht⟩),
      (C.b9 i).aon (v, t) (hdom i hi ht)]
  have hSK (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
      S i t ⊆ K i := by
    rintro _ ⟨v, rfl⟩
    exact (C.b9 i).a86
      ((C.b9 i).acj ⟨mem_univ _, hdom i hi ht⟩)
  have oW (i : ℤ) (hi : i ∈ C.shape.active) {t : ℝ} (ht : t ∈ Ioo (-L) L)
      {x : M} (hx : x ∈ K i) : H i x = t ↔ x ∈ S i t := by
    constructor
    · intro heq
      by_cases hc : x ∈ (C.b9 i).carrier
      · have jU := (hH i hi).2.1 x hc
        refine ⟨((C.b9 i).dD x).1, ?_⟩
        rw [heq] at jU
        rw [jU]
        exact (C.b9 i).an7 hc
      · rcases (hH i hi).2.2.1 x ⟨hx, hc⟩ with hn | hp <;> linarith [ht.1, ht.2]
    · rintro ⟨v, rfl⟩
      exact hpoint i hi v ht
  have ahw (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      A i t = K i ∩ (H i) ⁻¹' Iio t ∧ B i t = K i ∩ (H i) ⁻¹' Ioi t ∧
      frontier (A i t) = S i t ∧ frontier (B i t) = S i t ∧
      A i t ∪ S i t ∪ B i t = K i := by
    have hm : (t - L) / 2 ∈ Ioo (-L) L := by constructor <;> linarith [ht.1, ht.2]
    have hp : (t + L) / 2 ∈ Ioo (-L) L := by constructor <;> linarith [ht.1, ht.2]
    have hmr : (C.b9 i).cO (q i, (t - L) / 2) ∈
        (C.b9 i).region (-(C.b9 i).epsilon⁻¹) t := by
      refine ⟨(C.b9 i).acj ⟨mem_univ _, hdom i hi hm⟩, ?_⟩
      rw [(C.b9 i).aon _ (hdom i hi hm)]
      exact ⟨(hdom i hi hm).1, by linarith [ht.1]⟩
    have hpr : (C.b9 i).cO (q i, (t + L) / 2) ∈
        (C.b9 i).region t (C.b9 i).epsilon⁻¹ := by
      refine ⟨(C.b9 i).acj ⟨mem_univ _, hdom i hi hp⟩, ?_⟩
      rw [(C.b9 i).aon _ (hdom i hi hp)]
      exact ⟨by linarith [ht.2], (hdom i hi hp).2⟩
    obtain ⟨a₀, b₀, _, _, hn, hpos, _, hfa, hfb, hcover⟩ :=
      (C.b9 i).jBY (hsep i hi) (hdom i hi ht)
    have heA : connectedComponentIn (S i t)ᶜ a₀ = A i t := connectedComponentIn_eq (hn hmr)
    have heB : connectedComponentIn (S i t)ᶜ b₀ = B i t := connectedComponentIn_eq (hpos hpr)
    change frontier (connectedComponentIn (S i t)ᶜ a₀) = S i t at hfa
    change frontier (connectedComponentIn (S i t)ᶜ b₀) = S i t at hfb
    change connectedComponentIn (S i t)ᶜ a₀ ∪ S i t ∪
      connectedComponentIn (S i t)ᶜ b₀ = K i at hcover
    rw [heA] at hfa
    rw [heB] at hfb
    rw [heA, heB] at hcover
    have hAK {x : M} (hx : x ∈ A i t) : x ∈ K i := hcover ▸ Or.inl (Or.inl hx)
    have hBK {x : M} (hx : x ∈ B i t) : x ∈ K i := hcover ▸ Or.inr hx
    have hneg : ∀ x ∈ A i t, H i x < t := by
      intro x hx
      apply isPreconnected_connectedComponentIn.gt_of_ne (hH i hi).1.continuousOn _ _ hx
      · intro y hy heq
        exact connectedComponentIn_subset _ _ hy ((oW i hi ht (hAK hy)).mp heq)
      · refine ⟨(C.b9 i).cO (q i, (t - L) / 2), ?_, ?_⟩
        · change (C.b9 i).cO (q i, (t - L) / 2) ∈ A i t
          exact heA ▸ hn hmr
        · rw [hpoint i hi _ hm]
          linarith [ht.1]
    have mo : ∀ x ∈ B i t, t < H i x := by
      intro x hx
      apply isPreconnected_connectedComponentIn.lt_of_ne (hH i hi).1.continuousOn _ _ hx
      · intro y hy heq
        exact connectedComponentIn_subset _ _ hy ((oW i hi ht (hBK hy)).mp heq)
      · refine ⟨(C.b9 i).cO (q i, (t + L) / 2), ?_, ?_⟩
        · change (C.b9 i).cO (q i, (t + L) / 2) ∈ B i t
          exact heB ▸ hpos hpr
        · rw [hpoint i hi _ hp]
          linarith [ht.2]
    refine ⟨?_, ?_, hfa, hfb, hcover⟩
    · ext x
      constructor
      · intro hx
        exact ⟨hAK hx, hneg x hx⟩
      · rintro ⟨hxK, hxH⟩
        rcases hcover.symm ▸ hxK with (hxA | hxS) | hxB
        · exact hxA
        · exact False.elim (hxH.ne ((oW i hi ht hxK).mpr hxS))
        · exact False.elim (lt_asymm hxH (mo x hxB))
    · ext x
      constructor
      · intro hx
        exact ⟨hBK hx, mo x hx⟩
      · rintro ⟨hxK, hxH⟩
        rcases hcover.symm ▸ hxK with (hxA | hxS) | hxB
        · exact False.elim (lt_asymm hxH (hneg x hxA))
        · exact False.elim (hxH.ne ((oW i hi ht hxK).mpr hxS).symm)
        · exact hxB
  have hclosure (i : ℤ) (hi : i ∈ C.shape.active) (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      closure (A i t) = K i ∩ (H i) ⁻¹' Iic t ∧
      closure (B i t) = K i ∩ (H i) ⁻¹' Ici t := by
    obtain ⟨ha, hb, hfa, hfb, _⟩ := ahw i hi t ht
    constructor
    · rw [closure_eq_self_union_frontier, hfa]
      ext x
      constructor
      · rintro (hx | hx)
        · have hx' := ha ▸ hx
          exact ⟨hx'.1, (show H i x < t from hx'.2).le⟩
        · exact ⟨hSK i hi ht hx, ((oW i hi ht (hSK i hi ht hx)).mpr hx).le⟩
      · rintro ⟨hxK, hxH⟩
        change H i x ≤ t at hxH
        rcases hxH.eq_or_lt with heq | hlt
        · exact Or.inr ((oW i hi ht hxK).mp heq)
        · exact Or.inl (ha.symm ▸ ⟨hxK, hlt⟩)
    · rw [closure_eq_self_union_frontier, hfb]
      ext x
      constructor
      · rintro (hx | hx)
        · have hx' := hb ▸ hx
          exact ⟨hx'.1, (show t < H i x from hx'.2).le⟩
        · exact ⟨hSK i hi ht hx, ((oW i hi ht (hSK i hi ht hx)).mpr hx).ge⟩
      · rintro ⟨hxK, hxH⟩
        change t ≤ H i x at hxH
        rcases hxH.eq_or_lt with heq | hlt
        · exact Or.inr ((oW i hi ht hxK).mp heq.symm)
        · exact Or.inl (hb.symm ▸ ⟨hxK, hlt⟩)
  have ana {s : ℝ} (hs : s ∈ Ioo (L / 2) L) : s ∈ Ioo (-L) L :=
    ⟨by linarith [hs.1], hs.2⟩
  have hadj (i : ℤ) (hi : i ∈ C.shape.active) (hn : i + 1 ∈ C.shape.active)
      (s : ℝ) (hs : s ∈ Ioo (L / 2) L) (t : ℝ) (ht : t ∈ Ioo (L / 2) L) :
      closure (A i s) ⊆ A (i + 1) t ∧ closure (B (i + 1) t) ⊆ B i s := by
    obtain ⟨ha, hb, hfa, _, _⟩ := ahw i hi s (ana hs)
    obtain ⟨hna, _, _, _, _⟩ := ahw (i + 1) hn t (ana ht)
    have hSA : S i s ⊆ A (i + 1) t := by
      rintro x ⟨v, rfl⟩
      have ajL := (C.b9 i).acj (z := (v, s))
        ⟨mem_univ v, hdom i hi (ana hs)⟩
      have bpT : (C.b9 i).cO (v, s) ∈ (C.b9 i).region (L / 2) L := by
        refine ⟨ajL, ?_⟩
        rw [(C.b9 i).aon _ (hdom i hi (ana hs))]
        exact hs
      have aUm := (C.aBY i hi hn).1 bpT
      rw [hna]
      refine ⟨(C.b9 (i + 1)).a86 aUm, ?_⟩
      change H (i + 1) ((C.b9 i).cO (v, s)) < t
      rw [(hH (i + 1) hn).2.1 _ aUm]
      exact (C.aGi i hi hn ⟨ajL, aUm⟩).2.2.2.trans ht.1
    have hSB : S (i + 1) t ⊆ B i s := by
      rintro x ⟨v, rfl⟩
      have aUm := (C.b9 (i + 1)).acj (z := (v, t))
        ⟨mem_univ v, hdom (i + 1) hn (ana ht)⟩
      have atQ : (C.b9 (i + 1)).cO (v, t) ∉ (C.b9 i).carrier := by
        intro ajL
        have h := (C.aGi i hi hn ⟨ajL, aUm⟩).2.2.2
        rw [(C.b9 (i + 1)).aon _ (hdom (i + 1) hn (ana ht))] at h
        exact lt_asymm ht.1 h
      rw [hb]
      refine ⟨(ieE hi hn).symm ▸ (C.b9 (i + 1)).a86 aUm, ?_⟩
      change s < H i ((C.b9 (i + 1)).cO (v, t))
      rw [(hnext i hi hn).2 _ ⟨aUm, atQ⟩]
      exact hs.2
    have hopen : IsOpen (A (i + 1) t) := by
      rw [hna]
      exact isOpen_connectedComponent.inter (isOpen_Iio.preimage (hH (i + 1) hn).1)
    have hpS : (C.b9 i).cO (q i, s) ∈ S i s := mem_range_self _
    have a4g : (C.b9 i).cO (q i, s) ∈ closure (A i s) :=
      frontier_subset_closure (hfa.symm ▸ hpS)
    obtain ⟨w, hwn, hwi⟩ := mem_closure_iff.mp a4g _ hopen (hSA hpS)
    have hsign : ∀ x ∈ A i s, H (i + 1) x < t := by
      intro x hx
      apply isPreconnected_connectedComponentIn.gt_of_ne (hH (i + 1) hn).1.continuousOn _ _ hx
      · intro y hy heq
        change y ∈ A i s at hy
        have hyi := ha ▸ hy
        have hyS := (oW (i + 1) hn (ana ht) ((ieE hi hn) ▸ hyi.1)).mp heq
        have hyB := hb ▸ hSB hyS
        exact lt_asymm (show H i y < s from hyi.2) (show s < H i y from hyB.2)
      · exact ⟨w, hwi, (hna ▸ hwn).2⟩
    have hac : closure (A i s) ⊆ A (i + 1) t := by
      rw [closure_eq_self_union_frontier, hfa]
      rintro x (hx | hx)
      · rw [hna]
        exact ⟨(ieE hi hn) ▸ (ha ▸ hx).1, hsign x hx⟩
      · exact hSA hx
    refine ⟨hac, ?_⟩
    intro x hx
    have aPb := (hclosure (i + 1) hn t (ana ht)).2 ▸ hx
    have hxK : x ∈ K i := (ieE hi hn).symm ▸ aPb.1
    rw [hb]
    refine ⟨hxK, ?_⟩
    change s < H i x
    by_contra hnot
    have ajL : x ∈ closure (A i s) :=
      (hclosure i hi s (ana hs)).1.symm ▸ ⟨hxK, le_of_not_gt hnot⟩
    exact (not_lt_of_ge (show t ≤ H (i + 1) x from aPb.2))
      (show H (i + 1) x < t from (hna ▸ hac ajL).2)
  have hmid : 3 * L / 4 ∈ Ioo (L / 2) L := by constructor <;> linarith
  have aj4 (i : ℤ) (hi : i ∈ C.shape.active) (j : ℤ) (hj : j ∈ C.shape.active)
      (hij : i < j) (s : ℝ) (hs : s ∈ Ioo (L / 2) L)
      (t : ℝ) (ht : t ∈ Ioo (L / 2) L) :
      closure (A i s) ⊆ A j t ∧ closure (B j t) ⊆ B i s := by
    let P (k : ℤ) := ∀ s ∈ Ioo (L / 2) L, ∀ t ∈ Ioo (L / 2) L,
      closure (A i s) ⊆ A k t ∧ closure (B k t) ⊆ B i s
    have hP : P j := by
      refine Int.leInduction (m := i + 1)
        (motive := fun k _ => k ∈ C.shape.active → P k) ?_ ?_ j (by omega) hj
      · intro hn
        exact hadj i hi hn
      · intro k hik ih hk₁ s hs t ht
        have hk : k ∈ C.shape.active := aAb hi hk₁ (by omega) (by omega)
        have aeH := ih hk s hs (3 * L / 4) hmid
        have hsucc := hadj k hk hk₁ (3 * L / 4) hmid t ht
        exact ⟨aeH.1.trans (subset_closure.trans hsucc.1),
          hsucc.2.trans (subset_closure.trans aeH.2)⟩
    exact hP s hs t ht
  exact ⟨H, hzero, hH, vbY, hnext, ahw, aj4⟩
end PoincareMT.aaz
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qq M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem oQz
    (N N' : d9 g) (hsep : N.IsSeparating)
    (aiw : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N'.carrier)
    (adq : N.carrier ∩ N'.carrier ⊆
      N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
        N'.region (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2))
    (j : OpenPartialHomeomorph e8 M)
    (ieA : j.source = N'.acG)
    (d76 : j.target = N'.carrier)
    (oQH : ∀ z ∈ N'.acG,
      (N'.dD (j z)).2 = z.2)
    {t : ℝ} (ht : t ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹)
    (f : aZ → ℝ) (hf : Continuous f)
    (avs : ∀ q, f q ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (r7 : range (fun q : aZ => N.cO (q, t)) =
      range (fun q : aZ => j (q, f q))) :
    (∀ q, f q ∈ Ioo (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2)) ∧
      let q₀ := (N.dD N.center).1
      let S := range (fun q : aZ => N.cO (q, t))
      let A := connectedComponentIn Sᶜ
        (N.cO (q₀, (t - N.epsilon⁻¹) / 2))
      let B := connectedComponentIn Sᶜ
        (N.cO (q₀, (t + N.epsilon⁻¹) / 2))
      ∀ x ∈ N'.carrier,
        (x ∈ A ↔ (j.symm x).2 < f (j.symm x).1) ∧
        (x ∈ B ↔ f (j.symm x).1 < (j.symm x).2) := by
  classical
  let : ConnectedSpace aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  have hL : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hL' : 0 < N'.epsilon⁻¹ := inv_pos.mpr N'.epsilon_pos
  have ht0 : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    exact ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨H, hH, lU, abY, _, jBX, _, _⟩ :=
    N.oQI N' hsep aiw
      (fun _ hx => (adq hx).1)
  let q₀ := (N.dD N.center).1
  let S := range (fun q : aZ => N.cO (q, t))
  let a := N.cO (q₀, (t - N.epsilon⁻¹) / 2)
  let b := N.cO (q₀, (t + N.epsilon⁻¹) / 2)
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ b
  have bzF {x : M} : x ∈ S ↔ x ∈ N.carrier ∧ (N.dD x).2 = t := by
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨N.acj ⟨mem_univ _, ht0⟩,
        congrArg Prod.snd (N.aon _ ht0)⟩
    · rintro ⟨hx, he⟩
      refine ⟨(N.dD x).1, ?_⟩
      rw [← he]
      exact N.an7 hx
  have oW {x : M} (hx : x ∈ connectedComponent N.center) : H x = t ↔ x ∈ S := by
    constructor
    · intro he
      by_cases hxc : x ∈ N.carrier
      · exact bzF.mpr ⟨hxc, (lU x hxc).symm.trans he⟩
      · rcases abY x ⟨hx, hxc⟩ with hn | hp
        · exact False.elim (ne_of_lt ht0.1 (hn.symm.trans he))
        · exact False.elim (ne_of_gt ht0.2 (hp.symm.trans he))
    · intro hs
      exact (lU x (bzF.mp hs).1).trans (bzF.mp hs).2
  have oQJ (r : ℝ) (hr : r ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹) :
      N.cO (q₀, r) ∈ N.carrier ∩ N'.carrier := by
    have hr0 : r ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨by linarith [hr.1], hr.2⟩
    have hm : N.cO (q₀, r) ∈ N.carrier :=
      N.acj ⟨mem_univ _, hr0⟩
    refine ⟨hm, aiw ⟨hm, ?_⟩⟩
    simpa only [N.aon (q₀, r) hr0, mem_Ioo] using hr
  have fgP : N'.carrier ⊆ connectedComponent N.center := by
    have hp := oQJ (3 * N.epsilon⁻¹ / 4) ⟨by linarith, by linarith⟩
    intro x hx
    have hc := N'.aNT.subset_connectedComponent hp.2 hx
    rwa [← connectedComponent_eq (N.a86 hp.1)] at hc
  have hah : (t - N.epsilon⁻¹) / 2 ∈ Ioo (-N.epsilon⁻¹) t := by
    constructor <;> linarith [ht0.1]
  have hbh : (t + N.epsilon⁻¹) / 2 ∈ Ioo t N.epsilon⁻¹ := by
    constructor <;> linarith [ht.2]
  have gxU : (t - N.epsilon⁻¹) / 2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨hah.1, hah.2.trans ht.2⟩
  have c9M : (t + N.epsilon⁻¹) / 2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨ht0.1.trans hbh.1, hbh.2⟩
  have ha : a ∈ N.region (-N.epsilon⁻¹) t := by
    refine ⟨N.acj ⟨mem_univ _, gxU⟩, ?_⟩
    simpa only [a, N.aon (q₀, (t - N.epsilon⁻¹) / 2) gxU,
      mem_Ioo] using hah
  have hb : b ∈ N.region t N.epsilon⁻¹ := by
    refine ⟨N.acj ⟨mem_univ _, c9M⟩, ?_⟩
    simpa only [b, N.aon (q₀, (t + N.epsilon⁻¹) / 2) c9M,
      mem_Ioo] using hbh
  obtain ⟨a₁, b₁, _, _, hneg, hpos, _, _, _, hcover⟩ :=
    N.jBY hsep ht0
  have hAe : connectedComponentIn Sᶜ a₁ = A := connectedComponentIn_eq (hneg ha)
  have hBe : connectedComponentIn Sᶜ b₁ = B := connectedComponentIn_eq (hpos hb)
  change N.region (-N.epsilon⁻¹) t ⊆ connectedComponentIn Sᶜ a₁ at hneg
  change N.region t N.epsilon⁻¹ ⊆ connectedComponentIn Sᶜ b₁ at hpos
  change connectedComponentIn Sᶜ a₁ ∪ S ∪ connectedComponentIn Sᶜ b₁ =
    connectedComponent N.center at hcover
  rw [hAe] at hneg
  rw [hBe] at hpos
  rw [hAe, hBe] at hcover
  have hAK : A ⊆ connectedComponent N.center := by
    intro x hx
    rw [← hcover]
    exact Or.inl (Or.inl hx)
  have hBK : B ⊆ connectedComponent N.center := by
    intro x hx
    rw [← hcover]
    exact Or.inr hx
  have es3 : ∀ x ∈ A, H x ≠ t := by
    intro x hx he
    exact connectedComponentIn_subset Sᶜ a hx ((oW (hAK hx)).mp he)
  have lm2 : ∀ x ∈ B, H x ≠ t := by
    intro x hx he
    exact connectedComponentIn_subset Sᶜ b hx ((oW (hBK hx)).mp he)
  have ieB : ∀ x ∈ A, H x < t := by
    intro x hx
    apply isPreconnected_connectedComponentIn.gt_of_ne hH.continuousOn es3 _ hx
    refine ⟨a, hneg ha, ?_⟩
    rw [lU a ha.1]
    exact ha.2.2
  have gxV : ∀ x ∈ B, t < H x := by
    intro x hx
    apply isPreconnected_connectedComponentIn.lt_of_ne hH.continuousOn lm2 _ hx
    refine ⟨b, hpos hb, ?_⟩
    rw [lU b hb.1]
    exact hb.2.1
  have bso {x : M} (hx : x ∈ connectedComponent N.center) : x ∈ A ↔ H x < t := by
    refine ⟨ieB x, ?_⟩
    intro hs
    have hxK := hx
    rw [← hcover] at hx
    rcases hx with (hxa | hxs) | hxb
    · exact hxa
    · exact False.elim (hs.ne ((oW hxK).mpr hxs))
    · exact False.elim (lt_asymm hs (gxV x hxb))
  have a5y {x : M} (hx : x ∈ connectedComponent N.center) : x ∈ B ↔ t < H x := by
    refine ⟨gxV x, ?_⟩
    intro hs
    have hxK := hx
    rw [← hcover] at hx
    rcases hx with (hxa | hxs) | hxb
    · exact False.elim (lt_asymm hs (ieB x hxa))
    · exact False.elim (hs.ne ((oW hxK).mpr hxs).symm)
    · exact hxb
  have cAF {z : e8} (hz : z ∈ N'.acG) : z ∈ j.source :=
    ieA.symm ▸ hz
  have b5h {z : e8} (hz : z ∈ N'.acG) : j z ∈ N'.carrier :=
    d76 ▸ j.map_source (cAF hz)
  have dnE {x : M} (hx : x ∈ N'.carrier) : j.symm x ∈ N'.acG :=
    ieA ▸ j.map_target (d76.symm ▸ hx)
  have aDS : ∀ q, f q ∈ Ioo (-N'.epsilon⁻¹) (N'.epsilon⁻¹ / 2) := by
    intro q
    have oQK : (q, f q) ∈ N'.acG := ⟨mem_univ _, avs q⟩
    have hqs : j (q, f q) ∈ S := by
      change j (q, f q) ∈ range (fun p => N.cO (p, t))
      rw [r7]
      exact mem_range_self q
    have hq := (adq ⟨(bzF.mp hqs).1, b5h oQK⟩).2.2.2
    rw [oQH _ oQK] at hq
    exact ⟨(avs q).1, hq⟩
  let ctL : Set e8 := {z | -N'.epsilon⁻¹ < z.2 ∧ z.2 < f z.1}
  let ca1 : Set e8 := {z | f z.1 < z.2 ∧ z.2 < N'.epsilon⁻¹}
  let a23 := j '' ctL
  let a5E := j '' ca1
  have bS7 : ctL ⊆ N'.acG := by
    intro z hz
    exact ⟨mem_univ _, hz.1, hz.2.trans (avs z.1).2⟩
  have bW1 : ca1 ⊆ N'.acG := by
    intro z hz
    exact ⟨mem_univ _, (avs z.1).1.trans hz.1, hz.2⟩
  have aec : IsConnected a23 :=
    (bW2 continuous_const hf (fun q => (avs q).1)).image
      j (j.continuousOn.mono (fun _ hz => cAF (bS7 hz)))
  have aeB : IsConnected a5E :=
    (bW2 hf continuous_const (fun q => (avs q).2)).image
      j (j.continuousOn.mono (fun _ hz => cAF (bW1 hz)))
  have ePn : a23 ⊆ N'.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact b5h (bS7 hz)
  have d75 : a5E ⊆ N'.carrier := by
    rintro x ⟨z, hz, rfl⟩
    exact b5h (bW1 hz)
  have bL3 {x : M} (hx : x ∈ N'.carrier) :
      x ∈ a23 ↔ (j.symm x).2 < f (j.symm x).1 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [j.left_inv (cAF (bS7 hz))] using hz.2
    · intro hs
      exact ⟨j.symm x, ⟨(dnE hx).2.1, hs⟩, j.right_inv (d76.symm ▸ hx)⟩
  have bL4 {x : M} (hx : x ∈ N'.carrier) :
      x ∈ a5E ↔ f (j.symm x).1 < (j.symm x).2 := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [j.left_inv (cAF (bW1 hz))] using hz.1
    · intro hs
      exact ⟨j.symm x, ⟨hs, (dnE hx).2.2⟩, j.right_inv (d76.symm ▸ hx)⟩
  have ayt {x : M} (hx : x ∈ N'.carrier) :
      H x = t ↔ (j.symm x).2 = f (j.symm x).1 := by
    rw [oW (fgP hx), show S = range (fun q => j (q, f q)) from r7]
    constructor
    · rintro ⟨q, rfl⟩
      rw [j.left_inv (cAF ⟨mem_univ _, avs q⟩)]
    · intro hs
      refine ⟨(j.symm x).1, ?_⟩
      change j ((j.symm x).1, f (j.symm x).1) = x
      rw [← hs]
      exact j.right_inv (d76.symm ▸ hx)
  have iex : ∀ x ∈ a23, H x ≠ t := by
    intro x hx heq
    exact (ne_of_lt ((bL3 (ePn hx)).mp hx))
      ((ayt (ePn hx)).mp heq)
  have iey : ∀ x ∈ a5E, H x ≠ t := by
    intro x hx heq
    exact (ne_of_gt ((bL4 (d75 hx)).mp hx))
      ((ayt (d75 hx)).mp heq)
  let q₁ := (N'.dD N'.center).1
  let dRr := j (q₁, 3 * N'.epsilon⁻¹ / 4)
  have oQL : (q₁, 3 * N'.epsilon⁻¹ / 4) ∈ N'.acG := by
    refine ⟨mem_univ _, ?_, ?_⟩ <;> linarith
  have oQM : dRr ∈ N'.carrier := b5h oQL
  have vbE : dRr ∉ N.carrier := by
    intro hy
    have h := (adq ⟨hy, oQM⟩).2.2.2
    rw [oQH _ oQL] at h
    dsimp only at h
    linarith
  have vbF : dRr ∈ a5E := by
    refine ⟨(q₁, 3 * N'.epsilon⁻¹ / 4), ⟨?_, ?_⟩, rfl⟩
    · have h := (aDS q₁).2
      dsimp only
      linarith
    · dsimp only
      linarith
  have fgN : ∀ x ∈ a5E, t < H x := by
    intro x hx
    apply aeB.isPreconnected.lt_of_ne hH.continuousOn iey _ hx
    exact ⟨dRr, vbF, by rw [jBX dRr ⟨oQM, vbE⟩]; exact ht.2⟩
  let r := (N.epsilon⁻¹ / 2 + t) / 2
  have hr : r ∈ Ioo (N.epsilon⁻¹ / 2) t := by
    dsimp only [r]
    constructor <;> linarith [ht.1]
  have ck8 : r ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨by linarith [hr.1], hr.2.trans ht.2⟩
  have jBZ := oQJ r ⟨hr.1, hr.2.trans ht.2⟩
  have lm3 : H (N.cO (q₀, r)) < t := by
    rw [lU _ jBZ.1, N.aon _ ck8]
    exact hr.2
  have vbG : N.cO (q₀, r) ∈ a23 := by
    apply (bL3 jBZ.2).mpr
    rcases lt_trichotomy (j.symm (N.cO (q₀, r))).2
        (f (j.symm (N.cO (q₀, r))).1) with hlo | heq | hhi
    · exact hlo
    · exact False.elim (lm3.ne ((ayt jBZ.2).mpr heq))
    · exact False.elim (lt_asymm lm3 (fgN _ ((bL4 jBZ.2).mpr hhi)))
  have iez : ∀ x ∈ a23, H x < t := by
    intro x hx
    exact aec.isPreconnected.gt_of_ne hH.continuousOn iex
      ⟨N.cO (q₀, r), vbG, lm3⟩ hx
  refine ⟨aDS, ?_⟩
  change ∀ x ∈ N'.carrier,
    (x ∈ A ↔ (j.symm x).2 < f (j.symm x).1) ∧
    (x ∈ B ↔ f (j.symm x).1 < (j.symm x).2)
  intro x hx
  have nW (hs : (j.symm x).2 < f (j.symm x).1) : H x < t :=
    iez x ((bL3 hx).mpr hs)
  have tW (hs : f (j.symm x).1 < (j.symm x).2) : t < H x :=
    fgN x ((bL4 hx).mpr hs)
  rw [bso (fgP hx), a5y (fgP hx)]
  constructor
  · refine ⟨?_, nW⟩
    intro hs
    rcases lt_trichotomy (j.symm x).2 (f (j.symm x).1) with hlo | heq | hhi
    · exact hlo
    · exact False.elim (hs.ne ((ayt hx).mpr heq))
    · exact False.elim (lt_asymm hs (tW hhi))
  · refine ⟨?_, tW⟩
    intro hs
    rcases lt_trichotomy (j.symm x).2 (f (j.symm x).1) with hlo | heq | hhi
    · exact False.elim (lt_asymm hs (nW hlo))
    · exact False.elim (hs.ne ((ayt hx).mpr heq).symm)
    · exact hhi
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
noncomputable def jBK (epsilon : ℝ) :
    Homeomorph (axX epsilon) (axX epsilon) where
  toFun := fun z => (z.1, ⟨-z.2.1, by
    constructor <;> linarith [z.2.2.1, z.2.2.2]⟩)
  invFun := fun z => (z.1, ⟨-z.2.1, by
    constructor <;> linarith [z.2.2.1, z.2.2.2]⟩)
  left_inv := by intro z; ext <;> simp
  right_inv := by intro z; ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
noncomputable def d9.reverse
    {g : RiemannianMetric 3 M} (N : d9 g) : d9 g where
  epsilon := N.epsilon
  epsilon_pos := N.epsilon_pos
  aiJ := N.aiJ
  scale := N.scale
  iO := N.iO
  center := N.center
  connection := N.connection
  aiy := N.aiy
  aye := N.aye
  carrier := N.carrier
  rO := N.rO
  coordinate := (jBK N.epsilon).trans N.coordinate
  cO := fun z => N.cO (z.1, -z.2)
  cO_eq := fun z => N.cO_eq (jBK N.epsilon z)
  acz := by
    apply N.acz.comp dBF.contMDiff.contMDiffOn
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    change -N.epsilon⁻¹ < -z.2 ∧ -z.2 < N.epsilon⁻¹
    constructor <;> linarith [hz.2.1, hz.2.2]
  dD := fun x => ((N.dD x).1, -(N.dD x).2)
  aa3 := by
    intro x hx
    have hm := (N.aa3 x hx).2
    exact ⟨mem_univ _, by linarith [hm.2], by linarith [hm.1]⟩
  dD_left := by
    intro z
    change dBF
      (N.dD (N.coordinate (jBK N.epsilon z))) =
        (z.1, (z.2 : ℝ))
    rw [N.dD_left]
    change (z.1, - -(z.2 : ℝ)) = (z.1, (z.2 : ℝ))
    simp
  dD_right := by
    intro x hx
    simpa [jBK] using N.dD_right x hx
  afX :=
    dBF.contMDiff.comp_contMDiffOn N.afX
  lK := N.lK
  amF := by
    rw [N.amF]
    apply Set.image_congr
    intro z hz
    have hz0 : z.2 = 0 := hz.2
    congr 1
    ext <;> simp [hz0]
  aay := N.aay
  abQ := N.abQ
  aj0 := N.aj0.iek N.acz
theorem d9.bFP
    {g : RiemannianMetric 3 M} (N : d9 g) (a b : ℝ) :
    N.reverse.region a b = N.region (-b) (-a) := by
  ext x
  change (x ∈ N.carrier ∧ a < -(N.dD x).2 ∧
      -(N.dD x).2 < b) ↔
    (x ∈ N.carrier ∧ -b < (N.dD x).2 ∧
      (N.dD x).2 < -a)
  constructor <;> rintro ⟨hx, ha, hb⟩ <;> exact ⟨hx, by linarith, by linarith⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vfS
    (F : uO.{u}) (P : kD.{u})
    (t : ℝ) (htF : t ∈ F.interval)
    (γ : ℝ → (F.slice t).carrier) (hγ : Qo 𝓘(ℝ) (𝓡 3) 1 γ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ Γ : ∀ s : ↥(F.interval ∩ Ioo (t - δ) (t + δ)), ℝ → (F.slice s.val).carrier,
        (∀ s, Qf 𝓘(ℝ) (𝓡 3) 1 (Γ s) (Icc 0 1)) ∧
        (∀ ht : t ∈ F.interval ∩ Ioo (t - δ) (t + δ),
          ∀ v ∈ Icc (0 : ℝ) 1, Γ ⟨t, ht⟩ v = γ v) ∧
        Qm (fun z : ↥(F.interval ∩ Ioo (t - δ) (t + δ)) × unitInterval =>
          F.scalar ⟨z.1.val, Γ z.1 z.2.val⟩) ∧
        Qm (fun s : ↥(F.interval ∩ Ioo (t - δ) (t + δ)) =>
          (F.metric s.val).pathELength (Γ s) 0 1) := by
  obtain ⟨B, hB, δ, hδ, bcr⟩ := F.vfT t
    (γ '' Icc 0 1) (isCompact_Icc.image hγ.continuous)
  let b : B → F.alS := fun i => i.val.val
  have ht (i : B) : t ∈ (F.box (b i)).interval := i.val.property
  let J := F.interval ∩ Ioo (t - δ) (t + δ)
  have hJF : J ⊆ F.interval := inter_subset_left
  have hJ (s : ℝ) (hs : s ∈ J) (i : B) : s ∈ (F.box (b i)).interval := by
    apply bcr s hs.1 _ i.val i.property
    exact abs_lt.mpr ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  let U := range (dnJ F b t ht)
  have himage : MapsTo γ (Icc 0 1) U := by
    intro v hv
    obtain ⟨i, hi, y, hy⟩ := mem_iUnion₂.mp (hB (mem_image_of_mem γ hv))
    exact ⟨⟨⟨i, hi⟩, y⟩, hy⟩
  let Γ : ∀ s : J, ℝ → (F.slice s.val).carrier := fun s =>
    cgr F b t s.val ht (hJ _ s.property) (hJF s.property) ∘ γ
  refine ⟨δ, hδ, Γ, ?_, ?_, ?_, ?_⟩
  · intro s
    exact ((vfU F b t s.val ht (hJ _ s.property)
      (hJF s.property)).of_le (by norm_num)).comp hγ.contMDiffOn himage
  · intro htJ v hv
    obtain ⟨⟨i, y⟩, hy⟩ := himage hv
    change cgr F b t t ht (hJ t htJ) (hJF htJ) (γ v) = γ v
    rw [← hy]
    exact gyn F b t t ht (hJ t htJ) (hJF htJ) i y
  · have cRD : ∃ V : Set ℝ, IsOpen V ∧ J = F.interval ∩ V :=
      ⟨Ioo (t - δ) (t + δ), isOpen_Ioo, rfl⟩
    have hsp := (vfV F b t ht J hJF hJ htF cRD).continuous
    have abf : Qm (fun z : J × unitInterval =>
        (z.1, (⟨γ z.2.val, himage z.2.property⟩ : U))) :=
      continuous_fst.prodMk
        ((hγ.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    exact (F.vfR P).comp (hsp.comp abf)
  · exact vfW F b t ht J hJF hJ γ hγ himage
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.nF
theorem idy (n : ℕ) :
    aO1 n =
      (Measure.addHaarScalarFactor
        (volume : Measure (Qa ℝ (Fin n)))
        (Measure.hausdorffMeasure (n : ℝ)) : ℝ≥0∞) := by
  let H : Measure (Qa ℝ (Fin n)) := Measure.hausdorffMeasure (n : ℝ)
  let : Measure.IsAddHaarMeasure H := _root_.PoincareMT.ahq.Measure.d7Z n
  let c : NNReal := Measure.addHaarScalarFactor volume H
  have ePK : (volume : Measure (Qa ℝ (Fin n))) = c • H :=
    Measure.isAddLeftInvariant_eq_smul volume H
  have hball := congrArg
    (fun μ : Measure (Qa ℝ (Fin n)) => μ (Metric.ball 0 1)) ePK
  unfold aO1
  rw [hball]
  exact ENNReal.mul_div_cancel_right (_root_.PoincareMT.ahq.Measure.fNM n).ne'
    (_root_.PoincareMT.ahq.Measure.eO1 n).ne
section General
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qb M] [Qh M] [Qq M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem gyw (g : RiemannianMetric n M) :
    g.e6 = m7 g := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qv (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change Measure.euclideanHausdorffMeasure n =
    aO1 n • (Measure.hausdorffMeasure (n : ℝ) : Measure M)
  rw [Measure.euclideanHausdorffMeasure_def,
    idy, Measure.coe_nnreal_smul]
variable [Qb N] [Qh N] [Qq N] [T3Space N]
  [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
theorem oS3 (g : RiemannianMetric n M)
    (h : RiemannianMetric n N) (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞)
    (Q : ℝ) (hQ : 0 < Q) (hf : ame g h f Q) (S : Set M) :
    h.e6 (f '' S) =
      ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) * g.e6 S := by
  rw [gyw, gyw]
  exact M13.homothety_volume_image g h f Q hQ hf S
theorem vhy (g : RiemannianMetric n M)
    (Q : ℝ) (hQ : 0 < Q) (S : Set M) :
    RiemannianMetric.e6 (M13.ado g Q hQ) S =
      ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) * g.e6 S := by
  have h := oS3 g (M13.ado g Q hQ)
    (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (M13.aNS g Q hQ) S
  simpa only [Diffeomorph.coe_refl, Set.image_id] using h
end General
section vhz
variable {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qq M] [SecondCountableTopology M]
theorem llL (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) {S : Set U} (hS : MeasurableSet S) :
    (ag0 g U).e6 S =
      g.e6 ((Subtype.val : U → M) '' S) := by
  rw [gyw, gyw]
  exact oTh g U hS
theorem llT (g : RiemannianMetric 3 M)
    (U : TopologicalSpace.Opens M) :
    (ag0 g U).e6 Set.univ = g.e6 (U : Set M) := by
  have himage : (Subtype.val : U → M) '' (Set.univ : Set U) = (U : Set M) := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  calc
    _ = g.e6 ((Subtype.val : U → M) '' (Set.univ : Set U)) :=
      llL g U MeasurableSet.univ
    _ = g.e6 (U : Set M) := congrArg g.e6 himage
end vhz
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.nF
open PoincareMT.aaI PoincareMT.Proofs.nF.aUz iG
private abbrev CE := Qa ℝ (Fin 3)
private abbrev cAO := aaT 3
local instance : Qs cAO := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qy ℝ cAO := ContinuousLinearMap.toNormedSpace
private abbrev cAP := CE →L[ℝ] cAO
local instance : Qs cAP := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qy ℝ cAP := ContinuousLinearMap.toNormedSpace
private abbrev dnL := CE →L[ℝ] cAP
local instance : Qs dnL := ContinuousLinearMap.toNormedAddCommGroup
local instance : Qy ℝ dnL := ContinuousLinearMap.toNormedSpace
def ift : aaT 3 :=
  (innerSL ℝ).bilinearComp etm etm
def etn (u : ℝ) (x : CE) : aaT 3 :=
  (1 - u) • cgs x + u • ift
theorem oSC (u : ℝ) (x v w : CE) :
    etn u x v w =
      2 * (1 - u) * bkL (avt x).1 *
        inner ℝ (avt v).1 (avt w).1 +
      (avt v).2 * (avt w).2 := by
  have mJ : ift v w =
      (avt v).2 * (avt w).2 := by
    simp [ift, etm,
      ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, mul_comm]
  simp only [etn, add_apply, smul_apply, smul_eq_mul,
    ifu, mJ]
  ring
theorem vf6
    (u : ℝ) (q : aZ) (s : ℝ) (x : CE) (a b : Fin 3) :
    etn u x
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      ab6 u (chartAt (Qa ℝ (Fin 2)) q)
        (awU s x) a b := by
  rw [oSC,
    c03, c03,
    fOv]
  fin_cases a <;> fin_cases b <;>
    simp [oK, awU, Matrix.diagonal,
      EuclideanSpace.inner_single_left, mul_comm]
theorem oSD (u : ℝ) :
    Qr ℝ ∞ (etn u) :=
  (fOA.const_smul (1 - u)).add contDiff_const
theorem vf7
    {u : ℝ} (hu : u < 1) : (etn u 0).IsInvertible := by
  apply PoincareMT.Proofs.M03.d7Y
  intro v hv
  rw [oSC]
  simp only [map_zero, Prod.fst_zero, bkL, norm_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add]
  rw [real_inner_self_eq_norm_sq]
  have hne : avt v ≠ 0 := by
    intro hzero
    apply hv
    apply avt.injective
    simpa only [map_zero] using hzero
  have hpair : (avt v).1 ≠ 0 ∨
      (avt v).2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  have htime : 0 < 1 - u := sub_pos.mpr hu
  rcases hpair with hs | ha
  · have hp := sq_pos_of_pos (norm_pos_iff.mpr hs)
    nlinarith [mul_pos htime hp, sq_nonneg (avt v).2]
  · have hp := sq_pos_of_ne_zero ha
    nlinarith [mul_nonneg htime.le (sq_nonneg ‖(avt v).1‖)]
def ePH (u : ℝ) : afh 3 :=
  aax (etn u) 0
theorem vf8 (u : ℝ) :
    ePH u =
      ((1 - u) • cgs 0 + u • ift,
        (1 - u) • fderiv ℝ cgs 0,
        (1 - u) • fderiv ℝ (fderiv ℝ cgs) 0) := by
  have fO (x : CE) : fderiv ℝ (etn u) x =
      (1 - u) • fderiv ℝ cgs x := by
    have hd := (fOA.differentiable
      (by simp) x).hasFDerivAt
    exact ((hd.const_smul (1 - u)).add_const (u • ift)).fderiv
  have kJ : fderiv ℝ (fderiv ℝ (etn u)) 0 =
      (1 - u) • fderiv ℝ (fderiv ℝ cgs) 0 := by
    rw [funext fO]
    exact (((fOA.contDiffAt.fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.const_smul (1 - u)).fderiv
  exact Prod.ext rfl (Prod.ext (fO 0) kJ)
theorem vf9 : Qm ePH := by
  change Continuous (fun u : ℝ => ePH u)
  simp_rw [vf8]
  fun_prop
theorem vga :
    ∃ eta : ℝ, 0 < eta ∧ ∃ K : ℝ, 0 < K ∧
      ∀ u ∈ Icc (-(1 / 2 : ℝ)) 0, ∀ J : afh 3,
        dist J (ePH u) < eta → ca7 J ≤ K := by
  let S := ePH '' Icc (-(1 / 2 : ℝ)) 0
  have hS : Qj S := isCompact_Icc.image vf9
  have hI : ∀ J ∈ S, J.1.IsInvertible := by
    rintro J ⟨u, hu, rfl⟩
    exact vf7
      (lt_of_le_of_lt hu.2 (by norm_num))
  obtain ⟨eta, jh, lZ⟩ := oSE hS hI
    (by norm_num : (0 : ℝ) < 1)
  have afe : Qg ca7 S := fun J hJ =>
    (oSF (hI J hJ)).continuousWithinAt
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn afe
  refine ⟨eta, jh, max C 0 + 1, by positivity, ?_⟩
  intro u hu J hJ
  have oq : ePH u ∈ S := mem_image_of_mem _ hu
  have hdiff := (abs_lt.mp (lZ _ oq J hJ)).2
  have hbound : ca7 (ePH u) ≤ C := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC _ oq)
  linarith [le_max_left C 0]
end PoincareMT.nF
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
open iG
private abbrev E := Qa ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vgS (N : d9 g)
    (jg : N.scale = 1) (q : aZ) (s : ℝ) {x : E}
    (hx : x ∈ bTg N q s) (hxnorm : ‖x‖ ≤ 1) :
    (1 / 48 : ℝ) ≤ g.zR (aqY N q s) x ∧
      g.zR (aqY N q s) x ≤ 384 := by
  classical
  have hi := (fhc N q s hx).bijective.1
  have oM := oS0 N jg q s hx hxnorm
  obtain ⟨A, hA, hdet⟩ := g.dlk hi
  have hinv (v : E) : ‖A.symm v‖ ≤ 2 * ‖v‖ := by
    have h := (oM (A.symm v)).1
    rw [← hA, A.apply_symm_apply] at h
    linarith
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hentry (i j : Fin 3) :
      |LinearMap.toMatrix b.toBasis b.toBasis
        A.symm.toContinuousLinearMap.toLinearMap i j| ≤ (2 : ℝ) := by
    rw [LinearMap.toMatrix_apply]
    change |(A.symm (b j)) i| ≤ 2
    calc
      |(A.symm (b j)) i| ≤ ‖A.symm (b j)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A.symm (b j)) i
      _ ≤ 2 * ‖b j‖ := hinv _
      _ = 2 := by simp [b, EuclideanSpace.basisFun_apply]
  have loL : |A.symm.toContinuousLinearMap.det| ≤ (48 : ℝ) := by
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hentry
    rw [LinearMap.det_toMatrix] at h
    norm_num only [Fintype.card_fin, Nat.factorial, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one, pow_succ, pow_zero] at h
    exact h
  have ad7 : g.zR (aqY N q s) x *
      |A.symm.toContinuousLinearMap.det| = 1 := by
    have h := congrArg (fun t : ℝ => |t|) A.toLinearEquiv.det_mul_det_symm
    change |A.toContinuousLinearMap.det * A.symm.toContinuousLinearMap.det| = |1| at h
    simpa only [abs_mul, abs_one, hdet] using h
  have hnonneg : 0 ≤ g.zR (aqY N q s) x := by
    rw [← hdet]
    exact abs_nonneg _
  constructor
  · have h := mul_le_mul_of_nonneg_left loL hnonneg
    rw [ad7] at h
    linarith
  · have h := g.kUr hi
      (fun v => (oM v).2)
    norm_num at h ⊢
    exact h
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qq M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem jEr (N : nJ g) {q : ℝ}
    (hq : -N.epsilon⁻¹ < q) (hq' : q < N.epsilon⁻¹) :
    frontier (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q) =
      N.j9.cO '' (univ ×ˢ ({q} : Set ℝ)) := by
  let W : Set M := N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q
  obtain ⟨amu, _, dma⟩ := N.gyl hq hq'
  have hqN : q ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    rw [N.afa]
    exact ⟨hq, hq'⟩
  ext x
  constructor
  · intro hx
    have an3 : x ∈ closure W := frontier_subset_closure hx
    have hxnot : x ∉ W := (amu.frontier_eq ▸ hx).2
    have arW : x ∈ N.j9.carrier := by
      by_contra arW
      apply hxnot
      apply Or.inl
      rw [N.al8]
      exact ⟨dma an3, arW⟩
    have nW : -N.epsilon⁻¹ < (N.j9.dD x).2 := by
      simpa only [N.afa] using
        (N.j9.aa3 x arW).2.1
    have tW : (N.j9.dD x).2 < N.epsilon⁻¹ := by
      simpa only [N.afa] using
        (N.j9.aa3 x arW).2.2
    have heq : (N.j9.dD x).2 = q := by
      rcases lt_trichotomy (N.j9.dD x).2 q with hlt | heq | hgt
      · exact False.elim (hxnot (Or.inr ⟨arW, nW, hlt⟩))
      · exact heq
      · obtain ⟨y, enp, hyW⟩ := mem_closure_iff.mp an3
          (N.j9.region q N.epsilon⁻¹)
          (N.j9.aKS q N.epsilon⁻¹) ⟨arW, hgt, tW⟩
        rcases hyW with aMC | et2
        · rw [N.al8] at aMC
          exact False.elim (aMC.2 enp.1)
        · exact False.elim ((not_lt_of_ge et2.2.2.le) enp.2.1)
    exact ⟨N.j9.dD x, ⟨mem_univ _, heq⟩,
      N.j9.aif arW⟩
  · rintro ⟨z, hz, rfl⟩
    have hzq : z.2 = q := hz.2
    have hzN : z.2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ :=
      hzq.symm ▸ hqN
    have bxJ : z ∈ closure (univ ×ˢ Ioo (-N.epsilon⁻¹) q) := by
      rw [closure_prod_eq, closure_univ, closure_Ioo hq.ne]
      exact ⟨mem_univ _, by rw [hzq]; exact ⟨hq.le, le_rfl⟩⟩
    have hcont : ContinuousAt N.j9.cO z :=
      N.j9.acz.continuousOn.continuousAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hzN⟩)
    have himage : N.j9.cO ''
        (univ ×ˢ Ioo (-N.epsilon⁻¹) q) ⊆ W := by
      rintro y ⟨w, hw, rfl⟩
      have hwN : w.2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
        rw [N.afa]
        exact ⟨hw.2.1, hw.2.2.trans hq'⟩
      refine Or.inr ⟨N.j9.btu w hwN, ?_⟩
      rw [N.j9.b1l w hwN]
      exact hw.2
    have an3 : N.j9.cO z ∈ closure W :=
      closure_mono himage (hcont.continuousWithinAt.mem_closure_image bxJ)
    have hxnot : N.j9.cO z ∉ W := by
      rintro (aj8 | cX5)
      · rw [N.al8] at aj8
        exact aj8.2 (N.j9.btu z hzN)
      · have hlt := cX5.2.2
        rw [N.j9.b1l z hzN, hzq] at hlt
        exact (lt_irrefl q) hlt
    exact amu.frontier_eq.symm ▸ And.intro an3 hxnot
theorem oV3 (N : nJ g) {q : ℝ}
    (hq : -N.epsilon⁻¹ < q) (hq' : q < N.epsilon⁻¹)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qg γ (Icc a b)) (ha : γ a ∈ N.vQ)
    (hb : γ b ∉ N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q) :
    ∃ t ∈ Icc a b,
      γ t ∈ N.j9.cO '' (univ ×ˢ ({q} : Set ℝ)) := by
  let W : Set M := N.vQ ∪ N.j9.region (-N.epsilon⁻¹) q
  have hW : IsOpen W := N.ifg hq hq'
  have hconn : IsPreconnected (γ '' Icc a b) :=
    isPreconnected_Icc.image γ hγ
  by_contra mD
  push Not at mD
  have hsubset : γ '' Icc a b ⊆ W := by
    apply hconn.subset_of_closure_inter_subset hW
      ⟨γ a, ⟨a, left_mem_Icc.mpr hab, rfl⟩, Or.inl ha⟩
    rintro x ⟨an3, t, ht, rfl⟩
    by_contra hxnot
    have cW : γ t ∈ frontier W := hW.frontier_eq.symm ▸ And.intro an3 hxnot
    have aaW : γ t ∈ N.j9.cO ''
        (univ ×ˢ ({q} : Set ℝ)) := N.jEr hq hq' ▸ cW
    exact mD t ht aaW
  exact hb (hsubset ⟨b, right_mem_Icc.mpr hab, rfl⟩)
end PoincareMT.nJ
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT
open nF
variable {M : Type u} [Qb M] [T2Space M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qq M]
  {g : RiemannianMetric 3 M}
private theorem oTz {l : ℝ≥0∞} (hl : l ≠ ⊤) :
    l < ENNReal.ofReal (l.toReal + 1) := by
  apply (ENNReal.toReal_lt_toReal hl ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  linarith
namespace cgx
omit [T2Space M] in
theorem ifJ (C : cgx g) : IsOpen C.carrier := by
  rw [C.aCZ_union]
  exact (C.as9.rO.union C.iG.rO).union C.azi.rO
omit [T2Space M] in
theorem lpg (C : cgx g)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγC : MapsTo γ (Icc a b) C.carrier)
    (hfinite : g.pathELength γ a b ≠ ⊤) :
    ∃ paths : ℕ → ℝ → M,
      (∀ k, paths k 0 = γ a ∧ paths k 1 = γ b ∧
        Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 (paths k) (Icc (0 : ℝ) 1) ∧
        MapsTo (paths k) (Icc (0 : ℝ) 1) C.carrier ∧
        g.pathELength (paths k) 0 1 <
          ENNReal.ofReal ((g.pathELength γ a b).toReal + 1)) ∧
      Tendsto (fun k => g.pathELength (paths k) 0 1) atTop
        (𝓝 (adk g C.carrier (γ a) (γ b))) := by
  exact lph g hab hγ hγC
    (oTz hfinite)
theorem lpi (C : cgx g)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγC : MapsTo γ (Icc a b) C.carrier)
    (hfinite : g.pathELength γ a b ≠ ⊤) :
    ∃ σ : ℝ → M, σ 0 = γ a ∧ σ 1 = γ b ∧
      Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 σ (Icc (0 : ℝ) 1) ∧
      MapsTo σ (Icc (0 : ℝ) 1) C.carrier ∧
      g.pathELength σ 0 1 = adk g C.carrier (γ a) (γ b) ∧
      g.pathELength σ 0 1 ≠ ⊤ ∧
      g.pathELength σ 0 1 ≤ g.pathELength γ a b := by
  obtain ⟨paths, arf, uj⟩ :=
    C.lpg hab hγ hγC hfinite
  obtain ⟨σ, h0, h1, hσ, hσC, ifK, lpk⟩ :=
    lpl g
      ⟨C.carrier, C.ifJ⟩ C.compact (subset_refl C.carrier)
      (fun k => (arf k).2.2.1) (fun k => (arf k).1)
      (fun k => (arf k).2.1) (fun k => (arf k).2.2.2.1)
      (fun k => (arf k).2.2.2.2) uj
  refine ⟨σ, h0, h1, hσ, hσC, ifK, lpk, ?_⟩
  rw [ifK]
  exact bIS g hab hγ hγC
end cgx
namespace bW5
omit [T2Space M] [T3Space M] [Qh M] [Qq M] in
theorem ifJ {X : Set M} (C : bW5 g X) :
    IsOpen C.carrier := by
  rw [C.lpm]
  exact isOpen_iUnion (fun N => N.val.rO)
omit [T2Space M] [T3Space M] [Qh M] [Qq M] in
theorem lpg {X : Set M}
    (C : bW5 g X)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγC : MapsTo γ (Icc a b) C.carrier)
    (hfinite : g.pathELength γ a b ≠ ⊤) :
    ∃ paths : ℕ → ℝ → M,
      (∀ k, paths k 0 = γ a ∧ paths k 1 = γ b ∧
        Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 (paths k) (Icc (0 : ℝ) 1) ∧
        MapsTo (paths k) (Icc (0 : ℝ) 1) C.carrier ∧
        g.pathELength (paths k) 0 1 <
          ENNReal.ofReal ((g.pathELength γ a b).toReal + 1)) ∧
      Tendsto (fun k => g.pathELength (paths k) 0 1) atTop
        (𝓝 (adk g C.carrier (γ a) (γ b))) := by
  exact lph g hab hγ hγC
    (oTz hfinite)
omit [T3Space M] [Qh M] [Qq M] in
theorem lpi {X : Set M}
    (C : bW5 g X)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγC : MapsTo γ (Icc a b) C.carrier)
    (hfinite : g.pathELength γ a b ≠ ⊤) :
    ∃ σ : ℝ → M, σ 0 = γ a ∧ σ 1 = γ b ∧
      Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 σ (Icc (0 : ℝ) 1) ∧
      MapsTo σ (Icc (0 : ℝ) 1) C.carrier ∧
      g.pathELength σ 0 1 = adk g C.carrier (γ a) (γ b) ∧
      g.pathELength σ 0 1 ≠ ⊤ ∧
      g.pathELength σ 0 1 ≤ g.pathELength γ a b := by
  obtain ⟨paths, arf, uj⟩ :=
    C.lpg hab hγ hγC hfinite
  obtain ⟨σ, h0, h1, hσ, hσC, ifK, lpk⟩ :=
    lpl g
      ⟨C.carrier, C.ifJ⟩ C.compact (subset_refl C.carrier)
      (fun k => (arf k).2.2.1) (fun k => (arf k).1)
      (fun k => (arf k).2.1) (fun k => (arf k).2.2.2.1)
      (fun k => (arf k).2.2.2.2) uj
  refine ⟨σ, h0, h1, hσ, hσC, ifK, lpk, ?_⟩
  rw [ifK]
  exact bIS g hab hγ hγC
end bW5
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ae2
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] {U : Set M}
theorem ePQ (T : ae2 U)
    {z : e8} (hz : z.2 ∈ Ioo (0 : ℝ) 1) :
    T.coordinate z ∈ U := by
  simpa only [T.aLn] using
    (T.homeomorph (z.1, ⟨z.2, hz⟩)).property
def bTj (T : ae2 U) (a b : ℝ) : Set M :=
  T.coordinate '' (univ ×ˢ Icc a b)
theorem etu (T : ae2 U) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) : Qj (T.bTj a b) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply T.av5.continuousOn.mono
  intro z hz
  exact ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
theorem gyy (T : ae2 U) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) : T.bTj a b ⊆ U := by
  rintro x ⟨z, hz, rfl⟩
  exact T.ePQ ⟨ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
theorem b1o (T : ae2 U) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) {x : M} :
    x ∈ T.bTj a b ↔ x ∈ U ∧ (T.inverse x).2 ∈ Icc a b := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
    exact ⟨T.ePQ hz'.2, by rw [T.tA hz']; exact hz.2⟩
  · rintro ⟨hx, hh⟩
    exact ⟨T.inverse x, ⟨mem_univ _, hh⟩, T.z7 hx⟩
theorem jCW (T : ae2 U)
    {K : Set M} (hK : Qj K) (hKU : K ⊆ U) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ K ⊆ T.bTj a b := by
  have hc : Qg (fun x => (T.inverse x).2) K :=
    (continuous_snd.comp_continuousOn T.yF.continuousOn).mono hKU
  obtain ⟨lo, hlo, nW⟩ := hK.exists_forall_le' hc
    (fun x hx => (T.auh x (hKU hx)).2.1)
  obtain ⟨margin, aby, tW⟩ := hK.exists_forall_le'
    (continuousOn_const.sub hc)
    (fun x hx => sub_pos.mpr (T.auh x (hKU hx)).2.2)
  have hhi : 1 - margin < (1 : ℝ) := by linarith
  have b8Y (x : M) (hx : x ∈ K) : (T.inverse x).2 ≤ 1 - margin := by
    have hh := tW x hx
    change margin ≤ 1 - (T.inverse x).2 at hh
    linarith
  obtain ⟨a, ha, lo9⟩ := exists_between (lt_min hlo (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨b, oTu, hb⟩ := exists_between (max_lt hhi (by norm_num : (1 / 2 : ℝ) < 1))
  have hab : a < b :=
    (lo9.trans_le (min_le_right _ _)).trans
      ((le_max_right _ _).trans_lt oTu)
  refine ⟨a, b, ha, hab, hb, ?_⟩
  intro x hx
  exact (T.b1o ha hb).mpr ⟨hKU hx,
    (lo9.trans_le (min_le_left _ _)).le.trans (nW x hx),
    (b8Y x hx).trans ((le_max_left _ _).trans_lt oTu).le⟩
end PoincareMT.ae2
namespace PoincareMT.aKh
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qq M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem vh2 (T : aKh g) :
    ∃ b : ℝ, 0 < b ∧ b < T.cap.epsilon⁻¹ ∧
      T.carrier \ (T.cap.vQ ∪
        T.cap.j9.region (-T.cap.epsilon⁻¹) b) ⊆ T.iG.carrier := by
  obtain ⟨s, hs, htail⟩ := T.aJb.cl8
  obtain ⟨b, hsb, hb⟩ := exists_between hs.2
  refine ⟨b, hs.1.trans hsb, hb, ?_⟩
  intro x hx
  have cRE : x ∈ T.cap.carrier ∪ T.iG.carrier :=
    T.aCZ_union ▸ hx.1
  rcases cRE with aLX | bRQ
  · have arW : x ∈ T.cap.j9.carrier := by
      by_contra arW
      apply hx.2
      apply Or.inl
      rw [T.cap.al8]
      exact ⟨aLX, arW⟩
    have nW : -T.cap.epsilon⁻¹ < (T.cap.j9.dD x).2 := by
      simpa only [T.cap.afa] using
        (T.cap.j9.aa3 x arW).2.1
    have tW : (T.cap.j9.dD x).2 < T.cap.epsilon⁻¹ := by
      simpa only [T.cap.afa] using
        (T.cap.j9.aa3 x arW).2.2
    have jCX : b ≤ (T.cap.j9.dD x).2 := by
      by_contra h
      exact hx.2 (Or.inr ⟨arW, nW, lt_of_not_ge h⟩)
    exact htail ⟨arW, hsb.trans_le jCX, tW⟩
  · exact bRQ
end PoincareMT.aKh
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nF
theorem igu.vqk
    (P : kD.{u}) {epsilon C A D₀ D : ℝ}
    {E : amR.{u} epsilon C A D₀ D}
    (S : igu E) (hD₀ : 0 < D₀) (hD : 8 ≤ D) :
    let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
    let R := fun x : (E.flow.slice E.time).carrier => E.flow.scalar ⟨E.time, x⟩
    ∃ c : ℝ, S.dB7 < c ∧ c < 1 ∧ R (S.path c) = 8 * Q ∧
      (∀ v ∈ Ioc c 1, 8 * Q < R (S.path v)) ∧
      MapsTo S.path (Icc c 1)
        (connectedComponentIn {x | 4 * Q < R x} (S.path c)) ∧
      (E.flow.metric E.time).pathELength S.path c 1 <
        ENNReal.ofReal (A * Q ^ (-1 / 2 : ℝ)) ∧
      ∀ x ∈ connectedComponentIn {x | 4 * Q < R x} (S.path c),
        Nonempty (aRg (F := E.flow) E.time x epsilon C) := by
  dsimp only
  let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
  let R := fun x : (E.flow.slice E.time).carrier => E.flow.scalar ⟨E.time, x⟩
  have hQ : 0 < Q := lt_of_lt_of_le hD₀ E.fNO
  have hscalar : ContinuousOn (R ∘ S.path) (Icc S.dB7 1) :=
    (E.flow.gxz P E.time).comp_continuousOn
      S.byp.continuous.continuousOn
  have hstart : R (S.path S.dB7) ≤ 8 * Q := by
    change E.flow.scalar ⟨E.time, S.path S.dB7⟩ ≤ 8 * Q
    rw [S.level_eq]
    change 4 * Q ≤ 8 * Q
    linarith only [hQ]
  have j6 : 8 * Q < R (S.path 1) := by
    have hbound : 8 * Q ≤ D * Q := mul_le_mul_of_nonneg_right hD hQ.le
    exact hbound.trans_lt (by simpa only [R, Q, S.jDU] using E.fgy)
  obtain ⟨c, hc, oW, aw7⟩ :=
    gxA S.oVH.2 hscalar hstart j6
  have aeP : S.dB7 < c := by
    rcases eq_or_lt_of_le hc.1 with heq | hlt
    · have aCV : R (S.path S.dB7) = 4 * Q := S.level_eq
      have d8I : R (S.path S.dB7) = 8 * Q := by
        simpa only [Function.comp_apply, ← heq] using oW
      linarith only [aCV, d8I, hQ]
    · exact hlt
  have hlast : c < 1 := by
    by_contra h
    have hc1 : c = 1 := le_antisymm hc.2 (le_of_not_gt h)
    have d8I : R (S.path 1) = 8 * Q := by
      simpa only [Function.comp_apply, hc1] using oW
    exact (ne_of_lt j6) d8I.symm
  have ceK : S.path '' Icc c 1 ⊆ {x | 4 * Q < R x} := by
    rintro x ⟨v, hv, rfl⟩
    change 4 * Q < R (S.path v)
    rcases eq_or_lt_of_le hv.1 with heq | hlt
    · have d8I : R (S.path v) = 8 * Q := by
        simpa only [Function.comp_apply, heq] using oW
      linarith only [d8I, hQ]
    · exact (by linarith only [hQ] : 4 * Q < 8 * Q).trans (aw7 v ⟨hlt, hv.2⟩)
  have hpre : IsPreconnected (S.path '' Icc c 1) :=
    isPreconnected_Icc.image S.path S.byp.continuous.continuousOn
  have xO : S.path '' Icc c 1 ⊆
      connectedComponentIn {x | 4 * Q < R x} (S.path c) :=
    hpre.subset_connectedComponentIn
      (mem_image_of_mem S.path (left_mem_Icc.mpr hc.2)) ceK
  refine ⟨c, aeP, hlast, oW, aw7, ?_, ?_, ?_⟩
  · intro v hv
    exact xO (mem_image_of_mem S.path hv)
  · let : Bundle.RiemannianBundle
        (TangentSpace (𝓡 3) : (E.flow.slice E.time).carrier → Type _) :=
      ⟨(E.flow.metric E.time).toRiemannianMetric⟩
    exact (Manifold.pathELength_mono hc.1 le_rfl).trans_lt S.oVI
  · intro x hx
    exact E.canonical x (connectedComponentIn_subset _ _ hx).le
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem vrO (f k : aZ → ℝ)
    (hf : Qm f) (hk : Qm k)
    (avs : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (cRP : ∀ q, k q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hfk : ∀ q, f q < k q) (K S : Set M) (hK : Qj K)
    (cW : frontier K ⊆ S ∪ range (fun q => N.cO (q, f q)))
    (r : ℝ) (hr : 0 < r)
    (ad6 : ∀ (q : aZ) (t : ℝ),
      t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → f q - r < t → t ≤ f q →
        N.cO (q, t) ∈ K) :
    Qj (K ∪ N.cIx f k) ∧
    frontier (K ∪ N.cIx f k) ⊆
      S ∪ range (fun q => N.cO (q, k q)) ∧
    ∃ r' : ℝ, 0 < r' ∧ ∀ (q : aZ) (t : ℝ),
      t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → k q - r' < t → t ≤ k q →
        N.cO (q, t) ∈ K ∪ N.cIx f k := by
  let V := N.aOA (fun q => f q - r) ∩ N.avK k
  have hV : IsOpen V :=
    (N.igw _ (hf.sub continuous_const)).inter (N.igy k hk)
  have hsub : V ⊆ K ∪ N.cIx f k := by
    intro x hx
    have hxN := hx.1.1
    by_cases nW : (N.dD x).2 ≤ f (N.dD x).1
    · apply Or.inl
      have h := ad6 (N.dD x).1 (N.dD x).2
        (N.aa3 x hxN).2 hx.1.2 nW
      simpa only [Prod.mk.eta, N.aif hxN] using h
    · exact Or.inr ⟨hxN, (lt_of_not_ge nW).le, hx.2.2.le⟩
  have agh : range (fun q => N.cO (q, f q)) ⊆
      interior (K ∪ N.cIx f k) := by
    rintro x ⟨q, rfl⟩
    apply interior_mono hsub
    rw [hV.interior_eq]
    have hz : (q, f q) ∈ N.acG := ⟨mem_univ _, avs q⟩
    have hxN := N.acj hz
    change (_ ∧ _) ∧ (_ ∧ _)
    simp only [N.aib hz]
    exact ⟨⟨hxN, sub_lt_self _ hr⟩, ⟨hxN, hfk q⟩⟩
  refine ⟨hK.union (N.lr4 f k hf hk avs cRP hfk), ?_, ?_⟩
  · intro x hx
    rcases frontier_union_subset K (N.cIx f k) hx with
      ⟨fO, _⟩ | ⟨_, kJ⟩
    · rcases cW fO with hs | hs
      · exact Or.inl hs
      · exact False.elim (hx.2 (agh hs))
    · rcases N.oWf f k hf hk avs cRP hfk kJ with
        hs | hs
      · exact False.elim (hx.2 (agh hs))
      · exact Or.inr hs
  · obtain ⟨d, hd, o8⟩ :=
      (isCompact_univ : Qj (univ : Set aZ)).exists_forall_le'
        (hk.sub hf).continuousOn (a := 0) (fun q _ => sub_pos.mpr (hfk q))
    refine ⟨d, hd, ?_⟩
    intro q t ht nW tW
    apply Or.inr
    apply (N.oWg f k ht).mpr
    have vrP : d ≤ k q - f q := o8 q (mem_univ q)
    exact ⟨by linarith, tW⟩
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vr9 (A : d9 g)
    (f : aZ → ℝ) (hf : Qm f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {S : Set M} (hS : IsPreconnected S) (hsub : S ⊆ A.carrier)
    (kO : Disjoint S (range (fun q => A.cO (q, f q)))) :
    S ⊆ A.avK f ∨ S ⊆ A.aOA f := by
  have hc := (A.afX.continuousOn.snd.sub
    (hf.comp_continuousOn A.afX.continuousOn.fst)).mono hsub
  have hne (x : M) (hx : x ∈ S) :
      (A.dD x).2 - f (A.dD x).1 ≠ 0 := by
    intro heq
    exact disjoint_left.mp kO hx
      ((A.dBX f hdom).mpr ⟨hsub hx, sub_eq_zero.mp heq⟩)
  rcases hS.mapsTo_Ioi_or_Iio hc hne with h | h
  · exact Or.inr (fun x hx => ⟨hsub hx, sub_pos.mp (h hx)⟩)
  · exact Or.inl (fun x hx => ⟨hsub hx, sub_neg.mp (h hx)⟩)
theorem vsa (A B : d9 g)
    (f : aZ → ℝ) (hf : Qm f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (s : ℝ) (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hsq : s < -B.epsilon⁻¹ / 2)
    (r7 : range (fun q => A.cO (q, f q)) =
      range (fun q : aZ => B.cO (q, s)))
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (hdisj : Disjoint (A.avK f) (B.region s B.epsilon⁻¹)) :
    B.region (-B.epsilon⁻¹) s ⊆ A.avK f := by
  have hsub : B.region (-B.epsilon⁻¹) s ⊆ A.carrier :=
    fun x hx => hneg ⟨hx.1, hx.2.1, hx.2.2.trans hsq⟩
  have kO : Disjoint (B.region (-B.epsilon⁻¹) s)
      (range (fun q => A.cO (q, f q))) := by
    rw [r7]
    apply disjoint_left.mpr
    rintro x hx ⟨q, rfl⟩
    have hz : (q, s) ∈ B.acG := ⟨mem_univ _, hs⟩
    have heq := congrArg Prod.snd (B.aib hz)
    exact (ne_of_lt hx.2.2) heq
  rcases A.vr9 f hf hdom
    (B.aXh le_rfl hs.2.le hs.1).2 hsub kO with h | h
  · exact h
  exfalso
  let q := (A.dD A.center).1
  have hxB : A.cO (q, f q) ∈ B.carrier := by
    have hx : A.cO (q, f q) ∈ range
        (fun q : aZ => B.cO (q, s)) := r7 ▸ ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := hx
    rw [← hp]
    exact B.acj ⟨mem_univ _, hs⟩
  obtain ⟨x, hxB, fPz⟩ := mem_closure_iff_nhds.mp
    (A.igx f hdom q)
    B.carrier (B.rO.mem_nhds hxB)
  have bLi : (B.dD x).2 < s := by
    rcases lt_trichotomy (B.dD x).2 s with hlt | heq | hgt
    · exact hlt
    · exfalso
      have bTk : x ∈ range (fun q => A.cO (q, f q)) := by
        rw [r7]
        refine ⟨(B.dD x).1, ?_⟩
        change B.cO ((B.dD x).1, s) = x
        rw [← heq, Prod.mk.eta, B.aif hxB]
      exact (ne_of_lt fPz.2) ((A.dBX f hdom).mp bTk).2
    · exact False.elim (disjoint_left.mp hdisj fPz
        ⟨hxB, hgt, (B.aa3 x hxB).2.2⟩)
  exact disjoint_left.mp (A.vr4 f) fPz
    (h ⟨hxB, (B.aa3 x hxB).2.1, bLi⟩)
theorem vsb (A B : d9 g)
    (f : aZ → ℝ)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (s : ℝ) (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (r7 : range (fun q => A.cO (q, f q)) =
      range (fun q : aZ => B.cO (q, s)))
    (hdisj : Disjoint (A.avK f) (B.region s B.epsilon⁻¹))
    (jG : B.region (-B.epsilon⁻¹) s ⊆ A.avK f)
    {x : M} (hxA : x ∈ A.carrier) (hxB : x ∈ B.carrier) :
    s < (B.dD x).2 ↔ f (A.dD x).1 <
      (A.dD x).2 := by
  have heq : (B.dD x).2 = s ↔
      (A.dD x).2 = f (A.dD x).1 := by
    constructor
    · intro hx
      apply ((A.dBX f hdom).mp ?_).2
      rw [r7]
      refine ⟨(B.dD x).1, ?_⟩
      change B.cO ((B.dD x).1, s) = x
      rw [← hx, Prod.mk.eta, B.aif hxB]
    · intro hx
      have bTk := (A.dBX f hdom).mpr ⟨hxA, hx⟩
      rw [r7] at bTk
      obtain ⟨q, hq⟩ := bTk
      rw [← hq, B.aib ⟨mem_univ _, hs⟩]
  constructor
  · intro hpos
    rcases lt_trichotomy (A.dD x).2
        (f (A.dD x).1) with hlt | he | hgt
    · exact False.elim (disjoint_left.mp hdisj ⟨hxA, hlt⟩
        ⟨hxB, hpos, (B.aa3 x hxB).2.2⟩)
    · exact False.elim ((ne_of_gt hpos) (heq.mpr he))
    · exact hgt
  · intro hpos
    rcases lt_trichotomy (B.dD x).2 s with hlt | he | hgt
    · exact False.elim ((jG ⟨hxB, (B.aa3 x hxB).2.1, hlt⟩).2.not_gt hpos)
    · exact False.elim ((ne_of_gt hpos) (heq.mp he))
    · exact hgt
variable [Qh M] [Qq M] [T2Space M] [T3Space M]
theorem vsc (A B : d9 g)
    (f : aZ → ℝ) (hf : Qm f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    (s : ℝ) (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (r7 : range (fun q => A.cO (q, f q)) =
      range (fun q : aZ => B.cO (q, s)))
    (kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2)
    (ars : ∀ x ∈ A.carrier ∩ B.carrier,
      (B.dD x).2 < B.epsilon⁻¹ / 2) :
    A.aOA f ⊆ B.carrier := by
  let P := A.aOA f ∩ B.carrier
  let K := B.cO '' (univ ×ˢ Icc s (B.epsilon⁻¹ / 2))
  have kF : B.epsilon⁻¹ / 2 < B.epsilon⁻¹ := by
    linarith [inv_pos.mpr B.epsilon_pos]
  have hK : Qj K := B.aOz hs.1 kF
  have hKsub : K ⊆ B.carrier := B.ctQ hs.1 kF
  have hPK : P ⊆ K := by
    intro x hx
    exact ⟨B.dD x, ⟨mem_univ _,
      ((kH x ⟨hx.1.1, hx.2⟩).mpr hx.1.2).le,
      (ars x ⟨hx.1.1, hx.2⟩).le⟩,
      B.aif hx.2⟩
  let q := (A.dD A.center).1
  have hxB : A.cO (q, f q) ∈ B.carrier := by
    have hx : A.cO (q, f q) ∈ range
        (fun q : aZ => B.cO (q, s)) := r7 ▸ ⟨q, rfl⟩
    obtain ⟨p, hp⟩ := hx
    rw [← hp]
    exact B.acj ⟨mem_univ _, hs⟩
  obtain ⟨x, hxB, fPA⟩ := mem_closure_iff_nhds.mp
    (A.oV8 f hdom q)
    B.carrier (B.rO.mem_nhds hxB)
  have hsub : A.aOA f ⊆ P :=
    (A.fO0 f hf hdom).2.subset_of_closure_inter_subset
      ((A.igw f hf).inter B.rO)
      ⟨x, fPA, fPA, hxB⟩ (by
        intro x hx
        exact ⟨hx.2, hKsub ((closure_minimal hPK hK.isClosed) hx.1)⟩)
  exact fun x hx => (hsub hx).2
omit [Qh M] [Qq M] [T2Space M] [T3Space M] in
theorem vsd (A B : d9 g)
    (f : aZ → ℝ)
    (s : ℝ) (hsq : s < -B.epsilon⁻¹ / 2)
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2)
    (j4 : A.aOA f ⊆ B.carrier) :
    A.carrier ∪ B.carrier =
      (A.carrier \ A.aOA f) ∪ B.region s B.epsilon⁻¹ ∧
    Disjoint (A.carrier \ A.aOA f) (B.region s B.epsilon⁻¹) := by
  constructor
  · ext x
    constructor
    · rintro (hxA | hxB)
      · by_cases hx : x ∈ A.aOA f
        · exact Or.inr ⟨j4 hx,
            (kH x ⟨hxA, j4 hx⟩).mpr hx.2,
            (B.aa3 x (j4 hx)).2.2⟩
        · exact Or.inl ⟨hxA, hx⟩
      · by_cases hx : s < (B.dD x).2
        · exact Or.inr ⟨hxB, hx, (B.aa3 x hxB).2.2⟩
        · have hxA : x ∈ A.carrier := hneg ⟨hxB,
            (B.aa3 x hxB).2.1, (le_of_not_gt hx).trans_lt hsq⟩
          exact Or.inl ⟨hxA, fun ha => hx ((kH x ⟨hxA, hxB⟩).mpr ha.2)⟩
    · rintro (hx | hx)
      · exact Or.inl hx.1
      · exact Or.inr hx.1
  · apply disjoint_left.mpr
    intro x hxA hxB
    exact hxA.2 ⟨hxA.1, (kH x ⟨hxA.1, hxB.1⟩).mp hxB.2.1⟩
theorem lsf (A B : d9 g)
    (f : aZ → ℝ) (hf : Qm f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hsq : s < -B.epsilon⁻¹ / 2)
    (r7 : range (fun q : aZ => B.cO (q, s)) =
      range (fun q => A.cO (q, f q)))
    (hneg : B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier)
    (ars : A.carrier ∩ B.carrier ⊆
      A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) :
    (∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2) ∧
    A.carrier ∪ B.carrier =
      (A.carrier \ A.aOA f) ∪ B.region s B.epsilon⁻¹ ∧
    Disjoint (A.carrier \ A.aOA f) (B.region s B.epsilon⁻¹) := by
  have hd := A.vrW B f hf hdom hs r7 ars
  have hl := A.vsa B f hf hdom s hs hsq r7.symm hneg hd
  have kH : ∀ x ∈ A.carrier ∩ B.carrier,
      s < (B.dD x).2 ↔
        f (A.dD x).1 < (A.dD x).2 := by
    intro x hx
    exact A.vsb B f hdom s hs r7.symm hd hl hx.1 hx.2
  have hu := A.vsc B f hf hdom s hs r7.symm kH
    (fun x hx => (ars hx).2.2.2)
  exact ⟨kH, A.vsd B f s hsq hneg kH hu⟩
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
open Proofs.nF.fPI
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
set_option backward.isDefEq.respectTransparency false in
theorem vhM (N : d9 g) {p : M}
    (hp : p ∈ N.carrier) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = N.center ∧
      Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc (0 : ℝ) 1) ∧
      MapsTo γ (Icc (0 : ℝ) 1) N.carrier ∧
      g.pathELength γ 0 1 < ENNReal.ofReal
        ((2 * N.epsilon⁻¹ + 4 * aJe) * N.scale) := by
  have jg : 0 < N.scale := N.iO
  have hinv : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hL : 0 < aJe := cgh
  let q : aZ := (N.dD p).1
  let s : ℝ := (N.dD p).2
  have hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 p hp).2
  have dCh : |s| < N.epsilon⁻¹ := abs_lt.mpr hs
  let η : ℝ → e8 := fun t => (q, (1 - t) * s)
  let α : ℝ → M := N.cO ∘ η
  have hscalar : Qo 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (fun t : ℝ => (1 - t) * s) := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hη : Qo 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) 1 η :=
    contMDiff_const.prodMk hscalar
  have hηN : MapsTo η (Icc (0 : ℝ) 1)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) := by
    intro t ht
    refine ⟨mem_univ _, abs_lt.mp ((show |(1 - t) * s| ≤ |s| from ?_).trans_lt dCh)⟩
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    nlinarith [abs_nonneg s, ht.1]
  have hα : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 α (Icc (0 : ℝ) 1) :=
    (N.acz.of_le (by simp)).comp hη.contMDiffOn hηN
  have hαN : MapsTo α (Icc (0 : ℝ) 1) N.carrier :=
    fun t ht => N.btu (η t) (hηN ht).2
  have hα0 : α 0 = p := by
    simpa [α, η, q, s] using N.aif hp
  have hα1 : α 1 = N.cO (q, 0) := by simp [α, η]
  have fhZ (t : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t 1 = (0, -s) := by
    have hd : Qu (fun t : ℝ => (1 - t) * s) (-s) t := by
      simpa only [zero_sub, neg_mul, one_mul] using!
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const s
    change mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun t => (q, (1 - t) * s)) t 1 = _
    rw [mfderiv_prodMk mdifferentiableAt_const
      (hscalar.contMDiffAt.mdifferentiableAt one_ne_zero), mfderiv_const]
    apply Prod.ext
    · rfl
    · change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (1 - t) * s) t 1 = -s
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (fun u : ℝ => (1 - u) * s) t (1 : ℝ) = -s
      exact hd.deriv
  have ls5 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      jV α t =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (η t) (0, -s) := by
    have jU : Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.cO (η t) :=
      ((N.acz (η t) (hηN ht)).contMDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds (hηN ht))).mdifferentiableAt (by simp)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (N.cO ∘ η) t 1 = _
    rw [mfderiv_comp t jU (hη.contMDiffAt.mdifferentiableAt one_ne_zero)]
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (η t)
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) η t 1) = _
    rw [fhZ]
  have oM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g.cV (α t) (jV α t) ≤ 2 * N.scale * |s| := by
    rw [ls5 t ht]
    change g.cV (N.cO (η t))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (η t) (0, -s)) ≤ _
    have hh := (N.fOE (η t) (hηN ht).2 (0, -s)).2
    simpa only [eQr, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add, neg_sq, Real.sqrt_sq_eq_abs] using hh
  have dbw : g.pathELength α 0 1 < ENNReal.ofReal (2 * N.scale * N.epsilon⁻¹) := by
    have hb := Proofs.M09.jAX g α 0 1
      (2 * N.scale * |s|) (by positivity) oM
    have hstrict : 2 * N.scale * |s| < 2 * N.scale * N.epsilon⁻¹ :=
      mul_lt_mul_of_pos_left dCh (mul_pos (by norm_num) N.iO)
    have hb' : g.pathELength α 0 1 ≤ ENNReal.ofReal (2 * N.scale * |s|) := by
      simpa using hb
    exact hb'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (by positivity : 0 < 2 * N.scale * N.epsilon⁻¹)).mpr hstrict)
  have hx : N.cO (q, 0) ∈ N.lK := by
    rw [N.amF]
    exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  obtain ⟨β, hβ0, hβ1, hβ, ls6, dQS, _, _⟩ :=
    fht N hx N.aay
  have hβN : MapsTo β (Icc (0 : ℝ) 1) N.carrier :=
    fun t _ => N.abQ (ls6 (mem_univ t))
  obtain ⟨γ, hγ0, hγ1, hγ, hγN, caR⟩ :=
    fhD g hα hβ.contMDiffOn hαN hβN (hα1.trans hβ0.symm)
  refine ⟨γ, hγ0.trans hα0, hγ1.trans hβ1, hγ, hγN, ?_⟩
  rw [caR]
  have hsum := ENNReal.add_lt_add dbw dQS
  convert hsum using 1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.d9
open Proofs.nF.fPI
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vuS (N : d9 g)
    (z : e8) (hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : n6) :
    (N.scale * Real.sqrt (1 - N.epsilon)) * |v.2| ≤
      g.cV (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v) := by
  let P := oP g N.cO z v v
  let H := a1I z v v
  have xg : 0 ≤ 1 - N.epsilon := by linarith [N.aiJ]
  have oq : v.2 ^ 2 ≤ H := by
    dsimp only [H]
    rw [eQr]
    nlinarith only [sq_nonneg ‖v.1‖]
  have hH : 0 ≤ H := (sq_nonneg v.2).trans oq
  have hbound := mul_le_mul_of_nonneg_left
    (N.lsW z hz v).1 (sq_nonneg N.scale)
  have hcancel : N.scale ^ 2 * (N.scale⁻¹ ^ 2 * P) = P := by
    field_simp [ne_of_gt N.iO]
  change N.scale ^ 2 * ((1 - N.epsilon) * H) ≤
    N.scale ^ 2 * (N.scale⁻¹ ^ 2 * P) at hbound
  rw [hcancel] at hbound
  have hP : 0 ≤ P :=
    (mul_nonneg (sq_nonneg N.scale) (mul_nonneg xg hH)).trans hbound
  have aIm := mul_le_mul_of_nonneg_left oq
    (mul_nonneg (sq_nonneg N.scale) xg)
  change (N.scale * Real.sqrt (1 - N.epsilon)) * |v.2| ≤ Real.sqrt P
  apply (sq_le_sq₀
    (mul_nonneg (mul_nonneg N.iO.le (Real.sqrt_nonneg _)) (abs_nonneg _))
    (Real.sqrt_nonneg _)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt xg, sq_abs, Real.sq_sqrt hP]
  nlinarith only [aIm, hbound]
theorem ifQ (N : d9 g)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγN : MapsTo γ (Icc a b) N.carrier) :
    ENNReal.ofReal ((N.scale * Real.sqrt (1 - N.epsilon)) *
      |(N.dD (γ b)).2 - (N.dD (γ a)).2|) ≤
        g.pathELength γ a b :=
  nF.oW6 N
    (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
    N.vuS hab hγ hγN
theorem gyG [T2Space M]
    (N : d9 g) {r : ℝ} (hr : 0 < r) (hrA : r < N.epsilon⁻¹)
    {p x : M} (hp : p ∈ N.lK) (hx : x ∉ N.region (-r) r) :
    ENNReal.ofReal ((N.scale * Real.sqrt (1 - N.epsilon)) * r) ≤ g.edist p x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_contra h
  obtain ⟨γ, h0, h1, hγ, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt (lt_of_not_ge h)
  obtain ⟨t, ht0, ht1, hprefix, ju⟩ :=
    N.gzs hr hrA zero_le_one hγ.continuousOn
      (by simpa only [h0] using hp) (by simpa only [h1] using hx)
  have aUe := N.ifQ ht0.le
    (hγ.mono (Icc_subset_Icc le_rfl ht1)) hprefix
  rw [ju] at aUe
  exact (not_lt_of_ge (aUe.trans (Manifold.pathELength_mono le_rfl ht1))) uj
end PoincareMT.d9
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
def bqP : ℝ := 1 / (32 * aJe + 1)
theorem fgv : 0 < bqP := by
  have hL := cgh
  unfold bqP
  positivity
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem lrX (N : d9 g) :
    0 < N.scale * N.epsilon⁻¹ / 8 := by
  exact div_pos (mul_pos N.iO (inv_pos.mpr N.epsilon_pos)) (by norm_num)
theorem vuL (N : d9 g)
    (hepsilon : N.epsilon ≤ bqP)
    {γ : ℝ → M} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (ha : γ a ∈ N.lK) (hb : γ b ∈ N.lK)
    (hγN : MapsTo γ (Icc c d) N.carrier)
    (ju : N.epsilon⁻¹ / 2 ≤
      |(N.dD (γ d)).2 - (N.dD (γ c)).2|) :
    ∃ σ : ℝ → M, σ 0 = γ a ∧ σ 1 = γ b ∧
      Qo 𝓘(ℝ, ℝ) (𝓡 3) 1 σ ∧ MapsTo σ univ N.lK ∧
      g.pathELength σ 0 1 + ENNReal.ofReal (N.scale * N.epsilon⁻¹ / 8) ≤
        g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have bOQ : 32 * aJe + 1 ≤ N.epsilon⁻¹ := by
    have h := one_div_le_one_div_of_le N.epsilon_pos hepsilon
    simpa only [bqP, one_div_one_div, one_div, inv_inv] using h
  have aed : (4 * aJe) * N.scale +
      N.scale * N.epsilon⁻¹ / 8 ≤ (N.scale / 2) * (N.epsilon⁻¹ / 2) := by
    have h := mul_le_mul_of_nonneg_right bOQ N.iO.le
    nlinarith [N.iO]
  have aUe : ENNReal.ofReal ((N.scale / 2) * (N.epsilon⁻¹ / 2)) ≤
      g.pathELength γ a b := by
    calc
      _ ≤ ENNReal.ofReal ((N.scale / 2) *
          |(N.dD (γ d)).2 - (N.dD (γ c)).2|) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left ju
            (div_nonneg N.iO.le (by norm_num)))
      _ ≤ g.pathELength γ c d := fhi N hcd
        (hγ.mono (Icc_subset_Icc hac hdb)) hγN
      _ ≤ g.pathELength γ a b := Manifold.pathELength_mono hac hdb
  obtain ⟨σ, h0, h1, hσ, hσN, uj, _, _⟩ :=
    fht N ha hb
  refine ⟨σ, h0, h1, hσ, hσN, ?_⟩
  calc
    _ ≤ ENNReal.ofReal ((4 * aJe) * N.scale) +
        ENNReal.ofReal (N.scale * N.epsilon⁻¹ / 8) :=
      add_le_add uj.le le_rfl
    _ = ENNReal.ofReal ((4 * aJe) * N.scale +
        N.scale * N.epsilon⁻¹ / 8) :=
      (ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (by norm_num) cgh.le)
          N.iO.le) (lrX N).le).symm
    _ ≤ ENNReal.ofReal ((N.scale / 2) * (N.epsilon⁻¹ / 2)) :=
      ENNReal.ofReal_le_ofReal aed
    _ ≤ g.pathELength γ a b := aUe
theorem oV4 (N : d9 g)
    (hepsilon : N.epsilon ≤ bqP)
    {U : Set M} (hNU : N.lK ⊆ U)
    {γ : ℝ → M} {a b c d v w : ℝ}
    (hac : a ≤ c) (hcv : c ≤ v) (hvw : v ≤ w)
    (hwd : w ≤ d) (hdb : d ≤ b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hc : γ c ∈ N.lK) (hd : γ d ∈ N.lK)
    (hγN : MapsTo γ (Icc v w) N.carrier)
    (ju : N.epsilon⁻¹ / 2 ≤
      |(N.dD (γ w)).2 - (N.dD (γ v)).2|) :
    ∃ σ : ℝ → M, σ 0 = γ a ∧ σ 1 = γ b ∧
      Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 σ (Icc (0 : ℝ) 1) ∧
      MapsTo σ (Icc (0 : ℝ) 1) U ∧
      g.pathELength σ 0 1 + ENNReal.ofReal (N.scale * N.epsilon⁻¹ / 8) ≤
        g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcd : c ≤ d := hcv.trans (hvw.trans hwd)
  obtain ⟨α, hα0, hα1, hα, hαN, fPq⟩ :=
    vuL N hepsilon hcv hvw hwd
      (hγ.mono (Icc_subset_Icc hac hdb)) hc hd hγN ju
  have hαU : MapsTo α (Icc (0 : ℝ) 1) U :=
    fun t _ => hNU (hαN (mem_univ t))
  obtain ⟨σ, hσ0, hσ1, hσ, hσU, c1d⟩ :=
    oWm g hac hcd hdb hγ hγU
      hα.contMDiffOn hαU hα0 hα1
  refine ⟨σ, hσ0, hσ1, hσ, hσU, ?_⟩
  calc
    _ = g.pathELength γ a c +
        (g.pathELength α 0 1 + ENNReal.ofReal (N.scale * N.epsilon⁻¹ / 8)) +
        g.pathELength γ d b := by rw [c1d]; ac_rfl
    _ ≤ g.pathELength γ a c + g.pathELength γ c d + g.pathELength γ d b :=
      add_le_add (add_le_add le_rfl fPq) le_rfl
    _ = g.pathELength γ a b := by
      change Manifold.pathELength (𝓡 3) γ a c +
        Manifold.pathELength (𝓡 3) γ c d +
        Manifold.pathELength (𝓡 3) γ d b = Manifold.pathELength (𝓡 3) γ a b
      rw [Manifold.pathELength_add hac hcd,
        Manifold.pathELength_add (hac.trans hcd) hdb]
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem vu8 {tau : ℝ} (kB : 0 < tau) :
    ∃ F : Finset aZ, ∀ q : aZ, ∃ z ∈ F,
      ∃ gamma : ℝ → aZ, gamma 0 = q ∧ gamma 1 = z ∧
        Qo 𝓘(ℝ, ℝ) (𝓡 2) 1 gamma ∧
        bPv.pathELength gamma 0 1 < ENNReal.ofReal tau := by
  classical
  have hs : IsConnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
  let : Qt aZ := Subtype.connectedSpace hs
  let : Bundle.RiemannianBundle
      (Qc (𝓡 2) : aZ → Type _) :=
    ⟨bPv.toRiemannianMetric⟩
  let O : aZ → Set aZ :=
    fun z => {q | (bPv.edist z q).toReal < tau}
  have hopen (z : aZ) : IsOpen (O z) :=
    isOpen_lt (bPv.aSv z) continuous_const
  have hcover : (univ : Set aZ) ⊆ ⋃ z, O z := by
    intro q _hq
    refine mem_iUnion.mpr ⟨q, ?_⟩
    change (bPv.edist q q).toReal < tau
    have hzero : bPv.edist q q = 0 := Manifold.riemannianEDist_self
    simpa only [hzero, ENNReal.toReal_zero] using kB
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover O hopen hcover
  refine ⟨F, ?_⟩
  intro q
  obtain ⟨z, hzF, hq⟩ := mem_iUnion₂.mp (hF (mem_univ q))
  have hdist : bPv.edist q z < ENNReal.ofReal tau := by
    apply (ENNReal.toReal_lt_toReal (bPv.edist_ne_top q z)
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal kB.le]
    have hcomm : bPv.edist q z = bPv.edist z q :=
      Manifold.riemannianEDist_comm
    rw [hcomm]
    exact hq
  obtain ⟨gamma, h0, h1, kN, uj, _hflat0, _hflat1⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hdist zero_lt_one
  exact ⟨z, hzF, gamma, h0, h1, kN, uj⟩
private theorem oXc
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g)
    {V : Set M} (hSV : N.lK ⊆ V)
    {p q : aZ} {tau : ℝ}
    {gamma : ℝ → aZ} (h0 : gamma 0 = p) (h1 : gamma 1 = q)
    (kN : Qo 𝓘(ℝ, ℝ) (𝓡 2) 1 gamma)
    (uj : bPv.pathELength gamma 0 1 < ENNReal.ofReal tau) :
    adk g V (N.cO (p, 0)) (N.cO (q, 0)) <
      ENNReal.ofReal (4 * N.scale * tau) := by
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  let sigma : ℝ → M := fun t => N.cO (gamma t, 0)
  have hsmooth : Qo 𝓘(ℝ, ℝ) (𝓡 3) 1 sigma := by
    rw [← contMDiffOn_univ]
    apply (N.acz.of_le (by simp)).comp
    · exact (kN.prodMk contMDiff_const).contMDiffOn
    · intro t _ht
      exact ⟨mem_univ _, hzero⟩
  have hmap : MapsTo sigma (Icc (0 : ℝ) 1) V := by
    intro t _ht
    apply hSV
    rw [N.amF]
    exact ⟨(gamma t, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have hle := bIS g zero_le_one hsmooth.contMDiffOn hmap
  have jg : 0 < 4 * N.scale := mul_pos (by norm_num) N.iO
  have hbound := (jEt N kN hzero 0 1).trans_lt
    (ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr jg))
      ENNReal.ofReal_ne_top uj)
  have aWT : g.pathELength sigma 0 1 < ENNReal.ofReal (4 * N.scale * tau) := by
    simpa only [sigma, ← ENNReal.ofReal_mul jg.le] using hbound
  have hfinal := hle.trans_lt aWT
  simpa only [sigma, h0, h1] using hfinal
theorem u97 {eta : ℝ} (jh : 0 < eta) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ (M : Type u) [Qb M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) (N : d9 g)
        (U : TopologicalSpace.Opens M), N.lK ⊆ (U : Set M) →
        ∀ x : Fin (K + 1) → U, (∀ j, (x j : M) ∈ N.lK) →
          ∃ i j : Fin (K + 1), i ≠ j ∧
            (ag0 g U).edist (x i) (x j) <
              ENNReal.ofReal (eta * N.scale) := by
  classical
  let tau : ℝ := eta / 16
  have kB : 0 < tau := div_pos jh (by norm_num)
  obtain ⟨F, hcover⟩ := vu8 kB
  let K : ℕ := F.card + 1
  refine ⟨K, by dsimp only [K]; omega, ?_⟩
  intro M _ _ _ g N U hSU x hx
  let gU := ag0 g U
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  have aae (j : Fin (K + 1)) :
      ∃ q : aZ, N.cO (q, 0) = (x j : M) := by
    have h := hx j
    rw [N.amF] at h
    obtain ⟨⟨q, s⟩, ⟨_hq, hs⟩, hq⟩ := h
    have hs0 : s = 0 := hs
    subst s
    exact ⟨q, hq⟩
  choose q hq using aae
  choose z hz gamma h0 h1 kN uj using fun j => hcover (q j)
  have hcard : F.card < (Finset.univ : Finset (Fin (K + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin, K]
    omega
  obtain ⟨i, _hi, j, _hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := z) hcard
      (fun j (_hj : j ∈ (Finset.univ : Finset (Fin (K + 1)))) => hz j)
  have hzS : N.cO (z i, 0) ∈ N.lK := by
    rw [N.amF]
    exact ⟨(z i, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  let center : U := ⟨N.cO (z i, 0), hSU hzS⟩
  let B : ℝ := 4 * N.scale * tau
  have hB : 0 ≤ B := (mul_pos (mul_pos (by norm_num) N.iO) kB).le
  have hleft : gU.edist (x i) center < ENNReal.ofReal B := by
    rw [a2Z]
    change adk g (U : Set M) (x i : M) (N.cO (z i, 0)) < _
    rw [← hq i]
    exact oXc N hSU
      (h0 i) (h1 i) (kN i) (uj i)
  have hright : gU.edist (x j) center < ENNReal.ofReal B := by
    rw [a2Z]
    change adk g (U : Set M) (x j : M) (N.cO (z i, 0)) < _
    rw [← hq j, heq]
    exact oXc N hSU
      (h0 j) (h1 j) (kN j) (uj j)
  have adp : gU.edist (x i) (x j) ≤
      gU.edist (x i) center + gU.edist (x j) center := by
    have hcomm : gU.edist center (x j) = gU.edist (x j) center :=
      Manifold.riemannianEDist_comm
    simpa only [hcomm] using
      (show gU.edist (x i) (x j) ≤ gU.edist (x i) center + gU.edist center (x j) from
        Manifold.riemannianEDist_triangle)
  refine ⟨i, j, hij, ?_⟩
  have hsum := adp.trans_lt (ENNReal.add_lt_add hleft hright)
  rw [← ENNReal.ofReal_add hB hB] at hsum
  apply hsum.trans_le
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < eta * N.scale := mul_pos jh N.iO
  dsimp only [B, tau]
  nlinarith only [hpos]
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
private theorem bdO {g : RiemannianMetric 3 M} (D : aO g) :
    Qo (𝓡 3) 𝓘(ℝ, ℝ) ∞ D.aF :=
  Proofs.M09.jAW g D.v9
    D.dBG.2.1
theorem lsw (g : RiemannianMetric 3 M)
    (V : TopologicalSpace.Opens M) (DV : aO (ag0 g V))
    (D : aO g) {S : Set M} (hSV : S ⊆ (V : Set M)) :
    aem (ag0 g V) DV
        ((Subtype.val : V → M) ⁻¹' S) = aem g D S := by
  unfold aem
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : V), x.property⟩,
      (c1a g V DV D x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨⟨(x : M), hSV x.property⟩, x.property⟩,
      c1a g V DV D _⟩
theorem vsT (g : RiemannianMetric 3 M)
    (V : TopologicalSpace.Opens M) (DV : aO (ag0 g V))
    (D : aO g) (x : V) :
    aje (ag0 g V) DV x =
      aje g D (x : M) := by
  let L : Qc (𝓡 3) x ≃L[ℝ] Qc (𝓡 3) (x : M) :=
    (c0U V).mfderivToContinuousLinearEquiv (by simp) x
  have hscalar : DV.aF = D.aF ∘ (Subtype.val : V → M) := by
    funext y
    exact c1a g V DV D y
  have hchain (v : Qc (𝓡 3) x) :
      mvfderiv (𝓡 3) DV.aF x v =
        mvfderiv (𝓡 3) D.aF (x : M) (L v) := by
    rw [hscalar, mvfderiv_comp x
      ((bdO D).mdifferentiable (by simp) (x : M))
      ((c0U V).contMDiff.mdifferentiable (by simp) x)]
    rfl
  unfold aje
  apply congrArg sSup
  ext a
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨⟨L v, v.property⟩, ?_⟩
    exact congrArg abs (hchain v).symm
  · rintro ⟨v, rfl⟩
    have hunit : (ag0 g V).inner x (L.symm v) (L.symm v) = 1 := by
      change g.inner (x : M) (L (L.symm v)) (L (L.symm v)) = 1
      simpa only [L.apply_symm_apply] using v.property
    refine ⟨⟨L.symm v, hunit⟩, ?_⟩
    change |mvfderiv (𝓡 3) DV.aF x (L.symm v)| =
      |mvfderiv (𝓡 3) D.aF (x : M) v|
    rw [hchain, L.apply_symm_apply]
theorem vsV (g : RiemannianMetric 3 M)
    (V : TopologicalSpace.Opens M) (DV : aO (ag0 g V))
    (D : aO g) (x : V) : DV.z6 x = D.z6 (x : M) := by
  exact k6.eQn DV D isOpen_univ
    (contMDiff_subtype_val (I := 𝓡 3) (U := V)).contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem vsU (g : RiemannianMetric 3 M)
    (V : TopologicalSpace.Opens M) (DV : aO (ag0 g V))
    (D : aO g) (x : V) :
    DV.laplacian DV.aF x = D.laplacian D.aF (x : M) := by
  have hscalar : DV.aF = D.aF ∘ (Subtype.val : V → M) := by
    funext y
    exact c1a g V DV D y
  have hinv (y : V) :
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → M) y).IsInvertible := by
    rw [← (c0U V).mfderivToContinuousLinearEquiv_coe
      (by simp) y]
    exact ContinuousLinearMap.isInvertible_equiv
  rw [hscalar]
  exact DV.b89 D
    ((c0U V).contMDiff x)
    (Eventually.of_forall hinv) (Eventually.of_forall (fun _ _ _ => rfl))
    (bdO D (x : M))
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M] [Qt M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qq M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem vkC (N : d9 g) (hsep : N.IsSeparating)
    {P : Set M} (xO : ∀ x ∈ P, connectedComponentIn N.lKᶜ x = P)
    (ad6 : N.avK (fun _ => 0) ⊆ P ∨ N.aOA (fun _ => 0) ⊆ P) :
    ∃ L : d9 g, L.btt N ∧
      L.aOA (fun _ => 0) ⊆ P ∧ Disjoint (L.avK (fun _ => 0)) P := by
  have hzero : ∀ q : aZ, (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    fun _ => ⟨neg_lt_zero.mpr (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  obtain ⟨a, ha⟩ := (N.eP2 _ continuous_const hzero).nonempty
  obtain ⟨b, hb⟩ := (N.fO0 _ continuous_const hzero).nonempty
  obtain ⟨_ho0, _ho1, _hc0, _hc1, hd, _hu, _hf0, _hf1, _hcl0, _hcl1,
      hbelow, habove⟩ := N.jDp hsep ha hb
  rcases ad6 with hneg | hpos
  · have hdis : Disjoint (N.aOA (fun _ => 0)) P := by
      rw [← xO a (hneg ha)]
      exact hd.symm.mono_left habove
    have haR : N.reversed.aOA (fun _ => 0) = N.avK (fun _ => 0) := by
      ext x
      simp only [aOA, avK, mem_ofPred_eq, bkQ,
        bL8, neg_pos]
    have hbR : N.reversed.avK (fun _ => 0) = N.aOA (fun _ => 0) := by
      ext x
      simp only [aOA, avK, mem_ofPred_eq, bkQ,
        bL8, neg_lt_zero]
    exact ⟨N.reversed, N.igm, haR.symm ▸ hneg, hbR.symm ▸ hdis⟩
  · refine ⟨N, btt.refl N, hpos, ?_⟩
    rw [← xO b (hpos hb)]
    exact hd.mono_left hbelow
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem oT4 (N : d9 g) {P : Set M}
    (hPo : IsOpen P) (hPc : IsConnected P)
    (c1b : closure P = P ∪ N.lK)
    (habove : N.aOA (fun _ => 0) ⊆ P)
    (hbelow : Disjoint (N.avK (fun _ => 0)) P)
    {a b : ℝ} (ha : -N.epsilon⁻¹ < a) (ha0 : a < 0)
    (hb0 : 0 < b) (hb : b < N.epsilon⁻¹) :
    let W := P ∪ N.region a b
    let S := N.cO '' (univ ×ˢ ({a} : Set ℝ))
    IsOpen W ∧ IsConnected W ∧ N.lK ⊆ W ∧
      frontier W = S ∧ closure W = W ∪ S ∧
      (∀ x ∈ W, connectedComponentIn Sᶜ x = W) ∧
      W \ P ⊆ N.cO '' (univ ×ˢ Icc a 0) := by
  let W := P ∪ N.region a b
  let S := N.cO '' (univ ×ˢ ({a} : Set ℝ))
  have hWo : IsOpen W := hPo.union (N.aKS a b)
  have hSW : N.lK ⊆ W :=
    (N.etg ha0 hb0).trans subset_union_right
  let q : aZ := (N.dD N.center).1
  let w := N.cO (q, b / 2)
  have oXk : b / 2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    constructor <;> linarith
  have hwN : w ∈ N.carrier := N.btu (q, b / 2) oXk
  have dRs : (N.dD w).2 = b / 2 :=
    congrArg Prod.snd (N.b1l (q, b / 2) oXk)
  have hwR : w ∈ N.region a b := ⟨hwN, by rw [dRs]; constructor <;> linarith⟩
  have hwP : w ∈ P := by
    apply habove
    refine ⟨hwN, ?_⟩
    change 0 < (N.dD w).2
    rw [dRs]
    linarith
  have hWc : IsConnected W := IsConnected.union ⟨w, hwP, hwR⟩ hPc
    ⟨⟨w, hwR⟩, N.dRx ha.le hb.le⟩
  have cW : frontier W = S := by
    rw [hWo.frontier_eq]
    ext x
    constructor
    · rintro ⟨an3, hxnot⟩
      change x ∈ closure (P ∪ N.region a b) at an3
      rw [closure_union, c1b, N.oW7 ha (ha0.trans hb0) hb]
        at an3
      rcases an3 with (hxP | hxS) | fPK
      · exact False.elim (hxnot (Or.inl hxP))
      · exact False.elim (hxnot (hSW hxS))
      · obtain ⟨z, hz, rfl⟩ := fPK
        have dP9 : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
          ⟨ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
        have hzN := N.btu z dP9
        have ju := N.b1l z dP9
        have hza : z.2 = a := by
          by_contra hne
          have haz : a < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm hne)
          by_cases hzb : z.2 < b
          · exact hxnot (Or.inr ⟨hzN, by rw [ju]; exact ⟨haz, hzb⟩⟩)
          · apply hxnot
            apply Or.inl
            apply habove
            refine ⟨hzN, ?_⟩
            change 0 < (N.dD (N.cO z)).2
            rw [ju]
            exact hb0.trans_le (le_of_not_gt hzb)
        exact ⟨z, ⟨mem_univ _, hza⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hza : z.2 = a := hz.2
      have dP9 : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
        rw [hza]
        exact ⟨ha, ha0.trans (hb0.trans hb)⟩
      have hzN := N.btu z dP9
      have ju := N.b1l z dP9
      have an3 : N.cO z ∈ closure (N.region a b) := by
        rw [N.oW7 ha (ha0.trans hb0) hb]
        exact ⟨z, ⟨mem_univ _, by rw [hza]; exact ⟨le_rfl, (ha0.trans hb0).le⟩⟩, rfl⟩
      refine ⟨closure_mono subset_union_right an3, ?_⟩
      rintro (hxP | hxR)
      · apply disjoint_left.mp hbelow _ hxP
        refine ⟨hzN, ?_⟩
        change (N.dD (N.cO z)).2 < 0
        rw [ju, hza]
        exact ha0
      · have hh := hxR.2.1
        rw [ju, hza] at hh
        exact (lt_irrefl a) hh
  have hclosure : closure W = W ∪ S :=
    (closure_eq_self_union_frontier W).trans (congrArg (W ∪ ·) cW)
  have hWS : W ⊆ Sᶜ := by
    intro x hx hxS
    have hf : x ∈ frontier W := cW.symm ▸ hxS
    exact (hWo.frontier_eq ▸ hf).2 hx
  refine ⟨hWo, hWc, hSW, cW, hclosure, ?_, ?_⟩
  · intro x hx
    apply Subset.antisymm
    · apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hWo
        ⟨x, mem_connectedComponentIn (hWS hx), hx⟩
      rintro y ⟨cl5, hyC⟩
      rcases hclosure ▸ cl5 with hyW | hyS
      · exact hyW
      · exact False.elim (connectedComponentIn_subset Sᶜ x hyC hyS)
    · exact hWc.isPreconnected.subset_connectedComponentIn hx hWS
  · rintro x ⟨hxW, hxP⟩
    have hxR : x ∈ N.region a b := hxW.resolve_left hxP
    have ju : (N.dD x).2 ≤ 0 := by
      by_contra hnot
      exact hxP (habove ⟨hxR.1, lt_of_not_ge hnot⟩)
    exact ⟨N.dD x, ⟨mem_univ _, hxR.2.1.le, ju⟩,
      N.aif hxR.1⟩
end PoincareMT.d9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
private theorem lqY
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    {η : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hη : Qg η (Icc 0 L)) (hηU : MapsTo η (Icc 0 L) (U : Set M))
    (ahG : ∀ s ∈ Icc 0 L, ∀ r ∈ Icc 0 L,
      adk g (U : Set M) (η s) (η r) = ENNReal.ofReal |s - r|)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ ξ : ℝ → M,
      g.og ξ {t} ∧ EqOn ξ η (Icc 0 L ∩ Ioo (t - ρ) (t + ρ)) ∧
      g.cV (ξ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ξ t 1) = 1 := by
  obtain ⟨W, hW, htW, _, azo⟩ :=
    lma g U.isOpen (hηU ht)
  have hpre : η ⁻¹' W ∈ 𝓝[Icc 0 L] t :=
    (hη t ht).preimage_mem_nhdsWithin (hW.mem_nhds htW)
  obtain ⟨V, hV, asj⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  obtain ⟨l, r, hlr, vo1⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let δ := min (t - l) (r - t) / 2
  have hδ : 0 < δ := div_pos (lt_min (by linarith [hlr.1])
    (by linarith [hlr.2])) (by norm_num)
  have hδl : δ ≤ (t - l) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδr : δ ≤ (r - t) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let a := max 0 (t - δ)
  let b := min L (t + δ)
  have hab : a < b := by
    apply max_lt_iff.mpr
    exact ⟨lt_min hL (by linarith [ht.1]),
      lt_min (by linarith [ht.2]) (by linarith)⟩
  have hsub : Icc a b ⊆ Icc 0 L :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have cQ (s : ℝ) (hs : s ∈ Icc a b) : η s ∈ W := by
    apply asj
    refine ⟨vo1 ?_, hsub hs⟩
    have hlo : t - δ ≤ s := (le_max_right _ _).trans hs.1
    have hhi : s ≤ t + δ := hs.2.trans (min_le_right _ _)
    constructor <;> linarith [hlr.1, hlr.2]
  have vo2 : t ∈ Icc a b :=
    ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
  obtain ⟨ρ, hρ, ξ, hξ, heq, oM⟩ := vo3 g hab
    (fun s hs r hr => (azo _ (cQ s hs) _ (cQ r hr)).symm.trans
      (ahG s (hsub hs) r (hsub hr))) vo2
  refine ⟨min ρ δ / 2, div_pos (lt_min hρ hδ) (by norm_num), ξ, hξ, ?_, oM⟩
  intro s hs
  have hmρ : min ρ δ ≤ ρ := min_le_left _ _
  have hmδ : min ρ δ ≤ δ := min_le_right _ _
  have hm : 0 < min ρ δ := lt_min hρ hδ
  apply heq
  refine ⟨⟨max_le hs.1.1 ?_, le_min hs.1.2 ?_⟩, ?_⟩
  · linarith [hs.2.1]
  · linarith [hs.2.2]
  · constructor <;> linarith [hs.2.1, hs.2.2]
omit [T2Space M] in
private theorem iaZ
    {g : RiemannianMetric 3 M} {ξ ζ : ℝ → M} {t : ℝ}
    (hξ : g.og ξ {t}) (heq : ζ =ᶠ[𝓝 t] ξ) :
    g.og ζ {t} := by
  intro s hs
  have hs' : s = t := mem_singleton_iff.mp hs
  subst s
  obtain ⟨p, q, w, hlocal⟩ := hξ t (by simp)
  refine ⟨p, q, w, ?_⟩
  filter_upwards [heq, hlocal] with u hu oVp
  exact ⟨hu.trans oVp.1, oVp.2⟩
theorem oVq
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    {η : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hη : Qg η (Icc 0 L)) (hηU : MapsTo η (Icc 0 L) (U : Set M))
    (ahG : ∀ s ∈ Icc 0 L, ∀ r ∈ Icc 0 L,
      adk g (U : Set M) (η s) (η r) = ENNReal.ofReal |s - r|) :
    ∃ ζ : ℝ → M, g.og ζ (Icc 0 L) ∧ EqOn ζ η (Icc 0 L) ∧
      ∀ t ∈ Icc 0 L,
        g.cV (ζ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ζ t 1) = 1 := by
  obtain ⟨ρ₀, hρ₀, ξ₀, hξ₀, d3H, vo4⟩ :=
    lqY g U hL hη hηU ahG
      (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL.le⟩)
  obtain ⟨ρ₁, hρ₁, ξ₁, hξ₁, heq₁, vo5⟩ :=
    lqY g U hL hη hηU ahG
      (show L ∈ Icc 0 L from ⟨hL.le, le_rfl⟩)
  let ζ := fun t => if t < 0 then ξ₀ t else if L < t then ξ₁ t else η t
  have jDM : EqOn ζ η (Icc 0 L) := by
    intro t ht
    simp only [ζ, if_neg (not_lt.mpr ht.1), if_neg (not_lt.mpr ht.2)]
  have hzero : ζ =ᶠ[𝓝 0] ξ₀ := by
    filter_upwards [Ioo_mem_nhds (show -(min ρ₀ L) < (0 : ℝ) by
      linarith [lt_min hρ₀ hL]) (show (0 : ℝ) < min ρ₀ L from lt_min hρ₀ hL)]
      with t ht
    by_cases ht0 : t < 0
    · simp only [ζ, if_pos ht0]
    · have ht0' : 0 ≤ t := le_of_not_gt ht0
      have htL : t ≤ L := (ht.2.trans_le (min_le_right _ _)).le
      rw [jDM ⟨ht0', htL⟩]
      apply (d3H ?_).symm
      refine ⟨⟨ht0', htL⟩, ?_⟩
      constructor
      · simp only [zero_sub]
        linarith
      · simpa only [zero_add] using ht.2.trans_le (min_le_left _ _)
  have hone : ζ =ᶠ[𝓝 L] ξ₁ := by
    filter_upwards [Ioo_mem_nhds (show L - min ρ₁ L < L by
      linarith [lt_min hρ₁ hL]) (show L < L + min ρ₁ L by
      linarith [lt_min hρ₁ hL])] with t ht
    have ht0 : 0 ≤ t := by have := min_le_right ρ₁ L; linarith [ht.1]
    by_cases hLt : L < t
    · simp only [ζ, if_neg (not_lt.mpr ht0), if_pos hLt]
    · have htL : t ≤ L := le_of_not_gt hLt
      rw [jDM ⟨ht0, htL⟩]
      apply (heq₁ ?_).symm
      refine ⟨⟨ht0, htL⟩, ?_⟩
      have := min_le_left ρ₁ L
      constructor <;> linarith [ht.1, ht.2]
  have btA (t : ℝ) (ht : t ∈ Icc 0 L) :
      ∃ ξ : ℝ → M, g.og ξ {t} ∧ ζ =ᶠ[𝓝 t] ξ ∧
        g.cV (ξ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ξ t 1) = 1 := by
    rcases eq_or_lt_of_le ht.1 with h | ht0
    · subst t
      exact ⟨ξ₀, hξ₀, hzero, vo4⟩
    rcases eq_or_lt_of_le ht.2 with h | htL
    · subst t
      exact ⟨ξ₁, hξ₁, hone, vo5⟩
    obtain ⟨ρ, hρ, ξ, hξ, heq, oM⟩ :=
      lqY g U hL hη hηU ahG ht
    refine ⟨ξ, hξ, ?_, oM⟩
    filter_upwards [Ioo_mem_nhds ht0 htL,
      Ioo_mem_nhds (show t - ρ < t by linarith) (show t < t + ρ by linarith)]
      with s hs iJ
    exact (jDM ⟨hs.1.le, hs.2.le⟩).trans (heq ⟨⟨hs.1.le, hs.2.le⟩, iJ⟩).symm
  refine ⟨ζ, ?_, jDM, ?_⟩
  · intro t ht
    obtain ⟨ξ, hξ, heq, _⟩ := btA t ht
    exact iaZ hξ heq t (by simp)
  · intro t ht
    obtain ⟨ξ, _, heq, oM⟩ := btA t ht
    rw [heq.mfderiv_eq, heq.self_of_nhds]
    exact oM
end PoincareMT.nF
end
end
section
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
namespace PoincareMT.nF.iG
open PoincareMT.Proofs.nF.aUz
theorem oSx :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : ℝ), u < 1 → ∀ (q : aZ) (s : ℝ),
        ∀ a b d : Fin 3,
          ‖fderiv ℝ (fun p : n6 =>
            akc u
              (chartAt (Qa ℝ (Fin 2)) q) p a b d) (0, s)‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := loj 1
  refine ⟨C, hC, ?_⟩
  intro u hu q s a b d
  have h := hbound u hu q s 1 (by omega) a b d
  simpa only [norm_iteratedFDeriv_one] using h
end PoincareMT.nF.iG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.aaI
private abbrev bW6 := Qa ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
def c08
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon) (e : bW6 → N.model.carrier) :
    bW6 → aaT 3 :=
  fun y => N.scale • g.c7 (N.forward ∘ e) y -
    N.afY.c7 e y
theorem viz
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {e : bW6 → N.model.carrier} {U : Set bW6} (hU : IsOpen U)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e U) :
    Qn ℝ ∞ (c08 N e) U := by
  intro y hy
  have he' := he.contMDiffAt (hU.mem_nhds hy)
  have hf := (N.aa6 (e y)).comp y he'
  exact ((g.aii hf).const_smul N.scale).sub
    (N.afY.aii he') |>.contDiffWithinAt
theorem oTD
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {e : bW6 → N.model.carrier} {y : bW6}
    (he : Jb (𝓡 3) (𝓡 3) ∞ e y) (v : Fin 2 → bW6) :
    c08 N e y (v 0) (v 1) =
      cRF N (e y)
        (fun i => mfderiv (𝓡 3) (𝓡 3) e y (v i)) := by
  have hderiv := mfderiv_comp y
    ((N.aa6 (e y)).mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))
  simp only [c08, cRF,
    RiemannianMetric.c7, bax,
    hderiv, sub_apply, smul_apply, smul_eq_mul]
  rfl
private theorem viA
    {B : bW6 → aaT 3} (hB : Qr ℝ ∞ B) :
    vX
      (fun (y : bW6) (v : Fin 2 → Qc (𝓡 3) y) =>
        B y (v 0) (v 1)) := by
  constructor
  · intro y
    let A : MultilinearMap ℝ
        (fun _ : Fin 2 => Qc (𝓡 3) y) ℝ :=
      MultilinearMap.mk' (fun v => B y (v 0) (v 1))
        (by intro v i a b; fin_cases i <;> simp [map_add])
        (by intro v i c a; fin_cases i <;> simp [map_smul])
    exact ⟨A, fun _ => rfl⟩
  · intro U hU X hX y hy
    have hXi (i : Fin 2) : Qk ℝ ∞ (X i) y := by
      have h := (Bundle.contMDiffAt_totalSpace.mp
        ((hX i).contMDiffAt (hU.mem_nhds hy))).2
      simpa using contMDiffAt_iff_contDiffAt.mp h
    exact (contMDiffAt_iff_contDiffAt.mpr
      ((hB.contDiffAt.clm_apply (hXi 0)).clm_apply (hXi 1))).contMDiffWithinAt
theorem oTE
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {r s R : ℝ} (hr : 0 < r) (hrs : r < s) (hsR : s < R)
    (e : bW6 → N.model.carrier)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R)) :
    ∃ B : bW6 → aaT 3,
      Qr ℝ ∞ B ∧ Qw B ∧
      vX
        (fun (y : bW6) (v : Fin 2 → Qc (𝓡 3) y) =>
          B y (v 0) (v 1)) ∧
      (∀ y ∈ closedBall (0 : bW6) r,
        B y = c08 N e y) ∧
      (∀ y ∈ ball (0 : bW6) r, ∀ v : Fin 2 → bW6,
        B y (v 0) (v 1) = cRF N (e y)
          (fun i => mfderiv (𝓡 3) (𝓡 3) e y (v i))) ∧
      (∀ᶠ y in 𝓝 (0 : bW6), ∀ v : Fin 2 → bW6,
        B y (v 0) (v 1) = cRF N (e y)
          (fun i => mfderiv (𝓡 3) (𝓡 3) e y (v i))) := by
  let f : ContDiffBump (0 : bW6) := ⟨r, s, hr, hrs⟩
  let B : bW6 → aaT 3 :=
    fun y => f y • c08 N e y
  have z8 := viz N isOpen_ball he
  have hsupport (y : bW6) (hy : y ∈ tsupport f) : y ∈ ball (0 : bW6) R := by
    rw [f.tsupport_eq] at hy
    exact lt_of_le_of_lt hy hsR
  have hB : Qr ℝ ∞ B := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport f
    · exact f.contDiff.contDiffAt.smul
        (z8.contDiffAt (isOpen_ball.mem_nhds (hsupport y hy)))
    · apply (contDiffAt_const (c := (0 : aaT 3))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [B, hz]
  have hcompact : Qw B := f.hasCompactSupport.smul_right
  have heq (y : bW6) (hy : y ∈ closedBall (0 : bW6) r) :
      B y = c08 N e y := by
    simp only [B, f.one_of_mem_closedBall hy, one_smul]
  have yJ (y : bW6) (hy : y ∈ ball (0 : bW6) r) (v : Fin 2 → bW6) :
      B y (v 0) (v 1) = cRF N (e y)
        (fun i => mfderiv (𝓡 3) (𝓡 3) e y (v i)) := by
    rw [heq y (ball_subset_closedBall hy)]
    exact oTD N
      (he.contMDiffAt (isOpen_ball.mem_nhds
        (ball_subset_ball (hrs.trans hsR).le hy))) v
  refine ⟨B, hB, hcompact, viA hB, heq, yJ, ?_⟩
  exact Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) yJ
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.nF.iG
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
open PoincareMT.abq
open PoincareMT.aaI
theorem viq
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (e : Qa ℝ (Fin 3) → N.model.carrier)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (_h0 : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w) :
    aaZ (N.afY.c7 e) 0 = 0 := by
  have hR : 0 < R := hρ.trans hρR
  let B := N.afY.c7 e
  have hB : Qn ℝ ∞ B (ball 0 R) := by
    intro x hx
    exact (N.afY.aii
      (he.contMDiffAt (isOpen_ball.mem_nhds hx))).contDiffWithinAt
  have hsymm : ∀ x ∈ ball (0 : Qa ℝ (Fin 3)) R,
      ∀ v w, B x v w = B x w v := by
    intro x hx v w
    change N.afY.inner (e x)
      (mfderiv (𝓡 3) (𝓡 3) e x v)
      (mfderiv (𝓡 3) (𝓡 3) e x w) =
      N.afY.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x w)
        (mfderiv (𝓡 3) (𝓡 3) e x v)
    exact N.afY.symm (e x) _ _
  have hpos : ∀ x ∈ ball (0 : Qa ℝ (Fin 3)) R,
      ∀ v, v ≠ 0 → 0 < B x v v := by
    intro x hx v hv
    apply N.afY.pos (e x)
    intro hz
    apply hv
    apply (hi x hx).injective
    rw [map_zero]
    convert! hz using 1
  let s : ℝ := (ρ + R) / 2
  have hρs : ρ < s := by
    dsimp [s]
    linarith
  have hsR : s < R := by
    dsimp [s]
    linarith
  obtain ⟨gE, DE, heq, hG⟩ :=
    abq.fa2 hρ hρs hsR B hB hsymm hpos afr
  have fLa : aaZ gE.jd 0 = 0 := by
    have h := jCY DE hG
    simpa [DE.gog] using h
  have hEq : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ,
      gE.jd y = B y := by
    intro y hy
    exact heq y hy
  have h5n : gE.jd 0 = B 0 := hEq 0 (by simp [hρ.le])
  have vir : B =ᶠ[𝓝 (0 : Qa ℝ (Fin 3))]
      gE.jd := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with y hy
    exact (hEq y (mem_closedBall.mpr (le_of_lt (mem_ball.mp hy)))).symm
  have hDeriv : fderiv ℝ B 0 = fderiv ℝ gE.jd 0 :=
    vir.fderiv_eq
  have vit : aaZ B 0 =
      aaZ gE.jd 0 := by
    unfold aaZ
    rw [h5n.symm, hDeriv]
  rw [vit, fLa]
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped ContDiff Bundle BigOperators Topology Manifold
namespace PoincareMT.nF.iG
open Poincare
variable {E F : Type*}
  [Qs E] [Qy ℝ E] [FiniteDimensional ℝ E]
  [Qs F] [Qy ℝ F] [CompleteSpace F]
local notation "covDer" => Poincare.Riemannian.aVo.awb
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private lemma vjr
    {Γ : E → E →L[ℝ] F →L[ℝ] F} {S : E → F}
    {x : E} (hΓ : Qk ℝ ∞ Γ x) (hS : Qk ℝ ∞ S x)
    (v : E) :
    Qk ℝ ∞ (fun y => covDer Γ S y v) x := by
  exact ((hS.fderiv_right (by simp)).clm_apply contDiffAt_const).add
    ((hΓ.clm_apply contDiffAt_const).clm_apply hS)
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
omit [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem viQ
    {Γ : E → E →L[ℝ] F →L[ℝ] F} {S : E → F} {x : E}
    (hΓ : Qk ℝ ∞ Γ x) (hS : Qk ℝ ∞ S x)
    (hzero : Γ x = 0) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ S y v) x u =
      covDer Γ (fun y => covDer Γ S y v) x u -
        (fderiv ℝ Γ x u) v (S x) := by
  let A : E → F := fun y => covDer Γ S y v
  have hΓd : DifferentiableAt ℝ Γ x := hΓ.differentiableAt (by simp)
  have hSd : DifferentiableAt ℝ S x := hS.differentiableAt (by simp)
  have hfd : Qk ℝ ∞ (fun y => fderiv ℝ S y v) x :=
    (hS.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hconn : Qk ℝ ∞ (fun y => Γ y v (S y)) x :=
    (hΓ.clm_apply contDiffAt_const).clm_apply hS
  have hsum : A =
      (fun y => fderiv ℝ S y v) + (fun y => Γ y v (S y)) := by
    funext y
    rfl
  have hA : Qk ℝ ∞ A x := vjr hΓ hS v
  have hprod : fderiv ℝ (fun y => Γ y v (S y)) x u =
      (fderiv ℝ Γ x u) v (S x) := by
    rw [fderiv_clm_apply (hΓd.clm_apply (differentiableAt_const (c := v))) hSd,
      fderiv_clm_apply hΓd (differentiableAt_const (c := v))]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, add_apply, hzero, zero_apply, zero_add]
  have hadd := fderiv_fun_add (hfd.differentiableAt (by simp))
    (hconn.differentiableAt (by simp))
  have hlQ : fderiv ℝ A x u =
      fderiv ℝ (fun y => fderiv ℝ S y v) x u +
        fderiv ℝ (fun y => Γ y v (S y)) x u := by
    change fderiv ℝ (fun y => A y) x u = _
    rw [hsum]
    exact congrArg (fun L => L u) hadd
  have hcov : covDer Γ A x u = fderiv ℝ A x u := by
    change fderiv ℝ A x u + Γ x u (A x) = fderiv ℝ A x u
    simp only [hzero, zero_apply, add_zero]
  rw [hcov, hlQ, hprod]
  abel
end PoincareMT.nF.iG
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
theorem u6m
    {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T3Space M] [Qh M] [Qq M]
    [CompactSpace M] [Qt M]
    {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T aUx : ℝ)
    (kB : 0 < aUx) (ko : Icc (T - aUx) T ⊆ J)
    (hL : an6 F T aUx) (hV : dRc F T aUx)
    {c b : ℝ} (hc : 0 < c) (hcb : c < b) (hb : b < aUx)
    (g : RiemannianMetric n M) (p : M) {R C S : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hnorm : ∀ t ∈ Icc c b, ∀ x (v : Qc (𝓡 n) x),
      (F.metric (T - t)).cV x v ≤ C * g.cV x v)
    (hscalar : ∀ t ∈ Icc c b, ∀ x,
      (F.connection (T - t)).aF x ≤ S) :
    ∃ q0 : M, ∀ q ∈ g.ball q0 R,
      aat F T p q b ≤
        (n : ℝ) / 2 + (S + (C * R / (b - c)) ^ 2) * (b - c) / 2 := by
  have aNQ : c ≤ aUx := (hcb.trans hb).le
  obtain ⟨q0, _, hq0⟩ := hV.idu p c hc (hcb.trans hb)
  obtain ⟨P, hP0, hPc, eOX, lla⟩ := hL.c0N c hc aNQ p q0
  obtain ⟨RP⟩ := hL.fNH 0 c le_rfl hc aNQ P
    (hL.d7X 0 c le_rfl hc aNQ P eOX)
  have fNI : ag4 F T 0 c P.curve ≤ (n : ℝ) * Real.sqrt c := by
    rw [lla] at hq0
    have h := (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt c)).mp hq0
    nlinarith
  refine ⟨q0, ?_⟩
  intro q hq
  obtain ⟨Q, ⟨RQ⟩, hQc, hQb, u6q⟩ := u52
    F jo T aUx kB ko hc hcb hb g q0 q hR hC hS
      isClosed_closure.isCompact hq hnorm hscalar
  obtain ⟨U, hU0, hUb, u6r, u6s⟩ :=
    hL.c0N b (hc.trans hcb) hb.le p q
  have hsum : ag4 F T 0 b U.curve ≤
      ag4 F T 0 c P.curve + ag4 F T c b Q.curve := by
    apply le_of_forall_pos_le_add
    intro eta jh
    obtain ⟨W, hW0, hWb, hWa⟩ := u5Z
      F jo T aUx kB ko hc hcb hb P Q RP.path RQ
        (hPc.trans hQc.symm) eta jh
    exact (u6r W (hW0.trans (hP0.trans hU0.symm))
      (hWb.trans (hQb.trans hUb.symm))).trans hWa
  have hprefix : ag4 F T 0 c P.curve ≤ (n : ℝ) * Real.sqrt b :=
    fNI.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcb.le) (Nat.cast_nonneg n))
  rw [u6s]
  apply (div_le_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr (hc.trans hcb)))).mpr
  nlinarith
end PoincareMT.Generalized.asS
end
section
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace PoincareMT.k6
open Proofs.M09
variable {E : Type*} [Qs E] [Qy ℝ E]
theorem vD8 {f g : ℝ → E} {a b s : ℝ}
    (hf : Qg f (Icc a b)) (hg : Qg g (Icc a b))
    (hdf : Ja ℝ f (Ioo a b)) (hdg : Ja ℝ g (Ioo a b))
    (hEf : MemLp (deriv f) 2 (volume.restrict (Icc a b)))
    (hEg : MemLp (deriv g) 2 (volume.restrict (Icc a b)))
    (heq : f b = g b) (hs : s ∈ Icc a b) :
    ‖g s - f s‖ ^ 2 ≤ 2 * (b - s) *
      ((∫ t in a..b, ‖deriv f t‖ ^ 2) + ∫ t in a..b, ‖deriv g t‖ ^ 2) := by
  have hF := jFN hf hdf hEf hs
  have hG := jFN hg hdg hEg hs
  have adp : ‖g s - f s‖ ≤ ‖g b - g s‖ + ‖f b - f s‖ := by
    calc
      _ ≤ ‖g s - g b‖ + ‖g b - f s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := by rw [norm_sub_rev (g s) (g b), ← heq]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr adp
  nlinarith [sq_nonneg (‖g b - g s‖ - ‖f b - f s‖)]
theorem vD9 {f g : ℝ → E} {b d s K : ℝ}
    (hd : 0 < d) (hK : 0 ≤ K)
    (hKb : ∀ r ∈ Icc (-1 : ℝ) 1, ‖deriv bvQ r‖ ≤ K)
    (hf : Qg f (Icc (b - 2 * d) b))
    (hg : Qg g (Icc (b - 2 * d) b))
    (hdf : Ja ℝ f (Ioo (b - 2 * d) b))
    (hdg : Ja ℝ g (Ioo (b - 2 * d) b))
    (hEf : MemLp (deriv f) 2 (volume.restrict (Icc (b - 2 * d) b)))
    (hEg : MemLp (deriv g) 2 (volume.restrict (Icc (b - 2 * d) b)))
    (heq : f b = g b) (hs : s ∈ Ioo (b - 2 * d) (b - d)) :
    ‖deriv (bAF f g (b - 3 * d / 2) (d / 2)) s‖ ^ 2 ≤
      12 * (‖deriv f s‖ ^ 2 + ‖deriv g s‖ ^ 2) + (48 * K ^ 2 / d) *
        ((∫ t in (b - 2 * d)..b, ‖deriv f t‖ ^ 2) +
          ∫ t in (b - 2 * d)..b, ‖deriv g t‖ ^ 2) := by
  let e := (∫ t in (b - 2 * d)..b, ‖deriv f t‖ ^ 2) +
    ∫ t in (b - 2 * d)..b, ‖deriv g t‖ ^ 2
  have hpos : b - 2 * d ≤ b := by linarith
  have he : 0 ≤ e := add_nonneg
    (intervalIntegral.integral_nonneg hpos (fun _ _ => sq_nonneg _))
    (intervalIntegral.integral_nonneg hpos (fun _ _ => sq_nonneg _))
  have hsb : s ∈ Ioo (b - 2 * d) b := ⟨hs.1, by linarith [hs.2]⟩
  have hdiff := vD8 hf hg hdf hdg hEf hEg heq
    (Ioo_subset_Icc_self hsb)
  have hdiff' : ‖g s - f s‖ ^ 2 ≤ 4 * d * e :=
    hdiff.trans (mul_le_mul_of_nonneg_right (by linarith [hs.1]) he)
  have hbound := vDJ f g (by linarith : 0 < d / 2) hK hKb
    (show s ∈ Icc (b - 3 * d / 2 - d / 2) (b - 3 * d / 2 + d / 2) from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    ((hdf s hsb).differentiableAt (isOpen_Ioo.mem_nhds hsb))
    ((hdg s hsb).differentiableAt (isOpen_Ioo.mem_nhds hsb))
  have hterm := mul_le_mul_of_nonneg_left hdiff' (by positivity : 0 ≤ 3 * (K / (d / 2)) ^ 2)
  have hcancel : 3 * (K / (d / 2)) ^ 2 * (4 * d * e) = (48 * K ^ 2 / d) * e := by
    field_simp [hd.ne']
    ring
  rw [hcancel] at hterm
  change _ ≤ 12 * (‖deriv f s‖ ^ 2 + ‖deriv g s‖ ^ 2) + (48 * K ^ 2 / d) * e
  nlinarith [sq_nonneg ‖deriv g s‖]
end PoincareMT.k6
end
section
open Filter
open scoped ContDiff Topology
namespace PoincareMT.k6
open PoincareMT.Proofs.M09
variable {E : Type*} [Qs E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
set_option maxHeartbeats 800000 in
theorem vDG
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ × E → ℝ) (U : Set (ℝ × E))
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hR : ContDiffOn ℝ ∞ R U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v)
    (hsym : ∀ z ∈ U, ∀ v w : E, G z v w = G z w v)
    (q Y : ℝ → E) (s : ℝ) (hz : (s, q s) ∈ U)
    (hq : DifferentiableAt ℝ q s) (hq2 : DifferentiableAt ℝ (deriv q) s)
    (hY : DifferentiableAt ℝ Y s) (hY2 : DifferentiableAt ℝ (deriv Y) s)
    (zW : deriv (deriv q) s = (aWu G R (s, (q s, deriv q s))).2)
    (aj7 : deriv (deriv Y) s =
      (fderiv ℝ (aWu G R) (s, (q s, deriv q s))
        (0, (Y s, deriv Y s))).2) (W : E) :
    let C := a36 G
    let P : E → E →L[ℝ] ℝ := fun x =>
      (fderiv ℝ R (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
    let d : ℝ → E := fun r => deriv Y r + C (r, q r) (deriv q r) (Y r)
    G (s, q s) (deriv d s + C (s, q s) (deriv q s) (d s)) W -
      M08.gzX (G (s, q s)) (C (s, q s))
        ((fderiv ℝ C (s, q s)).comp (ContinuousLinearMap.inr ℝ ℝ E))
        (fderiv ℝ C (s, q s) (1, 0)) ((2 * s ^ 2) • P (q s))
        ((2 * s ^ 2) • fderiv ℝ P (q s)) (deriv q s) (Y s) W +
      fderiv ℝ G (s, q s) (1, 0) (d s) W = 0 := by
  let C := a36 G
  let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun x => fderiv ℝ G (s, x) (1, 0)
  let P : E → E →L[ℝ] ℝ := fun x =>
    (fderiv ℝ R (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let d : ℝ → E := fun r => deriv Y r + C (r, q r) (deriv q r) (Y r)
  have hC : DifferentiableAt ℝ C (s, q s) :=
    ((dCx G U hU hG hpos).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hCs : ∀ᶠ z in 𝓝 (s, q s), ∀ v w, C z v w = C z w v := by
    filter_upwards [hU.mem_nhds hz] with z hz'
    intro v w
    exact fQv G z
      ((hG.contDiffAt (hU.mem_nhds hz')).differentiableAt (by simp))
      (by filter_upwards [hU.mem_nhds hz'] with z' hz''; exact hsym z' hz'') v w
  have hcomm := lv4 C q Y s hC hCs hq hq2 hY hY2
  dsimp only at hcomm
  rw [zW, aj7] at hcomm
  have hlin := lv5 G R U hU hG hR
    hpos hsym s (q s) hz (deriv q s) (Y s) (deriv Y s) W
  dsimp only at hlin
  rw [← hcomm] at hlin
  have htime := vEk G U hU hG hpos hsym s (q s) hz
    (Y s) (deriv q s) W
  dsimp only at htime
  rw [htime] at hlin
  have vEl := c1v C (s, q s) hC hCs (1, 0) (deriv q s) (Y s)
  dsimp only
  rw [M08.jFU, M08.lv6]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    smul_apply, smul_eq_mul, map_add, map_sub, add_apply, sub_apply] at hlin ⊢
  rw [vEl] at hlin
  linear_combination hlin
end PoincareMT.k6
end
section
open Set
open scoped ContDiff
universe u
namespace PoincareMT.k6
variable {E F : Type u} [Qs E] [Qy ℝ E]
  [Qs F] [Qy ℝ F] {C : Set ℝ}
def o0n (f : ℝ × E → F) (hf : Qg f (C ×ˢ univ)) : C(C × E, F) :=
  ⟨fun z => f (z.1.val, z.2), hf.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨z.1.property, mem_univ _⟩)⟩
def b9R [CompactSpace C] (f : ℝ × E → F)
    (hf : Qg f (C ×ˢ univ)) : C(C, E) → C(C, F) :=
  jFV (o0n f hf)
theorem lwk {D : Set ℝ} {U : Set E} (hU : IsOpen U)
    (f : ℝ × E → F) (hf : Qn ℝ ∞ f (C ×ˢ U)) (hDC : D ⊆ C)
    {t : ℝ} {x : E} (ht : t ∈ D) (hx : x ∈ U) :
    M08.auF D U f (t, x) = M08.auF C U f (t, x) :=
  (M08.bdT hU f (hf.mono (prod_mono hDC Subset.rfl)) ht hx).unique
    (M08.bdT hU f hf (hDC ht) hx)
theorem o0j [CompactSpace C] [FiniteDimensional ℝ E]
    (hC : Qz ℝ C) (f : ℝ × E → F) (hf : Qn ℝ ∞ f (C ×ˢ univ))
    (φ : C(C, E)) :
    HasFDerivAt (b9R f hf.continuousOn)
      (Proofs.M09.dSf
        (b9R (M08.auF C univ f)
          (M08.btF hC isOpen_univ f hf).continuousOn φ)) φ := by
  apply vEr
  intro t x
  exact M08.bdT isOpen_univ f hf t.property (mem_univ x)
theorem vE7 [CompactSpace C] [FiniteDimensional ℝ E]
    (hC : Qz ℝ C) (k : ℕ) (f : ℝ × E → F)
    (hf : Qn ℝ ∞ f (C ×ˢ univ)) :
    Qr ℝ k (b9R f hf.continuousOn) := by
  induction k generalizing F with
  | zero =>
    exact contDiff_zero.mpr (vEq (o0n f hf.continuousOn))
  | succ k ih =>
    have hD := M08.btF hC isOpen_univ f hf
    simp only [Nat.cast_add, Nat.cast_one]
    refine contDiff_succ_iff_hasFDerivAt.mpr
      ⟨fun φ => Proofs.M09.dSf
        (b9R (M08.auF C univ f) hD.continuousOn φ), ?_,
        fun φ => o0j hC f hf φ⟩
    exact (Proofs.M09.c9g (K := C) (E := E) (F := F)).contDiff.comp
      (ih (M08.auF C univ f) hD)
theorem jqK [CompactSpace C] [FiniteDimensional ℝ E]
    (hC : Qz ℝ C) (f : ℝ × E → F) (hf : Qn ℝ ∞ f (C ×ˢ univ)) :
    Qr ℝ ∞ (b9R f hf.continuousOn) :=
  contDiff_infty.mpr fun k => vE7 hC k f hf
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {C : Type v} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {K : mO}
  (e : auf G.e9 (G.oZ.interval K) C)
  (g : aPa e)
private theorem vKm
    {t r : (G.oZ.interval K).Point} {c d : C}
    (ht : t = r) (hc : c = d)
    {v : Qc (𝓡 n) c} {w : Qc (𝓡 n) d}
    (hv : (show EuclideanSpace ℝ (Fin n) from v) = w) :
    HEq (g.abS t c v) (g.abS r d w) := by
  cases ht
  cases hc
  exact heq_of_eq (congrArg (g.abS t c) hv)
theorem vJU
    (t₀ : (G.oZ.interval K).Point) (c₀ : C)
    {F : bY n C K.domain} {iE τ : ℝ} {y : G.Point}
    (A : apa F t₀.val iE c₀)
    (W : Qc (𝓡 n) c₀)
    (p : zH G t₀.val 0 τ (e.tol9 (t₀, c₀)) y)
    (R : agU G p) (hmax : τ < iE)
    (θ : ℝ → (G.oZ.interval K).Point) (hθ₀ : θ 0 = t₀)
    (hθ : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (𝓡∂ 1) θ
      (nU 0 τ) 0)
    (heq : EqOn R.curve (fun s => e.tol9 (θ s, A.wJ W s))
      (nU 0 τ)) :
    ∃ h : R.curve 0 = e.tol9 (t₀, c₀),
      h ▸ R.zP 0 = (2 : ℝ) • g.abS t₀ c₀ W := by
  have hτ : 0 < τ := p.ad4
  have hroot : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hzero : (0 : ℝ) ∈ nU 0 τ := by
    simpa only [nU, Real.sqrt_zero] using
      (show (0 : ℝ) ∈ Icc 0 (Real.sqrt τ) from ⟨le_rfl, hroot.le⟩)
  have hdiff : UniqueDiffWithinAt ℝ (nU 0 τ) 0 := by
    simpa only [nU, Real.sqrt_zero] using
      uniqueDiffOn_Icc hroot 0 ⟨le_rfl, hroot.le⟩
  have hA := (Proofs.M09.dCA A W 0
    ⟨le_rfl, Real.sqrt_pos.mpr (hτ.trans hmax)⟩).mdifferentiableAt (by simp)
  have hv : (show EuclideanSpace ℝ (Fin n) from
      acy (A.wJ W) (nU 0 τ) 0) =
      (2 : ℝ) • W := by
    unfold acy
    rw [mfderivWithin_eq_mfderiv hdiff.uniqueMDiffWithinAt hA]
    exact Proofs.M09.eQZ A W
  have aAA := vKn e g θ (A.wJ W)
    hθ hA.mdifferentiableWithinAt hdiff
  have hsp := vKm e g hθ₀ (A.bFX W) hv
  have abx : HEq (R.zP 0)
      ((2 : ℝ) • g.abS t₀ c₀ W) :=
    (heq_of_eq (d80 R hzero)).trans
      ((d9d heq hzero).trans
        ((heq_of_eq aAA).trans (hsp.trans
          (heq_of_eq ((g.abS t₀ c₀).map_smul (2 : ℝ) W)))))
  have hbase : R.curve 0 = e.tol9 (t₀, c₀) := by
    simpa only [hθ₀, A.bFX] using heq hzero
  exact ⟨hbase, eq_of_heq ((eqRec_heq hbase (R.zP 0)).trans abx)⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
open Proofs.M09
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
  (α β : ℝ → G.Point) (x₀ : G.jN.wA b)
theorem vIu {U : Set G.Point} (hU : IsOpen U)
    (hlift : ContMDiffOn (gI n) (gI n) ∞ lift U)
    {T a d s : ℝ}
    (hα : ContMDiffAt (𝓘(ℝ, ℝ)) (gI n) 1 α s)
    (hβ : ContMDiffAt (𝓘(ℝ, ℝ)) (gI n) 1 β s)
    (hαU : α s ∈ U) (hβU : β s ∈ U)
    (hmem : bAF (fun t => (lift (α t)).2.val)
      (fun t => (lift (β t)).2.val) a d s ∈ G.jN.wA b)
    (lB : (lift (β s)).1.val = T - s) :
    let v := bAF (fun t => (lift (α t)).2.val)
      (fun t => (lift (β t)).2.val) a d
    aD5 G (cbl b lift α β a d)
      (aEb G (cbl b lift α β a d)) s =
      bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
        (s, v s) (deriv v s) (deriv v s) / 2 +
      cgH b (fun t => (lift (β t)).1) x₀ (s, v s) := by
  dsimp only
  have hA := (((hlift _ hαU).contMDiffAt (hU.mem_nhds hαU)).of_le (by simp)).comp s hα
  have hB := (((hlift _ hβU).contMDiffAt (hU.mem_nhds hβU)).of_le (by simp)).comp s hβ
  have hAv : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓡 n) 1 (fun t => (lift (α t)).2.val) s :=
    contMDiff_subtype_val.contMDiffAt.comp s hA.snd
  have hBv : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓡 n) 1 (fun t => (lift (β t)).2.val) s :=
    contMDiff_subtype_val.contMDiffAt.comp s hB.snd
  have hχ : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1
      (fun t => bvQ ((t - a) / d)) s :=
    ((gAs.of_le (by simp)).comp
      ((contDiff_id.sub contDiff_const).div_const d)).contMDiff.contMDiffAt
  have hshift := hχ.smul (hBv.sub hAv)
  have oD := ((((G.jN.wA b).dCp _ hmem).contMDiffAt
    ((G.jN.wA b).d84.mem_nhds hmem)).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).comp s (hA.snd.prodMk hshift)
  have hv := hAv.add hshift
  have heq : (fun t => ((G.jN.wA b).bCZ (lift (α t)).2
      (bvQ ((t - a) / d) •
        ((lift (β t)).2.val - (lift (α t)).2.val))).val) =ᶠ[𝓝 s]
      bAF (fun t => (lift (α t)).2.val)
        (fun t => (lift (β t)).2.val) a d := by
    filter_upwards [hv.continuousAt.preimage_mem_nhds
      ((G.jN.wA b).isOpen.mem_nhds hmem)] with t ht
    exact (G.jN.wA b).dCm ht
  have hden := oYw b (fun t => (lift (β t)).1) x₀
    (fun t => (G.jN.wA b).bCZ (lift (α t)).2
      (bvQ ((t - a) / d) • ((lift (β t)).2.val - (lift (α t)).2.val)))
    (hB.fst.mdifferentiableAt (by simp)) (oD.mdifferentiableAt (by simp)) lB
  unfold cbl
  simpa only [heq.eq_of_nhds, heq.deriv_eq] using hden
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b)
  (α β : ℝ → G.Point)
noncomputable def cmF (c r d s : ℝ) : G.Point :=
  if s < c - r then α s else if c ≤ s then β s else
    cbl b lift α β (c - 3 * d / 2) (d / 2) s
theorem ijP {c r d s : ℝ} (hs : s ∈ Ico (c - r) c) :
    cmF b lift α β c r d s =
      cbl b lift α β (c - 3 * d / 2) (d / 2) s := by
  simp only [cmF, if_neg (not_lt.mpr hs.1), if_neg (not_le.mpr hs.2)]
theorem lxB {c r d : ℝ} (hd : 0 < d)
    (hα : ∀ s ∈ Icc (c - r) c,
      (G.jN.cylinder b).tol9 (lift (α s)) = α s)
    (htime : ∀ s ∈ Icc (c - r) c, (lift (α s)).1 = (lift (β s)).1)
    {s : ℝ} (hs : s ≤ c - 2 * d) :
    cmF b lift α β c r d s = α s := by
  by_cases hl : s < c - r
  · simp only [cmF, if_pos hl]
  have hsI : s ∈ Ico (c - r) c := ⟨le_of_not_gt hl, by linarith⟩
  rw [ijP b lift α β hsI]
  exact vII b lift α β (by linarith) (by linarith)
    (hα s ⟨hsI.1, hsI.2.le⟩) (htime s ⟨hsI.1, hsI.2.le⟩)
theorem lxC {c r d : ℝ} (hd : 0 < d) (hdr : 2 * d < r)
    (hβ : ∀ s ∈ Icc (c - r) c,
      (G.jN.cylinder b).tol9 (lift (β s)) = β s)
    {s : ℝ} (hs : c - d ≤ s) :
    cmF b lift α β c r d s = β s := by
  have hleft : ¬s < c - r := by linarith
  by_cases hright : c ≤ s
  · simp only [cmF, if_neg hleft, if_pos hright]
  have hsI : s ∈ Ico (c - r) c := ⟨le_of_not_gt hleft, lt_of_not_ge hright⟩
  rw [ijP b lift α β hsI]
  exact vIJ b lift α β (by linarith) (by linarith)
    (hβ s ⟨hsI.1, hsI.2.le⟩)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
theorem vFs (R : agU G p)
    (α : ℝ → G.Point) (heq : EqOn R.curve α (nU a b))
    {s : ℝ} (hs : s ∈ nU a b)
    (hα : Qi (𝓘(ℝ, ℝ)) (gI n) α s)
    (j : G.jN.index)
    (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
      G.jN.wA j)
    (hlift : Qi (gI n) (gI n) lift (α s))
    (hrec : α =ᶠ[𝓝 s] fun t => (G.jN.cylinder j).tol9 (lift (α t))) :
    HEq (R.zP s) ((G.jN.metric j).abS
      (lift (α s)).1 (lift (α s)).2 (deriv (fun t => (lift (α t)).2.val) s)) := by
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4) s hs
  have hv := d9d (G := G) heq hs
  rw [fQr R Subset.rfl hs hC] at hv
  have adD : bcs G α (nU a b) s =
      aEb G α s := by
    exact congrArg (fun L : ℝ →L[ℝ] ahC n =>
      G.e9.aou (α s) (L (1 : ℝ)))
        (mfderivWithin_eq_mfderiv hC.uniqueMDiffWithinAt hα)
  rw [adD] at hv
  have hg := gz9 j (hlift.comp s hα) hrec (1 : ℝ)
  rw [fderiv_apply_one_eq_deriv] at hg
  exact hv.trans hg
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem fPZ {x y : G.Point} (h : x = y)
    {v : G.Horizontal x} {w : G.Horizontal y} (hv : HEq v w) :
    G.e9.q8.inner x v v = G.e9.q8.inner y w w := by
  cases h
  cases hv
  rfl
theorem lud
    (j5 : aaM.{u} n)
    {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
    (R : agU G p) :
    Qn ℝ ∞ (bI0 R) (nU a b) := by
  apply (ijf j5
    (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.akW p.ad4))
    (R.smooth.mono R.adn)).congr
  intro s hs
  simp only [bI0, a4q,
    d80 R hs, bcs,
    nU]
theorem vGr
    {T₁ T₂ a b c d : ℝ} {x₁ y₁ x₂ y₂ : G.Point}
    {p : zH G T₁ a b x₁ y₁} {q : zH G T₂ c d x₂ y₂}
    (R : agU G p) (S : agU G q) {K : Set ℝ}
    (hKR : K ⊆ nU a b) (hKS : K ⊆ nU c d)
    (heq : EqOn R.curve S.curve K) {s : ℝ} (hs : s ∈ K)
    (hK : UniqueDiffWithinAt ℝ K s) : bI0 R s = bI0 S s := by
  have hv := jFo R S hKR hKS heq hs hK
  have hinner := fPZ (G := G) (heq hs) hv
  unfold bI0
  rw [hinner, heq hs]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {K : mO} {T : ayA K}
  {C : Type v} [Qb C]
  [Qd (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  {e : aFv G.e9 T C}
  {g : aX3 e} {c : a82 g.metric}
  (H : c0J G.wC g c)
include H
theorem vyJ (t : T.Point) (x : C) :
    (c t.val).z6 x =
      (G.wC.at1 t.val).z6
        (aFR e G.slices t x) :=
  eQn (c t.val) (G.wC.at1 t.val)
    isOpen_univ (H.cH7 t).contMDiff.contMDiffOn
    (fun y _ a b => (H.dnl t y a b).symm) (mem_univ x)
theorem vyI
    (hscalar : Qo (gI n) 𝓘(ℝ) ∞
      (afA G.wC)) (t : T.Point) (x : C) :
    (c t.val).laplacian (c t.val).aF x =
      (G.wC.at1 t.val).laplacian
        (G.wC.at1 t.val).aF
        (aFR e G.slices t x) := by
  let : Qd (Qa ℝ (Fin n)) (G.slices t.val).Point :=
    (G.slices t.val).chartedSpace
  let f := aFR e G.slices t
  let D := G.wC.at1 t.val
  have luu : Qo (𝓡 n) 𝓘(ℝ) ∞ D.aF := by
    have hi : Qo (𝓡 n) (gI n) ∞
        (Subtype.val : (G.slices t.val).Point → G.Point) :=
      (G.slices t.val).aBh
    have hs := hscalar.comp hi
    have heq : afA G.wC ∘
        (Subtype.val : (G.slices t.val).Point → G.Point) = D.aF := by
      funext q
      exact ic4 G.wC q.val q.property
    rwa [heq] at hs
  have heq : (c t.val).aF = D.aF ∘ f := by
    funext y
    exact (H.scalar_eq t y).trans
      (ic4 G.wC _ (e.asE (t, y)))
  have hinv (y : C) : (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible := by
    rw [← (H.cH7 t).mfderivToContinuousLinearEquiv_coe (by simp) y]
    exact ContinuousLinearMap.isInvertible_equiv
  rw [heq]
  exact (c t.val).b89 D
    ((H.cH7 t).contMDiff x) (Eventually.of_forall hinv)
    (Eventually.of_forall (fun y a b => (H.dnl t y a b).symm))
    (luu (f x))
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vxr {T τ : ℝ}
    (q : (G.slices (T - τ)).Point) (f : G.Point → ℝ)
    (hf : Jb (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun r : (G.slices (T - τ)).Point => f r.val) q)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal q.val))
    (hb : ∀ i j, G.e9.q8.inner q.val (b i) (b j) =
      if i = j then 1 else 0) :
    (G.wC.at1 (T - τ)).laplacian (fun r => f r.val) q =
      ∑ i, baM G q f (b i) (b i) := by
  let : Qd (Qa ℝ (Fin n)) (G.slices (T - τ)).Point :=
    (G.slices (T - τ)).chartedSpace
  let : Bundle.RiemannianBundle
      (Qc (𝓡 n) : (G.slices (T - τ)).Point → Type _) :=
    ⟨(G.slices (T - τ)).abN.toRiemannianMetric⟩
  let bs := b.map ((G.slices (T - τ)).aoE q).symm.toLinearEquiv
  have hbs : Orthonormal ℝ bs := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change (G.slices (T - τ)).abN.inner q (bs i) (bs j) = _
    rw [(G.slices (T - τ)).ahN]
    simpa only [bs, Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.apply_symm_apply] using hb i j
  simpa only [Module.Basis.coe_toOrthonormalBasis, bs, Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, baM] using
    oXI (G.wC.at1 (T - τ))
      (fun r => f r.val) q hf (bs.toOrthonormalBasis hbs)
theorem vxs {T a τ : ℝ} (x : G.Point) :
    (fun q : (G.slices (T - τ)).Point => azw G T a x q.val) =
      (fun q : (G.slices (T - τ)).Point => aQx G T a τ x q.val) := by
  funext q
  unfold azw
  rw [q.property]
  congr 1
  ring
theorem jEK {T a τ : ℝ}
    (x : G.Point) (q : (G.slices (T - τ)).Point)
    (hf : Jb (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun r : (G.slices (T - τ)).Point => azw G T a x r.val) q)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal q.val))
    (hb : ∀ i j, G.e9.q8.inner q.val (b i) (b j) =
      if i = j then 1 else 0) :
    ct6 (T := T) (τ₁ := a) G x q =
      ∑ i, baM G q (azw G T a x) (b i) (b i) := by
  have h := vxr q (azw G T a x) hf b hb
  rw [vxs] at h
  exact h
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ}
theorem vJk
    (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    (E : acB G T ((G.jN.cylinder b).tol9 (t₀, x₀)))
    {Z : G.Horizontal ((G.jN.cylinder b).tol9 (t₀, x₀))}
    {S d : ℝ} (hS : 0 < S) (hd : 0 < d) (hdS : d ≤ S)
    (akt : (Z, S) ∈ E.domain)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc 0 d))
    (hrec : ∀ s ∈ Icc 0 d, (G.jN.cylinder b).tol9 (β s) = E.gamma Z s)
    (hzero : β 0 = (t₀, x₀)) :
    derivWithin (fun s => (β s).2.val) (Icc 0 d) 0 =
      (2 : ℝ) • ((G.jN.metric b).abS t₀ x₀).symm Z := by
  let R := E.adZ Z S akt hS
  have hsub : Icc 0 d ⊆ nU 0 (S ^ 2) := by
    rw [nU, Real.sqrt_zero, Real.sqrt_sq hS.le]
    exact Icc_subset_Icc le_rfl hdS
  have vJl (s : ℝ) (hs : s ∈ Icc 0 d) :
      (G.jN.cylinder b).tol9 (β s) = R.curve s :=
    (hrec s hs).trans (cmx E Z akt hS (hsub hs)).symm
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hv := fii b R hsub hβ vJl h0
    (uniqueDiffOn_Icc hd 0 h0)
  rw [hzero] at hv
  obtain ⟨hstart, oC⟩ := E.eO0 Z S akt hS
  have hi : HEq (R.zP 0) ((2 : ℝ) • Z) :=
    (eqRec_heq hstart (R.zP 0)).symm.trans (heq_of_eq oC)
  apply ((G.jN.metric b).abS t₀ x₀).injective
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  exact eq_of_heq (hv.symm.trans hi)
theorem vJm {x : G.Point}
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (b : G.jN.index)
    (β : G.Horizontal x → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b) (W : G.Horizontal x) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    MDifferentiableAt (𝓘(ℝ, G.Horizontal x)) (gI n) β Z →
    (fun A => E.gamma A s) =ᶠ[𝓝 Z]
      (fun A => (G.jN.cylinder b).tol9 (β A)) →
    HEq (E.differential Z s hs W)
      ((G.jN.metric b).abS (β Z).1 (β Z).2
        (fderiv ℝ (fun A => (β A).2.val) Z W)) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  dsimp only
  intro hβ hrec
  have hp : G.e9.aou (E.gamma Z s)
      (mfderiv (𝓘(ℝ, G.Horizontal x)) (gI n)
        (fun A => E.gamma A s) Z W) = E.differential Z s hs W := by
    change G.e9.aou (E.gamma Z s)
      (dof G E.gamma s Z W) = E.differential Z s hs W
    rw [← E.d8Y Z s hs W]
    exact G.e9.bIL _ _
  exact (heq_of_eq hp).symm.trans (gz9 b hβ hrec W)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem vAE
    (jo : kD.{u}) (D : aO g) (q : M)
    (A : TangentSpace (𝓡 n) q) {ι : Type*} [Fintype ι] :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) q),
      (∑ i, aOD D q (e i) A (e i)) =
        mvfderiv (𝓡 n) D.aF q A / 2 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro e
  rw [Proofs.M09.luU jo D q A e]
  have h := Proofs.M09.luV jo D q
    (M04.jy4 D q) A
  linarith
noncomputable def gzD (D : aO g) (q : M) (s : ℝ)
    (A Y W : Qc (𝓡 n) q) : ℝ :=
  g.inner q W W + D.jW q Y A A Y +
    2 * s ^ 2 * D.k8 D.aF q Y Y -
    4 * s * aOD D q Y A Y +
    2 * s * aOD D q A Y Y
theorem vAF (jo : kD.{u})
    (D : aO g) (q : M) (s : ℝ) (A : TangentSpace (𝓡 n) q) (f fp : ℝ) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) q),
      (∑ i, gzD D q s A (f • e i)
        (fp • e i - (2 * s * f) • Proofs.M09.cmz jo D q (e i))) =
      (n : ℝ) * fp ^ 2 - 4 * s * f * fp * D.aF q +
        f ^ 2 * (4 * s ^ 2 * D.z6 q +
          2 * s ^ 2 * D.laplacian D.aF q - D.e4 q A A) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro e
  let L := Proofs.M09.cmz jo D q
  have hf := Proofs.M09.b1D jo D
  obtain ⟨H, hH⟩ := lt1 D D.aF q (hf q)
  have dw9 (v : TangentSpace (𝓡 n) q) :
      D.k8 D.aF q (f • v) (f • v) =
        f ^ 2 * D.k8 D.aF q v v := by
    rw [hH, hH]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hone (i : Fin n) : g.inner q (e i) (e i) = 1 := e.inner_eq_one i
  have hnorm (i : Fin n) :
      g.inner q (fp • e i - (2 * s * f) • L (e i))
        (fp • e i - (2 * s * f) • L (e i)) =
      fp ^ 2 - 4 * s * f * fp * D.e4 q (e i) (e i) +
        4 * s ^ 2 * f ^ 2 * g.inner q (L (e i)) (L (e i)) := by
    have hsym : g.inner q (e i) (L (e i)) = g.inner q (L (e i)) (e i) := g.symm q _ _
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hone, hsym,
      Proofs.M09.gzU, L]
    ring
  have m5 := Proofs.M09.jFi jo D q e
  have bPh := Proofs.M09.luW jo D q e
  have hR := Proofs.M09.luX jo D q A e
  have ibN := oXI D D.aF q (hf q) e
  have hDiv := vAE jo D q A e
  have luY := Proofs.M09.luZ jo D q A e
  unfold gzD
  change (∑ i, (g.inner q (fp • e i - (2 * s * f) • L (e i))
      (fp • e i - (2 * s * f) • L (e i)) + D.jW q (f • e i) A A (f • e i) +
      2 * s ^ 2 * D.k8 D.aF q (f • e i) (f • e i) -
      4 * s * aOD D q (f • e i) A (f • e i) +
      2 * s * aOD D q A (f • e i) (f • e i))) = _
  simp_rw [hnorm, Proofs.M09.jFj jo D, dw9,
    Proofs.M09.jFk jo D,
    Proofs.M09.jFl jo D]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [m5, bPh, hR, ← ibN, hDiv, luY]
  ring
theorem vxj (jo : kD.{u})
    (D : aO g) (q : M) (s : ℝ) (A : TangentSpace (𝓡 n) q) (f fp : ℝ) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) q))
      (W : Fin n → TangentSpace (𝓡 n) q),
      (∀ i v, g.inner q (W i) v = fp * g.inner q (e i) v -
        2 * s * f * D.e4 q (e i) v) →
      (∑ i, gzD D q s A (f • e i) (W i)) =
      (n : ℝ) * fp ^ 2 - 4 * s * f * fp * D.aF q +
        f ^ 2 * (4 * s ^ 2 * D.z6 q +
          2 * s ^ 2 * D.laplacian D.aF q - D.e4 q A A) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro e W hW
  have heq (i : Fin n) :
      W i = fp • e i - (2 * s * f) • Proofs.M09.cmz jo D q (e i) := by
    apply ext_inner_right ℝ
    intro v
    change g.inner q (W i) v = _
    simp only [hW, inner_sub_left, real_inner_smul_left]
    exact congrArg (fun r => fp * g.inner q (e i) v - 2 * s * f * r)
      (Proofs.M09.gzU jo D q (e i) v).symm
  simp_rw [heq]
  exact vAF jo D q s A f fp e
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem vB0 {p q : G.Point} (h : p = q)
    (A : G.Horizontal x →L[ℝ] G.Horizontal p) (B : G.Horizontal x →L[ℝ] G.Horizontal q)
    (heq : ∀ W, HEq (A W) (B W)) : Function.Bijective A ↔ Function.Bijective B := by
  cases h
  have hAB : A = B := ContinuousLinearMap.ext (fun W => eq_of_heq (heq W))
  rw [hAB]
theorem oXO (E : acB G T x)
    (b : G.jN.index) {U : Set (G.Horizontal x)} (hU : IsOpen U) {C : Set ℝ}
    (β : G.Horizontal x × ℝ →
      (G.oZ.interval (G.jN.interval b)).Point × G.jN.wA b)
    (hrec : ∀ z ∈ U ×ˢ C, (G.jN.cylinder b).tol9 (β z) = E.gamma z.1 z.2)
    {Z : G.Horizontal x} (hZ : Z ∈ U) {s : ℝ} (hs : s ∈ C)
    (akt : (Z, s) ∈ E.domain) (hbij : Function.Bijective (E.differential Z s akt)) :
    let metric := G.e9.q8.toRiemannianMetric
    letI : NormedAddCommGroup (G.Horizontal x) :=
      (metric.toCore x).toNormedAddCommGroupOfTopology
        (metric.continuousAt x) (metric.isVonNBounded x)
    letI : InnerProductSpace ℝ (G.Horizontal x) :=
      .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
    letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
      ⟨metric⟩
    ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ)))
      (gI n) ∞ β (U ×ˢ C) →
    Function.Bijective (fderiv ℝ (fun W => (β (W, s)).2.val) Z) := by
  let metric := G.e9.q8.toRiemannianMetric
  let : NormedAddCommGroup (G.Horizontal x) :=
    (metric.toCore x).toNormedAddCommGroupOfTopology
      (metric.continuousAt x) (metric.isVonNBounded x)
  let : InnerProductSpace ℝ (G.Horizontal x) :=
    .ofCoreOfTopology (metric.toCore x) (metric.continuousAt x) (metric.isVonNBounded x)
  let : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) := ⟨metric⟩
  change ContMDiffOn ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ)))
    (gI n) ∞ β (U ×ˢ C) →
      Function.Bijective (fderiv ℝ (fun W => (β (W, s)).2.val) Z)
  intro hβ
  have hp : ContMDiffOn (𝓘(ℝ, G.Horizontal x)) (gI n) ∞
      (fun W => β (W, s)) U :=
    hβ.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hW => ⟨hW, hs⟩)
  have hβs := (hp.contMDiffAt (hU.mem_nhds hZ)).mdifferentiableAt (by simp)
  have hlocal : (fun W => E.gamma W s) =ᶠ[𝓝 Z]
      fun W => (G.jN.cylinder b).tol9 (β (W, s)) :=
    eventually_nhds_iff.mpr ⟨U, fun W hW => (hrec (W, s) ⟨hW, hs⟩).symm, hU, hZ⟩
  let K := (G.jN.metric b).abS (β (Z, s)).1 (β (Z, s)).2
  let D := fderiv ℝ (fun W => (β (W, s)).2.val) Z
  have hcomp (W : G.Horizontal x) : HEq (E.differential Z s akt W) (K (D W)) := by
    have h := gz9 b hβs hlocal W
    change HEq (G.e9.aou (E.gamma Z s)
      (dof G E.gamma s Z W)) (K (D W)) at h
    rw [← E.d8Y Z s akt W] at h
    exact (heq_of_eq (G.e9.bIL _
      (E.differential Z s akt W)).symm).trans h
  have hKD : Function.Bijective (K.toContinuousLinearMap.comp D) :=
    (vB0 (hrec (Z, s) ⟨hZ, hs⟩).symm
      (E.differential Z s akt) (K.toContinuousLinearMap.comp D) hcomp).mp hbij
  exact (Function.Bijective.of_comp_iff' K.bijective D).mp hKD
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem dox {q r : G.Point} (h : q = r)
    {a : G.Horizontal q} {b : G.Horizontal r} (hab : a.val = b.val) : HEq a b := by
  cases h
  exact heq_of_eq (Subtype.ext hab)
private theorem vBe {q r : G.Point} (h : q = r)
    {A V W : G.Horizontal q} {A' V' W' : G.Horizontal r}
    (hA : HEq A A') (hV : HEq V V') (hW : HEq W W') (s : ℝ) :
    G.e9.q8.inner q A W -
        (1 / 2 : ℝ) * aKR G q W.val +
        (1 / (2 * s) : ℝ) * G.e9.q8.inner q V W +
        2 * arB G.wC q V W =
      G.e9.q8.inner r A' W' -
        (1 / 2 : ℝ) * aKR G r W'.val +
        (1 / (2 * s) : ℝ) * G.e9.q8.inner r V' W' +
        2 * arB G.wC r V' W' := by
  cases h
  cases hA
  cases hV
  cases hW
  rfl
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
  (b : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b) (η : ℝ → Qa ℝ (Fin n))
theorem vA6 (x₀ : G.jN.wA b)
    (v8 : ao8.{0} n) (j5 : aaM.{u} n)
    (E : ahK G p.curve (Ioo τ₁ τ₂) p.zP)
    {U : Set G.Point} (hU : IsOpen U)
    (hlift : Qf (gI n) (gI n) ∞ lift U)
    (hright : ∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q)
    (hη : Qr ℝ ∞ η) (hsupp : tsupport η ⊆ Ioo τ₁ τ₂)
    (fQi : ∀ t ∈ tsupport η, p.curve t ∈ U)
    {s d : ℝ} (hs : s ∈ Ioo τ₁ τ₂) (hsrc : p.curve s ∈ U)
    (atM : ∀ W : G.Horizontal (p.curve s), cRR G p E s W = 0)
    (hdensity : Qu
      (fun v => aD5 G (bhw p b lift η v)
        (aEb G (bhw p b lift η v)) s) d 0) :
    Qu (fun t =>
      bTo (G.jN.wA b) (G.jN.metric b).metric T x₀
        (t, (lift (p.curve t)).2.val) (deriv (fun r => (lift (p.curve r)).2.val) t) (η t)) d s := by
  have gz1 : ∀ t ∈ tsupport η,
      (G.jN.cylinder b).tol9 (lift (p.curve t)) = p.curve t :=
    fun t ht => hright _ (fQi t ht)
  obtain ⟨r, hr, hshift⟩ :=
    jFw p b lift η hU hlift hη hsupp fQi
  let P := Ioo (-r) r
  have hP : IsOpen P := isOpen_Ioo
  have hzero : (0 : ℝ) ∈ P := ⟨neg_lt_zero.mpr hr, hr⟩
  let α := fun z : ℝ × ℝ => bhw p b lift η z.2 z.1
  have hα : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ α
      (Ioo τ₁ τ₂ ×ˢ P) :=
    oY4 p b lift η
      (oY1 p E) hU hlift hright hη fQi hshift
  have lB : ∀ z ∈ Ioo τ₁ τ₂ ×ˢ P, G.e9.rW (α z) = T - z.1 := by
    intro z hz
    exact jE8 p b lift η
      (fun t ht => ((G.jN.cylinder b).asE (lift (p.curve t))).symm.trans
        (congrArg G.e9.rW (gz1 t ht))) (Ioo_subset_Icc_self hz.1) z.2
  have hbase : p.curve = fun t => α (t, 0) :=
    (funext (jE7 p b lift η gz1)).symm
  have aev : ∀ t ∈ Ioo τ₁ τ₂,
      HEq (p.zP t) (bfR α t 0) := by
    intro t ht
    apply dox (congrFun hbase t)
    exact (congrArg Subtype.val (eQK p ht)).trans
      (congrArg (fun γ : ℝ → G.Point => (aEb G γ t).val) hbase)
  let EX := eQN E hbase aev
  obtain ⟨W, hW⟩ : ∃ W : G.Horizontal (p.curve s), HEq W (bq3 α s 0) := by
    rw [congrFun hbase s]
    exact ⟨bq3 α s 0, HEq.rfl⟩
  have oY5 := vBe (congrFun hbase s)
    (iiL E hbase aev s) (aev s hs) hW s
  change cRR G p E s W = _ at oY5
  have hpair := vAL v8 j5 isOpen_Ioo hP
    hα lB hs hzero (p.akW.trans_lt hs.1) EX
      (oY5.symm.trans (atM W)) hdensity
  apply hpair.congr_of_eventuallyEq
  have hp := (p.a2Y s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)
  filter_upwards [isOpen_Ioo.mem_nhds hs,
    hp.continuousAt.preimage_mem_nhds (hU.mem_nhds hsrc)] with t ht htU
  exact (oY6 p b lift η x₀
    hU hlift hright fQi ht htU).symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem luP
    (F : ∀ q, G.Horizontal q → G.Horizontal q → G.Horizontal q → ℝ)
    {q r : G.Point} (h : q = r)
    {A D Z : G.Horizontal q} {A' D' Z' : G.Horizontal r}
    (hA : HEq A A') (hD : HEq D D') (hZ : HEq Z Z') : F q A D Z = F r A' D' Z' := by
  cases h
  cases hA
  cases hD
  cases hZ
  rfl
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
theorem lu0
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : ContMDiff (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : ContMDiffOn (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β s) = R.curve s)
    (lB : ∀ s ∈ Icc a c, (β s).1.val = T - s ^ 2)
    (E : ahK G R.curve (nU τ₁ τ₂)
      R.zP)
    {s : ℝ} (hs : s ∈ Icc a c) {Z : G.Horizontal (R.curve s)}
    (w : EuclideanSpace ℝ (Fin n))
    (hZ : HEq Z ((G.jN.metric b).abS (β s).1 (β s).2 w)) :
    let q := fun r => (β r).2.val
    let v := derivWithin q (Icc a c)
    aCy G R E s Z =
      M08.ac9 W.flow T x₀ (s, q s)
        (derivWithin v (Icc a c) s +
          M08.aEa W.flow T x₀ (Icc a c) (s, q s) (v s) (v s)) w -
        M08.auF (Icc a c) (extChartAt (𝓡 n) x₀).target
          (M08.ay9 W.flow T x₀) (s, q s) w +
        M08.aYK (Icc a c) (extChartAt (𝓡 n) x₀).target
          (M08.ac9 W.flow T x₀) (s, q s) (v s) w := by
  dsimp only
  let q := fun r => (β r).2.val
  let v := derivWithin q (Icc a c)
  have hC := uniqueDiffOn_Icc hac
  have htime (r : ℝ) (hr : r ∈ Icc a c) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr]
    exact (β r).1.property
  have hA (r : ℝ) (hr : r ∈ Icc a c) :=
    fii b R hsub hβ hrec hr (hC r hr)
  have hD := dR7 b v8 W T x₀ hβ hrec lB
    (bXg E hsub) v hA hs (hC s hs)
  have hres := cRV E hsub (hC s hs)
    ((R.smooth.mono R.adn s (hsub hs)).mdifferentiableWithinAt (by simp))
  have hD' := (heq_of_eq hres).trans hD
  let φ := fun (z : G.Point) (A D Z : G.Horizontal z) =>
    G.e9.q8.inner z D Z -
      2 * s ^ 2 * aKR G z Z.val +
      4 * s * arB G.wC z A Z
  have ad5 := luP φ (hrec s hs).symm (hA s hs) hD' hZ
  change φ (R.curve s) (R.zP s) _ Z = _
  rw [ad5]
  have hy : (β s).2 ∈ (extChartAt (𝓡 n) x₀).source := by
    rw [extChartAt_source, (G.jN.wA b).bAE]
    exact mem_univ _
  have hval : extChartAt (𝓡 n) x₀ (β s).2 = (β s).2.val := by
    rw [extChartAt_coe]
    rfl
  have hy' : (β s).2.val ∈ (extChartAt (𝓡 n) x₀).target := by
    rw [← hval]
    exact (extChartAt (𝓡 n) x₀).map_source hy
  have aQh := oYY b W v8 hscalar jo T htime
    x₀ (β s).2 hs (β s).1 (lB s hs).symm w
  rw [(M08.bdT (isOpen_extChartAt_target (I := 𝓡 n) x₀) _
    (M08.cRW W.flow jo T x₀ htime) hs hy').fderiv] at aQh
  rw [eua b W T x₀ (β s).2 s (β s).1 (lB s hs).symm, aQh,
    luQ b v8 W jo T hac htime x₀ (β s).2 hs
      (β s).1 (lB s hs).symm]
end PoincareMT.k6
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J) (T : ℝ) (x : M)
noncomputable def cA4 (z : ℝ × Qa ℝ (Fin n)) : ℝ :=
  (F.connection (T - z.1 ^ 2)).aF ((extChartAt (𝓡 n) x).symm z.2)
theorem jFp
    (jo : kD.{u}) {C : Set ℝ}
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    Qn ℝ ∞ (cA4 F T x) (C ×ˢ (extChartAt (𝓡 n) x).target) := by
  have ht : Qf (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => T - z.1 ^ 2)
      (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    (contDiff_const.sub (contDiff_fst.pow 2)).contMDiff.contMDiffOn
  have hq : Qf (𝓘(ℝ, ℝ × Qa ℝ (Fin n))) (𝓡 n) ∞
      (fun z : ℝ × Qa ℝ (Fin n) => (extChartAt (𝓡 n) x).symm z.2)
      (C ×ˢ (extChartAt (𝓡 n) x).target) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) x).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz => hz.2)
  exact ((jo.azp n M J F).comp (ht.prodMk hq)
    (fun z hz => ⟨htime z.1 hz.1, mem_univ _⟩)).contDiffOn
theorem lu6
    (jo : kD.{u}) {C : Set ℝ}
    (htime : ∀ r ∈ C, T - r ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C) (iJ : C ∈ 𝓝 s)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target) :
    M08.auF C (extChartAt (𝓡 n) x).target
      (M08.ay9 F T x) (s, q) =
      (2 * s ^ 2) • M08.aAB (cA4 F T x) (s, q) := by
  have hU := isOpen_extChartAt_target (I := 𝓡 n) x
  have hR := M08.bdT hU (cA4 F T x)
    (jFp F T x jo htime) hs hq
  have hP := M08.bdT hU (M08.ay9 F T x)
    (M08.cRW F jo T x htime) hs hq
  have abK : HasFDerivAt (fun y => M08.ay9 F T x (s, y))
      ((2 * s ^ 2) • M08.auF C (extChartAt (𝓡 n) x).target
        (cA4 F T x) (s, q)) q := hR.const_smul (2 * s ^ 2)
  rw [hP.unique abK, M08.c1s hU _ iJ hq]
theorem vAT
    (jo : kD.{u}) {C : Set ℝ} (hC : Qz ℝ C)
    (htime : ∀ r ∈ C, T - r ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C) (iJ : C ∈ 𝓝 s)
    {q : Qa ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target) :
    M08.auF C (extChartAt (𝓡 n) x).target
      (M08.auF C (extChartAt (𝓡 n) x).target
        (M08.ay9 F T x)) (s, q) =
      (2 * s ^ 2) • fderiv ℝ (fun y => M08.aAB (cA4 F T x) (s, y)) q := by
  have hU := isOpen_extChartAt_target (I := 𝓡 n) x
  have hR := (jFp F T x jo htime).contDiffAt
    (prod_mem_nhds iJ (hU.mem_nhds hq))
  have hD : Qk ℝ ∞
      (fun y => M08.aAB (cA4 F T x) (s, y)) q :=
    ((hR.fderiv_right (m := ∞) (by simp)).comp q
      (contDiffAt_const.prodMk contDiffAt_id)).clm_comp contDiffAt_const
  have hP := M08.bdT hU
    (M08.auF C (extChartAt (𝓡 n) x).target (M08.ay9 F T x))
    (M08.btF hC hU _
      (M08.cRW F jo T x htime)) hs hq
  have heq : (fun y => M08.auF C (extChartAt (𝓡 n) x).target
      (M08.ay9 F T x) (s, y)) =ᶠ[𝓝 q]
      fun y => (2 * s ^ 2) • M08.aAB (cA4 F T x) (s, y) := by
    filter_upwards [hU.mem_nhds hq] with y hy
    exact lu6 F T x jo htime hs iJ hy
  exact hP.unique (((hD.differentiableAt (by simp)).hasFDerivAt.const_smul
    (2 * s ^ 2)).congr_of_eventuallyEq heq)
theorem vAU
    (jo : kD.{u}) {C : Set ℝ} (hC : UniqueDiffOn ℝ C)
    (htime : ∀ r ∈ C, T - r ^ 2 ∈ J) {s : ℝ} (hs : s ∈ C) (iJ : C ∈ 𝓝 s)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ (extChartAt (𝓡 n) x).target)
    (A : EuclideanSpace ℝ (Fin n)) :
    let Γ := Proofs.M09.a36 (M08.ac9 F T x)
    let P := fun y => M08.aAB (cA4 F T x) (s, y)
    M08.cgI F T x C (s, q) A =
      M08.gzX (M08.ac9 F T x (s, q)) (Γ (s, q))
        ((fderiv ℝ Γ (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))))
        (fderiv ℝ Γ (s, q) (1, 0)) ((2 * s ^ 2) • P q)
        ((2 * s ^ 2) • fderiv ℝ P q) A := by
  dsimp only
  unfold M08.cgI
  rw [iiE F T x iJ hq,
    lu6 F T x jo htime hs iJ hq,
    vAT F T x jo hC htime hs iJ hq]
  unfold M08.auF M08.aYK
  rw [vAV F T x iJ hq]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
private theorem dor (V : aoo G p R) :
    IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
theorem eQF (V : aoo G p R)
    {s u : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (hu : u ∈ V.afZ) :
    G.e9.rW (V.wJ s u) = T - s ^ 2 := by
  rw [V.azL s hs u hu]
  apply V.fh9 u hu
  have hs0 := (Real.sqrt_nonneg τ₁).trans hs.1
  constructor
  · nlinarith [Real.sq_sqrt p.akW, Real.sqrt_nonneg τ₁, hs.1]
  · nlinarith [Real.sq_sqrt (p.akW.trans p.ad4.le), hs.2,
      Real.sqrt_nonneg τ₂]
theorem lui (V : aoo G p R)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    Qf (𝓘(ℝ, ℝ)) (gI n) ∞
      (fun u => V.wJ s u) V.afZ :=
  (V.azM.mono V.aA2).comp
    ((contMDiff_const (c := s)).prodMk contMDiff_id).contMDiffOn (fun _ hu => ⟨hs, hu⟩)
theorem oYq (V : aoo G p R)
    {s u : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (hu : u ∈ V.afZ) :
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW
      (V.wJ s u)
      (mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun r => V.wJ s r) u (1 : ℝ))) = 0 := by
  have hγ := ((lui V hs u hu).contMDiffAt
    ((dor V).mem_nhds hu)).mdifferentiableAt (by simp)
  have htime : Qo (gI n) 𝓘(ℝ) ∞ G.e9.rW :=
    G.e9.bdJ
  have ht := (htime.mdifferentiable (by simp)
    (V.wJ s u)).hasMFDerivAt.comp u hγ.hasMFDerivAt
  have hd := ht.hasFDerivAt.hasDerivAt
  have hc : Qu (fun r => G.e9.rW (V.wJ s r)) 0 u := by
    apply (hasDerivAt_const u (T - s ^ 2)).congr_of_eventuallyEq
    filter_upwards [(dor V).mem_nhds hu] with r hr
    exact eQF V hs hr
  exact hd.unique hc
theorem fh5 (V : aoo G p R)
    {s u : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (hu : u ∈ V.afZ) :
    (cmw V s u).val =
      mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun r => V.wJ s r) u (1 : ℝ) := by
  let v : Qc (gI n) (V.wJ s u) :=
    mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun r => V.wJ s r) u (1 : ℝ)
  change (G.e9.aou (V.wJ s u) v).val = v
  rw [G.e9.cRj]
  change v - (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW
    (V.wJ s u) v) • G.e9.ajt (V.wJ s u) = v
  rw [show (show ℝ from mfderiv (gI n) 𝓘(ℝ) G.e9.rW
    (V.wJ s u) v) = 0 from oYq V hs hu,
    zero_smul, sub_zero]
private theorem cIK {q r : G.Point} (h : q = r)
    (v : G.Horizontal r) : (h.symm ▸ v : G.Horizontal q).val = v.val := by
  cases h
  rfl
theorem oYr (V : aoo G p R)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂) :
    b6d V s 0 = (V.a0M s).symm ▸ R.zP s := by
  apply Subtype.ext
  rw [cIK (V.a0M s)]
  have hd := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := gI n)
    (fun r (_ : r ∈ nU τ₁ τ₂) => V.a0M r) hs
  have hv := congrArg (fun L : ℝ →L[ℝ] ahC n => L 1) hd
  unfold b6d
  erw [hv, V.a0M s]
  exact congrArg Subtype.val (d80 R hs).symm
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  (b : G.jN.index)
  {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
    G.jN.wA b} {J : Set ℝ}
theorem dou
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β J) :
    Qn ℝ ∞ (fun s => (β s).2.val) J := by
  have hi : Qo (𝓡 n) (𝓡 n) ∞
      (Subtype.val : G.jN.wA b → Qa ℝ (Fin n)) := contMDiff_subtype_val
  exact (hi.comp_contMDiffOn (fun s hs => (hβ s hs).snd)).contDiffOn
theorem fQd {q : G.Point} {s : ℝ}
    (h : (G.jN.cylinder b).tol9 (β s) = q) (Y : G.Horizontal q) :
    ∃ v : Qa ℝ (Fin n),
      HEq Y ((G.jN.metric b).abS (β s).1 (β s).2 v) := by
  refine ⟨((G.jN.metric b).abS (β s).1 (β s).2).symm (h.symm ▸ Y), ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (eqRec_heq _ _).symm
theorem dR8 {γ : ℝ → G.Point}
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β J)
    (hrec : ∀ s ∈ J, (G.jN.cylinder b).tol9 (β s) = γ s)
    (Y : ∀ s, G.Horizontal (γ s))
    (hY : Qf (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (γ s) (Y s)) J) :
    ∃ f : ℝ → Qa ℝ (Fin n), Qn ℝ ∞ f J ∧
      ∀ s ∈ J, HEq (Y s) ((G.jN.metric b).abS (β s).1 (β s).2 (f s)) := by
  classical
  let f : ℝ → Qa ℝ (Fin n) := fun s =>
    ((G.jN.metric b).abS (β s).1 (β s).2).symm
    (if hs : s ∈ J then (hrec s hs).symm ▸ Y s else 0)
  have aaL (s : ℝ) (hs : s ∈ J) :
      HEq (Y s) ((G.jN.metric b).abS (β s).1 (β s).2 (f s)) := by
    dsimp only [f]
    rw [ContinuousLinearEquiv.apply_symm_apply, dif_pos hs]
    exact (eqRec_heq _ _).symm
  let Y' := fun s => (G.jN.metric b).abS (β s).1 (β s).2 (f s)
  have hY' : Qf (𝓘(ℝ, ℝ))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun s => Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
        ((G.jN.cylinder b).tol9 (β s)) (Y' s)) J :=
    hY.congr (fun s hs => Bundle.TotalSpace.ext (hrec s hs) (aaL s hs).symm)
  refine ⟨f, ?_, aaL⟩
  intro s hs
  have hp := lvq
    (G.jN.cylinder b).toaFv
    (G.jN.metric b).toaX3 (hβ s hs) (hY' s hs)
  have hc := (G.jN.wA b).lvF.contMDiffAt.comp_contMDiffWithinAt
    s hp
  have hf : ContMDiffWithinAt (𝓘(ℝ, ℝ)) (𝓡 n) ∞ f J s := by
    apply hc.congr
    · intro r _
      exact (((G.jN.metric b).abS (β r).1 (β r).2).symm_apply_apply
        (f r)).symm
    · exact (((G.jN.metric b).abS (β s).1 (β s).2).symm_apply_apply
        (f s)).symm
  exact hf.contDiffWithinAt
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
private theorem vDH
    (F : ∀ q, G.Horizontal q → G.Horizontal q → G.Horizontal q →
      G.Horizontal q → G.Horizontal q → ℝ)
    {q r : G.Point} (h : q = r)
    {A Y P DP Z : G.Horizontal q} {A' Y' P' DP' Z' : G.Horizontal r}
    (hA : HEq A A') (hY : HEq Y Y') (hP : HEq P P') (hDP : HEq DP DP') (hZ : HEq Z Z') :
    F q A Y P DP Z = F r A' Y' P' DP' Z' := by
  cases h
  cases hA
  cases hY
  cases hP
  cases hDP
  cases hZ
  rfl
variable {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  (R : agU G p) (b : G.jN.index)
theorem jFy
    (v8 : aR5.{u, 0} G.wC G.oZ)
    (hscalar : Qo (gI n) (𝓘(ℝ, ℝ)) ∞
      (afA G.wC))
    (W : aZN G.wC (G.jN.cylinder b) (G.jN.metric b))
    (jo : kD.{0}) (x₀ : G.jN.wA b)
    {a c : ℝ} (hac : a < c) (hsub : Icc a c ⊆ nU τ₁ τ₂)
    {β : ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
      G.jN.wA b}
    (hβ : Qf (𝓘(ℝ, ℝ)) (gI n) ∞ β (Icc a c))
    (hrec : ∀ s ∈ Icc a c, (G.jN.cylinder b).tol9 (β s) = R.curve s)
    (lB : ∀ s ∈ Icc a c, (β s).1.val = T - s ^ 2)
    {s : ℝ} (hs : s ∈ Icc a c) {Y P DP Z : G.Horizontal (R.curve s)}
    (v f d w : Qa ℝ (Fin n))
    (hY : HEq Y ((G.jN.metric b).abS (β s).1 (β s).2 v))
    (hP : HEq P ((G.jN.metric b).abS (β s).1 (β s).2 f))
    (hDP : HEq DP ((G.jN.metric b).abS (β s).1 (β s).2 d))
    (hZ : HEq Z ((G.jN.metric b).abS (β s).1 (β s).2 w)) :
    dCq R s Y P DP Z =
      M08.ac9 W.flow T x₀ (s, (β s).2.val) d w -
        M08.cgI W.flow T x₀ (Icc a c) (s, (β s).2.val)
          (derivWithin (fun r => (β r).2.val) (Icc a c) s) v w +
        M08.aYK (Icc a c) (extChartAt (𝓡 n) x₀).target
          (M08.ac9 W.flow T x₀) (s, (β s).2.val) f w := by
  have htime (r : ℝ) (hr : r ∈ Icc a c) : T - r ^ 2 ∈ (G.jN.interval b).domain := by
    rw [← lB r hr]
    exact (β r).1.property
  let A := derivWithin (fun r => (β r).2.val) (Icc a c) s
  have hA := fii b R hsub hβ hrec hs (uniqueDiffOn_Icc hac s hs)
  let φ := fun (q : G.Point) (A Y P DP Z : G.Horizontal q) =>
    G.e9.q8.inner q DP Z + byg G.wC q Y A Z A -
      2 * s * dRX G q A Y Z - 2 * s ^ 2 * dRY G q Y Z +
      4 * s * cA0 G q Y A Z +
      4 * s * arB G.wC q P Z
  have ad5 := vDH φ (hrec s hs).symm hA hY hP hDP hZ
  change φ (R.curve s) (R.zP s) Y P DP Z = _
  rw [ad5]
  rw [eua b W T x₀ (β s).2 s (β s).1 (lB s hs).symm,
    oZb b v8 W jo T hac htime x₀ (β s).2 hs (β s).1
      (lB s hs).symm hscalar,
    luQ b v8 W jo T hac htime x₀ (β s).2 hs
      (β s).1 (lB s hs).symm]
  dsimp only [φ]
  ring
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
open PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
lemma wyk
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (K : ℝ) (x : M)
    (m5 : ∀ u v w : TangentSpace (𝓡 n) x,
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ K * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w)
    (u v w : TangentSpace (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    |(F.metric t).inner x
      ((deriv (fun s => (F.connection s).connection
        (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v) x) t) u) w| ≤
      3 * K * (F.metric t).cV x u * (F.metric t).cV x v *
        (F.metric t).cV x w := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  rw [F.gwm ht]
  obtain ⟨h₁, h₁'⟩ := abs_le.mp (m5 u v w)
  obtain ⟨h₂, h₂'⟩ := abs_le.mp (m5 v u w)
  obtain ⟨h₃, h₃'⟩ := abs_le.mp (m5 w u v)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
lemma wyl
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (K : ℝ) (x : M)
    (m5 : ∀ u v w : TangentSpace (𝓡 n) x,
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ K * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w)
    (u v : TangentSpace (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    (F.metric t).cV x
      ((deriv (fun s => (F.connection s).connection
        (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v) x) t) u) ≤
      3 * K * (F.metric t).cV x u * (F.metric t).cV x v := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let a := (deriv (fun s => (F.connection s).connection
    (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v) x) t) u
  have h := F.wyk ht K x m5 u v a
  have hn : (F.metric t).cV x a = ‖a‖ := by
    change Real.sqrt (inner ℝ a a) = ‖a‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  change |inner ℝ a a| ≤ _ at h
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), hn] at h
  rw [hn]
  by_cases ha : a = 0
  · subst a
    have hzero := m5 u v v
    have hnonneg := (abs_nonneg _).trans hzero
    by_cases hv : (F.metric t).cV x v = 0
    · simp [hv, ha]
    · have alA : 0 < (F.metric t).cV x v :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
      have hKuv : 0 ≤ K * (F.metric t).cV x u *
          (F.metric t).cV x v :=
        nonneg_of_mul_nonneg_left hnonneg alA
      nlinarith
  · have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
    nlinarith
lemma plJ
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (f : M → ℝ) (x : M) (u v : TangentSpace (𝓡 n) x) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    HasDerivAt (fun s => (F.connection s).k8 f x u v)
      (-mvfderiv (𝓡 n) f x
        ((deriv (fun s => (F.connection s).connection
          (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v) x) t) u)) t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  have h := ((F.dA6 ht
    (FiberBundle.contMDiffAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v)).differentiableAt
      (by simp) |>.hasDerivAt).clm_apply (hasDerivAt_const t u)
  have h' := (mvfderiv (𝓡 n) f x).hasFDerivAt.comp_hasDerivAt t h
  have h'' := (hasDerivAt_const t
    (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y
      (FiberBundle.extend (EuclideanSpace ℝ (Fin n)) v y)) x u)).sub h'
  simp only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self, zero_sub, map_zero, add_zero, Function.comp_def] at h'' ⊢
  convert h'' using 1 <;> rfl
lemma wym
    (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (f : M → ℝ) (K G : ℝ) (hG : 0 ≤ G) (x : M)
    (m5 : ∀ u v w : Qc (𝓡 n) x,
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ K * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w)
    (hf : ∀ v : Qc (𝓡 n) x,
      |mvfderiv (𝓡 n) f x v| ≤ G * (F.metric t).cV x v)
    (v : Qc (𝓡 n) x) :
    |deriv (fun s => (F.connection s).k8 f x v v) t| ≤
      3 * G * K * (F.metric t).inner x v v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  rw [(F.plJ ht f x v v).deriv, abs_neg]
  refine (hf _).trans ((mul_le_mul_of_nonneg_left
    (F.wyl ht K x m5 v v) hG).trans_eq ?_)
  have hv : (F.metric t).cV x v ^ 2 = (F.metric t).inner x v v := by
    change (Real.sqrt (inner ℝ v v)) ^ 2 = inner ℝ v v
    exact Real.sq_sqrt (real_inner_self_nonneg)
  rw [← hv]
  ring
lemma wyn
    (F : bY n M J) {I : Set ℝ} (hI : Convex ℝ I)
    (hIJ : I ⊆ J)
    (f : M → ℝ) (K A G T : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (x : M) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hT : ∀ t ∈ I, |t - a| ≤ T)
    (m5 : ∀ t ∈ I, ∀ v : Qc (𝓡 n) x,
      |(F.connection t).e4 x v v| ≤ K * (F.metric t).inner x v v)
    (cg7 : ∀ t ∈ I, ∀ u v w : Qc (𝓡 n) x,
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ A * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w)
    (hf : ∀ v : Qc (𝓡 n) x,
      |mvfderiv (𝓡 n) f x v| ≤ G * (F.metric a).cV x v)
    (v : Qc (𝓡 n) x) :
    |(F.connection b).k8 f x v v - (F.connection a).k8 f x v v| ≤
      (3 * G * A * Real.exp (K * T) ^ 3 * (F.metric a).inner x v v) * |b - a| := by
  let E := Real.exp (K * T)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hQ (t : ℝ) : 0 ≤ (F.metric t).inner x v v := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    change 0 ≤ inner ℝ v v
    exact real_inner_self_nonneg
  have hsub : I ⊆ J := hIJ
  have oR (t : ℝ) (ht : t ∈ I) (w : Qc (𝓡 n) x) :
      |mvfderiv (𝓡 n) f x w| ≤ (G * E) * (F.metric t).cV x w := by
    have hnorm := F.cHS hI hsub x w K
      (fun s hs => m5 s hs w) ht ha
    have he : Real.exp (K * |a - t|) ≤ E := by
      apply Real.exp_le_exp.mpr
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hT t ht) hK
    have a3U := hnorm.trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
    exact (hf w).trans ((mul_le_mul_of_nonneg_left a3U hG).trans_eq (by ring))
  have d7 (t : ℝ) (ht : t ∈ I) :
      (F.metric t).inner x v v ≤ E ^ 2 * (F.metric a).inner x v v := by
    have h := (F.cHo hI hsub x v K
      (fun s hs => m5 s hs v) ha ht).2
    have he : Real.exp ((2 * K) * |t - a|) ≤ E ^ 2 := by
      dsimp only [E]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      norm_num only [Nat.cast_ofNat]
      nlinarith [hT t ht]
    exact h.trans (mul_le_mul_of_nonneg_right he (hQ a))
  have hdiff (t : ℝ) (ht : t ∈ interior I) :
      DifferentiableAt ℝ (fun s => (F.connection s).k8 f x v v) t :=
    (F.plJ (interior_mono hIJ ht) f x v v).differentiableAt
  have hbound (t : ℝ) (ht : t ∈ interior I) :
      ‖deriv (fun s => (F.connection s).k8 f x v v) t‖ ≤
        3 * G * A * E ^ 3 * (F.metric a).inner x v v := by
    rw [Real.norm_eq_abs]
    have htI := interior_subset ht
    have h := F.wym (interior_mono hIJ ht) f A (G * E)
      (mul_nonneg hG hE) x (cg7 t htI) (oR t htI) v
    refine h.trans ((mul_le_mul_of_nonneg_left (d7 t htI)
      (by positivity : 0 ≤ 3 * (G * E) * A)).trans_eq ?_)
    ring
  have hcont : Qg (fun s => (F.connection s).k8 f x v v) I :=
    fun t ht => (F.wkJ (hIJ ht) f x v v).continuousWithinAt.mono hIJ
  have plK : Ja ℝ (fun s => (F.connection s).k8 f x v v) (interior I) :=
    fun t ht => (hdiff t ht).differentiableWithinAt
  have hu := hI.image_sub_le_mul_sub_of_deriv_le hcont plK
    (fun t ht => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbound t ht))
  have hl := hI.mul_sub_le_image_sub_of_le_deriv hcont plK
    (fun t ht => (neg_le_of_abs_le (by simpa only [Real.norm_eq_abs] using hbound t ht)))
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact abs_le.mpr ⟨by have h := hl a ha b hb hab; linarith, hu a ha b hb hab⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hba)]
    apply abs_le.mpr
    constructor
    · have h := hu b hb a ha hba
      dsimp only [E] at *
      nlinarith
    · have h := hl b hb a ha hba
      dsimp only [E] at *
      nlinarith
lemma wm1
    (F : bY n M J) {I : Set ℝ} (hI : Convex ℝ I) (hIJ : I ⊆ J)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (O : M)
    (S : RiemannianMetric.dOa (F.metric a) (F.connection a) O)
    (K : ℝ)
    (m5 : ∀ t ∈ I, ∀ x (v : Qc (𝓡 n) x),
      |(F.connection t).e4 x v v| ≤ K * (F.metric t).inner x v v)
    (x : M) (v : Qc (𝓡 n) x) :
    |mvfderiv (𝓡 n) S.toFun x v| ≤
      (S.bound * Real.exp (K * |b - a|)) * (F.metric b).cV x v := by
  have h := F.cHS hI hIJ x v K
    (fun t ht => m5 t ht x v) hb ha
  rw [abs_sub_comm a b] at h
  exact (S.aND x v).trans ((mul_le_mul_of_nonneg_left h S.bound_nonneg).trans_eq
    (by ring))
lemma wm2
    (F : bY n M J) {I : Set ℝ} (hI : Convex ℝ I)
    (hIJ : I ⊆ J)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (O : M)
    (S : RiemannianMetric.dOa (F.metric a) (F.connection a) O)
    (K A T : ℝ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hT : ∀ t ∈ I, |t - a| ≤ T)
    (m5 : ∀ t ∈ I, ∀ x (v : Qc (𝓡 n) x),
      |(F.connection t).e4 x v v| ≤ K * (F.metric t).inner x v v)
    (cg7 : ∀ t ∈ I, ∀ x (u v w : Qc (𝓡 n) x),
      |(F.connection t).j7 (F.connection t).v9
        x ![u, v, w]| ≤ A * (F.metric t).cV x u *
          (F.metric t).cV x v * (F.metric t).cV x w)
    (x : M) (v : Qc (𝓡 n) x) :
    (F.connection b).k8 S.toFun x v v ≤
      (S.bound * (1 + 3 * A * Real.exp (K * T) ^ 3 * T) * Real.exp (K * T) ^ 2) *
        (F.metric b).inner x v v := by
  let E := Real.exp (K * T)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hT₀ : 0 ≤ T := by simpa using hT a ha
  have hS : 0 ≤ S.bound := S.bound_nonneg
  have hQ (t : ℝ) : 0 ≤ (F.metric t).inner x v v := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    change 0 ≤ inner ℝ v v
    exact real_inner_self_nonneg
  have h := F.wyn hI hIJ S.toFun K A S.bound T hK hA
    S.bound_nonneg x ha hb hT (fun t ht => m5 t ht x)
    (fun t ht => cg7 t ht x) (S.aND x) v
  have hcoeff : 0 ≤ 3 * S.bound * A * E ^ 3 * (F.metric a).inner x v v :=
    mul_nonneg (by positivity) (hQ a)
  have apo := (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_left (hT b hb) hcoeff))
  have hstep : (F.connection b).k8 S.toFun x v v ≤
      (S.bound * (1 + 3 * A * E ^ 3 * T)) * (F.metric a).inner x v v := by
    have hs := S.k8_bound x v
    dsimp only [E] at apo ⊢
    nlinarith
  have d7 := (F.cHo hI hIJ
    x v K (fun t ht => m5 t ht x v) hb ha).2
  have hexp : Real.exp (2 * K * |a - b|) ≤ E ^ 2 := by
    dsimp only [E]
    rw [← Real.exp_nat_mul, abs_sub_comm a b]
    apply Real.exp_le_exp.mpr
    norm_num only [Nat.cast_ofNat]
    nlinarith [hT b hb]
  have hm := d7.trans (mul_le_mul_of_nonneg_right hexp (hQ b))
  refine hstep.trans ((mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ S.bound * (1 + 3 * A * E ^ 3 * T))).trans_eq ?_)
  dsimp only [E]
  ring
private lemma plL
    (g h : RiemannianMetric n M) (C : ℝ) (hC : 0 < C)
    (hbound : ∀ x (v : Qc (𝓡 n) x), h.cV x v ≤ C * g.cV x v)
    (x y : M) : h.edist x y ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdiv : h.edist x y / ENNReal.ofReal C ≤ g.edist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨γ, hγ0, hγ1, aFm, bxq⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt hr
    have uj := RiemannianMetric.dxh g h γ 0 1 C hC.le
      (fun _ _ => hbound _)
    have hdist : h.edist x y ≤ h.pathELength γ 0 1 := by
      let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
        ⟨h.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_le_pathELength aFm hγ0 hγ1 zero_le_one
    apply (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hC) ENNReal.ofReal_ne_top).mpr
    exact (hdist.trans uj).trans (by
      rw [mul_comm r]
      exact mul_le_mul_right bxq.le _)
  simpa only [mul_comm] using
    (ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hC) ENNReal.ofReal_ne_top).mp hdiv
lemma toReal_edist_le_exp_of_ricci_bound
    (F : bY n M J) {I : Set ℝ} (hI : Convex ℝ I) (hIJ : I ⊆ J)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (K : ℝ)
    (m5 : ∀ t ∈ I, ∀ x (v : Qc (𝓡 n) x),
      |(F.connection t).e4 x v v| ≤ K * (F.metric t).inner x v v)
    (x y : M) :
    ((F.metric b).edist x y).toReal ≤
      Real.exp (K * |b - a|) * ((F.metric a).edist x y).toReal := by
  have yI := plL (F.metric a) (F.metric b)
    (Real.exp (K * |b - a|)) (Real.exp_pos _)
    (fun z v => F.cHS hI hIJ z v K
      (fun t ht => m5 t ht z v) ha hb) x y
  by_cases htop : (F.metric a).edist x y = ⊤
  · have ano := plL (F.metric b) (F.metric a)
      (Real.exp (K * |a - b|)) (Real.exp_pos _)
      (fun z v => F.cHS hI hIJ z v K
        (fun t ht => m5 t ht z v) hb ha) x y
    have jMP : (F.metric b).edist x y = ⊤ := by
      by_contra hfinite
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
        (top_unique (by simpa [htop] using ano))
    simp [htop, jMP]
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) yI
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
lemma phK
    (F : bY n M J) {I : Set ℝ} (hI : Convex ℝ I) (hIJ : I ⊆ J)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (O : M)
    (S : RiemannianMetric.dOa (F.metric a) (F.connection a) O)
    (K T : ℝ) (hK : 0 ≤ K) (hT : |b - a| ≤ T)
    (m5 : ∀ t ∈ I, ∀ x (v : Qc (𝓡 n) x),
      |(F.connection t).e4 x v v| ≤ K * (F.metric t).inner x v v)
    (x : M) :
    ((F.metric b).edist O x).toReal + 1 ≤ Real.exp (K * T) * S.toFun x ∧
      Real.exp (K * T) * S.toFun x ≤
        (S.bound * Real.exp (K * T) ^ 2) * (((F.metric b).edist O x).toReal + 1) := by
  let E := Real.exp (K * T)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hE₁ : 1 ≤ E := Real.one_le_exp (mul_nonneg hK ((abs_nonneg _).trans hT))
  have he : Real.exp (K * |b - a|) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hK)
  have yI := (F.toReal_edist_le_exp_of_ricci_bound hI hIJ ha hb K m5 O x).trans
    (mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg)
  have ano := F.toReal_edist_le_exp_of_ricci_bound hI hIJ hb ha K m5 O x
  rw [abs_sub_comm a b] at ano
  have plM := ano.trans (mul_le_mul_of_nonneg_right he ENNReal.toReal_nonneg)
  constructor
  · have jG := mul_le_mul_of_nonneg_left (S.fGT x) hE
    dsimp only [E] at *
    nlinarith
  · have hu := mul_le_mul_of_nonneg_left (S.hG8 x) hE
    have hdist : ((F.metric a).edist O x).toReal + 1 ≤
        E * (((F.metric b).edist O x).toReal + 1) := by linarith
    have abK := mul_le_mul_of_nonneg_left hdist (mul_nonneg hE S.bound_nonneg)
    dsimp only [E] at *
    nlinarith
end PoincareMT.bY
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
noncomputable def gMR {J : Set ℝ} (F : bY n M J)
    (T iE : ℝ) (p : M) (Z : Qc (𝓡 n) p) : ℝ → M :=
  fun τ ↦ cUc F T iE p Z (Real.sqrt τ)
set_option backward.isDefEq.respectTransparency false in
theorem y9o {J : Set ℝ}
    [Qt M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (p : M) (Z : Qc (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hbmax : b < iE) :
    ∃ P : adA F T 0 b,
      P.curve = gMR F T iE p Z ∧
      Nonempty (bGh P) := by
  let α := cUc F T iE p Z
  let γ := gMR F T iE p Z
  let q0 : Ql (𝓡 n) M := ⟨p, (2 : ℝ) • Z⟩
  let D := dGo F T iE 0 q0
  let K := abF 0 b
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp [K, abF]
  have hD : IsOpen D := mlp F T iE 0 q0
  have hα : cC1 F T α D :=
    mlr F jo T iE aaJ ko 0 q0
  have yI : Set.Ico 0 (Real.sqrt iE) ⊆ D :=
    mlx F jo T iE aaJ ko acn q0
  have yT : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have qgp : Real.sqrt b < Real.sqrt iE := Real.sqrt_lt_sqrt hb.le hbmax
  have hKD : K ⊆ D := by
    rw [hK]
    intro s hs
    exact yI ⟨hs.1, hs.2.trans_lt qgp⟩
  have htime : K ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) := by
    rw [hK]
    intro s hs
    exact ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1,
      hs.2.trans_lt qgp⟩
  have hKcompact : Qj K := hK ▸ isCompact_Icc
  have chz : Qz ℝ K := hK ▸ uniqueDiffOn_Icc yT
  obtain ⟨E, heq⟩ := j3f F jo T iE aaJ ko
    α D K hD hKD hKcompact chz htime hα.smooth (fun s hs ↦ hα.equation s (hKD hs))
  have zQ : Qg (blb F T α) K := by
    intro s hs
    exact (j3p F jo T iE aaJ ko
      α D K hD hKD chz hα.smooth E s hs (htime hs) (heq s hs)).continuousAt.continuousWithinAt
  have y9p : Qg α K := hα.smooth.continuousOn.mono hKD
  have kXr : Qg (fun s : ℝ ↦ T - s ^ 2) K :=
    (continuous_const.sub (continuous_id.pow 2)).continuousOn
  have r7 : Qg (fun s : ℝ ↦ (T - s ^ 2, α s)) K :=
    kXr.prodMk y9p
  have hR : Qg (fun z : ℝ × M ↦ (F.connection z.1).aF z.2)
      (J ×ˢ Set.univ) := (jo.azp n M J F).continuousOn
  have hmaps : Set.MapsTo (fun s : ℝ ↦ (T - s ^ 2, α s)) K (J ×ˢ Set.univ) := by
    intro s hs
    exact ⟨ko (fp0 T aaJ (htime hs)), Set.mem_univ _⟩
  have hscalar := hR.comp r7 hmaps
  have y9q : ∀ s ∈ D, Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s :=
    fun s hs ↦ (hα.smooth.contMDiffAt (hD.mem_nhds hs)).mdifferentiableAt (by simp)
  have cN8 : Qp (aBX F T γ) MeasureTheory.volume 0 b := by
    apply qgc F T b hb α
    · intro s hs
      apply y9q s (hKD ?_)
      rw [hK]
      exact ⟨hs.1.le, hs.2.le⟩
    · simpa only [hK, Function.comp_def] using hscalar
    · simpa only [hK] using zQ
  have qgq : Set.MapsTo Real.sqrt (Set.Icc 0 b) D := by
    intro τ hτ
    apply hKD
    rw [hK]
    exact ⟨Real.sqrt_nonneg τ, Real.sqrt_le_sqrt hτ.2⟩
  have y9r : Qg γ (Set.Icc 0 b) :=
    hα.smooth.continuousOn.comp Real.continuous_sqrt.continuousOn qgq
  have y9s : Qf (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ Real.sqrt (Set.Ioo 0 b) := by
    intro τ hτ
    exact (Real.contDiffAt_sqrt hτ.1.ne').contMDiffAt.contMDiffWithinAt
  have aFm : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ (Set.Ioo 0 b) :=
    hα.smooth.comp y9s (fun τ hτ ↦ qgq (Set.Ioo_subset_Icc_self hτ))
  let P : adA F T 0 b := {
    curve := γ
    nonnegative := le_rfl
    ordered := hb
    bhj := ko ⟨by linarith, le_rfl⟩
    agF := fun τ hτ ↦ ko ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    continuous := y9r
    regular := aFm.of_le (by simp)
    a1G := cN8
  }
  refine ⟨P, rfl, ⟨{
    path := {
      curve := α
      domain := D
      acq := hD
      adn := hKD
      smooth := hα.smooth
      agrees := ?_
    }
    aNZ := E
    equation := heq
  }⟩⟩
  intro s hs
  have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
  change α s = α (Real.sqrt (s ^ 2))
  rw [Real.sqrt_sq hs0]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem y6D
    {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) {p : M}
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) (B : M × ℝ → ℝ)
    (hB : Jb ((𝓡 n).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞ B (A.gamma Z b, b))
    (hvalue : B (A.gamma Z b, b) = A.action Z b / (2 * Real.sqrt b))
    (jG : ∀ᶠ w in 𝓝 (A.gamma Z b, b), B w ≤ aat F T p w.1 w.2) :
    (∀ v : Qc (𝓡 n) (A.gamma Z b),
      mvfderiv (𝓡 n) (fun q ↦ B (q, b)) (A.gamma Z b) v =
        (F.metric (T - b)).inner (A.gamma Z b) (jV (A.gamma Z) b) v) ∧
    aTL F T B b (A.gamma Z b) =
      (F.metric (T - b)).inner (A.gamma Z b)
        (jV (A.gamma Z) b) (jV (A.gamma Z) b) ∧
    deriv (fun t ↦ B (A.gamma Z b, t)) b =
      ((F.connection (T - b)).aF (A.gamma Z b) -
        (F.metric (T - b)).inner (A.gamma Z b)
          (jV (A.gamma Z) b) (jV (A.gamma Z) b)) / 2 -
        B (A.gamma Z b, b) / (2 * b) := by
  have oD := qf8 jo aaJ
    ko hL A Z b hb hmax (fun q ↦ B (q, b))
    (hB.comp (A.gamma Z b) (contMDiffAt_id.prodMk contMDiffAt_const)) hvalue
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually jG)
  refine ⟨oD, iig F T b B _ _ oD, ?_⟩
  have hswap := (hB.comp (b, A.gamma Z b)
    (contMDiffAt_snd.prodMk contMDiffAt_fst)).mdifferentiableAt (by simp)
  have aak := (mlF A Z b hb hmax).mdifferentiableAt (by simp)
  have hchain := gLY (fun z : ℝ × M ↦ B (z.2, z.1))
    (A.gamma Z) b hswap aak
  have adD := qga jo ko A Z b hb hmax
  have iJ : ∀ᶠ t in 𝓝 b,
      B (A.gamma Z t, t) ≤ aat F T p (A.gamma Z t) t :=
    (aak.continuousAt.prodMk continuousAt_id).tendsto.eventually jG
  have hmin : IsLocalMin
      (fun t ↦ A.action Z t / (2 * Real.sqrt t) - B (A.gamma Z t, t)) b := by
    filter_upwards [isOpen_Ioo.mem_nhds (show b ∈ Set.Ioo 0 iE from ⟨hb, hmax⟩), iJ]
      with t ht hl
    rw [← hvalue, sub_self]
    exact sub_nonneg.mpr (hl.trans
      (qfj hL A Z t ht.1 ht.2))
  have a8G := hmin.hasDerivAt_eq_zero (adD.sub hchain)
  dsimp only at a8G
  rw [oD, ← hvalue] at a8G
  linarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ir2 {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (α : ℝ → M) (D : Set ℝ) (hD : IsOpen D)
    (hI : Set.Icc 0 (Real.sqrt b) ⊆ D) (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D) :
    ag4 F T 0 b (fun t ↦ α (Real.sqrt t)) =
      ∫ s in 0..Real.sqrt b, aM7 F T α s := by
  exact j3j F T b hb α (fun s hs ↦
    (hα.contMDiffAt (hD.mem_nhds (hI (Set.Ioo_subset_Icc_self hs)))).mdifferentiableAt (by simp))
theorem qf1 {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (c b : ℝ) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (P : adA F T 0 b) (hmin : aEx F T 0 b P)
    (α β : ℝ → M) (D : Set ℝ) (hD : IsOpen D) (hI : Set.Icc 0 (Real.sqrt b) ⊆ D)
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α D)
    (hβ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β D)
    (heq : α (Real.sqrt c) = β (Real.sqrt c))
    (hleft : α 0 = P.curve 0) (hright : β (Real.sqrt b) = P.curve b) :
    ag4 F T 0 b P.curve ≤
      ag4 F T 0 c (fun t ↦ α (Real.sqrt t)) +
        ag4 F T 0 b (fun t ↦ β (Real.sqrt t)) -
          ag4 F T 0 c (fun t ↦ β (Real.sqrt t)) := by
  have hb : 0 < b := hc.trans hcb
  have hIc : Set.Icc 0 (Real.sqrt c) ⊆ D :=
    (Set.Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hcb.le)).trans hI
  have hcomp := lOn F jo T iE aaJ ko
    b hb hmax P hmin α β D hD hI hα hβ (Real.sqrt c)
    ⟨Real.sqrt_pos.mpr hc, Real.sqrt_lt_sqrt hc.le hcb⟩ heq hleft hright
  have hi := fVB F jo T iE aaJ ko
    b hb hmax β D hD hI hβ
  have mlC : Qp (aM7 F T β) MeasureTheory.volume 0 (Real.sqrt c) :=
    hi.mono_set (by
      rw [Set.uIcc_of_le (Real.sqrt_nonneg c), Set.uIcc_of_le (Real.sqrt_nonneg b)]
      exact Set.Icc_subset_Icc le_rfl (Real.sqrt_le_sqrt hcb.le))
  have mlD : Qp (aM7 F T β) MeasureTheory.volume
      (Real.sqrt c) (Real.sqrt b) := hi.mono_set (by
    rw [Set.uIcc_of_le (Real.sqrt_le_sqrt hcb.le), Set.uIcc_of_le (Real.sqrt_nonneg b)]
    exact Set.Icc_subset_Icc (Real.sqrt_nonneg c) le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals mlC mlD
  rw [ir2 F T c hc α D hD hIc hα,
    ir2 F T b hb β D hD hI hβ,
    ir2 F T c hc β D hD hIc hβ]
  linarith
theorem gFN {J : Set ℝ} {F : bY n M J}
    {T iE : ℝ} {p : M} (A : apa F T iE p)
    (Z : Qc (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (α : ℝ → M) (heq : Set.EqOn α (A.wJ Z) (Set.Icc 0 (Real.sqrt b))) :
    ag4 F T 0 b (fun t ↦ α (Real.sqrt t)) = A.action Z b := by
  apply dEu F T 0 b hb.le
  intro t ht
  have hs : Real.sqrt t ∈ Set.Icc 0 (Real.sqrt b) :=
    ⟨Real.sqrt_nonneg t, Real.sqrt_le_sqrt ht.2.le⟩
  apply (heq hs).trans
  have hsq := A.azL Z (Real.sqrt t)
    ⟨hs.1, hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  simpa only [Real.sq_sqrt ht.1.le] using hsq
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem mkf
    (jo : kD.{u}) (hL : an6 F T iE)
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b hb hmax))
    (f : M → ℝ) (O : Set M) (hO : IsOpen O) (hqO : A.gamma Z b ∈ O)
    (hf : Qf (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O)
    (hvalue : f (A.gamma Z b) = A.action Z b / (2 * Real.sqrt b))
    (jG : ∀ᶠ q in 𝓝 (A.gamma Z b), f q ≤ aat F T p q b)
    (V : b2D F T 0 b (A.path Z b hb hmax))
    (hbase : V.toaqx.ac1 = A.wJ Z) :
    ∃ D : aHY V.toaqx,
      (F.connection (T - b)).k8 f (A.gamma Z b)
        (atq V.toaqx (Real.sqrt b))
        (atq V.toaqx (Real.sqrt b)) ≤
          by1 V.toaqx D / (2 * Real.sqrt b) := by
  let c := Real.sqrt b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  have hc2 : c ^ 2 = b := Real.sq_sqrt hb.le
  have hcK : c ∈ abF 0 b := ⟨Real.sqrt_le_sqrt hb.le, le_rfl⟩
  let I := V.toaqx.afZ
  have hI : IsOpen I := isOpen_Ioo
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  let η := V.wJ c
  let S := brw V.toaqx
  let g : ℝ → ℝ := fun u ↦ f (η u)
  have hη : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ η I :=
    qeV V.toaqx c hcK
  have hη0 : η 0 = A.gamma Z b := by
    change V.toaqx.ac1 c = A.gamma Z b
    rw [hbase, A.azL Z c ⟨hc.le, Real.sqrt_lt_sqrt hb.le hmax⟩, hc2]
  have hS : Qk ℝ ∞ S 0 :=
    qeW jo aaJ ko hb hmax V.toaqx 0 h0I
  have hfη : Jb (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (η 0) :=
    hf.contMDiffAt (hO.mem_nhds (hη0.symm ▸ hqO))
  have hg : Qk ℝ ∞ g 0 :=
    (hfη.comp 0 (hη.contMDiffAt (hI.mem_nhds h0I))).contDiffAt
  have hstart : (A.path Z b hb hmax).curve 0 = p :=
    (congrFun (A.aFA Z b hb hmax) 0).trans (A.bfQ Z)
  have hS0 : S 0 = A.action Z b := by
    change ag4 F T 0 b (fun t ↦ V.family t 0) = A.action Z b
    simp only [V.at_zero, A.aFA, apa.action]
  have iJ : ∀ᶠ u in 𝓝 (0 : ℝ), f (η u) ≤ aat F T p (η u) b :=
    (hη.contMDiffAt (hI.mem_nhds h0I)).continuousAt.tendsto.eventually (by
      rw [hη0]
      exact jG)
  have o8 : IsLocalMin (fun u ↦ S u - (2 * c) * g u) 0 := by
    have hzero : S 0 - (2 * c) * g 0 = 0 := by
      change S 0 - (2 * c) * f (η 0) = 0
      rw [hS0, hη0, hvalue, mul_div_cancel₀ _ (mul_pos zero_lt_two hc).ne', sub_self]
    filter_upwards [hI.mem_nhds h0I, iJ] with u hu hl
    rw [hzero]
    have hcomp := y5y jo hL aaJ ko hb hmax
      V p hstart u hu
    exact sub_nonneg.mpr (by
      simpa only [mul_comm] using
        (le_div_iff₀ (mul_pos zero_lt_two hc)).mp (hl.trans hcomp))
  have kJ := lt0 S g (2 * c) 0 hS hg o8
  obtain ⟨D, Q, hQ, aoW⟩ := hL.iis 0 b le_rfl hb hmax.le
    (A.path Z b hb hmax) (hL.d7X 0 b le_rfl hb hmax.le _ hmin) V.toaqx
  have hchain := qfX F (T - c ^ 2) η I hI hη
    (D.c1o c hcK) 0 h0I f O hO (hη0.symm ▸ hqO) hf
  change deriv (deriv g) 0 =
    (F.connection (T - c ^ 2)).k8 f (η 0)
      (atq V.toaqx c) (atq V.toaqx c) +
    mvfderiv (𝓡 n) f (η 0) (cCU V.toaqx D c hcK) at hchain
  rw [hc2, hη0] at hchain
  have hdf := qf8 jo aaJ ko
    hL A Z b hb hmax f (hf.contMDiffAt (hO.mem_nhds hqO)) hvalue jG
    (cCU V.toaqx D c hcK)
  have fq := qe6 A Z b hb hmax V D hbase
  rw [hQ.deriv, aoW, hchain, hdf] at kJ
  rw [fq] at kJ
  refine ⟨D, (le_div_iff₀ (mul_pos zero_lt_two hc)).mpr ?_⟩
  nlinarith
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M] [T3Space M] [SecondCountableTopology M]
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Q" => ℝ × (V × V)
set_option backward.isDefEq.respectTransparency false in
theorem y9B {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (acn : azg F (Set.Icc (T - b) T))
    (p0 p : M) (z0 : Q) (A : j3g F T b p z0)
    (Z0 : TangentSpace (𝓡 n) p0) (r t : ℝ) (hr : r ∈ Set.Ico 0 (Real.sqrt b))
    (ht : 0 < t) (hrt : t ∈ Set.Ioo (r - A.radius) (r + A.radius))
    (lC : cUc F T b p0 Z0 r ∈ (chartAt V p).source)
    (u7 : (r, bGz p
      (aQr (n := n) (cUc F T b p0 Z0) r)) ∈ A.neighborhood) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    (Z0, r) ∈ eza (n := n)
      (fun z ↦ cUc F T b p0 z.1 z.2) →
    (Z0, t) ∈ eza (n := n)
      (fun z ↦ cUc F T b p0 z.1 z.2) := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  intro hstart
  let E := TangentSpace (𝓡 n) p0
  let f : E × ℝ → M := fun z ↦ cUc F T b p0 z.1 z.2
  obtain ⟨U, hU, hZU, hf⟩ := hstart
  let i : E → E × ℝ := fun Z ↦ (Z, r)
  let q : E → TangentBundle (𝓡 n) M := fun Z ↦ h6o (n := n) f (i Z)
  let W0 : Set E := i ⁻¹' U
  have hi : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E × ℝ)) ∞ i :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hW0 : IsOpen W0 := hU.preimage hi.continuous
  have hq : ContMDiffOn (𝓘(ℝ, E)) ((𝓡 n).prod (𝓡 n)) ∞ q W0 :=
    (fd6 f U hU hf).comp hi.contMDiffOn (fun _ hZ ↦ hZ)
  have hbase : ContMDiffOn (𝓘(ℝ, E)) (𝓡 n) ∞ (fun Z ↦ f (Z, r)) W0 :=
    hf.comp hi.contMDiffOn (fun _ hZ ↦ hZ)
  let W1 := W0 ∩ (fun Z : E ↦ f (Z, r)) ⁻¹' (chartAt V p).source
  have hW1 : IsOpen W1 :=
    hbase.continuousOn.isOpen_inter_preimage hW0 (chartAt V p).open_source
  have jU : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, V × V)) ∞
      (fun Z ↦ bGz p (q Z)) W1 :=
    (cP9 p).comp (hq.mono Set.inter_subset_left)
      (fun Z hZ ↦ hZ.2)
  let psi : E → Q := fun Z ↦ (r, bGz p (q Z))
  have aad : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, Q)) ∞ psi W1 :=
    (contMDiffOn_prod_module_iff psi).mpr ⟨contMDiffOn_const, jU⟩
  let W := W1 ∩ psi ⁻¹' A.neighborhood
  have hW : IsOpen W := aad.continuousOn.isOpen_inter_preimage hW1 A.a5x
  have hZ0 : Z0 ∈ W := ⟨⟨hZU, lC⟩, u7⟩
  let L := Set.Ioo (r - A.radius) (r + A.radius)
  let I := L ∩ Set.Ioi 0
  have hI : IsOpen I := isOpen_Ioo.inter isOpen_Ioi
  have hrL : r ∈ L := ⟨by linarith [A.radius_pos], by linarith [A.radius_pos]⟩
  have y9O := aad.mono (show W ⊆ W1 from Set.inter_subset_left)
  have hfst : ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E)) ∞ Prod.fst :=
    contDiff_fst.contMDiff
  have hsnd : ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, ℝ)) ∞ Prod.snd :=
    contDiff_snd.contMDiff
  have hmap : ContMDiffOn (𝓘(ℝ, E × ℝ)) ((𝓘(ℝ, Q)).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : E × ℝ ↦ (psi z.1, z.2)) (W ×ˢ I) :=
    (y9O.comp hfst.contMDiffOn (fun z hz ↦ hz.1)).prodMk hsnd.contMDiffOn
  have hH : ContMDiffOn (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞
      (fun z : E × ℝ ↦ A.curve (psi z.1) z.2) (W ×ˢ I) := by
    apply A.f18.comp hmap
    intro z hz
    refine ⟨hz.1.2, ?_, ?_⟩
    · change -A.radius < z.2 - r
      linarith [hz.2.1.1]
    · change z.2 - r < A.radius
      linarith [hz.2.1.2]
  have heq : Set.EqOn f (fun z : E × ℝ ↦ A.curve (psi z.1) z.2) (W ×ˢ I) := by
    rintro ⟨Z, s⟩ ⟨hZ, hs⟩
    let q0 : TangentBundle (𝓡 n) M := ⟨p0, (2 : ℝ) • Z⟩
    let S := j3e F jo T b hb ko 0
      ⟨neg_lt_zero.mpr (Real.sqrt_pos.mpr hb), Real.sqrt_pos.mpr hb⟩ q0
    have yI : Set.Ico 0 (Real.sqrt b) ⊆ S.domain :=
      mlx F jo T b hb ko acn q0
    have hlocal := A.mlw jo hb ko (psi Z) hZ.2
    have zW : aQr (n := n) S.curve r =
        aQr (n := n) (A.curve (psi Z)) r := by
      have hA := A.cT9 (psi Z) hZ.2
      change aQr (n := n) (A.curve (psi Z)) r =
        (⟨(chartAt V p).symm (bGz p (q Z)).1,
          (mfderiv (𝓡 n) (𝓡 n) (chartAt V p).symm (bGz p (q Z)).1)
            (bGz p (q Z)).2⟩ : TangentBundle (𝓡 n) M) at hA
      exact (hA.trans (eLQ p (q Z) hZ.1.2)).symm
    have huniq := mlq F jo T b hb ko
      S.curve (A.curve (psi Z)) (S.domain ∩ L) (S.acq.inter isOpen_Ioo)
      (S.blx.ordConnected.inter Set.ordConnected_Ioo).isPreconnected
      (fun _ h ↦ S.agF h.1) (S.isLocal.mono Set.inter_subset_left)
      (hlocal.mono Set.inter_subset_right) r ⟨yI hr, hrL⟩ zW
    have dbJ : s < Real.sqrt b := (A.agF (psi Z) hZ.2 s hs.1).2
    exact congrArg Bundle.TotalSpace.proj (huniq ⟨yI ⟨hs.2.le, dbJ⟩, hs.1⟩)
  exact ⟨W ×ˢ I, hW.prod hI, ⟨hZ0, hrt, ht⟩, hH.congr heq⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M] [T3Space M] [SecondCountableTopology M]
theorem mkS {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (hL : an6 F T iE) (p : M) (A : apa F T iE p)
    (Q : Set (M × ℝ)) (hQ : Qj Q) (hQt : Q ⊆ Set.univ ×ˢ Set.Ioo 0 iE) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ Z τ (hτ : 0 < τ) (hmax : τ < iE),
      (A.gamma Z τ, τ) ∈ Q → aEx F T 0 τ (A.path Z τ hτ hmax) →
        (F.metric T).cV p Z ≤ R := by
  rcases Q.eq_empty_or_nonempty with hzero | hnonempty
  · refine ⟨0, le_rfl, ?_⟩
    intro Z τ hτ hmax hmem
    exact (Set.notMem_empty _ (hzero ▸ hmem)).elim
  obtain ⟨za, hza, hmin⟩ := hQ.exists_isMinOn hnonempty continuous_snd.continuousOn
  obtain ⟨zb, hzb, hmax⟩ := hQ.exists_isMaxOn hnonempty continuous_snd.continuousOn
  have ha : 0 < za.2 := (hQt hza).2.1
  have hb : 0 < zb.2 := (hQt hzb).2.1
  have hbmax : zb.2 < iE := (hQt hzb).2.2
  obtain ⟨D, hD, bfd⟩ := y6s F jo T iE
    aaJ ko hL p Q hQ hQt
  obtain ⟨B, C, hB, hC, atg⟩ := qfi
    F jo T iE aaJ ko acn zb.2 hb hbmax
  let K := Real.exp (B * Real.sqrt zb.2) *
    (2 * D + 4 * C * (Real.sqrt zb.2) ^ 3 + Real.sqrt zb.2)
  refine ⟨Real.sqrt (K / Real.sqrt za.2), Real.sqrt_nonneg _, ?_⟩
  intro Z τ hτ aaJ hmem eOX
  have hta : za.2 ≤ τ := hmin hmem
  have htb : τ ≤ zb.2 := hmax hmem
  have afT : A.action Z τ ≤ D := by
    have he := bfd (A.gamma Z τ, τ) hmem (A.path Z τ hτ aaJ)
      ((congrFun (A.aFA Z τ hτ aaJ) 0).trans (A.bfQ Z))
      (congrFun (A.aFA Z τ hτ aaJ) τ) eOX
    simpa only [apa.action, A.aFA] using he
  have he : 0 ≤ (F.metric T).inner p Z Z := by
    rcases eq_or_ne Z 0 with rfl | hne
    · simp
    · exact ((F.metric T).pos p Z hne).le
  have hs0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
  have hsb : Real.sqrt τ ≤ Real.sqrt zb.2 := Real.sqrt_le_sqrt htb
  have hsa : Real.sqrt za.2 ≤ Real.sqrt τ := Real.sqrt_le_sqrt hta
  have gML : (Real.sqrt τ) ^ 3 ≤ (Real.sqrt zb.2) ^ 3 := pow_le_pow_left₀ hs0 hsb 3
  have hf : 2 * D + 4 * C * (Real.sqrt τ) ^ 3 + Real.sqrt τ ≤
      2 * D + 4 * C * (Real.sqrt zb.2) ^ 3 + Real.sqrt zb.2 := by
    have hmul : 4 * C * (Real.sqrt τ) ^ 3 ≤ 4 * C * (Real.sqrt zb.2) ^ 3 :=
      mul_le_mul_of_nonneg_left gML (mul_nonneg (by norm_num) hC)
    linarith
  have hexp : Real.exp (B * Real.sqrt τ) ≤ Real.exp (B * Real.sqrt zb.2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsb hB.le)
  have hnonneg : 0 ≤ 2 * D + 4 * C * (Real.sqrt τ) ^ 3 + Real.sqrt τ := by positivity
  have j4 : Real.sqrt τ * (4 * (F.metric T).inner p Z Z + 1) ≤ K := by
    calc
      _ ≤ Real.exp (B * Real.sqrt τ) *
          (2 * A.action Z τ + 4 * C * (Real.sqrt τ) ^ 3 + Real.sqrt τ) :=
        atg p A Z τ hτ htb
      _ ≤ Real.exp (B * Real.sqrt τ) *
          (2 * D + 4 * C * (Real.sqrt τ) ^ 3 + Real.sqrt τ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith
      _ ≤ K := mul_le_mul hexp hf hnonneg (Real.exp_pos _).le
  have cQ : Real.sqrt za.2 * (F.metric T).inner p Z Z ≤ K := by
    have hmul := mul_le_mul_of_nonneg_right hsa he
    have zQ : Real.sqrt τ * (F.metric T).inner p Z Z ≤
        Real.sqrt τ * (4 * (F.metric T).inner p Z Z + 1) := by
      apply mul_le_mul_of_nonneg_left _ hs0
      linarith
    exact hmul.trans (zQ.trans j4)
  apply Real.sqrt_le_sqrt
  exact (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mpr (by simpa only [mul_comm] using cQ)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qt M]
theorem y6r {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) (p : M) (A : apa F T iE p)
    (K : Set (Qc (𝓡 n) p × ℝ)) (hK : Qj K)
    (hKt : K ⊆ Set.univ ×ˢ Set.Ioo 0 iE) :
    Qj {z : Qc (𝓡 n) p × ℝ | z ∈ K ∧
      ∃ (ht : 0 < z.2) (hmax : z.2 < iE),
        aEx F T 0 z.2 (A.path z.1 z.2 ht hmax)} := by
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let Φ : Qc (𝓡 n) p × ℝ → M × ℝ := fun z ↦ (A.gamma z.1 z.2, z.2)
  let a : Qc (𝓡 n) p × ℝ → ℝ := fun z ↦ A.action z.1 z.2 / (2 * Real.sqrt z.2)
  have hΦ : Qg Φ K :=
    (A.bwt.continuousOn.mono hKt).prodMk continuous_snd.continuousOn
  have ha : Qg a K :=
    ((j25 jo aaJ ko A).continuousOn.mono hKt).div
      (continuous_const.mul (Real.continuous_sqrt.comp continuous_snd)).continuousOn
      (fun z hz ↦ (mul_pos zero_lt_two (Real.sqrt_pos.mpr (hKt hz).2.1)).ne')
  have hl : UpperSemicontinuousOn
      (fun z : Qc (𝓡 n) p × ℝ ↦ aat F T p (A.gamma z.1 z.2) z.2) K :=
    (y6w F jo T iE aaJ ko hL p).comp hΦ
      (fun z hz ↦ ⟨Set.mem_univ _, (hKt hz).2⟩)
  let g : Qc (𝓡 n) p × ℝ → ℝ := fun z ↦
    aat F T p (A.gamma z.1 z.2) z.2 + -a z
  have hg : UpperSemicontinuousOn g K := hl.add ha.neg.upperSemicontinuousOn
  have heq : K ∩ g ⁻¹' Set.Ici 0 =
      {z : Qc (𝓡 n) p × ℝ | z ∈ K ∧
        ∃ (ht : 0 < z.2) (hmax : z.2 < iE),
          aEx F T 0 z.2 (A.path z.1 z.2 ht hmax)} := by
    ext z
    constructor
    · rintro ⟨hz, o8⟩
      have ht := (hKt hz).2
      have hle := qfj hL A z.1 z.2 ht.1 ht.2
      have hvalue : aat F T p (A.gamma z.1 z.2) z.2 =
          A.action z.1 z.2 / (2 * Real.sqrt z.2) := by
        change 0 ≤ aat F T p (A.gamma z.1 z.2) z.2 +
          -(A.action z.1 z.2 / (2 * Real.sqrt z.2)) at o8
        linarith
      exact ⟨hz, ht.1, ht.2,
        (iFq hL A z.1 z.2 ht.1 ht.2).mp hvalue⟩
    · rintro ⟨hz, ht, hmax, hmin⟩
      have hvalue := (iFq hL A z.1 z.2 ht hmax).mpr hmin
      refine ⟨hz, ?_⟩
      change 0 ≤ aat F T p (A.gamma z.1 z.2) z.2 +
        -(A.action z.1 z.2 / (2 * Real.sqrt z.2))
      rw [hvalue]
      exact (add_neg_cancel _).ge
  exact heq ▸ hg.isCompact_inter_preimage_Ici hK 0
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qt M] [T2Space M]
theorem y6b {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (hL : an6 F T iE) {p : M} (A : apa F T iE p)
    (Z : Qc (𝓡 n) p) (c b : ℝ) (hc : 0 < c) (hcb : c < b) (hmax : b < iE)
    (hmin : aEx F T 0 b (A.path Z b (hc.trans hcb) hmax)) :
    aEx F T 0 c (A.path Z c hc (hcb.trans hmax)) := by
  have aNQ := hcb.trans hmax
  obtain ⟨W, iE3, eXE⟩ := gMI
    jo hL aaJ ko A c hc aNQ (A.gamma Z c)
  have acM : A.action Z c ≤ A.action W c := by
    by_contra h
    have o8 : 0 < (A.action Z c - A.action W c) / 2 := by linarith
    obtain ⟨Q, hQ0, hQb, u6q⟩ := y6c
      jo aaJ ko A A W Z c b hc hcb hmax iE3 _ o8
    have y6d : Q.curve 0 = (A.path Z b (hc.trans hcb) hmax).curve 0 := by
      simpa only [A.aFA, A.bfQ] using hQ0
    have qfc : Q.curve b = (A.path Z b (hc.trans hcb) hmax).curve b := by
      simpa only [A.aFA] using hQb
    have kL := hmin Q y6d qfc
    rw [A.aFA] at kL
    change A.action Z b ≤ ag4 F T 0 b Q.curve at kL
    linarith
  intro P hP0 hPc
  have y6e : P.curve 0 = (A.path W c hc aNQ).curve 0 := by
    simpa only [A.aFA, A.bfQ] using hP0
  have y6f : P.curve c = (A.path W c hc aNQ).curve c := by
    rw [A.aFA] at hPc ⊢
    exact hPc.trans iE3.symm
  have hcomp := eXE P y6e y6f
  rw [A.aFA] at hcomp ⊢
  exact acM.trans hcomp
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def eXL {J : Set ℝ} (F : bY n M J) (T : ℝ) (α : ℝ → M)
    (C : Set ℝ) (Y : ∀ s, Qc (𝓡 n) (α s))
    (H : agB C α Y) (s : ℝ) : ℝ :=
  let A := acy (n := n) α C s
  let DY := ajM F (fun r ↦ T - r ^ 2) α Y C H s
  let connection := F.connection (T - s ^ 2)
  (F.metric (T - s ^ 2)).inner (α s) DY DY +
    connection.jW (α s) (Y s) A A (Y s) +
    2 * s ^ 2 * connection.k8 connection.aF (α s) (Y s) (Y s) -
    4 * s * aOD connection (α s) (Y s) A (Y s) +
    2 * s * aOD connection (α s) A (Y s) (Y s)
theorem zaE
    {J : Set ℝ} {F : bY n M J} {T a b : ℝ} {p : adA F T a b}
    (V : aqx F T a b p) (D : aHY V)
    (α : ℝ → M) (Y : ∀ s, Qc (𝓡 n) (α s))
    (H : agB (abF a b) α Y)
    (aak : EqOn V.ac1 α (abF a b))
    (aaL : ∀ s ∈ abF a b, atq V s = Y s)
    {s : ℝ} (hs : s ∈ abF a b)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    bDB V D s = eXL F T α (abF a b) Y H s := by
  have hC := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered) s hs
  have aYO := f1u F (fun r ↦ T - r ^ 2)
    aak aaL D.aD9 H hs hC hα
  unfold bDB eXL
  dsimp only
  rw [aYO, drx aak hs, aaL s hs, aak hs]
end PoincareMT.aaE.Variation.Geometry
namespace PoincareMT.oz
open aaE.Variation aaE.Variation.Geometry
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qh M] [Qq M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
theorem zaF (K : oz 2 M)
    {τ : ℝ} {p : adA K.flow 0 0 τ} (S : a1F p)
    (E : agB (Icc 0 (Real.sqrt τ)) S.curve
      (acy (n := 2) S.curve (Icc 0 (Real.sqrt τ))))
    (hmin : ∀ q : adA K.flow 0 0 τ, q.curve 0 = p.curve 0 →
      ag4 K.flow 0 0 τ p.curve ≤ ag4 K.flow 0 0 τ q.curve)
    (atM : ∀ s ∈ Ioo 0 (Real.sqrt τ),
      aTN K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) E s)
    (yP : acy (n := 2) S.curve (Icc 0 (Real.sqrt τ)) (Real.sqrt τ) = 0)
    (Y : ∀ s, Qc (𝓡 2) (S.curve s)) (U : Set ℝ)
    (hU : IsOpen U) (hCU : Icc 0 (Real.sqrt τ) ⊆ U)
    (hY : Qf (𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun s ↦ (⟨S.curve s, Y s⟩ : Ql (𝓡 2) M)) U)
    (hY0 : Y 0 = 0)
    (H : agB (Icc 0 (Real.sqrt τ)) S.curve Y) :
    Qp (eXL K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) Y H)
      volume 0 (Real.sqrt τ) ∧
    0 ≤ ∫ s in (0 : ℝ)..Real.sqrt τ,
      eXL K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) Y H s := by
  let C := abF 0 τ
  let O := U ∩ S.domain
  have hO : IsOpen O := hU.inter S.acq
  have hCO : Icc 0 (Real.sqrt τ) ⊆ O := by
    intro s hs
    exact ⟨hCU hs, S.adn (by simpa only [abF, Real.sqrt_zero] using hs)⟩
  have aFy (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt τ)) : S.curve s = p.curve (s ^ 2) :=
    S.agrees s (by simpa only [abF, Real.sqrt_zero] using hs)
  obtain ⟨V, hbase, aaL⟩ := K.gME
    p S.curve Y O hO hCO (S.smooth.mono inter_subset_right)
    (hY.mono inter_subset_left) aFy hY0
  obtain ⟨D, hindex, hint⟩ := K.zau
    S E hmin atM yP V
  let HC : agB C S.curve Y := {
    extension := H.extension
    domain := H.domain
    acq := H.acq
    arY := fun s hs ↦ H.arY s (by
      simpa only [C, abF, Real.sqrt_zero] using hs)
    smooth := H.smooth
    agrees := fun s hs ↦ H.agrees s (by
      simpa only [C, abF, Real.sqrt_zero] using hs) }
  have aak : EqOn V.toaqx.ac1 S.curve C :=
    fun s _ ↦ congrFun hbase s
  have zaG (s : ℝ) (hs : s ∈ C) : atq V.toaqx s = Y s :=
    aaL s (by simpa only [C, abF, Real.sqrt_zero] using hs)
  have hdensity (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt τ)) :
      bDB V.toaqx D s =
        eXL K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) Y H s := by
    have hsC : s ∈ C := by simpa only [C, abF, Real.sqrt_zero] using hs
    have hSs := ((S.smooth s (S.adn hsC)).contMDiffAt
      (S.acq.mem_nhds (S.adn hsC))).mdifferentiableAt (by simp)
    have h := zaE V.toaqx D
      S.curve Y HC aak zaG hsC hSs
    simpa only [eXL, ajM, HC, C,
      abF, Real.sqrt_zero] using h
  have hcongr : EqOn (bDB V.toaqx D)
      (eXL K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) Y H)
      (uIoo 0 (Real.sqrt τ)) := by
    rw [uIoo_of_le (Real.sqrt_nonneg τ)]
    exact fun s hs ↦ hdensity s (Ioo_subset_Icc_self hs)
  refine ⟨hint.congr_uIoo hcongr, ?_⟩
  have zaH : 0 ≤ ∫ s in (0 : ℝ)..Real.sqrt τ, bDB V.toaqx D s := by
    simpa only [by1, Real.sqrt_zero] using hindex
  rwa [intervalIntegral.integral_congr_uIoo hcongr] at zaH
end PoincareMT.oz
end
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem mkM {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (K : Set ℝ) (hK : Qj K) (hKU : K ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ K, ∀ v : Qc (𝓡 n) (γ t),
      ∃ A : bGA F T γ U t v,
        Set.Ioo (t - d) (t + d) ⊆ A.domain := by
  classical
  choose W r hW hmem hWU hr adR using fun t : K ↦
    iFn F T b hb ko γ U hU htime hγ t (hKU t.property)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover W hW (fun t ht ↦
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hmem ⟨t, ht⟩⟩)
  have hbound (S : Finset K) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ S, d ≤ r i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨d, hd, hdi⟩ := ih
      refine ⟨min d (r i), lt_min hd (hr i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hdi j hj)
  obtain ⟨d, hd, hdi⟩ := hbound S
  refine ⟨d, hd, ?_⟩
  intro t ht v
  obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp (hS ht)
  obtain ⟨P, hPU, hP0, hP⟩ := adR i t hti v
  let A : bGA F T γ U t v := {
    domain := Set.Ioo (t - r i) (t + r i)
    acq := isOpen_Ioo
    blx := isPreconnected_Ioo
    bbc := ⟨by linarith [hr i], by linarith [hr i]⟩
    aIH := hPU
    field := P
    adapted := hP
    cn8 := hP0
  }
  refine ⟨A, ?_⟩
  intro s hs
  change t - r i < s ∧ s < t + r i
  have hle := hdi i hi
  constructor <;> linarith [hs.1, hs.2]
theorem mkN (D : Set ℝ) (hD : IsOpen D)
    (a c s0 : ℝ) (hs0 : s0 ∈ Set.Icc a c) (h0 : s0 ∈ D) (r : ℝ) (hr : 0 < r)
    (hstep : ∀ t ∈ Set.Icc a c, t ∈ D → Set.Ioo (t - r) (t + r) ⊆ D) :
    Set.Icc a c ⊆ D := by
  let E := Set.Icc a c
  letI : PreconnectedSpace E := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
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
    ⟨⟨s0, hs0⟩, h0⟩
  intro s hs
  have hm : (⟨s, hs⟩ : E) ∈ A := by rw [bFk]; trivial
  exact hm
theorem mkC {J : Set ℝ} [T2Space M] (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (U : Set ℝ) (hU : IsOpen U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (a c s0 : ℝ) (hKU : Set.Icc a c ⊆ U) (hs0 : s0 ∈ Set.Icc a c)
    (v0 : Qc (𝓡 n) (γ s0)) :
    ∃ (D : Set ℝ) (P : ∀ t, Qc (𝓡 n) (γ t)),
      IsOpen D ∧ IsPreconnected D ∧ Set.Icc a c ⊆ D ∧ D ⊆ U ∧
        P s0 = v0 ∧ aL5 F T γ P D := by
  let A := iFl F T b hb ko γ U hU htime hγ s0 (hKU hs0) v0
  obtain ⟨d, hd, bql⟩ := mkM F T b hb ko
    γ U hU htime hγ (Set.Icc a c) isCompact_Icc hKU
  have hcover : Set.Icc a c ⊆ A.domain := by
    apply mkN A.domain A.acq a c s0 hs0
      A.bbc d hd
    intro t ht htA
    obtain ⟨B, hB⟩ := bql t ht (A.field t)
    exact hB.trans (mkK F T b hb ko γ U hU
      htime hγ s0 (hKU hs0) v0 t htA B)
  exact ⟨A.domain, A.field, A.acq, A.blx, hcover,
    A.aIH, A.cn8, A.adapted⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology intervalIntegral BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
noncomputable def fp1 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (α : ℝ → M) (c s : ℝ) : ℝ :=
  let D := F.connection (T - s ^ 2)
  (n : ℝ) / c ^ 2 - 4 * s ^ 2 / c ^ 2 * D.aF (α s) +
    s ^ 2 / c ^ 2 * (4 * s ^ 2 * D.z6 (α s) +
      2 * s ^ 2 * D.laplacian D.aF (α s) -
      D.e4 (α s) (jV α s) (jV α s))
set_option backward.isDefEq.respectTransparency false in
theorem y4W {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (α : ℝ → M) (c : ℝ) (hc : 0 < c) (s : ℝ)
    (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
    ∀ e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) (α s)),
      (∑ i, b7d F T (α s) s (jV α s)
        ((s / c) • e i) ((1 / c : ℝ) • e i - (2 * s * (s / c)) •
          cmz jo (F.connection (T - s ^ 2)) (α s) (e i))) =
        fp1 F T α c s := by
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
  intro e
  rw [y5e F jo T b hb ko
    (α s) s hs (jV α s) (s / c) (1 / c) e]
  unfold fp1
  field_simp [hc.ne'] <;> ring
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y4X {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    {p : M} (A : apa F T iE p)
    (Z : Qc (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    Qp (fp1 F T (A.wJ Z) (Real.sqrt b))
        MeasureTheory.volume 0 (Real.sqrt b) ∧
      (∫ s in 0..Real.sqrt b, fp1 F T (A.wJ Z) (Real.sqrt b) s) =
        (n : ℝ) / Real.sqrt b - 2 * Real.sqrt b *
          (F.connection (T - (Real.sqrt b) ^ 2)).aF (A.wJ Z (Real.sqrt b)) -
          bwq F T (A.gamma Z)
            (cvH F T (A.gamma Z)) b / (Real.sqrt b) ^ 2 := by
  let c := Real.sqrt b
  have hc : 0 < c := Real.sqrt_pos.mpr hb
  let U := ((fun s : ℝ ↦ (Z, s)) ⁻¹' A.awH) ∩
    Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  have hU : IsOpen U := (A.aKW.preimage
    (continuous_const.prodMk continuous_id)).inter isOpen_Ioo
  have hKU : Set.Icc 0 c ⊆ U := by
    intro s hs
    have aJh := hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
    exact ⟨A.aA2 ⟨Set.mem_univ _, hs.1, aJh⟩,
      (neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs.1, aJh⟩
  have hα := (eTZ A Z).mono
    (show U ⊆ (fun s : ℝ ↦ (Z, s)) ⁻¹' A.awH from Set.inter_subset_left)
  let S : ℝ → ℝ := fun s ↦ (F.connection (T - s ^ 2)).aF (A.wJ Z s)
  let E := blb F T (A.wJ Z)
  have hS : Qn ℝ ∞ S U :=
    ((eXA F jo T iE aaJ ko).comp
      (contMDiffOn_id.prodMk hα) (fun _ hs ↦ ⟨hs.2, Set.mem_univ _⟩)).contDiffOn
  have hE : Qn ℝ ∞ E U := mki F T iE aaJ ko
    (A.wJ Z) U hU hα Set.inter_subset_right
  let Q : ℝ → ℝ := fun s ↦ -(s ^ 3 * S s) + s * E s / 4
  let D : ℝ → ℝ := fun s ↦ 2 * s ^ 2 * S s + (1 / 2 : ℝ) * E s
  have hQ : Qn ℝ ∞ Q U :=
    ((contDiffOn_id.pow 3).mul hS).neg.add ((contDiffOn_id.mul hE).div_const 4)
  have hD : Qn ℝ ∞ D U :=
    ((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hS).add (contDiffOn_const.mul hE)
  have hQi : Qp (deriv Q) MeasureTheory.volume 0 c :=
    ((hQ.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn.mono hKU).intervalIntegrable_of_Icc
      hc.le
  have hDi : Qp D MeasureTheory.volume 0 c :=
    (hD.continuousOn.mono hKU).intervalIntegrable_of_Icc hc.le
  have fH9 (s : ℝ) (hs : s ∈ Set.Ioo 0 c) :
      deriv Q s = -(3 * s ^ 2 * S s + s ^ 3 * deriv S s) +
        (E s + s * deriv E s) / 4 := by
    have hSd := ((hS.contDiffAt (hU.mem_nhds (hKU (Set.Ioo_subset_Icc_self hs)))).differentiableAt
      (by simp)).hasDerivAt
    have hEd := ((hE.contDiffAt (hU.mem_nhds (hKU (Set.Ioo_subset_Icc_self hs)))).differentiableAt
      (by simp)).hasDerivAt
    convert! ((((hasDerivAt_pow 3 s).mul hSd).neg).add
      (((hasDerivAt_id s).mul hEd).div_const 4)).deriv using 1 <;>
      simp only [Q, Nat.cast_ofNat, Nat.reduceSub, one_mul, id_eq]
  let I := fp1 F T (A.wJ Z) c
  have cra (s : ℝ) (hs : s ∈ Set.Ioo 0 c) :
      I s = (n : ℝ) / c ^ 2 + (deriv Q s - D s / 2) / c ^ 2 := by
    have hαd := (hα.contMDiffAt (hU.mem_nhds (hKU (Set.Ioo_subset_Icc_self hs)))).mdifferentiableAt
      (by simp)
    have hSd := (qeM F jo T iE b hb hmax ko
      (A.wJ Z) s hs hαd).deriv
    have hEd := (qeN jo aaJ ko
      A Z b hb hmax s (Set.Ioo_subset_Icc_self hs)).deriv
    rw [fH9 s hs]
    dsimp only [S, E, D, I, fp1]
    rw [hSd, hEd]
    ring
  have hRi : Qp
      (fun s ↦ (n : ℝ) / c ^ 2 + (deriv Q s - D s / 2) / c ^ 2)
      MeasureTheory.volume 0 c := intervalIntegrable_const.add ((hQi.sub (hDi.div_const 2)).div_const _)
  have hIi : Qp I MeasureTheory.volume 0 c := hRi.congr_uIoo (by
    intro s hs
    have hs' : s ∈ Set.Ioo 0 c := by simpa only [Set.uIoo_of_le hc.le] using hs
    exact (cra s hs').symm)
  have avp : (∫ s in 0..c, deriv Q s) = Q c - Q 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hQi
    intro s hs
    have hs' : s ∈ Set.Icc 0 c := by simpa only [Set.uIcc_of_le hc.le] using hs
    exact ((hQ.contDiffAt (hU.mem_nhds (hKU hs'))).differentiableAt (by simp)).hasDerivAt
  have hQ0 : Q 0 = 0 := by simp [Q]
  have afT : (∫ s in 0..c, D s) = A.action Z b :=
    (fp4 A Z b hb hmax).symm
  refine ⟨hIi, ?_⟩
  change (∫ s in 0..c, I s) = (n : ℝ) / c - 2 * c * S c - _ / c ^ 2
  calc
    (∫ s in 0..c, I s) =
        ∫ s in 0..c, ((n : ℝ) / c ^ 2 + (deriv Q s - D s / 2) / c ^ 2) :=
      intervalIntegral.integral_congr_Ioo_of_le hc.le cra
    _ = c * ((n : ℝ) / c ^ 2) + (Q c - A.action Z b / 2) / c ^ 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hQi.sub (hDi.div_const 2)).div_const _), intervalIntegral.integral_const,
        intervalIntegral.integral_div,
        intervalIntegral.integral_sub hQi (hDi.div_const 2), intervalIntegral.integral_div,
        avp, afT, hQ0, sub_zero]
      simp only [sub_zero, smul_eq_mul]
    _ = (n : ℝ) / c - 2 * c * S c -
        bwq F T (A.gamma Z)
          (cvH F T (A.gamma Z)) b / c ^ 2 := by
      rw [qeO jo aaJ ko A Z b hb hmax]
      dsimp only [Q, S, E, c]
      field_simp [hc.ne']
      ring
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem y5f {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (q : M) (s : ℝ) (a v w : Qc (𝓡 n) q)
    (hv : (F.metric (T - s ^ 2)).inner q v v = 1) :
    b7d F T q s a v (v + w) -
      b7d F T q s a v w - 1 =
        2 * (F.metric (T - s ^ 2)).inner q v w := by
  dsimp only [b7d]
  simp only [map_add, add_apply, hv, (F.metric (T - s ^ 2)).symm q w v]
  ring
set_option backward.isDefEq.respectTransparency false in
theorem y5g {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (q : M) (s : ℝ)
    (hs : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (a v w : Qc (𝓡 n) q) (f fp : ℝ)
    (hv : (F.metric (T - s ^ 2)).inner q v v = 1) :
    b7d F T q s a (f • v) (fp • v + f • w) =
      fp ^ 2 + (2 * (F.metric (T - s ^ 2)).inner q v w) * f * fp +
        b7d F T q s a v w * f ^ 2 := by
  let D := F.connection (T - s ^ 2)
  obtain ⟨H, hH⟩ := mkj F T iE aaJ ko q s hs
    D.aF (b1D jo D).contMDiffOn
  have dw9 : D.k8 D.aF q (f • v) (f • v) =
      f ^ 2 * D.k8 D.aF q v v := by
    rw [hH, hH]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  dsimp only [b7d]
  rw [jFj jo D, jFk jo D,
    jFl jo D, dw9]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hv,
    (F.metric (T - s ^ 2)).symm q w v]
  ring
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem y46 {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T iE : ℝ) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J)
    (α : ℝ → M) (P : ∀ s, Qc (𝓡 n) (α s)) (c : ℝ) (hc : 0 < c)
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 c ⊆ U)
    (htime : U ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE))
    (hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hP : aL5 F T α P U)
    (hunit : ∀ s ∈ U, (F.metric (T - s ^ 2)).inner (α s) (P s) (P s) = 1) :
    ∃ (V : Set ℝ) (B C : ℝ → ℝ), IsOpen V ∧ Set.Icc 0 c ⊆ V ∧ V ⊆ U ∧
      Qn ℝ ∞ B V ∧ Qn ℝ ∞ C V ∧
      ∀ s ∈ Set.Icc 0 c,
        B s = -4 * s * (F.connection (T - s ^ 2)).e4 (α s) (P s) (P s) ∧
        ∀ f fp : ℝ,
          b7d F T (α s) s (jV α s) (f • P s)
            (fp • P s - (2 * s * f) •
              cmz jo (F.connection (T - s ^ 2)) (α s) (P s)) =
            fp ^ 2 + B s * f * fp + C s * f ^ 2 := by
  let K := Set.Icc 0 c
  have hKd : Qz ℝ K := uniqueDiffOn_Icc hc
  obtain ⟨HP⟩ := eem α P U K hU hKU
    isCompact_Icc hα hP.smooth
  obtain ⟨HA⟩ := mkk α U K hU hKU isCompact_Icc hKd hα
  obtain ⟨HW⟩ := mj9 F T iE aaJ ko
    α P U K hU hKU isCompact_Icc hKd (hKU.trans htime) hα HP
  let g : ℝ → ℝ × M := fun s ↦ (s, α s)
  have hg : Qf (𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞ g U :=
    contMDiffOn_id.prodMk hα
  let V := U ∩ g ⁻¹' (HA.domain ∩ HW.domain)
  have hV : IsOpen V := hg.continuousOn.isOpen_inter_preimage hU
    (HA.acq.inter HW.acq)
  have hKV : K ⊆ V := fun s hs ↦ ⟨hKU hs, HA.arY s hs, HW.arY s hs⟩
  have hαV := hα.mono (show V ⊆ U from Set.inter_subset_left)
  have hgV := hg.mono (show V ⊆ U from Set.inter_subset_left)
  let A0 : ∀ s, Qc (𝓡 n) (α s) := fun s ↦ HA.extension s (α s)
  let W : ∀ s, Qc (𝓡 n) (α s) := fun s ↦ HW.extension s (α s)
  have hA0 : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, A0 s⟩ : Ql (𝓡 n) M)) V :=
    HA.smooth.comp hgV (fun _ hs ↦ hs.2.1)
  have hW : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, W s⟩ : Ql (𝓡 n) M)) V :=
    HW.smooth.comp hgV (fun _ hs ↦ hs.2.2)
  have hPV := hP.smooth.mono (show V ⊆ U from Set.inter_subset_left)
  have hPW : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, P s + W s⟩ : Ql (𝓡 n) M)) V := by
    have hsum := qey α (fun i : Fin 2 ↦ ![P, W] i) V hV hαV (by
      intro i
      fin_cases i
      · exact hPV
      · exact hW)
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hsum
  let C : ℝ → ℝ := fun s ↦ b7d F T (α s) s (A0 s) (P s) (W s)
  let C1 : ℝ → ℝ := fun s ↦
    b7d F T (α s) s (A0 s) (P s) (P s + W s)
  let B : ℝ → ℝ := fun s ↦ C1 s - C s - 1
  have hC := mke F jo T iE aaJ ko
    α A0 P W V hV (fun _ hs ↦ htime hs.1) hαV hA0 hPV hW
  have hC1 := mke F jo T iE aaJ ko
    α A0 P (fun s ↦ P s + W s) V hV (fun _ hs ↦ htime hs.1) hαV hA0 hPV hPW
  refine ⟨V, B, C, hV, hKV, Set.inter_subset_left, (hC1.sub hC).sub contDiffOn_const, hC, ?_⟩
  intro s hs
  have aH8 : A0 s = jV α s := (HA.agrees s hs).trans
    (cnv α K s (hKd s hs)
      ((hα.contMDiffAt (hU.mem_nhds (hKU hs))).mdifferentiableAt (by simp)))
  have aTi : W s = -(2 * s) •
      cmz jo (F.connection (T - s ^ 2)) (α s) (P s) :=
    (HW.agrees s hs).trans (aL5.qeQ F jo T iE
      aaJ ko α P K U hU hα hP HP s hs (hKU hs) (hKd s hs) (htime (hKU hs)))
  have qeR : B s = 2 * (F.metric (T - s ^ 2)).inner (α s) (P s) (W s) :=
    y5f F T (α s) s (A0 s) (P s) (W s) (hunit s (hKU hs))
  refine ⟨?_, ?_⟩
  · rw [qeR, aTi]
    simp only [map_smul, smul_apply, smul_eq_mul,
      (F.metric (T - s ^ 2)).symm (α s) (P s) _, gzU]
    ring
  · intro f fp
    have h := y5g F jo T iE aaJ ko
      (α s) s (htime (hKU hs)) (A0 s) (P s) (W s) f fp (hunit s (hKU hs))
    rw [← qeR] at h
    change _ = fp ^ 2 + B s * f * fp + C s * f ^ 2 at h
    rw [aH8, aTi, smul_smul,
      show f * -(2 * s) = -(2 * s * f) by ring, neg_smul, ← sub_eq_add_neg] at h
    exact h
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T b iE : ℝ}
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem mkb
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (hb : 0 < b) (hmax : b < iE)
    {P : adA F T 0 b} (V : aqx F T 0 b P)
    (D : aHY V) :
    Qp (bDB V D) MeasureTheory.volume 0 (Real.sqrt b) := by
  let K := abF 0 b
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  obtain ⟨hU, hKU, _⟩ := qez V
  have hf : Qf (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z ↦ V.wJ z.1 z.2) V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hi : Qo (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ)) ∞ (fun s : ℝ ↦ (s, (0 : ℝ))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hα : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    hf.comp hi.contMDiffOn (fun _ hs ↦ hs)
  have hKd : Qz ℝ K := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt (le_refl 0) hb)
  have htime : K ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) := by
    intro s hs
    have hs0 : 0 ≤ s := by simpa only [K, abF, Real.sqrt_zero] using hs.1
    exact ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le hs0,
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)⟩
  obtain ⟨H⟩ := mj9 F T iE aaJ ko
    V.ac1 (atq V) U K hU hKU isCompact_Icc hKd htime hα
    D.aD9
  let g : ℝ → ℝ × M := fun s ↦ (s, V.ac1 s)
  have hg : Qf (𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞ g U :=
    contMDiffOn_id.prodMk hα
  let W := U ∩ g ⁻¹' (D.aNZ.domain ∩ D.aD9.domain ∩ H.domain) ∩
    Set.Ioo (-Real.sqrt iE) (Real.sqrt iE)
  have hW : IsOpen W := (hg.continuousOn.isOpen_inter_preimage hU
    ((D.aNZ.acq.inter D.aD9.acq).inter
      H.acq)).inter isOpen_Ioo
  have hKW : K ⊆ W := fun s hs ↦
    ⟨⟨hKU hs, ⟨D.aNZ.arY s hs, D.aD9.arY s hs⟩,
      H.arY s hs⟩, htime hs⟩
  have hgW := hg.mono (show W ⊆ U from fun _ h ↦ h.1.1)
  let A := fun s ↦ D.aNZ.extension s (V.ac1 s)
  let Y := fun s ↦ D.aD9.extension s (V.ac1 s)
  let Z := fun s ↦ H.extension s (V.ac1 s)
  have hA : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨V.ac1 s, A s⟩ : Ql (𝓡 n) M)) W :=
    D.aNZ.smooth.comp hgW (fun _ hs ↦ hs.1.2.1.1)
  have hY : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨V.ac1 s, Y s⟩ : Ql (𝓡 n) M)) W :=
    D.aD9.smooth.comp hgW (fun _ hs ↦ hs.1.2.1.2)
  have hZ : Qf (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨V.ac1 s, Z s⟩ : Ql (𝓡 n) M)) W :=
    H.smooth.comp hgW (fun _ hs ↦ hs.1.2.2)
  have hsmooth := mke F jo T iE aaJ ko
    V.ac1 A Y Z W hW Set.inter_subset_right
    (hα.mono (fun _ h ↦ h.1.1)) hA hY hZ
  have hcont : Qg (bDB V D) K := by
    apply (hsmooth.continuousOn.mono hKW).congr
    intro s hs
    rw [qeP]
    change _ = b7d F T (V.ac1 s) s
      (D.aNZ.extension s (V.ac1 s))
      (D.aD9.extension s (V.ac1 s)) (H.extension s (V.ac1 s))
    rw [D.aNZ.agrees s hs, D.aD9.agrees s hs, H.agrees s hs]
  apply ContinuousOn.intervalIntegrable_of_Icc (Real.sqrt_nonneg b)
  simpa only [K, abF, Real.sqrt_zero] using hcont
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
namespace bfZ
variable {S : afB.{u}} (A : bfZ S)
  (P : btn.{u}) {p : afC S.constants}
  {F : kW.{u}} {O : adG F}
  (hp : S.avL p) (old : apF p F O)
  {Q : cbO.{u} p} {N : bMu p Q}
  (controls : dcK p F O Q N)
  {L : aRq F O.H} (R : dFO L)
include P hp old controls in
theorem yta (t : ℝ) (ht : t ∈ R.history.generalized.interval)
    (l7 : t = 0 ∨ t ∉ L.dFP)
    (x : (R.history.generalized.slice t).carrier)
    (hQ : (A.ch5 N.nO)⁻¹ ^ 2 ≤ R.history.generalized.scalar ⟨t, x⟩) :
    aRg (F := R.history.generalized) t x S.setup.epsilon S.setup.C := by
  have htO : t ∈ abg O :=
    (show t ∈ L.cvl.interval from R.history.aPg ▸ ht)
  have hreg : t ∉ F.lG := by
    rcases l7 with rfl | hreg
    · exact F.cAv
    · exact fun hs => hreg ((L.p1o htO).mpr hs)
  have hr : A.ch5 N.nO ≤ N.nO :=
    (A.maX N.r_pos).le.trans (A.jZb N.nO)
  have hi : N.nO⁻¹ ≤ (A.ch5 N.nO)⁻¹ :=
    (inv_le_inv₀ N.r_pos (A.iBH N.r_pos)).2 hr
  have ap3 : N.nO⁻¹ ^ 2 ≤ (A.ch5 N.nO)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr N.r_pos.le) hi 2
  have adD : N.nO⁻¹ ^ 2 ≤ (F.connection t).aF
      (R.history.history.forward t ht x) := by
    rw [R.history.aBH]
    exact ap3.trans hQ
  have h := R.history.dpF P.m13 t ht hreg x
    (controls.canonical t htO (O.adn htO) _ adD)
  simpa only [old.aaX, old.C_eq, hp.ayk] using h
include P hp old controls in
theorem ytb
    (reference : edA L R.history) :
    ∃ I : zX R.history.generalized O.H (F.slice L.start).carrier,
      I.reference = reference.reference ∧ I.r₀ = A.ch5 N.nO ∧
        I.epsilon = S.setup.epsilon ∧ I.constant = S.setup.C ∧
        I.awW = S.aiz.awW ∧
        I.chU = L.dFP := by
  refine ⟨{
  reference := reference.reference
  dU2 := by
    intro t ht
    have h : t ∈ L.cvl.interval := R.history.aPg ▸ ht
    exact h.1
  dFp := by
    intro t ht
    exact (show t ∈ L.cvl.interval from R.history.aPg ▸ ht)
  dFq := by
    intro t ht
    exact R.history.aPg.symm ▸ (show t ∈ L.cvl.interval from ht)
  eVx := by
    rw [R.history.aPg]
    exact fun h => lt_irrefl O.H h.2
  chU := L.dFP
  pOM := L.ysj
  jVw := L.ysk
  jVx := R.jVx
  l2A := by
    intro q hq
    have h := (p1q old R q.1 hq).2.1 q.2 (mem_univ _)
    change 0 ≤ (R.history.generalized.connection q.1).aF q.2 + _
    rw [neg_div] at h
    linarith
  jVy := by
    intro q hq abH
    exact (p1q old R q.1 hq).2.2 q.2 (mem_univ _) abH
  pON := ⟨-6, fun q hq => ysn old R q.1 hq q.2⟩
  r₀ := A.ch5 N.nO
  cnQ := A.iBH N.r_pos
  epsilon := S.setup.epsilon
  epsilon_pos := S.setup.epsilon_pos
  xRr := by
    have h := S.setup.a3g.trans (min_le_left _ _)
    linarith
  l2B := by
    simpa only [old.aaX, hp.ayk] using old.l2B hp
  constant := S.setup.C
  an2 := S.setup.C_pos
  awW := S.aiz.awW
  bGd := S.aiz.bGd
  dp1 := A.ysf P hp old controls R
  lM6_bound := A.ysm hp old controls R
  dpF := A.yta P hp old controls R },
    rfl, rfl, rfl, rfl, rfl, rfl⟩
include P hp old controls in
theorem aBF :
    ∃ reference : edA L R.history,
      ∃ I : zX R.history.generalized O.H (F.slice L.start).carrier,
        I.reference = reference.reference ∧ I.r₀ = A.ch5 N.nO ∧
          I.epsilon = S.setup.epsilon ∧ I.constant = S.setup.C ∧
          I.awW = S.aiz.awW ∧
          I.chU = L.dFP ∧
          ∃ limit : bjx I,
          ∃ horn : btY I,
            horn.limit = limit ∧
              anJ * S.setup.epsilon ≤ S.aiz.cKf.l8 := by
  obtain ⟨reference⟩ := P.ysv R
  obtain ⟨I, href, hr, he, hC, hA, avE⟩ := A.ytb P hp old controls R reference
  refine ⟨reference, I, href, hr, he, hC, hA, avE, ?_⟩
  have cQ : I.epsilon ≤ S.aiz.dVe := by
    rw [he]
    linarith [S.aiz.jXc, S.setup.epsilon_pos]
  simpa only [he] using ysP S I cQ
end bfZ
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (lOn)
end PoincareMT.Proofs.M09
end
