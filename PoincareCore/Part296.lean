/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Group.CocompactMap
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import PoincareCore.Part293
import PoincareCore.Part294
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ContinuousOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsManifold
local notation:max "Qg" => MDifferentiableAt
local notation:max "Qh" => ContDiff
local notation:max "Qi" => HasCompactSupport
local notation:max "Qj" => ContMDiffAt
local notation:max "Qk" => IsContinuousRiemannianBundle
local notation:max "Ql" => Continuous
local notation:max "Qm" => ContMDiffOn
local notation:max "Qn" => TangentBundle
local notation:max "Qo" => HasDerivAt
local notation:max "Qp" => NormedAddCommGroup
local notation:max "Qq" => IsCompact
local notation:max "Qr" => AddCircle
local notation:max "Qs" => LocallyCompactSpace
local notation:max "Qt" => LipschitzOnWith
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => MeasurableSet
local notation:max "Qw" => ContDiffAt
local notation:max "Qx" => ContDiffOn
local notation:max "Qy" => EMetricSpace
local notation:max "Qz" => Differentiable
local notation:max "Ja" => ContMDiff
local notation:max "Jb" => CompleteSpace
local notation:max "Jc" => MeasurableSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT
theorem uAQ
    {f g : ℝ → ℝ} (hf : Ql f) (hfpos : ∀ x, 0 < f x)
    (hg : Ql g) (eNo : ∀ x, 0 ≤ g x)
    {l u A τ : ℝ} (hlu : l < u) (hA : 0 ≤ A) (hτ : 3 < τ)
    (T : Set (ℝ × ℝ))
    (hT : ∀ p ∈ T, l ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ u)
    (hfocus : ∀ p ∈ T,
      (∫ x in p.1..p.2, f x) ≤ A * ∫ x in p.1..p.2, g x) :
    ∃ E : Set ℝ, Qv E ∧ E ⊆ Icc l u ∧
      (∀ p ∈ T, Icc p.1 p.2 ⊆ E) ∧
      (∫ x in E, f x) ≤ (τ * A) * ∫ x in l..u, g x := by
  let Q := (fun p : ℝ × ℝ => (p.1 - l, p.2 - l)) '' T
  have hQ (q : ℝ × ℝ) (hq : q ∈ Q) :
      0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ u - l := by
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨ha, hab, hb⟩ := hT p hp
    exact ⟨sub_nonneg.mpr ha, sub_lt_sub_right hab l, sub_le_sub_right hb l⟩
  have h8K (q : ℝ × ℝ) (hq : q ∈ Q) :
      (∫ x in q.1..q.2, f (x + l)) ≤ A * ∫ x in q.1..q.2, g (x + l) := by
    obtain ⟨p, hp, rfl⟩ := hq
    simpa only [intervalIntegral.integral_comp_add_right, sub_add_cancel] using hfocus p hp
  obtain ⟨B, hB, hBsub, hcover, hbound⟩ :=
    oCV
      (hf.comp (continuous_id.add continuous_const)) (fun x => hfpos (x + l))
      (hg.comp (continuous_id.add continuous_const)) (fun x => eNo (x + l))
      (sub_pos.mpr hlu) hA hτ Q hQ h8K
  let E := (fun x : ℝ => x + l) '' B
  have hE : Qv E :=
    (MeasurableEquiv.addRight l).measurableEmbedding.measurableSet_image' hB
  have bai : E ⊆ Icc l u := by
    rintro _ ⟨x, hx, rfl⟩
    have h := hBsub hx
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have al5 : (∫ x in E, f x) = ∫ x in B, f (x + l) :=
    (measurePreserving_add_right (volume : Measure ℝ) l).setIntegral_image_emb
      (MeasurableEquiv.addRight l).measurableEmbedding f B
  refine ⟨E, hE, bai, ?_, ?_⟩
  · intro p hp x hx
    refine ⟨x - l, hcover (p.1 - l, p.2 - l) ⟨p, hp, rfl⟩ ?_, sub_add_cancel x l⟩
    exact ⟨sub_le_sub_right hx.1 l, sub_le_sub_right hx.2 l⟩
  · rw [al5]
    change (∫ x in B, f (x + l)) ≤ (τ * A) * ∫ x in (0 : ℝ)..u - l, g (x + l) at hbound
    simpa only [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel] using hbound
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
theorem uvl
    {a : aW → ℝ} {O : Set aW} (hO : IsOpen O)
    (ha : Qx ℝ ∞ a O) (s : ℝ)
    (hpoint : ∀ x ∈ Icc (0 : ℝ) c9, g8 x s ∈ O)
    (hpos : ∀ x ∈ Icc (0 : ℝ) c9, 0 < a (g8 x s)) :
    Tendsto (fun m : ℕ => ∫ x in Icc (0 : ℝ) c9,
      fderiv ℝ (fun q => Real.log (a q + 1 / ((m : ℝ) + 1)))
        (g8 x s) (EuclideanSpace.single (1 : Fin 2) 1)) atTop
      (𝓝 (∫ x in Icc (0 : ℝ) c9,
        fderiv ℝ a (g8 x s) (EuclideanSpace.single (1 : Fin 2) 1) /
          a (g8 x s))) := by
  let b1 : aW := EuclideanSpace.single (1 : Fin 2) 1
  let F := fun x : ℝ => a (g8 x s)
  let G := fun x : ℝ => fderiv ℝ a (g8 x s) b1 / F x
  have aak : Ql (fun x : ℝ => g8 x s) := by
    unfold g8
    fun_prop
  have hF : Qd F (Icc (0 : ℝ) c9) :=
    ha.continuousOn.comp aak.continuousOn hpoint
  have hD : Qd (fun x => fderiv ℝ a (g8 x s) b1)
      (Icc (0 : ℝ) c9) :=
    ((ha.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn.comp
      aak.continuousOn hpoint
  have hG : IntegrableOn G (Icc (0 : ℝ) c9) volume :=
    (hD.div hF (fun x hx => (hpos x hx).ne')).integrableOn_compact isCompact_Icc
  have uvm : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) c9), 0 < F x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hpos x hx
  have hlim := q6.kMa
    (hF.aemeasurable measurableSet_Icc) uvm hG
  convert hlim using 1
  funext m
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hepsilon : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have hden : 0 < a (g8 x s) + 1 / ((m : ℝ) + 1) :=
    add_pos (hpos x hx) hepsilon
  have hd := (((ha.contDiffAt (hO.mem_nhds (hpoint x hx))).differentiableAt
    (by simp)).hasFDerivAt.add_const (1 / ((m : ℝ) + 1))).log hden.ne'
  have hnormal : fderiv ℝ (fun q => Real.log (a q + 1 / ((m : ℝ) + 1)))
      (g8 x s) b1 =
        fderiv ℝ a (g8 x s) b1 / (a (g8 x s) + 1 / ((m : ℝ) + 1)) := by
    rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hnormal]
  dsimp only [F, G]
  field_simp [(hpos x hx).ne']
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem eqY
    {f : aW → M} {p : aW}
    (hf : Qj (𝓡 2) (𝓡 n) ∞ f p) (i j : Fin 2) :
    Qw ℝ ∞ (fun q => xZ g f q i j) p := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have he (k : Fin 2) : Qj (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun q : aW => (⟨q, e k⟩ : Qn (𝓡 2) aW)) p := by
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := e k)⟩
  have h := (q6.eIA g hf).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial aW ℝ) (he i) (he j)
  have hg : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => xZ g f q i j) p := by
    simpa [q6.bEG, xZ, e] using
      (Bundle.contMDiffAt_totalSpace.mp h).2
  exact contMDiffAt_iff_contDiffAt.mp hg
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set MeasureTheory
open scoped ContDiff
namespace PoincareMT
open Proofs.lT
variable {E : Type*} [Qp E] [NormedSpace ℝ E]
theorem uu8
    {J0 J1 : aW → E}
    (hc0 : Qd J0 pJ)
    (hc1 : Qd J1 pJ)
    (hd0 : ∀ p ∈ ay3, Qu ℝ J0 p)
    (hd1 : ∀ p ∈ ay3, Qu ℝ J1 p)
    (hi : IntegrableOn (fun p =>
      fderiv ℝ J0 p (EuclideanSpace.single (0 : Fin 2) 1) +
        fderiv ℝ J1 p (EuclideanSpace.single (1 : Fin 2) 1))
      pJ volume) :
    (∫ p in pJ,
      fderiv ℝ J0 p (EuclideanSpace.single (0 : Fin 2) 1) +
        fderiv ℝ J1 p (EuclideanSpace.single (1 : Fin 2) 1)) =
      ((∫ x in Icc (0 : ℝ) c9, J1 (g8 x 1)) -
        ∫ x in Icc (0 : ℝ) c9, J1 (g8 x 0)) +
      ((∫ y in Icc (0 : ℝ) 1, J0 (g8 c9 y)) -
        ∫ y in Icc (0 : ℝ) 1, J0 (g8 0 y)) := by
  let L : (ℝ × ℝ) →L[ℝ] aW :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)
  have hL (q : ℝ × ℝ) : L q = g8 q.1 q.2 := by
    ext i
    fin_cases i <;> simp [L, g8]
  have hL0 : L (1, 0) = EuclideanSpace.single (0 : Fin 2) 1 := by simp [L]
  have hL1 : L (0, 1) = EuclideanSpace.single (1 : Fin 2) 1 := by simp [L]
  let D := fun p =>
    fderiv ℝ J0 p (EuclideanSpace.single (0 : Fin 2) 1) +
      fderiv ℝ J1 p (EuclideanSpace.single (1 : Fin 2) 1)
  have hclosed (q : ℝ × ℝ) (hq : q ∈ Icc ((0 : ℝ), (0 : ℝ)) (c9, 1)) :
      L q ∈ pJ := by
    rw [hL]
    exact ⟨hq.1.1, hq.2.1, hq.1.2, hq.2.2⟩
  have hopen (q : ℝ × ℝ)
      (hq : q ∈ Ioo (0 : ℝ) c9 ×ˢ Ioo (0 : ℝ) 1) :
      L q ∈ ay3 := by
    rw [hL]
    intro i _
    fin_cases i
    · exact hq.1
    · exact hq.2
  have hpi : IntegrableOn (fun q : ℝ × ℝ => D (L q))
      (Icc ((0 : ℝ), (0 : ℝ)) (c9, 1)) volume := by
    have h := bO0.integrable_comp_of_integrable
      (hi.mono_set interior_subset)
    simpa +instances only [IntegrableOn, Measure.prod_restrict, Icc_prod_eq, hL, D,
      Function.comp_def] using! h
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun q => J0 (L q)) (fun q => J1 (L q))
    (fun q => (fderiv ℝ J0 (L q)).comp L) (fun q => (fderiv ℝ J1 (L q)).comp L)
    ((0 : ℝ), (0 : ℝ)) (c9, 1)
    (show ((0 : ℝ), (0 : ℝ)) ≤ (c9, 1) from
      ⟨by unfold c9; positivity, zero_le_one⟩)
    (hc0.comp L.continuous.continuousOn hclosed)
    (hc1.comp L.continuous.continuousOn hclosed)
    (fun q hq => (hd0 _ (hopen q hq)).hasFDerivAt.comp q L.hasFDerivAt)
    (fun q hq => (hd1 _ (hopen q hq)).hasFDerivAt.comp q L.hasFDerivAt)
    (by simpa only [ContinuousLinearMap.comp_apply, hL0, hL1] using hpi)
  have hpre : bl5.symm ⁻¹' pJ =
      Icc ((0 : ℝ), (0 : ℝ)) (c9, 1) := by
    ext q
    change (0 ≤ q.1 ∧ q.1 ≤ c9 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1) ↔
      (0 ≤ q.1 ∧ 0 ≤ q.2) ∧ q.1 ≤ c9 ∧ q.2 ≤ 1
    tauto
  have hint := d3n.symm.setIntegral_preimage_emb
    bl5.symm.measurableEmbedding D pJ
  rw [hpre] at hint
  have aE4 : (∫ p in pJ, D p) =
      ∫ q in Icc ((0 : ℝ), (0 : ℝ)) (c9, 1), D (L q) := by
    convert hint.symm using 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => congrArg D (hL q)
  rw [aE4]
  simp only [ContinuousLinearMap.comp_apply, hL0, hL1] at hdiv
  have hp : 0 ≤ c9 := by unfold c9; positivity
  simp only [hL, intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))] at hdiv
  simpa only [D, hL, sub_eq_add_neg, add_assoc] using hdiv
end PoincareMT
end
end
section
set_option autoImplicit true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
local macro "D.hessian_nonneg_of_isLocalMin" : term =>
  `(PoincareMT.aO.k63 $(Lean.mkIdent `D))
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
private theorem ouc
    {a : aW → ℝ} {p : aW} (ha : Qw ℝ 2 a p)
    (ε : ℝ) (hpos : a p + ε ≠ 0) (v : aW) :
    fderiv ℝ (fun q => fderiv ℝ (fun r => Real.log (a r + ε)) q v) p v =
      fderiv ℝ (fun q => fderiv ℝ a q v) p v / (a p + ε) -
        (fderiv ℝ a p v) ^ 2 / (a p + ε) ^ 2 := by
  have fO : (fun q => fderiv ℝ (fun r => a r + ε) q v) =ᶠ[𝓝 p]
      fun q => fderiv ℝ a q v := by
    filter_upwards [ha.eventually (by norm_num)] with q hq
    rw [((hq.differentiableAt (by norm_num)).hasFDerivAt.add_const ε).fderiv]
  have udI := congrArg (fun L : aW →L[ℝ] ℝ => L v)
    ((ha.differentiableAt (by norm_num)).hasFDerivAt.add_const ε).fderiv
  rw [q6.jh5 (ha.add contDiffAt_const) hpos v,
    fO.fderiv_eq, udI]
theorem udJ
    {a : aW → ℝ} {O : Set aW} {p : aW} {K ε : ℝ}
    (d e : aW) (hO : IsOpen O) (hp : p ∈ O) (ha : Qx ℝ ∞ a O)
    (hnonneg : ∀ q ∈ O, 0 ≤ a q) (hK : 0 ≤ K) (hε : 0 < ε)
    (l7 : 0 < a p →
      ((fderiv ℝ a p d) ^ 2 + (fderiv ℝ a p e) ^ 2) / a p -
        2 * K * (a p) ^ 2 ≤
      fderiv ℝ (fun q => fderiv ℝ a q d) p d +
        fderiv ℝ (fun q => fderiv ℝ a q e) p e) :
    -2 * K * a p ≤
      fderiv ℝ (fun q => fderiv ℝ (fun r => Real.log (a r + ε)) q d) p d +
        fderiv ℝ (fun q => fderiv ℝ (fun r => Real.log (a r + ε)) q e) p e := by
  have hap : Qw ℝ ∞ a p := ha.contDiffAt (hO.mem_nhds hp)
  have oud : Qw ℝ 2 a p := hap.of_le (WithTop.coe_le_coe.mpr le_top)
  have hpos : 0 < a p + ε := add_pos_of_nonneg_of_pos (hnonneg p hp) hε
  by_cases hpa : 0 < a p
  · rw [ouc oud ε hpos.ne' d,
      ouc oud ε hpos.ne' e]
    have hreg := l7 hpa
    have z8 := q6.nUX
      (a := a p) (ε := ε) (b :=
        fderiv ℝ (fun q => fderiv ℝ a q d) p d +
          fderiv ℝ (fun q => fderiv ℝ a q e) p e)
      (c := 1 + K * a p)
      (q := (fderiv ℝ a p d) ^ 2 + (fderiv ℝ a p e) ^ 2)
      hpa hε (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by
        convert hreg using 1
        ring)
    have hbound : -2 * K * a p ≤ -2 * K * (a p) ^ 2 / (a p + ε) := by
      apply (le_div_iff₀ hpos).mpr
      nlinarith [mul_nonneg (mul_nonneg hK hpa.le) hε.le]
    calc
      -2 * K * a p ≤ -2 * K * (a p) ^ 2 / (a p + ε) := hbound
      _ ≤ _ := by convert z8 using 1 <;> ring
  · have hz : a p = 0 := le_antisymm (le_of_not_gt hpa) (hnonneg p hp)
    have hlog : Qw ℝ ∞ (fun q => Real.log (a q + ε)) p :=
      (hap.add contDiffAt_const).log hpos.ne'
    have hmin : IsLocalMin (fun q => Real.log (a q + ε)) p := by
      filter_upwards [hO.mem_nhds hp] with q hq
      rw [hz, zero_add]
      exact Real.strictMonoOn_log.monotoneOn hε
        (add_pos_of_nonneg_of_pos (hnonneg q hq) hε)
        (le_add_of_nonneg_left (hnonneg q hq))
    let D := (RiemannianMetric.aFI 2).a6k
    have hdir (v : aW) : 0 ≤
        fderiv ℝ (fun q => fderiv ℝ (fun r => Real.log (a r + ε)) q v) p v := by
      have h := D.hessian_nonneg_of_isLocalMin
        (contMDiffAt_iff_contDiffAt.mpr hlog) hmin v
      rw [D.kKi hlog] at h
      rw [q6.ckt (hlog.of_le (WithTop.coe_le_coe.mpr le_top)) v v]
      exact h
    simpa only [hz, mul_zero] using add_nonneg (hdir d) (hdir e)
theorem oue
    {f : aW → ℝ} {p : aW} (hf : Qw ℝ 2 f p)
    (c : ℝ) (d : aW) :
    fderiv ℝ (fun q => fderiv ℝ f q (c • d)) p (c • d) =
      c ^ 2 * fderiv ℝ (fun q => fderiv ℝ f q d) p d := by
  rw [q6.ckt hf (c • d) (c • d), q6.ckt hf d d]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem uoN
    (g : RiemannianMetric n M) {f h : aW → M}
    (heq : EqOn f h pJ) :
    abV g f =ᵐ[volume.restrict pJ]
      abV g h := by
  rw [dAh]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
  apply cOx g
  filter_upwards [isOpen_interior.mem_nhds hp] with q hq
  exact heq (interior_subset hq)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set MeasureTheory Metric
namespace PoincareMT.bs8
theorem utc {M E C : Type*}
    [Qp E] [NormedSpace ℝ E] [Qp C]
    (e : M → E) (H : E → C) (A : C → M) (q0 : M)
    {rho delta : ℝ} (hdelta : 0 < delta)
    (hcap : ∀ q : M, dist (e q) (e q0) < delta →
      ‖H (e q)‖ < rho / 4 ∧ A (H (e q)) = q)
    (gamma : ℝ → M) (W : ℝ → E)
    (hW : MemLp W 2 (volume.restrict (Icc (0 : ℝ) Real.pi)))
    (avp : ∀ theta ∈ Icc (0 : ℝ) Real.pi,
      e (gamma theta) - e (gamma 0) = ∫ s in (0 : ℝ)..theta, W s)
    (fO : dist (e (gamma 0)) (e q0) < delta / 2)
    (cQ : Real.pi * (∫ theta in Icc (0 : ℝ) Real.pi, ‖W theta‖ ^ 2) <
      (delta / 2) ^ 2) :
    MapsTo (H ∘ e ∘ gamma) (Icc (0 : ℝ) Real.pi) (ball 0 (rho / 4)) ∧
      ∀ theta ∈ Icc (0 : ℝ) Real.pi, A (H (e (gamma theta))) = gamma theta := by
  have iJ (theta : ℝ) (lX : theta ∈ Icc (0 : ℝ) Real.pi) :
      dist (e (gamma theta)) (e q0) < delta := by
    have hs := juR (e ∘ gamma) W hW avp lX
    have hd : dist (e (gamma theta)) (e (gamma 0)) < delta / 2 := by
      rw [dist_eq_norm]
      change ‖e (gamma theta) - e (gamma 0)‖ ^ 2 ≤ _ at hs
      nlinarith [norm_nonneg (e (gamma theta) - e (gamma 0))]
    exact (dist_triangle _ (e (gamma 0)) _).trans_lt
      ((add_lt_add hd fO).trans_eq (by ring))
  refine ⟨fun theta lX => ?_, fun theta lX => (hcap _ (iJ theta lX)).2⟩
  simpa only [Function.comp_apply, mem_ball, dist_zero_right] using
    (hcap _ (iJ theta lX)).1
end PoincareMT.bs8
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.Euclidean
open Poincare.Analysis.Sobolev.cYz
theorem uum
    {u : aW → ℝ} {a : aW} {r R : ℝ}
    (hrR : r < R) (hu : awB 2 u (ball a R)) :
    MemLp u 4 (volume.restrict (ball a r)) := by
  obtain ⟨oF, alb, hc, -, hone, hs⟩ :=
    Poincare.Analysis.Sobolev.aOi.apg.bzR
      (isCompact_closedBall a r) isOpen_ball (closedBall_subset_ball hrR)
  have hlocal : ac4 1 2 u (ball a R ∩ univ) := by
    simpa only [inter_univ] using ac4.cOY.mpr hu
  have ahv :=
    Poincare.Analysis.Sobolev.b9A.cfe
      1 isOpen_univ isOpen_ball hlocal alb hc hs
  have nW := gus.h7A 1
    isOpen_univ (isClosed_tsupport (fun p => oF p * u p)) hc.mul_right.measure_lt_top.ne
    (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((4 : ℝ) / 3) by norm_num)
    (show ENNReal.ofReal ((4 : ℝ) / 3) ≤ 2 by norm_num)
    (subset_refl _) ahv
  have aCV := (dAw.lal 0
    (by norm_num : (1 : ℝ) ≤ 4 / 3) (by norm_num : (4 : ℝ) / 3 < (2 : ℕ))
    isOpen_univ hc.mul_right (subset_univ _) nW).1.memLp
  norm_num [dAw.cZZ] at aCV
  apply (aCV.restrict (ball a r)).ae_eq
  filter_upwards [ae_restrict_mem measurableSet_ball] with p hp
  change oF p * u p = u p
  rw [hone p (ball_subset_closedBall hp), one_mul]
theorem uun
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ} {a : aW} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hu : MemLp u 2 (volume.restrict (ball a R)))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball a R)))
    (hw : ∀ i, aaK i (V i) u (ball a R))
    {F : ℝ → ℝ} (hF : Qh ℝ 1 F) {K : ℝ} (hK : 0 < K)
    (hDF : ∀ x, |deriv F x| ≤ K) (i : Fin 2) :
    aaK i (fun p => deriv F (u p) * V i p)
      (fun p => F (u p)) (ball a r) := by
  let R' := (r + R) / 2
  have hr' : r < R' := by dsimp only [R']; linarith
  have hR' : R' < R := by dsimp only [R']; linarith
  have hu4 := uum hR' ⟨hu, fun i => ⟨V i, hV i, hw i⟩⟩
  let E := Qa ℝ (Fin 1)
  let U : aW → E := fun p => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => u p)
  let W : Fin 2 → aW → E := fun i p =>
    (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => V i p)
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let G := F ∘ L
  have hG : Qh ℝ 1 G := hF.comp L.contDiff
  have hderiv (z : E) : fderiv ℝ G z = deriv F (z 0) • L := by
    have hd := ((hF.differentiable (by simp) (z 0)).hasDerivAt.hasFDerivAt).comp z
      L.hasFDerivAt
    apply hd.fderiv.trans
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, L]
    ring
  have hLn : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    change ‖z 0‖ ≤ 1 * ‖z‖
    simpa only [one_mul] using PiLp.norm_apply_le z (0 : Fin 1)
  have a1t (z : E) : ‖fderiv ℝ G z‖ ≤ K * (1 + ‖z‖ ^ 2) := by
    rw [hderiv, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ K * 1 := mul_le_mul (hDF (z 0)) hLn (norm_nonneg _) hK.le
      _ ≤ _ := by nlinarith [mul_nonneg hK.le (sq_nonneg ‖z‖)]
  have hU : MemLp U 4 (volume.restrict (ball a R')) :=
    MemLp.of_eval_piLp (fun _ => hu4)
  have hW (j : Fin 2) : MemLp (W j) 2 (volume.restrict (ball a R')) :=
    MemLp.of_eval_piLp (fun _ =>
      (hV j).mono_measure (Measure.restrict_mono (ball_subset_ball hR'.le) le_rfl))
  have aaj (j : Fin 2) (b : Fin 1) : aaK j
      (fun p => W j p b) (fun p => U p b) (ball a R') :=
    (hw j).restrict isOpen_ball (ball_subset_ball hR'.le)
  have hc := q6.gmB hr hr' hU hW aaj hG hK a1t i
  simp only [hderiv, smul_apply, smul_eq_mul] at hc
  exact hc
theorem jvD
    {O : Set aW} (hO : IsOpen O)
    {u : aW → ℝ} {V : Fin 2 → aW → ℝ}
    (hu : MemLp u 2 (volume.restrict O))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i, aaK i (V i) u O)
    {F : ℝ → ℝ} (hF : Qh ℝ 1 F) {K : ℝ} (hK : 0 < K)
    (hDF : ∀ x, |deriv F x| ≤ K) {i : Fin 2} {z : aW → ℝ}
    (hz : MemLp z 2 (volume.restrict O))
    (hwz : aaK i z (fun p => F (u p)) O) :
    z =ᵐ[volume.restrict O] fun p => deriv F (u p) * V i p := by
  classical
  let g := fun p => deriv F (u p) * V i p
  have hg : MemLp g 2 (volume.restrict O) := by
    apply (hV i).of_le_mul (c := K)
      (((hF.continuous_deriv_one).comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
        (hV i).aestronglyMeasurable)
    filter_upwards with p
    change ‖deriv F (u p) * V i p‖ ≤ K * ‖V i p‖
    rw [norm_mul, Real.norm_eq_abs (deriv F (u p))]
    exact mul_le_mul_of_nonneg_right (hDF (u p)) (norm_nonneg _)
  choose R hR hsub using fun a : O => Metric.mem_nhds_iff.mp (hO.mem_nhds a.property)
  let U := fun a : O => ball (a : aW) (R a / 2)
  have hU (a : O) : IsOpen (U a) := isOpen_ball
  have hmem (a : O) : (a : aW) ∈ U a := mem_ball_self (half_pos (hR a))
  have hlocal (a : O) : z =ᵐ[volume.restrict (U a)] g := by
    have hle := Measure.restrict_mono (hsub a) (le_rfl : volume ≤ (volume : Measure aW))
    have cQ : U a ⊆ O := (ball_subset_ball (half_le_self (hR a).le)).trans (hsub a)
    have hle' := Measure.restrict_mono cQ (le_rfl : volume ≤ (volume : Measure aW))
    exact aaK.ae_eq (hU a) (hwz.restrict (hU a) cQ)
      (uun (half_pos (hR a)) (half_lt_self (hR a))
        (hu.mono_measure hle) (fun j => (hV j).mono_measure hle)
        (fun j => (hw j).restrict isOpen_ball (hsub a)) hF hK hDF i)
      ((hz.mono_measure hle').locallyIntegrable (by norm_num))
      ((hg.mono_measure hle').locallyIntegrable (by norm_num))
  obtain ⟨T, hT, hcover⟩ := (HereditarilyLindelofSpace.isLindelof O).elim_countable_subcover
    U hU (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
  exact ae_restrict_of_ae_restrict_of_subset hcover
    ((ae_eq_restrict_biUnion_iff U hT z g).mpr fun a _ => hlocal a)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace PoincareMT
open Poincare.Analysis.Sobolev.bgM
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
theorem umH
    (f : ℕ → aW → ℝ) (hf : ∀ j, Qh ℝ 1 (f j))
    (hU : ∀ j, MemLp (f j) 2 mu)
    (hV : ∀ j, MemLp (fun p => fderiv ℝ (f j) p
      (EuclideanSpace.single (1 : Fin 2) 1)) 2 mu)
    {u V : Lp ℝ 2 mu}
    (hu : Tendsto (fun j => (hU j).toLp (f j)) atTop (𝓝 u))
    (hv : aLL (fun j => (hV j).toLp (fun p => fderiv ℝ (f j) p
      (EuclideanSpace.single (1 : Fin 2) 1))) V)
    {C : ℝ} (hC : ∀ j, (∫ p in S,
      (fderiv ℝ (f j) p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2) ≤ C)
    (b : ℝ → ℝ) (hb : MemLp b 2 nu)
    (alh : ∀ phi : aW → ℝ, Qh ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V p) +
        (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x)) :
    ∃ hT : ∀ j, MemLp (fun x => f j (g8 x 0)) 2 nu,
      Tendsto (fun j => (hT j).toLp (fun x => f j (g8 x 0)))
        atTop (𝓝 (hb.toLp b)) := by
  obtain ⟨hT, dM2⟩ := utq f hf hC hU hu.cauchySeq
  obtain ⟨T, oAA⟩ := cauchySeq_tendsto_of_complete dM2
  have hae : (T : ℝ → ℝ) =ᵐ[nu] b := by
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp T).integrable (by norm_num)).locallyIntegrable
      (hb.integrable (by norm_num)).locallyIntegrable
    intro psi aad hcompact
    let phi := fun p : aW => psi (p 0) * (1 - p 1)
    let azE := fun p : aW =>
      fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1)
    have jw : Qh ℝ 1 phi :=
      ((aad.of_le (show (1 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
        (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    have htop (x : ℝ) : phi (g8 x 1) = 0 := by simp [phi, g8]
    have acR (x : ℝ) : phi (g8 x 0) = psi x := by simp [phi, g8]
    have hp : MemLp phi 2 mu := by
      apply (memLp_two_iff_integrable_sq jw.continuous.aestronglyMeasurable).mpr
      exact (jw.continuous.pow 2).continuousOn.integrableOn_compact
        aR3 |>.mono_set interior_subset
    have hdc : Ql azE :=
      (jw.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdp : MemLp azE 2 mu := by
      apply (memLp_two_iff_integrable_sq hdc.aestronglyMeasurable).mpr
      exact (hdc.pow 2).continuousOn.integrableOn_compact
        aR3 |>.mono_set interior_subset
    have hps : MemLp psi 2 nu :=
      (aad.continuous.memLp_of_hasCompactSupport hcompact).mono_measure
        Measure.restrict_le_self
    let A := bqv (F := ℝ) phi hp
    let B := bqv (F := ℝ) azE hdp
    let D := bqv (F := ℝ) psi hps
    have hseq (j : ℕ) :
        A ((hV j).toLp (fun p => fderiv ℝ (f j) p
          (EuclideanSpace.single (1 : Fin 2) 1))) + B ((hU j).toLp (f j)) =
        -D ((hT j).toLp (fun x => f j (g8 x 0))) := by
      have h := ue1 (hf j) jw
      simp only [htop, acR, zero_smul, zero_sub, integral_neg] at h
      simpa only [A, B, D, dPN, smul_eq_mul, azE] using h
    have hl : Tendsto (fun j =>
        A ((hV j).toLp (fun p => fderiv ℝ (f j) p
          (EuclideanSpace.single (1 : Fin 2) 1))) + B ((hU j).toLp (f j)))
        atTop (𝓝 (A V + B u)) :=
      (hv A).add ((B.continuous.tendsto u).comp hu)
    have hr : Tendsto (fun j =>
        A ((hV j).toLp (fun p => fderiv ℝ (f j) p
          (EuclideanSpace.single (1 : Fin 2) 1))) + B ((hU j).toLp (f j)))
        atTop (𝓝 (-D T)) := by
      simpa only [hseq, Function.comp_apply] using ((D.continuous.tendsto T).comp oAA).neg
    have heq := tendsto_nhds_unique hl hr
    have hg := alh phi jw htop
    simp only [acR] at hg
    change A V + B u = -D T at heq
    simp only [A, B, D, dmu, smul_eq_mul, azE] at heq
    simp only [smul_eq_mul]
    linarith
  have hTb : T = hb.toLp b := by
    apply Lp.ext
    exact hae.trans hb.coeFn_toLp.symm
  exact ⟨hT, hTb ▸ oAA⟩
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT
theorem ouK {m n : ℕ}
    {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)} {a : aW} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hu : Qd u (closedBall a R))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball a R)))
    (aaj : ∀ i j, aaK i (fun p => V i p j) (fun p => u p j) (ball a R))
    {H : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    (hH : Qh ℝ 1 H) {K : ℝ} (hK : 0 < K) (hDH : ∀ y, ‖fderiv ℝ H y‖ ≤ K) :
    MemLp (H ∘ u) 2 (volume.restrict (ball a R)) ∧
      (∀ i, MemLp (fun p => fderiv ℝ H (u p) (V i p)) 2 (volume.restrict (ball a R))) ∧
      ∀ i j, aaK i (fun p => (fderiv ℝ H (u p) (V i p)) j)
        (fun p => H (u p) j) (ball a r) := by
  have hD : Qd (fun p => fderiv ℝ H (u p)) (ball a R) :=
    (hH.continuous_fderiv one_ne_zero).comp_continuousOn (hu.mono ball_subset_closedBall)
  have hcols (i : Fin 2) : MemLp (fun p => fderiv ℝ H (u p) (V i p)) 2
      (volume.restrict (ball a R)) := by
    apply (hV i).of_le_mul (c := K)
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hD.aestronglyMeasurable isOpen_ball.measurableSet).prodMk
          (hV i).aestronglyMeasurable))
    exact Eventually.of_forall fun p => ((fderiv ℝ H (u p)).le_opNorm (V i p)).trans
      (mul_le_mul_of_nonneg_right (hDH _) (norm_nonneg _))
  refine ⟨q6.bxA (hH.continuous.comp_continuousOn hu), hcols, ?_⟩
  intro i j
  let L := EuclideanSpace.proj (𝕜 := ℝ) j
  have hs : Qh ℝ 1 (L ∘ H) := L.contDiff.comp hH
  have hd (y : Qa ℝ (Fin m)) :
      fderiv ℝ (L ∘ H) y = L.comp (fderiv ℝ H y) :=
    (L.hasFDerivAt.comp y ((hH.differentiable one_ne_zero) y).hasFDerivAt).fderiv
  have hbound (y : Qa ℝ (Fin m)) : ‖fderiv ℝ (L ∘ H) y‖ ≤ K := by
    rw [hd]
    apply (L.comp (fderiv ℝ H y)).opNorm_le_bound hK.le
    intro v
    exact (PiLp.norm_apply_le (fderiv ℝ H y v) j).trans
      (((fderiv ℝ H y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hDH y) (norm_nonneg v)))
  have afR (y : Qa ℝ (Fin m)) :
      ‖fderiv ℝ (L ∘ H) y‖ ≤ K * (1 + ‖y‖ ^ 2) :=
    (hbound y).trans (by nlinarith [mul_nonneg hK.le (sq_nonneg ‖y‖)])
  have hw := q6.gmB hr hrR (q6.bxA hu)
    hV aaj hs hK afR i
  simpa only [hd, ContinuousLinearMap.comp_apply, Function.comp_apply, L,
    EuclideanSpace.proj, PiLp.proj_apply] using hw
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem uev
    (g : RiemannianMetric n M) {f : aW → M} {S : Set aW}
    {x : aW} (hS : Convex ℝ S)
    (hf : ContMDiffWithinAt (𝓡 2) (𝓡 n) 1 f S x) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝[S] x, ∀ y ∈ U, ∀ z ∈ U,
      g.edist (f y) (f z) ≤ (K : ℝ≥0∞) * ENNReal.ofReal ‖y - z‖ := by
  let : Qs M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qk (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  let e := chartAt (Qa ℝ (Fin n)) (f x)
  have he : e.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_chart _
  have hx : f x ∈ e.source := mem_chart_source _ _
  let oF := M40.bzU e he hx
  have alb : f x ∈ oF.source := by
    simpa only [oF, M40.cOO] using hx
  obtain ⟨R, hR, -, hInv, -⟩ :=
    M40.dxO e he hx
      contMDiffOn_chart contMDiffOn_chart_symm 2 (by norm_num)
  have k7d :=
    (M40.dxN e he hx contMDiffOn_chart).contMDiffAt
      (oF.open_source.mem_nhds alb)
  have jU : ContMDiffWithinAt (𝓡 2) 𝓘(ℝ, Qc (𝓡 n) (f x)) 1
      (oF ∘ f) S x := (k7d.of_le (m := 1) (by norm_num)).comp_contMDiffWithinAt x hf
  obtain ⟨K, U, hU, k7e⟩ := jU.contDiffWithinAt.exists_lipschitzOnWith hS
  let V := U ∩ f ⁻¹' oF.source ∩ (oF ∘ f) ⁻¹' Metric.ball (oF (f x)) R
  have hV : V ∈ 𝓝[S] x := inter_mem (inter_mem hU
    (hf.continuousWithinAt.preimage_mem_nhdsWithin (oF.open_source.mem_nhds alb)))
      (jU.continuousWithinAt.preimage_mem_nhdsWithin (Metric.ball_mem_nhds _ hR))
  have k7f : Qt K (oF ∘ f) V :=
    k7e.mono fun _ hy => hy.1.1
  have hm : MapsTo (oF ∘ f) V (Metric.ball (oF (f x)) R) := fun _ hy => hy.2
  have hcomp : Qt (2 * K) (oF.symm ∘ (oF ∘ f)) V :=
    hInv.comp k7f hm
  refine ⟨2 * K, V, hV, ?_⟩
  intro y hy z hz
  have fJ7 : oF.symm (oF (f y)) = f y := oF.left_inv hy.1.2
  have dPz : oF.symm (oF (f z)) = f z := oF.left_inv hz.1.2
  have hc := hcomp hy hz
  change g.edist (oF.symm (oF (f y))) (oF.symm (oF (f z))) ≤
    ((2 * K : ℝ≥0) : ℝ≥0∞) * edist y z at hc
  simpa only [fJ7, dPz, edist_dist, dist_eq_norm] using hc
theorem uew
    (g : RiemannianMetric n M) {f : aW → M}
    (hf : Qm (𝓡 2) (𝓡 n) 1 f pJ) :
    ∃ K : ℝ≥0, ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal ‖(x : aW) - y‖ := by
  let : Qs M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qk (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hloc : LocallyLipschitzOn pJ f := by
    intro x hx
    obtain ⟨K, U, hU, hK⟩ := uev g
      gtY (hf x hx)
    refine ⟨K, U, hU, ?_⟩
    intro y hy z hz
    change g.edist (f y) (f z) ≤ (K : ℝ≥0∞) * edist y z
    simpa only [edist_dist, dist_eq_norm] using hK y hy z hz
  obtain ⟨K, hK⟩ := q6.fDH
    aR3 hloc
      (h6J g hf.continuousOn)
  refine ⟨K, ?_⟩
  intro x y
  have h := hK x.property y.property
  change g.edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist (x : aW) y at h
  simpa only [edist_dist, dist_eq_norm] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
variable {E : Type*} [Qp E] [InnerProductSpace ℝ E] [Jb E]
omit [Jb E] in
private theorem ouE {X : Type*} [Jc X] {mu : Measure X}
    {f g : X → E} (hf : MemLp f 2 mu) (hg : MemLp g 2 mu) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with x hx hxf hxg
  simp only [hx, Pi.sub_apply, hxf, hxg]
omit [Jb E] in
private theorem ouF {X : Type*} [Jc X] {mu : Measure X}
    {f : ℕ → X → E} {u : X → E} (hf : ∀ j, MemLp (f j) 2 mu) (hu : MemLp u 2 mu)
    (hlim : Tendsto (fun j => ∫ x, ‖f j x - u x‖ ^ 2 ∂mu) atTop (𝓝 0)) :
    Tendsto (fun j => (hf j).toLp (f j)) atTop (𝓝 (hu.toLp u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Tendsto (fun j => ‖(hf j).toLp (f j) - hu.toLp u‖ ^ 2) atTop (𝓝 0) := by
    simpa only [ouE] using hlim
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs.sqrt
omit [Jb E] in
private theorem ouG {X : Type*} [Jc X] {mu : Measure X}
    {f : ℕ → X → E} {u : X → E} (hf : ∀ j, MemLp (f j) 2 mu) (hu : MemLp u 2 mu)
    (hlim : Tendsto (fun j => ∫ x, ‖f j x - u x‖ ^ 2 ∂mu) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, ‖f p.1 x - f p.2 x‖ ^ 2 ∂mu)
      (atTop ×ˢ atTop) (𝓝 0) := by
  have h := ouF hf hu hlim
  have hh := ((h.comp tendsto_fst).sub (h.comp tendsto_snd)).norm.pow 2
  simpa only [Function.comp_apply, sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0), ouE] using hh
set_option maxHeartbeats 800000 in
theorem ueA
    (w d : ℕ → ℝ → E) (hd : ∀ j, Ql (d j))
    (hw : ∀ j t, Qo (w j) (d j t) t) {T : ℝ} (hT : 0 < T)
    (u v : ℝ → E) (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hv : MemLp v 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hval : Tendsto (fun j => ∫ t in Icc (0 : ℝ) T, ‖w j t - u t‖ ^ 2) atTop (𝓝 0))
    (hder : Tendsto (fun j => ∫ t in Icc (0 : ℝ) T, ‖d j t - v t‖ ^ 2) atTop (𝓝 0)) :
    ∃ W : ℝ → E, Qd W (Icc (0 : ℝ) T) ∧
      W =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u ∧
      TendstoUniformlyOn w W atTop (Icc (0 : ℝ) T) := by
  have hwc (j : ℕ) : Ql (w j) :=
    continuous_iff_continuousAt.mpr fun t => (hw j t).continuousAt
  have hwL (j : ℕ) : MemLp (w j) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
    apply (memLp_two_iff_integrable_sq_norm (hwc j).aestronglyMeasurable).mpr
    exact ((hwc j).norm.pow 2).integrableOn_Icc
  have hdL (j : ℕ) : MemLp (d j) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
    apply (memLp_two_iff_integrable_sq_norm (hd j).aestronglyMeasurable).mpr
    exact ((hd j).norm.pow 2).integrableOn_Icc
  have awx := ouF hwL hu hval
  have hvc := ouG hwL hu hval
  have hpc := ouG hdL hv hder
  have hc := ouD w d hd hw hT hvc hpc
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_Lp awx).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) T), ∀ j,
      (hwL (k j)).toLp (w (k j)) x = w (k j) x :=
    ae_all_iff.mpr fun j => (hwL (k j)).coeFn_toLp
  have z8 : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) T),
      Tendsto (fun j => w (k j) x) atTop (𝓝 (u x)) := by
    filter_upwards [hae, hrep, hu.coeFn_toLp] with x hx hxr hxu
    simpa only [hxr, hxu] using hx
  have b0b : Tendsto (fun p : ℕ × ℕ => ∫ t in Icc (0 : ℝ) T,
      ‖w (k p.1) t - w (k p.2) t‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) :=
    hvc.comp (hk.tendsto_atTop.prodMap hk.tendsto_atTop)
  have dAi : Tendsto (fun p : ℕ × ℕ => ∫ t in Icc (0 : ℝ) T,
      ‖d (k p.1) t - d (k p.2) t‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) :=
    hpc.comp (hk.tendsto_atTop.prodMap hk.tendsto_atTop)
  obtain ⟨W, hW, hWu, hsub⟩ := uez
    (fun j => w (k j)) (fun j => d (k j)) (fun j => hd (k j)) (fun j => hw (k j))
    hT b0b dAi u z8
  refine ⟨W, hW, hWu, hc.tendstoUniformlyOn_of_tendsto ?_⟩
  intro x hx
  have hcx : CauchySeq (fun j => w j x) := hc.cauchy_map hx
  exact tendsto_nhds_of_cauchySeq_of_subseq hcx hk.tendsto_atTop (hsub.tendsto_at hx)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem k8V (x : ℝ) :
    LipschitzWith 1 (g8 x) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have heq : g8 x a - g8 x b =
      (a - b) • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp [g8]
  simp [dist_eq_norm, heq, norm_smul]
theorem k8W (s : ℝ) :
    LipschitzWith 1 (fun x => g8 x s) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have heq : g8 a s - g8 b s =
      (a - b) • EuclideanSpace.single (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp [g8]
  simp [dist_eq_norm, heq, norm_smul]
theorem uos {f : aW → ℝ} {K : ℝ≥0}
    (hf : Qt K f pJ) (i : Fin 2) :
    IntegrableOn (fun p => fderiv ℝ f p (EuclideanSpace.single i 1)) S volume := by
  let : IsFiniteMeasure mu := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono interior_subset).trans_lt aR3.measure_lt_top⟩
  exact (b0L isOpen_interior
    (hf.mono interior_subset) (EuclideanSpace.single i 1)).integrable (by simp)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Proofs.lT
def aWn (a : aW) (rho : ℝ) (p : aW) : aW :=
  a + (rho * Real.exp (-p 1)) • lO (p 0 - Real.pi)
theorem fel (a : aW) (rho : ℝ) :
    Qh ℝ ∞ (aWn a rho) := by
  have h0 : ContDiff ℝ ∞ (fun p : aW => p 0) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun p : aW => p 1) := by fun_prop
  exact contDiff_const.add ((contDiff_const.mul h1.neg.exp).smul
    (aDi.comp (h0.sub contDiff_const)))
theorem ou6 (a : aW) (rho : ℝ) (p v : aW) :
    fderiv ℝ (aWn a rho) p v =
      (-v 1 * (rho * Real.exp (-p 1))) • lO (p 0 - Real.pi) +
        (v 0 * (rho * Real.exp (-p 1))) • aoc (p 0 - Real.pi) := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)
  have hr := h1.neg.exp.const_mul rho
  have ht := (b4w (p 0 - Real.pi)).hasFDerivAt.comp p (h0.sub_const Real.pi)
  have hh := (hasFDerivAt_const a p).add (hr.smul ht)
  change HasFDerivAt (aWn a rho) _ p at hh
  rw [hh.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, neg_apply,
    EuclideanSpace.coe_proj, Function.comp_apply, Pi.neg_apply, smul_smul, zero_add]
  module
theorem h6V (a : aW) (rho : ℝ) (p : aW) :
    (fderiv ℝ (aWn a rho) p).det = (rho * Real.exp (-p 1)) ^ 2 := by
  change LinearMap.det (fderiv ℝ (aWn a rho) p).toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe]
  change (fderiv ℝ (aWn a rho) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 *
      (fderiv ℝ (aWn a rho) p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
    (fderiv ℝ (aWn a rho) p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 *
      (fderiv ℝ (aWn a rho) p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = _
  simp only [ou6]
  simp [EuclideanSpace.basisFun_apply, lO, aoc]
  nlinarith [congrArg (fun t : ℝ => (rho * Real.exp (-p 1)) ^ 2 * t)
    (Real.sin_sq_add_cos_sq (p 0))]
theorem juC (a : aW) {rho : ℝ} (jD : 0 ≤ rho) :
    MapsTo (aWn a rho) pJ (Metric.closedBall a rho) := by
  intro p hp
  rw [Metric.mem_closedBall, dist_eq_norm]
  change ‖(a + (rho * Real.exp (-p 1)) • lO (p 0 - Real.pi)) - a‖ ≤ rho
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg jD (Real.exp_pos _).le), amC, mul_one]
  exact mul_le_of_le_one_right jD (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.2.2.1))
theorem ou5 (a : aW) {rho : ℝ} (jD : 0 < rho)
    {p : aW} (hp : p ∈ pJ) :
    (rho * Real.exp (-1)) ^ 2 ≤ |(fderiv ℝ (aWn a rho) p).det| := by
  rw [h6V, abs_of_nonneg (sq_nonneg _)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hp.2.2.2])) jD.le
theorem ufK (a : aW) {rho : ℝ} (jD : 0 < rho) :
    InjOn (aWn a rho) {p : aW | 0 < p 0 ∧ p 0 < c9} := by
  intro p hp q hq hpq
  have hp' : (rho * Real.exp (-p 1), p 0 - Real.pi) ∈ polarCoord.target := by
    change 0 < rho * Real.exp (-p 1) ∧ -Real.pi < p 0 - Real.pi ∧ p 0 - Real.pi < Real.pi
    change 0 < p 0 ∧ p 0 < c9 at hp
    refine ⟨by positivity, ?_⟩
    unfold c9 at hp
    constructor <;> linarith
  have hq' : (rho * Real.exp (-q 1), q 0 - Real.pi) ∈ polarCoord.target := by
    change 0 < rho * Real.exp (-q 1) ∧ -Real.pi < q 0 - Real.pi ∧ q 0 - Real.pi < Real.pi
    change 0 < q 0 ∧ q 0 < c9 at hq
    refine ⟨by positivity, ?_⟩
    unfold c9 at hq
    constructor <;> linarith
  have fEo : polarCoord.symm (rho * Real.exp (-p 1), p 0 - Real.pi) =
      polarCoord.symm (rho * Real.exp (-q 1), q 0 - Real.pi) := by
    apply bl5.symm.injective
    rw [d3o, d3o]
    exact add_left_cancel hpq
  have heq := polarCoord.symm.injOn hp' hq' fEo
  have hangle := congrArg Prod.snd heq
  have aao := mul_left_cancel₀ jD.ne' (congrArg Prod.fst heq)
  have ju := neg_injective (Real.exp_injective aao)
  ext i
  fin_cases i
  · change p 0 - Real.pi = q 0 - Real.pi at hangle
    change p 0 = q 0
    linarith
  · exact ju
theorem k7E (a : aW) (rho x s : ℝ) :
    aWn a rho (g8 (x + c9) s) =
      aWn a rho (g8 x s) := by
  change a + (rho * Real.exp (-s)) • lO (x + c9 - Real.pi) =
    a + (rho * Real.exp (-s)) • lO (x - Real.pi)
  have ht : x + c9 - Real.pi = (x - Real.pi) + 2 * Real.pi := by
    unfold c9
    ring
  rw [ht]
  congr 2
  ext i
  fin_cases i <;> simp [lO, Real.cos_add_two_pi, Real.sin_add_two_pi]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
theorem uoa
    {X : Type*} [Jc X] {mu : Measure X}
    (f : ℕ → X → ℝ) (hf : ∀ j, Integrable (f j) mu)
    (hpos : ∀ j x, 0 ≤ f j x)
    (hlim : Tendsto (fun j => ∫ x, f j x ∂mu) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂mu, Tendsto (fun j => f (k j) x) atTop (𝓝 0) := by
  let F : ℕ → Lp ℝ 1 mu := fun j => (hf j).toL1 (f j)
  have hnorm (j : ℕ) : ‖F j‖ = ∫ x, f j x ∂mu := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [(hf j).coeFn_toL1] with x hx
    change (F j) x = f j x at hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (hpos j x)]
  have hF : Tendsto F atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa only [hnorm] using hlim)
  obtain ⟨k, hk, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂mu, ∀ j, (F (k j)) x = f (k j) x :=
    ae_all_iff.mpr fun j => (hf (k j)).coeFn_toL1
  refine ⟨k, hk, ?_⟩
  filter_upwards [hae, hrep, Lp.coeFn_zero ℝ 1 mu] with x hx hxr hz
  simpa only [hxr, hz, Pi.zero_apply] using hx
theorem oxP
    {E : Type*} [Qp E] {l : ℕ}
    (f : ℕ → Fin l → aW → E) (u : Fin l → aW → E)
    (hi : ∀ j i, IntegrableOn (fun p => ‖f j i p - u i p‖ ^ 2)
      (interior pJ) volume)
    (hlim : ∀ i, Tendsto (fun j => ∫ p in interior pJ,
      ‖f j i p - u i p‖ ^ 2) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), ∀ i,
        Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
          ‖f (k j) i (g8 x s) - u i (g8 x s)‖ ^ 2) atTop (𝓝 0) := by
  let q := fun j i s => ∫ x in Icc (0 : ℝ) c9,
    ‖f j i (g8 x s) - u i (g8 x s)‖ ^ 2
  have hq (j : ℕ) (i : Fin l) : IntegrableOn (q j i) (Icc (0 : ℝ) 1) volume :=
    (bO0.integrable_comp_of_integrable (hi j i)).integral_prod_right
  have hpos (j : ℕ) (i : Fin l) (s : ℝ) : 0 ≤ q j i s :=
    integral_nonneg fun x => sq_nonneg _
  have aEo (j : ℕ) (i : Fin l) : (∫ s in Icc (0 : ℝ) 1, q j i s) =
      ∫ p in interior pJ, ‖f j i p - u i p‖ ^ 2 :=
    (fKa _ (hi j i)).symm
  let Q := fun j s => ∑ i : Fin l, q j i s
  have hQ (j : ℕ) : IntegrableOn (Q j) (Icc (0 : ℝ) 1) volume :=
    integrable_finsetSum Finset.univ fun i _ => hq j i
  have a3W (j : ℕ) (s : ℝ) : 0 ≤ Q j s :=
    Finset.sum_nonneg fun i _ => hpos j i s
  have dAl : Tendsto (fun j => ∫ s in Icc (0 : ℝ) 1, Q j s) atTop (𝓝 0) := by
    have heq (j : ℕ) : (∫ s in Icc (0 : ℝ) 1, Q j s) =
        ∑ i : Fin l, ∫ p in interior pJ, ‖f j i p - u i p‖ ^ 2 := by
      rw [integral_finsetSum Finset.univ (fun i _ => hq j i)]
      simp only [aEo]
    simpa only [heq, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hlim i)
  obtain ⟨k, hk, sO⟩ := uoa Q hQ a3W dAl
  refine ⟨k, hk, ?_⟩
  filter_upwards [sO] with s hs
  intro i
  exact squeeze_zero (fun j => hpos (k j) i s)
    (fun j => Finset.single_le_sum (fun b _ => hpos (k j) b s) (Finset.mem_univ i)) hs
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {E : Type*} [Qp E] [NormedSpace ℝ E]
theorem ugE
    (g : RiemannianMetric n M) {f : E → M} {x : E}
    (hf : Qj 𝓘(ℝ, E) (𝓡 n) 1 f x) :
    ∃ C : ℝ≥0, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U,
        g.edist (f y) (f z) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖y - z‖ := by
  let : Qs M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qk (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  let e := chartAt (Qa ℝ (Fin n)) (f x)
  have he : e.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_chart _
  have hx : f x ∈ e.source := mem_chart_source _ _
  let oF := M40.bzU e he hx
  have alb : f x ∈ oF.source := by
    simpa only [oF, M40.cOO] using hx
  obtain ⟨R, hR, -, hInv, -⟩ := M40.dxO
    e he hx contMDiffOn_chart contMDiffOn_chart_symm 2 (by norm_num)
  have jU : Qw ℝ 1 (oF ∘ f) x :=
    (((M40.dxN e he hx contMDiffOn_chart).contMDiffAt
      (oF.open_source.mem_nhds alb)).of_le (m := 1) (by norm_num)).comp x hf
      |>.contDiffAt
  obtain ⟨C, U, hU, zO⟩ := jU.exists_lipschitzOnWith
  have ko : U ∩ f ⁻¹' oF.source ∩
      (oF ∘ f) ⁻¹' Metric.ball (oF (f x)) R ∈ 𝓝 x :=
    inter_mem (inter_mem hU (hf.continuousAt.preimage_mem_nhds
      (oF.open_source.mem_nhds alb)))
      (jU.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hR))
  obtain ⟨V, asj, hV, hxV⟩ := mem_nhds_iff.mp ko
  have ugF : Qt C (oF ∘ f) V := zO.mono (fun y hy => (asj hy).1.1)
  have hcomp := hInv.comp ugF (fun y hy => (asj hy).2)
  refine ⟨2 * C, V, hV, hxV, ?_⟩
  intro y hy z hz
  have hh := hcomp hy hz
  change g.edist (oF.symm (oF (f y))) (oF.symm (oF (f z))) ≤
    ((2 * C : ℝ≥0) : ℝ≥0∞) * edist y z at hh
  simpa only [oF.left_inv (asj hy).1.2, oF.left_inv (asj hz).1.2,
    edist_dist, dist_eq_norm] using hh
theorem ugG
    (g : RiemannianMetric n M) {rho : E → M} {K O : Set E}
    (hK : Qq K) (hO : IsOpen O) (hKO : K ⊆ O)
    (jD : Qm 𝓘(ℝ, E) (𝓡 n) 1 rho O) :
    ∃ C : ℝ, 0 < C ∧ ∃ V : Set (E × E), IsOpen V ∧
      (∀ z ∈ K, (z, z) ∈ V) ∧
      ∀ p ∈ V, g.edist (rho p.1) (rho p.2) ≤ ENNReal.ofReal (C * ‖p.1 - p.2‖) := by
  classical
  have hlocal (z : K) := ugE g
    (jD.contMDiffAt (hO.mem_nhds (hKO z.property)))
  choose C U hU hmem zO using hlocal
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun z hz => U ⟨z, hz⟩)
    (fun z hz => (hU ⟨z, hz⟩).mem_nhds (hmem ⟨z, hz⟩))
  let L : ℝ := (∑ z ∈ s, (C z : ℝ)) + 1
  let V : Set (E × E) := ⋃ z ∈ s, U z ×ˢ U z
  have hL : 0 < L := by
    have bz1 := Finset.sum_nonneg (fun z (_ : z ∈ s) => (C z).coe_nonneg)
    dsimp only [L]
    linarith
  refine ⟨L, hL, V, isOpen_biUnion (fun z _ => (hU z).prod (hU z)), ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion₂.mpr ⟨w, hw, hzw, hzw⟩
  · intro p hp
    obtain ⟨z, hz, hp0, hp1⟩ := mem_iUnion₂.mp hp
    have hC : (C z : ℝ) ≤ L := by
      have hsum := Finset.single_le_sum (fun y (_ : y ∈ s) => (C y).coe_nonneg) hz
      dsimp only [L]
      linarith
    have hh := zO z p.1 hp0 p.2 hp1
    calc
      _ ≤ (C z : ℝ≥0∞) * ENNReal.ofReal ‖p.1 - p.2‖ := hh
      _ = ENNReal.ofReal ((C z : ℝ) * ‖p.1 - p.2‖) := by
        rw [ENNReal.ofReal_mul (C z).coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (L * ‖p.1 - p.2‖) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
end PoincareMT.M64
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem juD
    (P : oY.ac5 F circumference) (q : P.circle.Point)
    {c : ℝ → ℝ → M} {J : Set ℝ} (hc : akG F c J) :
    akG P.flow (fun x t => anB P q (c x t)) J := by
  let d := fun x t => anB P q (c x t)
  have he := csI P q
  have hdiff (t : ℝ) (ht : t ∈ J) (x : ℝ) :
      Qg 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y t) x :=
    (hc.wA_regular t ht).mdifferentiableAt (by norm_num)
  have hpush := he.continuous_tangentMap (by simp)
  have abx := hpush.comp_continuousOn hc.bbX
  have kq := hpush.comp_continuousOn hc.bdC
  refine
    { aIH := hc.aIH
      periodic := fun t ht x => ?_
      wA_regular := fun t ht =>
        (he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp
          (hc.wA_regular t ht)
      bE3 := (he.of_le (by simp)).comp_contMDiffOn hc.bE3
      immersed := fun t ht x hzero => ?_
      continuous := he.continuous.comp_continuousOn hc.continuous
      bbX := abx.congr (fun z hz => ?_)
      bdC := kq.congr (fun z hz => ?_)
      equation := fun t ht x => ?_ }
  · change anB P q (c (x + c9) t) =
      anB P q (c x t)
    exact congrArg (anB P q) (hc.periodic t ht x)
  · apply hc.immersed t ht x
    have hs := juE P q (hdiff t ht x)
    change jV (anB P q ∘ fun y => c y t) x = 0 at hzero
    rw [hzero, map_zero] at hs
    exact (congrArg Prod.fst hs).symm
  · change (⟨d z.1 z.2, jV (fun y => d y z.2) z.1⟩ :
        Qn (𝓡 (n + 1)) P.charts.Point) = _
    apply congrArg (fun v => (⟨d z.1 z.2, v⟩ : Qn (𝓡 (n + 1)) P.charts.Point))
    exact juF P q (hdiff z.2 hz.2 z.1)
  · change (⟨d z.1 z.2, adK P.flow d z.2 z.1⟩ :
        Qn (𝓡 (n + 1)) P.charts.Point) = _
    apply congrArg (fun v => (⟨d z.1 z.2, v⟩ : Qn (𝓡 (n + 1)) P.charts.Point))
    exact k7H P q c z.2 (hc.wA_regular z.2 hz.2)
      (hc.immersed z.2 hz.2) z.1
  · have hmem : (x, t) ∈ univ ×ˢ interior J := ⟨mem_univ _, ht⟩
    have htime : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun s : ℝ => (x, s)) t :=
      ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
    have hct : Qg 𝓘(ℝ, ℝ) (𝓡 n) (fun s => c x s) t :=
      (((hc.bE3 (x, t) hmem).contMDiffAt
        ((isOpen_univ.prod isOpen_interior).mem_nhds hmem)).mdifferentiableAt
          (by norm_num)).comp t htime
    change jV (anB P q ∘ fun s => c x s) t = _
    rw [juF P q hct, hc.equation t ht x]
    exact (k7H P q c t
      (hc.wA_regular t (interior_subset ht))
      (hc.immersed t (interior_subset ht)) x).symm
end PoincareMT.M64
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ovo
    (P : oY.ac5 F circumference) (delta : ℝ)
    {f : aW → M} {z : aW} (hf : Qg (𝓡 2) (𝓡 n) f z)
    (v : aW) :
    P.charts.split (cHD P f delta z)
        (mfderiv (𝓡 2) (𝓡 (n + 1)) (cHD P f delta) z v) =
      (mfderiv (𝓡 2) (𝓡 n) f z v,
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) P.circle.quotient (delta * z 1) (delta * v 1)) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  let phi : aW → ℝ := fun p => delta * p 1
  let L : aW →L[ℝ] ℝ := delta • EuclideanSpace.proj 1
  have jw : HasFDerivAt phi L z := L.hasFDerivAt
  have hc : Qg (𝓡 2) (𝓡 1)
      (fun p => P.circle.quotient (phi p)) z :=
    (P.circle.cr3.mdifferentiableAt (by simp)).comp z
      jw.hasMFDerivAt.mdifferentiableAt
  have r7 : Qg (𝓡 2) (𝓡 (n + 1))
      (cHD P f delta) z :=
    (P.charts.bvg.mdifferentiableAt (by simp)).comp z (hf.prodMk hc)
  apply Prod.ext
  · rw [P.charts.bmo]
    have h := mfderiv_comp_apply (f := cHD P f delta)
      (g := (Prod.fst : P.charts.Point → M)) z
      ((contMDiff_fst.comp P.charts.aI7).mdifferentiableAt (by simp)) r7 v
    exact h.symm
  · rw [P.charts.cG2]
    have h := mfderiv_comp_apply (f := cHD P f delta)
      (g := (Prod.snd : P.charts.Point → P.circle.Point)) z
      ((contMDiff_snd.comp P.charts.aI7).mdifferentiableAt (by simp)) r7 v
    have hq := mfderiv_comp_apply z
      (P.circle.cr3.mdifferentiableAt (by simp))
      jw.hasMFDerivAt.mdifferentiableAt v
    rw [jw.hasMFDerivAt.mfderiv] at hq
    exact h.symm.trans hq
theorem ugi
    (P : oY.ac5 F circumference) (time delta : ℝ)
    {f : aW → M} {z : aW} (hf : Qg (𝓡 2) (𝓡 n) f z)
    (i j : Fin 2) :
    xZ (P.flow.metric time) (cHD P f delta) z i j =
      xZ (F.metric time) f z i j +
        (delta * (EuclideanSpace.basisFun (Fin 2) ℝ i) 1) *
          (delta * (EuclideanSpace.basisFun (Fin 2) ℝ j) 1) := by
  dsimp only [xZ]
  rw [P.ahN, ovo P delta hf,
    ovo P delta hf]
  change (F.metric time).inner (f z) _ _ +
    P.circle.abN.inner (P.circle.quotient (delta * z 1)) _ _ = _
  erw [P.circle.epV]
theorem ugj
    (P : oY.ac5 F circumference) (time delta : ℝ)
    {f : aW → M} {z : aW} (hf : Qg (𝓡 2) (𝓡 n) f z) :
    (xZ (P.flow.metric time) (cHD P f delta) z).det =
      (xZ (F.metric time) f z).det +
        delta ^ 2 * xZ (F.metric time) f z 0 0 := by
  simp only [Matrix.det_fin_two, ugi P time delta hf]
  norm_num [EuclideanSpace.basisFun_apply]
  ring
theorem ugk
    (P : oY.ac5 F circumference) (time delta : ℝ)
    {f : aW → M} {z : aW} (hf : Qg (𝓡 2) (𝓡 n) f z) :
    abV (P.flow.metric time) (cHD P f delta) z ≤
      abV (F.metric time) f z +
        |delta| * Real.sqrt (xZ (F.metric time) f z 0 0) := by
  have hd := dj4 (F.metric time) f z
  have h00 := bZU (F.metric time) f z 0
  unfold abV
  rw [ugj P time delta hf,
    max_eq_right (add_nonneg hd (mul_nonneg (sq_nonneg delta) h00)), max_eq_right hd]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, mul_pow, Real.sq_sqrt hd, Real.sq_sqrt h00, sq_abs]
  nlinarith [mul_nonneg (Real.sqrt_nonneg ((xZ (F.metric time) f z).det))
    (mul_nonneg (abs_nonneg delta) (Real.sqrt_nonneg (xZ (F.metric time) f z 0 0)))]
theorem ugl
    (g : RiemannianMetric n M) (f : aW → M) (z : aW) :
    Real.sqrt (xZ g f z 0 0) ≤ 1 + agl g f z := by
  have h00 := bZU g f z 0
  have h11 := bZU g f z 1
  rw [agl, Matrix.trace_fin_two]
  nlinarith [Real.sq_sqrt h00, sq_nonneg (Real.sqrt (xZ g f z 0 0) - 1)]
theorem ugm
    (P : oY.ac5 F circumference) (time delta : ℝ)
    {f : aW → M} {z : aW} (hf : Qg (𝓡 2) (𝓡 n) f z) :
    abV (P.flow.metric time) (cHD P f delta) z ≤
      abV (F.metric time) f z +
        |delta| * (1 + agl (F.metric time) f z) := by
  exact (ugk P time delta hf).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ugl (F.metric time) f z) (abs_nonneg delta)))
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace PoincareMT
theorem juO (p : aW) :
    p ∈ ay3 ↔
      0 < p 0 ∧ p 0 < c9 ∧ 0 < p 1 ∧ p 1 < 1 := by
  simp [ay3, Set.mem_pi, Fin.forall_fin_two, and_assoc]
theorem h6N : ay3 ⊆ pJ := by
  intro p hp
  rw [juO] at hp
  exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem uhC
    (A : agw g c0 c1) {f : aW → M} {U K : Set aW}
    (hU : IsOpen U) (hK : Qq K) (hKU : K ⊆ U)
    (fKi : K ⊆ ay3)
    (hf : Qm (𝓡 2) (𝓡 n) 1 f U)
    (hfix : ∀ p ∉ K, f p = A.map p) :
    ∃ B : agw g c0 c1, EqOn B.map f pJ := by
  have afe : Qd f pJ := by
    intro p hp
    by_cases hpU : p ∈ U
    · exact (hf.continuousOn.continuousAt (hU.mem_nhds hpU)).continuousWithinAt
    · have hpK : p ∉ K := fun h => hpU (hKU h)
      apply (A.d54 p hp).congr_of_eventuallyEq_of_mem _ hp
      apply nhdsWithin_le_nhds
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq
      exact hfix q hq
  let : Qs M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qk (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hloc : LocallyLipschitzOn pJ f := by
    intro p hp
    by_cases hpU : p ∈ U
    · obtain ⟨C, W, hW, hC⟩ := h6G g
        (hf.contMDiffAt (hU.mem_nhds hpU))
      refine ⟨C, W ∩ pJ,
        inter_mem (nhdsWithin_le_nhds hW) self_mem_nhdsWithin, ?_⟩
      intro x hx y hy
      change g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y
      simpa only [edist_dist, dist_eq_norm] using hC x hx.1 y hy.1
    · have hpK : p ∉ K := fun h => hpU (hKU h)
      let C : ℝ≥0 := ⟨A.axD, A.aLK⟩
      refine ⟨C, Kᶜ ∩ pJ,
        inter_mem (nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds hpK))
          self_mem_nhdsWithin, ?_⟩
      intro x hx y hy
      change g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y
      rw [hfix x hx.1, hfix y hy.1]
      have hcoe : (C : ℝ≥0∞) = ENNReal.ofReal A.axD := by
        exact (ENNReal.ofReal_coe_nnreal).symm
      rw [hcoe, edist_dist, dist_eq_norm]
      exact A.dme ⟨x, hx.2⟩ ⟨y, hy.2⟩
  obtain ⟨C, hC⟩ := q6.fDH
    aR3 hloc (h6J g afe)
  have zO : ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        ENNReal.ofReal (C : ℝ) * ENNReal.ofReal ‖(x : aW) - y‖ := by
    intro x y
    have h := hC x.property y.property
    change g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist (x : aW) y at h
    simpa only [ENNReal.ofReal_coe_nnreal, edist_dist, dist_eq_norm] using h
  have fq (x s : ℝ) (h : x = 0 ∨ x = c9 ∨ s = 0 ∨ s = 1) :
      f (g8 x s) = A.map (g8 x s) := by
    apply hfix
    intro hp
    have hi := (juO _).mp (fKi hp)
    change 0 < x ∧ x < c9 ∧ 0 < s ∧ s < 1 at hi
    rcases h with h | h | h | h <;> subst_vars <;> linarith
  have hc0 : Function.Periodic c0 c9 := by
    intro x
    rw [← A.bFl (x + c9), A.periodic, A.bFl]
  have hc1 : Function.Periodic c1 c9 := by
    intro x
    rw [← A.bLx (x + c9), A.periodic, A.bLx]
  apply k7g g hc0 hc1 f afe
    (fun s _ => ?_) (fun x _ => ?_) (fun x _ => ?_) C.coe_nonneg zO
  · rw [fq c9 s (Or.inr (Or.inl rfl)),
      fq 0 s (Or.inl rfl)]
    simpa only [zero_add] using A.periodic 0 s
  · rw [fq x 0 (Or.inr (Or.inr (Or.inl rfl))), A.bFl]
  · rw [fq x 1 (Or.inr (Or.inr (Or.inr rfl))), A.bLx]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem umh
    {H : Plane → ℝ} (hHc : Ql H)
    (hHs : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (x : closure aaP) (hxnorm : ‖(x : Plane)‖ = 1 ∨ ‖(x : Plane)‖ = 2) :
    ∃ L : Plane →L[ℝ] ℝ, L ≠ 0 ∧
      Tendsto (fderiv ℝ H) (𝓝[aaP] (x : Plane)) (𝓝 L) := by
  obtain ⟨e, O, J, hx, -, hO, -, -, hOs, he, hei, hflat, hshape,
    hJc, bi1, -, bWx⟩ :=
    ujl D hHc hHs ab7 hinner o9 x hxnorm
  obtain ⟨r, hr, hshape⟩ := hshape
  have hzs : e.symm (x : Plane) ∈ e.source := e.map_target hx
  have hes := contMDiffOn_iff_contDiffOn.mp he
  have gm1 := contMDiffOn_iff_contDiffOn.mp hei
  have b5z := (gm1.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hed := (hes.contDiffAt (e.open_source.mem_nhds hzs)).differentiableAt (by simp)
  have yQ : (fderiv ℝ e.symm (x : Plane)).comp
      (fderiv ℝ e (e.symm (x : Plane))) = ContinuousLinearMap.id ℝ Plane := by
    have umo : Qu ℝ e.symm (e (e.symm (x : Plane))) := by
      simpa only [e.right_inv hx] using b5z
    have hcomp := fderiv_comp (e.symm (x : Plane)) umo hed
    rw [e.right_inv hx] at hcomp
    rw [← hcomp]
    have hloc : (e.symm : Plane → Plane) ∘ e =ᶠ[𝓝 (e.symm (x : Plane))] id := by
      filter_upwards [e.open_source.mem_nhds hzs] with z hz
      exact e.left_inv hz
    simpa only [fderiv_id] using hloc.fderiv_eq (𝕜 := ℝ)
  let E : Plane → Plane →L[ℝ] ℝ := fun y => (J (e.symm y)).comp (fderiv ℝ e.symm y)
  have hEc : ContinuousAt E (x : Plane) :=
    ((hJc.continuousAt (e.open_source.mem_nhds hzs)).comp b5z.continuousAt).clm_comp
      ((gm1.continuousOn_fderiv_of_isOpen e.open_target (by simp)).continuousAt
        (e.open_target.mem_nhds hx))
  have hEne : E x ≠ 0 := by
    intro hzero
    apply bWx
    ext v
    have hv := congrArg (fun A : Plane →L[ℝ] ℝ => A (fderiv ℝ e (e.symm x) v)) hzero
    have hi := congrArg (fun A : Plane →L[ℝ] Plane => A v) yQ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hi
    simpa only [E, ContinuousLinearMap.comp_apply, hi, zero_apply] using hv
  have hball : ∀ᶠ y in 𝓝 (x : Plane), e.symm y ∈ Metric.ball (e.symm (x : Plane)) r :=
    b5z.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have heq : fderiv ℝ H =ᶠ[𝓝[aaP] (x : Plane)] E := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hx),
      mem_nhdsWithin_of_mem_nhds hball] with y hy hyt azk
    have hyO : e.symm y ∈ O := by
      rw [hshape]
      refine ⟨azk, ?_⟩
      exact (hflat _ (e.map_target hyt)).mp (by simpa only [e.right_inv hyt] using hy)
    have hyd := ((contMDiffOn_iff_contDiffOn.mp hHs).contDiffAt
      (a5t.mem_nhds hy)).differentiableAt (by simp)
    have ump := (hes.contDiffAt (e.open_source.mem_nhds
      (e.map_target hyt))).differentiableAt (by simp)
    have umq := (gm1.contDiffAt (e.open_target.mem_nhds hyt)).differentiableAt (by simp)
    have umr : Qu ℝ H (e (e.symm y)) := by
      simpa only [e.right_inv hyt] using hyd
    have ums : Qu ℝ (H ∘ e) (e.symm y) :=
      umr.comp _ ump
    have hloc : (H ∘ e) ∘ e.symm =ᶠ[𝓝 y] H := by
      filter_upwards [e.open_target.mem_nhds hyt] with z hz
      simp only [Function.comp_apply, e.right_inv hz]
    calc
      fderiv ℝ H y = fderiv ℝ ((H ∘ e) ∘ e.symm) y := hloc.fderiv_eq.symm
      _ = (fderiv ℝ (H ∘ e) (e.symm y)).comp (fderiv ℝ e.symm y) :=
        fderiv_comp y ums umq
      _ = E y := by rw [bi1 hyO]
  exact ⟨E x, hEne, hEc.continuousWithinAt.tendsto.congr' heq.symm⟩
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem owr {H : Plane → ℝ}
    (hHs : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP) :
    IntegrableOn (fun z : Cover => ‖fderiv ℝ H (afM z)‖ ^ 2)
      (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) := by
  let Q : Cover → ℝ := fun z => (2 * Real.pi * z.1) *
    ‖fderiv ℝ H (afM z)‖ ^ 2
  have fEG : Qd (fderiv ℝ H) aaP :=
    (contMDiffOn_iff_contDiffOn.mp hHs).continuousOn_fderiv_of_isOpen
      a5t (by simp)
  have hEc : Qd (fun z : Cover => ‖fderiv ℝ H (afM z)‖ ^ 2)
      ajY :=
    ((fEG.comp bfx.continuous.continuousOn
      (fun _ hz => bWw hz)).norm).pow 2
  have hQc : Qd Q ajY :=
    (continuous_const.mul continuous_fst).continuousOn.mul hEc
  have hper (r : ℝ) : Function.Periodic (fun t => Q (r, t)) 1 := by
    intro t
    have hp := d6s (r, t)
    simp only [Prod.mk_add_mk, add_zero] at hp
    dsimp only [Q]
    rw [hp]
  have hI : IntegrableOn Q
      (Ioo (1 : ℝ) 2 ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :=
    owD hE
  have hunit := (owE hQc hper (-(1 / 2 : ℝ)) 0 (by
    convert! hI using 1
    norm_num)).1
  norm_num only [zero_add] at hunit
  apply (hunit.const_mul (1 / (2 * Real.pi))).mono_nonneg
    ((hEc.mono (fun _ hz => hz.1)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)) (ae_of_all _ (fun _ => sq_nonneg _))
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
  calc
    _ ≤ z.1 * ‖fderiv ℝ H (afM z)‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hz.1.1.le
    _ = (1 / (2 * Real.pi)) * Q z := by
      dsimp only [Q]
      field_simp
theorem ujJ {H : Plane → ℝ}
    (hHs : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP) :
    IntegrableOn (fun r : ℝ => ∫ t in Ioo (0 : ℝ) 1,
      ‖fderiv ℝ H (afM (r, t))‖ ^ 2) (Ioo (1 : ℝ) 2) := by
  have hi := owr hHs hE
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  exact hi.integral_prod_left
theorem ui9 {H : Plane → ℝ}
    (hHs : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP)
    {epsilon delta : ℝ} (hepsilon : 0 < epsilon) (hdelta : 0 < delta) :
    (∃ r ∈ Ioo (1 : ℝ) 2, r - 1 < delta ∧
      (r - 1) * (∫ t in Ioo (0 : ℝ) 1,
        ‖fderiv ℝ H (afM (r, t))‖ ^ 2) < epsilon) ∧
    (∃ r ∈ Ioo (1 : ℝ) 2, 2 - r < delta ∧
      (2 - r) * (∫ t in Ioo (0 : ℝ) 1,
        ‖fderiv ℝ H (afM (r, t))‖ ^ 2) < epsilon) := by
  have hi := ujJ hHs hE
  have hnon (r : ℝ) (_hr : r ∈ Ioo (1 : ℝ) 2) :
      0 ≤ ∫ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ H (afM (r, t))‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  exact ⟨ujK (by norm_num) hi hnon hepsilon hdelta,
    ujL (by norm_num) hi hnon hepsilon hdelta⟩
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open Proofs.lT
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ulL (H : Plane → ℝ) (x : Plane) :
    ‖bqy D H x‖ ≤
      (2 * |g.zR id x| * ‖(g.jd x).inverse‖) *
        ‖fderiv ℝ H x‖ := by
  let V : Plane := D.gradient H x
  have r8 (i : Fin 2) : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [one_mul, EuclideanSpace.coe_proj] using PiLp.norm_apply_le v i
  have hdf : mvfderiv (𝓡 2) H x = fderiv ℝ H x := by
    simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
    rfl
  have oR : ‖V‖ ≤
      ‖(g.jd x).inverse‖ * ‖fderiv ℝ H x‖ := by
    dsimp only [V, aO.gradient]
    rw [hdf]
    exact (g.jd x).inverse.le_opNorm _
  have hc (i : Fin 2) : |V i| ≤ ‖V‖ := PiLp.norm_apply_le V i
  have alH : ‖bqy D H x‖ ≤
      2 * |g.zR id x| * ‖V‖ := by
    unfold bqy q6.crh
    calc
      _ ≤ ‖-(cQw D H 1 x) • EuclideanSpace.proj (0 : Fin 2)‖ +
          ‖cQw D H 0 x • EuclideanSpace.proj (1 : Fin 2)‖ := norm_add_le _ _
      _ ≤ |cQw D H 1 x| + |cQw D H 0 x| := by
        simp only [norm_smul, Real.norm_eq_abs, abs_neg]
        exact add_le_add ((mul_le_mul_of_nonneg_left (r8 0) (abs_nonneg _)).trans_eq
          (mul_one _)) ((mul_le_mul_of_nonneg_left (r8 1) (abs_nonneg _)).trans_eq
          (mul_one _))
      _ = |g.zR id x| * |V 1| +
          |g.zR id x| * |V 0| := by
        simp only [cQw, abs_mul]
        rfl
      _ ≤ |g.zR id x| * ‖V‖ +
          |g.zR id x| * ‖V‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hc 1) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hc 0) (abs_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ 2 * |g.zR id x| * ‖V‖ := alH
    _ ≤ 2 * |g.zR id x| *
        (‖(g.jd x).inverse‖ * ‖fderiv ℝ H x‖) :=
      mul_le_mul_of_nonneg_left oR (by positivity)
    _ = _ := by ring
theorem ulM (z : Cover) :
    ‖fderiv ℝ afM z (0, 1)‖ = |z.1| * (2 * Real.pi) := by
  have heq : fderiv ℝ afM z (0, 1) =
      (z.1 * (2 * Real.pi)) • lO (2 * Real.pi * z.2 + Real.pi / 2) := by
    rw [owk]
    ext i
    fin_cases i <;> simp [lO, Real.cos_add, Real.sin_add] <;> ring
  rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, amC, mul_one,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
theorem ui6 :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Plane → ℝ) (z : Cover), z ∈ ajY →
      |aVH D H z (0, 1)| ≤ C * ‖fderiv ℝ H (afM z)‖ := by
  let B : Plane → ℝ := fun x =>
    2 * |g.zR id x| * ‖(g.jd x).inverse‖
  have jD : Ql (g.zR id) :=
    continuous_iff_continuousAt.mpr fun x =>
      (g.aFq (f := id) (x := x) contMDiffAt_id
        (by simpa using Function.injective_id)).1.continuousAt
  have hIc : Ql (fun x : Plane => (g.jd x).inverse) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hi : (g.jd x).IsInvertible := by
      convert! g.akx x
    exact (hi.contDiffAt_map_inverse.comp x (g.afL x)).continuousAt
  have hBc : Ql B := by
    have hn : Ql (fun A : (Plane →L[ℝ] ℝ) →L[ℝ] Plane => ‖A‖) := by
      convert! (continuous_norm (E := (Plane →L[ℝ] ℝ) →L[ℝ] Plane)) using 1
    exact (continuous_const.mul jD.abs).mul (hn.comp hIc)
  obtain ⟨p, -, hmax⟩ := dAq.exists_isMaxOn
    guk.nonempty hBc.continuousOn
  let K := max (B p) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K * (4 * Real.pi), mul_pos hK (mul_pos (by norm_num) Real.pi_pos), ?_⟩
  intro H z hz
  have hx := bWw hz
  have hBx : B (afM z) ≤ K :=
    (hmax (((csL _).mpr hx).le)).trans (le_max_left _ _)
  have zF : ‖bqy D H (afM z)‖ ≤
      K * ‖fderiv ℝ H (afM z)‖ :=
    (ulL D H _).trans
      (mul_le_mul_of_nonneg_right hBx (norm_nonneg _))
  have hcol : ‖fderiv ℝ afM z (0, 1)‖ ≤ 4 * Real.pi := by
    rw [ulM, abs_of_pos (zero_lt_one.trans hz.1)]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right hz.2.le Real.pi_pos.le]
  calc
    _ ≤ ‖bqy D H (afM z)‖ *
        ‖fderiv ℝ afM z (0, 1)‖ :=
      (bqy D H (afM z)).le_opNorm _
    _ ≤ (K * ‖fderiv ℝ H (afM z)‖) * (4 * Real.pi) :=
      mul_le_mul zF hcol (norm_nonneg _) (mul_nonneg hK.le (norm_nonneg _))
    _ = _ := by ring
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem unn
    (u : ℕ → aW → E) (V : ℕ → Fin 2 → aW → E)
    (hu : ∀ j, MemLp (u j) 2 mu) (hV : ∀ j i, MemLp (V j i) 2 mu)
    (aaj : ∀ j i b, aaK i (fun p => V j i p b) (fun p => u j p b) S)
    {A C : ℝ} (hA : ∀ j p, ‖u j p‖ ≤ A)
    (hC : ∀ j i, (∫ p in S, ‖V j i p‖ ^ 2) ≤ C) :
    ∃ hU : ∀ j, MemLp ((S).indicator (u j)) 2 volume,
      Qq (closure (range (fun j => (hU j).toLp ((S).indicator (u j))))) := by
  have hS : Qv S := isOpen_interior.measurableSet
  have hU (j : ℕ) : MemLp ((S).indicator (u j)) 2 volume :=
    (memLp_indicator_iff_restrict hS).mpr (hu j)
  let W (b : Fin m) (j : ℕ) : aLN 2 (fun p => u j p b) S :=
    { memLp := (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hu j)
      ak8 := fun p => WithLp.toLp 2 (fun i => V j i p b)
      aJC := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hV j i)
      aWg := fun i => aaj j i b }
  have jU (b : Fin m) :
      ∃ hU : ∀ j, MemLp ((S).indicator (fun p => u j p b)) 2 volume,
        Qq (closure (range (fun j => (hU j).toLp
          ((S).indicator (fun p => u j p b))))) := by
    apply um1 (fun j p => u j p b) (W b) (C := C)
      (fun j p => (PiLp.norm_apply_le (u j p) b).trans (hA j p))
    intro j i
    change (∫ p in S, (V j i p b) ^ 2) ≤ C
    apply le_trans _ (hC j i)
    apply integral_mono ((W b j).aJC i).integrable_sq
      ((memLp_two_iff_integrable_sq_norm (hV j i).aestronglyMeasurable).mp (hV j i))
    intro p
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le (V j i p) b)
  choose ox2 hcompact using jU
  have heq (b : Fin m) (j : ℕ) :
      caw.b5x volume b ((hU j).toLp ((S).indicator (u j))) =
        (ox2 b j).toLp ((S).indicator (fun p => u j p b)) := by
    apply Lp.ext
    filter_upwards [caw.unp volume b (hU j),
      (ox2 b j).coeFn_toLp] with p hp hq
    rw [hp, hq]
    by_cases hpS : p ∈ S <;> simp [hpS]
  refine ⟨hU, jvo.unq
    (fun b v => caw.b5x volume b v)
    (fun b => caw.d6x volume b) ?_ ?_⟩
  · intro b
    apply (hcompact b).totallyBounded.subset
    rintro _ ⟨v, ⟨j, rfl⟩, rfl⟩
    exact subset_closure ⟨j, (heq b j).symm⟩
  · intro v _
    exact caw.k8O volume v
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
variable [T2Space M] {a b : ℝ} {F : bY n M (Icc a b)}
  {circumference : ℝ}
theorem uhw
    (P : oY.ac5 F circumference)
    (hn : 1 ≤ n) (t : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (q : P.charts.Point)
    (kq : (F.connection t).iQ q.1 ≤ K)
    (v : Qc (𝓡 (n + 1)) q) :
    |(P.flow.connection t).e4 q v v| ≤
      ((n : ℝ) - 1) * K * (P.flow.metric t).inner q v v := by
  have hsec (u w : Qc (𝓡 n) q.1) :
      |(F.connection t).oH q.1 u w| ≤ K :=
    ((F.connection t).dMz q.1 u w).trans kq
  have hbase := (F.connection t).kIZ
    q.1 K hsec (P.charts.split q v).1
  have d7 :
      (F.metric t).inner q.1 (P.charts.split q v).1 (P.charts.split q v).1 ≤
        (P.flow.metric t).inner q v v := by
    rw [P.ahN]
    exact le_add_of_nonneg_right
      ((P.circle.abN.toRiemannianMetric.toCore q.2).re_inner_nonneg _)
  have hcoef : 0 ≤ ((n : ℝ) - 1) * K := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (sub_nonneg.mpr hn') hK
  rw [oY.ep1 (F.metric t) (F.connection t) P.circle P.charts
    (P.flow.metric t) (P.flow.connection t) (P.ahN t)]
  exact hbase.trans (mul_le_mul_of_nonneg_left d7 hcoef)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem uc9
    (g : RiemannianMetric n M) {c0 c1 : ℝ → M}
    {f : aW → M} {U : Set aW}
    (hU : IsOpen U) (hdom : pJ ⊆ U)
    (hf : Qm (𝓡 2) (𝓡 n) 1 f U)
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    (jG : ∀ x, f (g8 x 0) = c0 x)
    (j4 : ∀ x, f (g8 x 1) = c1 x) :
    ∃ A : agw g c0 c1, A.map = f := by
  have afe : Qd f pJ := hf.continuousOn.mono hdom
  let : Qs M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qk (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hloc : LocallyLipschitzOn pJ f := by
    intro p hp
    obtain ⟨C, W, hW, hC⟩ := h6G g
      (hf.contMDiffAt (hU.mem_nhds (hdom hp)))
    refine ⟨C, W ∩ pJ,
      inter_mem (nhdsWithin_le_nhds hW) self_mem_nhdsWithin, ?_⟩
    intro x hx y hy
    change g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y
    simpa only [edist_dist, dist_eq_norm] using hC x hx.1 y hy.1
  obtain ⟨C, hC⟩ := q6.fDH
    aR3 hloc (h6J g afe)
  have zO : ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        ENNReal.ofReal (C : ℝ) * ENNReal.ofReal ‖(x : aW) - y‖ := by
    intro x y
    have h := hC x.property y.property
    change g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist (x : aW) y at h
    simpa only [ENNReal.ofReal_coe_nnreal, edist_dist, dist_eq_norm] using h
  have hfinite : volume ay3 ≠ (⊤ : ENNReal) := by
    rw [← MeasureTheory.measure_congr cfM]
    exact dmp
  obtain ⟨A, hA, _⟩ := eMJ g f afe
    aDY jG j4 C.coe_nonneg zO hfinite
    (lt_add_one (∫ p in pJ, abV g f p))
  exact ⟨A, hA⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
noncomputable def czR (d : ℝ) (p : aW) : aW :=
  g8 (p 0) (2 * p 1 - d)
theorem udu (d : ℝ) (p q : aW) :
    ‖czR d p - czR d q‖ ≤ 2 * ‖p - q‖ := by
  have heq : czR d p - czR d q =
      (p - q) + (p 1 - q 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [czR, g8, EuclideanSpace.basisFun_apply]
    ring
  rw [heq]
  have hc : |p 1 - q 1| ≤ ‖p - q‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) 1
  calc
    _ ≤ ‖p - q‖ + ‖(p 1 - q 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1‖ := norm_add_le _ _
    _ = ‖p - q‖ + |p 1 - q 1| := by
      rw [norm_smul, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one]
    _ ≤ 2 * ‖p - q‖ := by linarith
noncomputable def c9U {M : Type u} (f h : aW → M) (p : aW) : M :=
  if p 1 ≤ (1 / 2 : ℝ) then f (czR 0 p) else h (czR 1 p)
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem udv
    {g : RiemannianMetric n M} {c0 c1 c2 : ℝ → M}
    (A : agw g c0 c1) (B : agw g c1 c2) :
    ∃ K : ℝ≥0, ∀ x y : pJ,
      g.edist (c9U A.map B.map x) (c9U A.map B.map y) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal ‖(x : aW) - y‖ := by
  let : Qs M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : R1Space M := T2Space.r1Space
  let : RegularSpace M := RegularSpace.of_hasBasis
    isCompact_isClosed_basis_nhds (fun _ _ ⟨_, _, h⟩ => h)
  let : T3Space M := ⟨⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qk (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let K : ℝ≥0 := ⟨2 * A.axD, mul_nonneg (by norm_num) A.aLK⟩
  let L : ℝ≥0 := ⟨2 * B.axD, mul_nonneg (by norm_num) B.aLK⟩
  have hbound {c d : ℝ → M} (D : agw g c d) (shift : ℝ)
      {S : Set aW} (hS : MapsTo (czR shift) S pJ) :
      Qt (⟨2 * D.axD,
        mul_nonneg (by norm_num) D.aLK⟩ : ℝ≥0)
        (fun p => D.map (czR shift p)) S := by
    intro x hx y hy
    change g.edist _ _ ≤ _
    have h := D.dme ⟨_, hS hx⟩ ⟨_, hS hy⟩
    calc
      _ ≤ ENNReal.ofReal D.axD *
          ENNReal.ofReal ‖czR shift x - czR shift y‖ := h
      _ ≤ ENNReal.ofReal D.axD * ENNReal.ofReal (2 * ‖x - y‖) := by
        gcongr
        exact udu shift x y
      _ = _ := by
        rw [ENNReal.coe_nnreal_eq]
        change ENNReal.ofReal D.axD * ENNReal.ofReal (2 * ‖x - y‖) =
          ENNReal.ofReal (2 * D.axD) * edist x y
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [edist_dist, dist_eq_norm]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
  have hleft : Qt K (fun p => A.map (czR 0 p))
      (pJ ∩ {p | p 1 ≤ (1 / 2 : ℝ)}) := by
    apply hbound A 0
    intro p hp
    change 0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ 2 * p 1 - 0 ∧ 2 * p 1 - 0 ≤ 1
    have kF : p 1 ≤ (1 / 2 : ℝ) := hp.2
    refine ⟨hp.1.1, hp.1.2.1, ?_, ?_⟩ <;> linarith [hp.1.2.2.1]
  have hright : Qt L (fun p => B.map (czR 1 p))
      (pJ ∩ {p | (1 / 2 : ℝ) ≤ p 1}) := by
    apply hbound B 1
    intro p hp
    change 0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ 2 * p 1 - 1 ∧ 2 * p 1 - 1 ≤ 1
    have kF : (1 / 2 : ℝ) ≤ p 1 := hp.2
    refine ⟨hp.1.1, hp.1.2.1, ?_, ?_⟩ <;> linarith [hp.1.2.2.2]
  have hjoin := q6.g8q gtY
    (fun p : aW => p 1) (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousOn
    (1 / 2 : ℝ) hleft hright (fun p _ hp => by
      simp only [czR, hp]
      norm_num
      rw [A.bLx, B.bFl])
  refine ⟨max K L, ?_⟩
  intro x y
  have h := hjoin x.property y.property
  change g.edist _ _ ≤ _ at h
  simpa only [c9U, Set.piecewise, mem_ofPred_eq, edist_dist, dist_eq_norm] using
    h
theorem k6R
    {g : RiemannianMetric n M} {c0 c1 c2 : ℝ → M}
    (A : agw g c0 c1) (B : agw g c1 c2) :
    ∃ C : agw g c0 c2, C.map = c9U A.map B.map := by
  let f := c9U A.map B.map
  obtain ⟨K, hK⟩ := udv A B
  have zO : ∀ x y : pJ, g.edist (f x) (f y) ≤
      ENNReal.ofReal (K : ℝ) * ENNReal.ofReal ‖(x : aW) - y‖ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hK
  have afe : Qd f pJ := by
    let : Qs M :=
      ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
    let : R1Space M := T2Space.r1Space
    let : RegularSpace M := RegularSpace.of_hasBasis
      isCompact_isClosed_basis_nhds (fun _ _ ⟨_, _, h⟩ => h)
    let : T3Space M := ⟨⟩
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qk (Qa ℝ (Fin n))
        (Qc (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
    let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    have h : Qt K f pJ := by
      intro x hx y hy
      change g.edist (f x) (f y) ≤ _
      simpa only [edist_dist, dist_eq_norm] using hK ⟨x, hx⟩ ⟨y, hy⟩
    exact h.continuousOn
  have hfinite : volume ay3 ≠ (⊤ : ENNReal) := by
    rw [← measure_congr cfM]
    exact dmp
  obtain ⟨C, hmap, _⟩ := eMJ g (c0 := c0) (c1 := c2) f afe
    (by
      intro x s
      simp only [f, c9U, czR, g8,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs <;> first | exact A.periodic x (2 * s - 0) | exact B.periodic x (2 * s - 1))
    (by
      intro x
      norm_num [f, c9U, czR, g8]
      exact A.bFl x)
    (by
      intro x
      norm_num [f, c9U, czR, g8]
      exact B.bLx x)
    K.coe_nonneg zO hfinite
    (show cfH g f < cfH g f + 1 by linarith)
  exact ⟨C, hmap⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem udl (g : RiemannianMetric n M)
    {c : ℝ → M} {s t K : ℝ} (hst : s ≤ t)
    (hc : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 c (Icc s t))
    (hbound : ∀ x ∈ Icc s t,
      g.cV (c x) (jV c x) ≤ K) :
    g.edist (c s) (c t) ≤ ENNReal.ofReal K * ENNReal.ofReal (t - s) := by
  have h := g.crT hc (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
  apply h.trans
  rw [RiemannianMetric.aUb]
  calc
    _ ≤ ∫⁻ _ in Icc s t, ENNReal.ofReal K := by
      apply setLIntegral_mono' measurableSet_Icc
      intro x hx
      exact ENNReal.ofReal_le_ofReal (hbound x hx)
    _ = _ := by simp [Real.volume_Icc]
theorem otZ [T2Space M]
    (g : RiemannianMetric n M) {c : ℝ → M} {a b K : ℝ} (hK : 0 ≤ K)
    (hc : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 c (Ioo a b))
    (hcont : Qd c (Icc a b))
    (hbound : ∀ x ∈ Ioo a b, g.cV (c x) (jV c x) ≤ K) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      g.edist (c s) (c t) ≤ ENNReal.ofReal K * ENNReal.ofReal |s - t| := by
  let : Qs M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : R1Space M := T2Space.r1Space
  let : RegularSpace M := RegularSpace.of_hasBasis
    isCompact_isClosed_basis_nhds (fun _ _ ⟨_, _, h⟩ => h)
  let : T3Space M := ⟨⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qk (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : Qy M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let C : ℝ≥0 := ⟨K, hK⟩
  by_cases hab : a < b
  · have hleft {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
        g.edist (c s) (c t) ≤ ENNReal.ofReal K * ENNReal.ofReal (t - s) := by
      have hsub : Icc s t ⊆ Ioo a b := fun x hx =>
        ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
      exact udl g hst (hc.mono hsub)
        (fun x hx => hbound x (hsub hx))
    have zO : Qt C c (Ioo a b) := by
      intro s hs t ht
      change g.edist (c s) (c t) ≤ (C : ℝ≥0∞) * edist s t
      rw [ENNReal.coe_nnreal_eq, edist_dist, Real.dist_eq]
      change g.edist (c s) (c t) ≤ ENNReal.ofReal K * ENNReal.ofReal |s - t|
      rcases le_total s t with hst | hts
      · simpa only [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hleft hs ht hst
      · have h := hleft ht hs hts
        have hsym : g.edist (c s) (c t) = g.edist (c t) (c s) := by
          change edist (c s) (c t) = edist (c t) (c s)
          exact edist_comm _ _
        simpa only [abs_of_nonneg (sub_nonneg.mpr hts), hsym] using h
    have hclosed : Qt C c (Icc a b) := by
      have hc' : Qd c (closure (Ioo a b)) := by
        simpa only [closure_Ioo hab.ne] using hcont
      simpa only [closure_Ioo hab.ne] using LipschitzOnWith.closure hc' zO
    intro s hs t ht
    have h := hclosed hs ht
    change g.edist (c s) (c t) ≤ (C : ℝ≥0∞) * edist s t at h
    rw [ENNReal.coe_nnreal_eq, edist_dist, Real.dist_eq] at h
    exact h
  · intro s hs t ht
    have hst : s = t := by linarith [hs.1, hs.2, ht.1, ht.2]
    subst t
    simp only [sub_self, abs_zero, ENNReal.ofReal_zero, mul_zero]
    change edist (c s) (c s) ≤ 0
    exact le_of_eq (edist_self _)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem udn
    (g h : RiemannianMetric n M) (x : M) {D : ℝ} (hD : 0 ≤ D)
    (acM : ∀ v : Qc (𝓡 n) x, h.inner x v v ≤ D * g.inner x v v)
    (u v : Qc (𝓡 n) x) :
    h.inner x u u * h.inner x v v - (h.inner x u v) ^ 2 ≤
      D ^ 2 * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
  by_cases hu : u = 0
  · subst u
    simp
  have hpos : 0 < g.inner x u u := g.pos x u hu
  have hne : g.inner x u u ≠ 0 := ne_of_gt hpos
  let q := g.inner x u v / g.inner x u u
  let w := v - q • u
  have fIG (m : RiemannianMetric n M) :
      m.inner x u u * m.inner x v v - (m.inner x u v) ^ 2 =
        m.inner x u u * m.inner x w w - (m.inner x u w) ^ 2 := by
    dsimp only [w]
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    rw [m.symm x v u]
    ring
  have horth : g.inner x u w = 0 := by
    dsimp only [w, q]
    simp only [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have hgu : 0 ≤ g.inner x u u := hpos.le
  have hhw : 0 ≤ h.inner x w w := (h.toRiemannianMetric.toCore x).re_inner_nonneg _
  calc
    _ = h.inner x u u * h.inner x w w - (h.inner x u w) ^ 2 := fIG h
    _ ≤ h.inner x u u * h.inner x w w := sub_le_self _ (sq_nonneg _)
    _ ≤ (D * g.inner x u u) * (D * g.inner x w w) :=
      mul_le_mul (acM u) (acM w) hhw (mul_nonneg hD hgu)
    _ = D ^ 2 * (g.inner x u u * g.inner x w w - (g.inner x u w) ^ 2) := by
      rw [horth]
      ring
    _ = _ := by rw [← fIG g]
theorem udo
    (g h : RiemannianMetric n M) {C : ℝ} (_hC : 0 ≤ C)
    (acM : ∀ x : M, ∀ v : Qc (𝓡 n) x,
      h.cV x v ≤ C * g.cV x v)
    (f : aW → M) (p : aW) :
    abV h f p ≤ C ^ 2 * abV g f p := by
  have baf (x : M) (v : Qc (𝓡 n) x) :
      h.inner x v v ≤ C ^ 2 * g.inner x v v := by
    have aek := pow_le_pow_left₀ (Real.sqrt_nonneg _) (acM x v) 2
    have hgp : 0 ≤ g.inner x v v := (g.toRiemannianMetric.toCore x).re_inner_nonneg v
    have hhp : 0 ≤ h.inner x v v := (h.toRiemannianMetric.toCore x).re_inner_nonneg v
    change (Real.sqrt (h.inner x v v)) ^ 2 ≤
      (C * Real.sqrt (g.inner x v v)) ^ 2 at aek
    rw [mul_pow, Real.sq_sqrt hgp, Real.sq_sqrt hhp] at aek
    exact aek
  have hdet : Matrix.det (xZ h f p) ≤
      (C ^ 2) ^ 2 * Matrix.det (xZ g f p) := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two,
      d3x h f p 1 0, d3x g f p 1 0]
    simpa only [xZ, pow_two] using
      udn g h (f p) (sq_nonneg C) (baf (f p))
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  simp only [abV, max_eq_right (dj4 h f p),
    max_eq_right (dj4 g f p)]
  calc
    _ ≤ Real.sqrt ((C ^ 2) ^ 2 * Matrix.det (xZ g f p)) :=
      Real.sqrt_le_sqrt hdet
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg C)]
theorem udp [T2Space M]
    (g h : RiemannianMetric n M) {c0 c1 : ℝ → M}
    (A : agw g c0 c1) {C : ℝ} (hC : 0 < C)
    (acM : ∀ x : M, ∀ v : Qc (𝓡 n) x,
      h.cV x v ≤ C * g.cV x v) :
    ∃ B : agw h c0 c1, B.map = A.map ∧ B.area ≤ C ^ 2 * A.area := by
  have hdist (x y : M) : h.edist x y ≤ ENNReal.ofReal C * g.edist x y := by
    apply RiemannianMetric.d36 g h
      (F := id) contMDiff_id hC
    intro q v
    simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using acM q v
  obtain ⟨B, hmap⟩ := ot0 g h A hC.le hdist
  refine ⟨B, hmap, ?_⟩
  change (∫ p in pJ, abV h B.map p) ≤ _
  calc
    _ ≤ ∫ p in pJ, C ^ 2 * abV g A.map p :=
      integral_mono B.a2y (A.a2y.const_mul (C ^ 2)) (fun p => by
        rw [hmap]
        exact udo g h hC.le acM A.map p)
    _ = _ := integral_const_mul _ _
theorem ot1 [T2Space M]
    {a b : ℝ} (F : bY n M (Icc a b)) {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ t ∈ Icc a b, ∀ x : M, (F.connection t).iQ x ≤ K)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {c0 c1 : ℝ → M} (A : agw (F.metric s) c0 c1) :
    ∃ B : agw (F.metric t) c0 c1, B.map = A.map ∧
      B.area ≤ Real.exp ((n : ℝ) * K * |t - s|) ^ 2 * A.area :=
  udp (F.metric s) (F.metric t) A (Real.exp_pos _)
    (ot2 F hK kq hs ht)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem ucN
    {n : ℕ} {M : Type u} [Qb M] [T2Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) (t : ℝ)
    {gamma beta : ℝ → M} (f : aW → M)
    (hf : ∀ p ∈ pJ, Qj (𝓡 2) (𝓡 n) 1 f p)
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    (jG : ∀ x : ℝ, f (g8 x 0) = gamma x)
    (j4 : ∀ x : ℝ, f (g8 x 1) = beta x)
    {B epsilon mu : ℝ} (hB : 0 ≤ B) (hepsilon : 0 ≤ epsilon)
    (c9y : ∀ p ∈ pJ,
      (F.metric t).cV (f p)
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B)
    (dzN : ∀ p ∈ pJ,
      (F.metric t).cV (f p)
        (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ epsilon)
    (a0x : circumference ≤ c9)
    (hstrict : (B + 1) * epsilon * volume.real pJ < mu) :
    ∃ A : agw (P.flow.metric t) (aOo P gamma) (aOo P beta),
      A.map = cQp P f ∧ A.area < mu := by
  let caq := cQp P f
  have l7 : ∀ p ∈ pJ,
      Qj (𝓡 2) (𝓡 (n + 1)) 1 caq p :=
    fun p hp => ucK P (hf p hp)
  have afe : Qd caq pJ :=
    fun p hp => (l7 p hp).continuousAt.continuousWithinAt
  obtain ⟨L, zO⟩ := otD (P.flow.metric t) afe
    (fun p hp => h6G (P.flow.metric t) (l7 p hp))
  have fef : ∀ x y : pJ,
      (P.flow.metric t).edist (caq x) (caq y) ≤
        ENNReal.ofReal (L : ℝ) * ENNReal.ofReal ‖(x : aW) - y‖ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using zO
  have eIQ : ∀ p ∈ pJ,
      (P.flow.metric t).cV (caq p)
          (mfderiv (𝓡 2) (𝓡 (n + 1)) caq p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B + 1 ∧
      (P.flow.metric t).cV (caq p)
          (mfderiv (𝓡 2) (𝓡 (n + 1)) caq p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ epsilon :=
    fun p hp => ucM P t
      ((hf p hp).mdifferentiableAt one_ne_zero) hB hepsilon (c9y p hp) (dzN p hp) a0x
  have hfinite : volume ay3 ≠ (⊤ : ENNReal) := by
    rw [← measure_congr cfM]
    exact dmp
  have h0 : ∀ᵐ p ∂volume.restrict pJ,
      (P.flow.metric t).cV (caq p)
        (mfderiv (𝓡 2) (𝓡 (n + 1)) caq p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B + 1 := by
    filter_upwards [ae_restrict_mem cZR] with p hp
    exact (eIQ p hp).1
  have h1 : ∀ᵐ p ∂volume.restrict pJ,
      (P.flow.metric t).cV (caq p)
        (mfderiv (𝓡 2) (𝓡 (n + 1)) caq p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ epsilon := by
    filter_upwards [ae_restrict_mem cZR] with p hp
    exact (eIQ p hp).2
  have aeW := otE
    (P.flow.metric t) L.coe_nonneg (show 0 ≤ B + 1 by linarith) fef hfinite h0 h1
  apply eMJ (P.flow.metric t) caq afe
    ?_ ?_ ?_ L.coe_nonneg fef hfinite (aeW.trans_lt hstrict)
  · intro x s
    have h := u9.jo9 P
      (show Function.Periodic (fun y => f (g8 y s)) c9 from
        fun y => aDY y s) x
    exact h
  · intro x
    apply Prod.ext
    · exact jG x
    · rfl
  · intro x
    apply Prod.ext
    · exact j4 x
    · rfl
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {c0 c1 : ℝ → M}
theorem ucR
    (A : agw g c0 c1) (ad9 agM : yW (M := M))
    (h0 : ∀ x, qo ad9 x = c0 x)
    (h1 : ∀ x, qo agM x = c1 x)
    (D : aok g ad9)
    (hD : ∀ z : q9, D.map z = ad9 z) :
    ∃ D' : aok g agM, D'.area ≤ D.area + A.area := by
  let H := cQo A.map
  let sigma : b4v := {
    map := id
    inverse := id
    tA := fun _ => rfl
    z7 := fun _ => rfl
    continuous_map := continuous_id
    bp3 := continuous_id }
  have hmatch (z : aW) (hz : ‖z‖ = (1 / 2 : ℝ)) :
      D.map ((1 / 2 : ℝ)⁻¹ • z) = H z := by
    let theta := cez z
    have aA8 : (1 / 2 : ℝ) • Proofs.lT.lO theta = z := by
      simpa only [hz] using fDG z
    have hnorm : (1 / 2 : ℝ)⁻¹ • z = Proofs.lT.lO theta := by
      rw [← aA8, smul_smul, inv_mul_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), one_smul]
    let q : q9 := ⟨Proofs.lT.lO theta, Proofs.lT.amC theta⟩
    calc
      _ = D.map (Proofs.lT.lO theta) := congrArg D.map hnorm
      _ = ad9 q := hD q
      _ = qo ad9 theta := (ad9.boundary q).symm
      _ = c0 theta := h0 theta
      _ = H ((1 / 2 : ℝ) • Proofs.lT.lO theta) :=
        (otu A theta).1.symm
      _ = H z := congrArg H aA8
  have fq (z : q9) : H z = agM (sigma.map z) := by
    let theta := cez z
    have hang : Proofs.lT.lO theta = z.val := by
      simpa only [z.property, one_smul] using fDG z.val
    let q : q9 := ⟨Proofs.lT.lO theta, Proofs.lT.amC theta⟩
    have hq : q = z := Subtype.ext hang
    calc
      H z = H (Proofs.lT.lO theta) := congrArg H hang.symm
      _ = c1 theta := (otu A theta).2
      _ = qo agM theta := (h1 theta).symm
      _ = agM q := agM.boundary q
      _ = agM (sigma.map z) := by rw [hq]; rfl
  obtain ⟨L, hL, zO⟩ := otv A
  obtain ⟨D', _hmap, aeW⟩ := kJ7 g D
    (r := 1 / 2) (by norm_num) (by norm_num) H sigma hmatch fq hL zO
    (otw A)
  refine ⟨D', ?_⟩
  rw [aeW]
  exact add_le_add le_rfl (ucF A)
theorem otF
    (A : agw g c0 c1) (ad9 agM : yW (M := M))
    (h0 : ∀ x, qo ad9 x = c0 x)
    (h1 : ∀ x, qo agM x = c1 x)
    (D : aok g ad9) :
    ∃ D' : aok g agM, D'.area ≤ D.area + A.area := by
  obtain ⟨E, hE, aeW⟩ := ucS D
  obtain ⟨D', hD'⟩ := ucR A ad9 agM h0 h1 E hE
  exact ⟨D', by simpa only [aeW] using hD'⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
theorem oDC
    {gamma : ℝ → d6} (hg : Qh ℝ ∞ gamma) {a b p : ℝ}
    (hinj : InjOn gamma (Icc a b)) (hp : p ∈ Ioo a b) (l7 : deriv gamma p ≠ 0)
    {K U V : Set d6} (hK : Qq K) (hpK : gamma p ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc a b ∪ K) (hfV : frontier V = frontier U) :
    ∃ (phi : d6 → ℝ) (ell : d6 →L[ℝ] ℝ),
      HasFDerivAt phi ell (gamma p) ∧ phi (gamma p) = 0 ∧ ell ≠ 0 ∧
        (∀ᶠ z in 𝓝 (gamma p), z ∈ closure U ↔ 0 ≤ phi z) := by
  obtain ⟨L, h, X, W, hX, hh, hW, hpW, dmR⟩ :=
    oFu hg hinj hp l7 hK hpK
  obtain ⟨H, hsource, _, oA, _, _⟩ := lc9 L hX hh
  let x := (L (gamma p)).1
  have hxX : x ∈ X := (dmR (gamma p) hpW).1
  have cs7 : (L (gamma p)).2 = h x :=
    (dmR (gamma p) hpW).2.mp (Or.inl ⟨p, Ioo_subset_Icc_self hp, rfl⟩)
  have jU : L (gamma p) = (x, h x) := Prod.ext rfl cs7
  have hbase : L.symm (x, h x) = gamma p := by rw [← jU, L.symm_apply_apply]
  have hx : (x, 0) ∈ H.source := by rw [hsource]; exact ⟨hxX, mem_univ _⟩
  have bWF : H (x, 0) = gamma p := by rw [oA, add_zero, hbase]
  have cW : H (x, 0) ∈ frontier U := by
    rw [bWF, hfU]
    exact Or.inl ⟨p, Ioo_subset_Icc_self hp, rfl⟩
  have hpre : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ W :=
    (H.continuousAt hx).preimage_mem_nhds (by simpa only [bWF] using hW.mem_nhds hpW)
  have w8 : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ frontier U ↔ z.2 = 0 := by
    filter_upwards [hpre] with z hz
    rw [hfU, (dmR (H z) hz).2, oA, L.apply_symm_apply]
    simp only [add_eq_left]
  have kH := fK0 hU hV hdisj hfV.symm H hx cW w8
  let X0 : d6 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L.toContinuousLinearMap
  let Y0 : d6 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.toContinuousLinearMap
  let phi := fun z => Y0 z - h (X0 z)
  let ell : d6 →L[ℝ] ℝ := Y0 - deriv h x • X0
  have hdh : Qo h (deriv h x) x :=
    ((hh x hxX).contDiffAt (hX.mem_nhds hxX)).differentiableAt (by simp) |>.hasDerivAt
  have ffm : X0 (gamma p) = x := rfl
  have leL : Y0 (gamma p) = h x := cs7
  have hd : HasFDerivAt phi ell (gamma p) :=
    Y0.hasFDerivAt.sub (hdh.comp_hasFDerivAt_of_eq (gamma p) X0.hasFDerivAt ffm.symm)
  have hzero : phi (gamma p) = 0 := by simp only [phi, ffm, leL, sub_self]
  have hv : ell (L.symm (0, 1)) = 1 := by
    change (L (L.symm (0, 1))).2 - deriv h x * (L (L.symm (0, 1))).1 = 1
    rw [L.apply_symm_apply]
    simp
  have hell : ell ≠ 0 := by
    intro heq
    have hz : ell (L.symm (0, 1)) = 0 := by rw [heq]; rfl
    linarith
  let psi := fun z : d6 => ((L z).1, (L z).2 - h (L z).1)
  have hshift : ContinuousAt psi (gamma p) :=
    L.continuous.fst.continuousAt.prodMk (L.continuous.snd.continuousAt.sub
      (hdh.continuousAt.comp_of_eq L.continuous.fst.continuousAt rfl))
  have ht : Tendsto psi (𝓝 (gamma p)) (𝓝 (x, (0 : ℝ))) := by
    simpa only [psi, jU, sub_self] using hshift.tendsto
  have hcancel (z : d6) : H (psi z) = z := by
    rw [oA]
    simp only [psi, add_sub_cancel, L.symm_apply_apply]
  rcases kH with hs | hs
  · refine ⟨phi, ell, hd, hzero, hell, ?_⟩
    filter_upwards [ht.eventually hs] with z hz
    rw [hcancel] at hz
    exact hz
  · refine ⟨fun z => -phi z, -ell, hd.neg, by simp only [hzero, neg_zero],
      neg_ne_zero.mpr hell, ?_⟩
    filter_upwards [ht.eventually hs] with z hz
    rw [hcancel] at hz
    exact hz.trans neg_nonneg.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uHV
    {alpha : ℝ → d6} (ha : Qh ℝ ∞ alpha) {a b p : ℝ}
    (hinj : InjOn alpha (Icc a b)) (hp : p ∈ Ioo a b) (l7 : deriv alpha p ≠ 0)
    {W U V : Set d6} (hW : Qq W) (hpW : alpha p ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc a b ∪ W) (hfV : frontier V = frontier U) :
    ∃ H : OpenPartialHomeomorph d6 d6,
      (0 : d6) ∈ H.source ∧ H 0 = alpha p ∧
      Qm (𝓡 2) (𝓡 2) ∞ H H.source ∧
      Qm (𝓡 2) (𝓡 2) ∞ H.symm H.target ∧
      (∀ᶠ z in 𝓝 (0 : d6), H z ∈ frontier U ↔ z 1 = 0) ∧
      ((∀ᶠ z in 𝓝 (0 : d6), H z ∈ closure U ↔ 0 ≤ z 1) ∨
        (∀ᶠ z in 𝓝 (0 : d6), H z ∈ closure U ↔ z 1 ≤ 0)) := by
  obtain ⟨L, h, X, O, hX, hh, hO, hpO, r7⟩ :=
    oFu ha hinj hp l7 hW hpW
  obtain ⟨G, hsource, _, oA, hG, hGi⟩ :=
    lc9 L hX hh
  let x := (L (alpha p)).1
  have hxX : x ∈ X := (r7 (alpha p) hpO).1
  have cs7 : (L (alpha p)).2 = h x :=
    (r7 (alpha p) hpO).2.mp (Or.inl ⟨p, Ioo_subset_Icc_self hp, rfl⟩)
  have hx : (x, 0) ∈ G.source := by rw [hsource]; exact ⟨hxX, mem_univ _⟩
  have hbase : G (x, 0) = alpha p := by
    rw [oA, add_zero]
    apply L.injective
    rw [L.apply_symm_apply]
    exact Prod.ext rfl cs7.symm
  have ah0 : G (x, 0) ∈ frontier U := by
    rw [hbase, hfU]
    exact Or.inl ⟨p, Ioo_subset_Icc_self hp, rfl⟩
  have hpre : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), G z ∈ O :=
    (G.continuousAt hx).preimage_mem_nhds (by simpa only [hbase] using hO.mem_nhds hpO)
  have w8 : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), G z ∈ frontier U ↔ z.2 = 0 := by
    filter_upwards [hpre] with z hz
    rw [hfU, (r7 (G z) hz).2, oA, L.apply_symm_apply]
    simp only [add_eq_left]
  have kH := fK0 hU hV hdisj hfV.symm G hx ah0 w8
  let e : d6 ≃ₜ (ℝ × ℝ) :=
    m8.toHomeomorph.trans (Homeomorph.addRight (x, 0))
  have he (z : d6) : e z = (z 0 + x, z 1) := by
    ext <;> simp [e, m8]
  have he0 : e (0 : d6) = (x, 0) := by simp only [he]; simp
  have ffk : Qh ℝ ∞ e :=
    m8.contDiff.add contDiff_const
  have uHW : Qh ℝ ∞ e.symm :=
    m8.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  let H := e.toOpenPartialHomeomorph.trans G
  have h0 : (0 : d6) ∈ H.source :=
    ⟨mem_univ _, by change e 0 ∈ G.source; rw [he0]; exact hx⟩
  have hH : Qx ℝ ∞ H H.source :=
    hG.comp ffk.contDiffOn (fun _ hz => hz.2)
  have hHi : Qx ℝ ∞ H.symm H.target :=
    uHW.comp_contDiffOn (hGi.mono (fun _ hz => hz.1))
  have ht : Tendsto e (𝓝 (0 : d6)) (𝓝 (x, (0 : ℝ))) := by
    simpa only [he0] using e.continuous.tendsto (0 : d6)
  refine ⟨H, h0, ?_, contMDiffOn_iff_contDiffOn.mpr hH,
    contMDiffOn_iff_contDiffOn.mpr hHi, ?_, ?_⟩
  · change G (e 0) = alpha p
    rw [he0, hbase]
  · filter_upwards [ht.eventually w8] with z hz
    change G (e z) ∈ frontier U ↔ z 1 = 0
    simpa only [he] using hz
  · rcases kH with hpos | hneg
    · left
      filter_upwards [ht.eventually hpos] with z hz
      change G (e z) ∈ closure U ↔ 0 ≤ z 1
      simpa only [he] using hz
    · right
      filter_upwards [ht.eventually hneg] with z hz
      change G (e z) ∈ closure U ↔ z 1 ≤ 0
      simpa only [he] using hz
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem feS
    {gamma : ℝ → d6}
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : OpenPartialHomeomorph ℝ ℝ) {f : ℝ → ℝ}
    (hf : Qx ℝ ∞ f G.target) {a b : ℝ}
    (hI : Icc a b ⊆ G.source) (hab : G a ≤ G b)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    (himage : G '' Icc a b = Icc (G a) (G b))
    {ua wa ub wb : ℝ} (P : aF9 f (G a) (G b) ua wa ub wb) :
    (fun t => P.aIh L.symm G.open_target hf (t, 0)) '' Icc (0 : ℝ) 1 =
      gamma '' Icc a b := by
  have u7 : (fun t : ℝ => G a + t * (G b - G a)) '' Icc (0 : ℝ) 1 =
      Icc (G a) (G b) := by
    have heq : (fun t : ℝ => G a + t * (G b - G a)) =
        AffineMap.lineMap (G a) (G b) := by
      funext t
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      ring
    rw [heq, ← segment_eq_image_lineMap, segment_eq_Icc hab]
  calc
    _ = (fun x => L.symm (x, f x)) ''
        ((fun t : ℝ => G a + t * (G b - G a)) '' Icc (0 : ℝ) 1) := by
      rw [image_image]
      exact image_congr (fun t _ => P.dAE L.symm G.open_target hf t)
    _ = (fun t => L.symm (G t, f (G t))) '' Icc a b := by
      rw [u7, ← himage, image_image]
    _ = _ := image_congr (fun t ht => by rw [← r7 t (hI ht), L.symm_apply_apply])
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ENNReal Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uDF
    (N : ajz) {K : Set d6} (hK : Qq K)
    {a b A B p : ℝ} (hp : p ∈ Icc a b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {alpha beta : ℝ → d6}
    (ha : Qh ℝ ∞ alpha) (hb : Qh ℝ ∞ beta)
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (ha0 : alpha 0 = r9 1 a)
    (hb0 : beta 0 = r9 1 b) (nZ : alpha A = beta B)
    (dai : MapsTo alpha (Icc 0 A) K) (dmO : MapsTo beta (Icc 0 B) K)
    (hbase : MapsTo (r9 1) (Icc a b) K) :
    ∃ (gamma : ℝ → d6) (L : ℝ),
      0 ≤ L ∧ L ≤ aki N.metric 1 a b / 2 + max A B ∧
      Qd gamma (Icc 0 L) ∧ gamma 0 = r9 1 p ∧
      gamma L = alpha A ∧ MapsTo gamma (Icc 0 L) K ∧ InjOn gamma (Icc 0 L) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        N.metric.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        a7Q N.metric gamma s t = ENNReal.ofReal (t - s)) ∧
      N.metric.og gamma {u | u ∈ Ioo 0 L ∧ gamma u ∈ interior K} ∧
      (∀ u ∈ Ioo 0 L, gamma u ∈ interior K →
        Qj 𝓘(ℝ, ℝ) (𝓡 2) ∞ gamma u) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
        ∀ tau : ℝ → d6, Qd tau (Icc 0 1) →
          tau 0 = gamma s → tau 1 = gamma t → MapsTo tau (Icc 0 1) K →
          ENNReal.ofReal (t - s) ≤ a7Q N.metric tau 0 1) := by
  obtain ⟨tau, htc, ht0, ht1, h9e, eNz⟩ :=
    uDG N hp hA hB ha hb aUs aXb
      ha0 hb0 nZ dai dmO hbase
  obtain ⟨gamma, L, hL, hLB, hc, hg0, hgL, abP, hinj, hlip, aRK, hmin⟩ :=
    uDH N.metric hK htc ht0 ht1 h9e eNz
  have aed : 0 ≤ aki N.metric 1 a b / 2 + max A B :=
    add_nonneg (div_nonneg (c0d N 1 a b (hp.1.trans hp.2))
      (by norm_num)) (hA.trans (le_max_left A B))
  obtain ⟨ow, hsmooth⟩ :=
    lcx N.metric hK hlip hmin
  exact ⟨gamma, L, hL, by simpa only [max_eq_left aed] using hLB,
    hc, hg0, hgL, abP, hinj, hlip, aRK, ow, hsmooth, hmin⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
theorem uLd
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    {h : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X) (hh : Qd h X)
    {p : d6} {d : ℝ} (hdh : Qo h d (L p).1)
    {U V W : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfV : frontier V = frontier U)
    (hW : IsOpen W) (hpW : p ∈ W) (ah0 : p ∈ frontier U)
    (r7 : ∀ z ∈ W, (L z).1 ∈ X ∧ (z ∈ frontier U ↔ (L z).2 = h (L z).1)) :
    ∃ (phi : d6 → ℝ) (ell : d6 →L[ℝ] ℝ),
      HasFDerivAt phi ell p ∧ phi p = 0 ∧ ell ≠ 0 ∧
        (∀ᶠ z in 𝓝 p, z ∈ closure U ↔ 0 ≤ phi z) := by
  let H := (jwH hX hh).trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hsource : H.source = X ×ˢ univ := by
    ext q
    simp [H, jwH]
  have oA (q : ℝ × ℝ) : H q = L.symm (q.1, h q.1 + q.2) := rfl
  let x := (L p).1
  have hxX : x ∈ X := (r7 p hpW).1
  have cs7 : (L p).2 = h x := (r7 p hpW).2.mp ah0
  have jU : L p = (x, h x) := Prod.ext rfl cs7
  have hx : (x, (0 : ℝ)) ∈ H.source := by rw [hsource]; exact ⟨hxX, mem_univ _⟩
  have hbase : H (x, 0) = p := by rw [oA, add_zero, ← jU, L.symm_apply_apply]
  have hpre : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ W :=
    (H.continuousAt hx).preimage_mem_nhds (by simpa only [hbase] using hW.mem_nhds hpW)
  have w8 : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ frontier U ↔ z.2 = 0 := by
    filter_upwards [hpre] with z hz
    rw [(r7 (H z) hz).2, oA, L.apply_symm_apply]
    simp only [add_eq_left]
  have kH := fK0 hU hV hdisj hfV.symm H hx
    (by rw [hbase]; exact ah0) w8
  let X0 : d6 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L.toContinuousLinearMap
  let Y0 : d6 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L.toContinuousLinearMap
  let phi := fun z => Y0 z - h (X0 z)
  let ell : d6 →L[ℝ] ℝ := Y0 - d • X0
  have hd : HasFDerivAt phi ell p :=
    Y0.hasFDerivAt.sub (hdh.comp_hasFDerivAt_of_eq p X0.hasFDerivAt rfl)
  have hzero : phi p = 0 := sub_eq_zero.mpr cs7
  have hv : ell (L.symm (0, 1)) = 1 := by
    change (L (L.symm (0, 1))).2 - d * (L (L.symm (0, 1))).1 = 1
    rw [L.apply_symm_apply]
    simp
  have hell : ell ≠ 0 := by
    intro heq
    have hz : ell (L.symm (0, 1)) = 0 := by rw [heq]; rfl
    linarith
  let psi := fun z : d6 => ((L z).1, (L z).2 - h (L z).1)
  have hshift : ContinuousAt psi p :=
    L.continuous.fst.continuousAt.prodMk (L.continuous.snd.continuousAt.sub
      (hdh.continuousAt.comp_of_eq L.continuous.fst.continuousAt rfl))
  have ht : Tendsto psi (𝓝 p) (𝓝 (x, (0 : ℝ))) := by
    simpa only [psi, jU, sub_self] using hshift.tendsto
  have hcancel (z : d6) : H (psi z) = z := by
    rw [oA]
    simp only [psi, add_sub_cancel, L.symm_apply_apply]
  rcases kH with hs | hs
  · refine ⟨phi, ell, hd, hzero, hell, ?_⟩
    filter_upwards [ht.eventually hs] with z hz
    rw [hcancel] at hz
    exact hz
  · refine ⟨fun z => -phi z, -ell, hd.neg, by simp only [hzero, neg_zero],
      neg_ne_zero.mpr hell, ?_⟩
    filter_upwards [ht.eventually hs] with z hz
    rw [hcancel] at hz
    exact hz.trans neg_nonneg.symm
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace PoincareMT
private theorem uGq
    {f : ℝ → ℝ} {P : ℝ} (hf : Ql f) (bZQ : ∀ x, 0 ≤ f x)
    (hfp : Function.Periodic f P) (hP : 0 < P)
    {B : Set ℝ} (hB : Qv B) (hBsub : B ⊆ Icc (0 : ℝ) (2 * P)) :
    ∃ E : Set ℝ, Qv E ∧ E ⊆ Icc (0 : ℝ) P ∧
      B ∩ Icc (0 : ℝ) P ⊆ E ∧
      (fun x => x - P) '' (B ∩ Icc P (2 * P)) ⊆ E ∧
      (∫ x in E, f x) ≤ ∫ x in B, f x := by
  let C := B ∩ Icc (0 : ℝ) P
  let D := (fun x : ℝ => x + P) ⁻¹' (B \ Icc (0 : ℝ) P)
  let E := insert 0 (C ∪ D)
  have hC : Qv C := hB.inter measurableSet_Icc
  have hD : Qv D :=
    (continuous_id.add continuous_const).measurable (hB.diff measurableSet_Icc)
  have aBf : C ⊆ Icc (0 : ℝ) P := inter_subset_right
  have aBz : D ⊆ Icc (0 : ℝ) P := by
    intro x hx
    have hxB := hBsub hx.1
    have hlt : P < x + P := by
      by_contra h
      exact hx.2 ⟨hxB.1, le_of_not_gt h⟩
    exact ⟨by linarith, by linarith [hxB.2]⟩
  have hE : Qv E := (hC.union hD).insert 0
  have bai : E ⊆ Icc (0 : ℝ) P := by
    rintro x (rfl | hx)
    · exact ⟨le_rfl, hP.le⟩
    · exact union_subset aBf aBz hx
  have hCi : IntegrableOn f C := hf.integrableOn_Icc.mono_set aBf
  have hDi : IntegrableOn f D := hf.integrableOn_Icc.mono_set aBz
  have hBi : IntegrableOn f B := hf.integrableOn_Icc.mono_set hBsub
  have himage : (fun x : ℝ => x + P) '' D = B \ Icc (0 : ℝ) P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x - P, by simpa only [D, mem_preimage, sub_add_cancel] using hx,
        sub_add_cancel x P⟩
  have hshift : (∫ x in D, f x) = ∫ x in B \ Icc (0 : ℝ) P, f x := by
    have h := integral_image_eq_integral_abs_deriv_smul hD
      (fun x _ => ((hasDerivAt_id x).add_const P).hasDerivWithinAt)
      (fun x _ y _ h => add_right_cancel h) f
    simp only [id_eq] at h
    rw [himage] at h
    have p8 : (fun x => f (x + P)) = f := funext hfp
    simpa only [abs_one, one_smul, p8] using h.symm
  have hunion : (∫ x in C ∪ D, f x) ≤ (∫ x in C, f x) + ∫ x in D, f x := by
    have hset : C ∪ D = C ∪ (D \ C) := by
      ext x
      simp only [mem_union, Set.mem_sdiff]
      tauto
    rw [hset, setIntegral_union
      (disjoint_left.mpr (fun _ hx hy => hy.2 hx)) (hD.diff hC)
      hCi (hDi.mono_set sdiff_subset)]
    exact add_le_add le_rfl (setIntegral_mono_set (s := D \ C) hDi
      (Eventually.of_forall bZQ) (Eventually.of_forall sdiff_subset))
  refine ⟨E, hE, bai, ?_, ?_, ?_⟩
  · intro x hx
    exact mem_insert_of_mem 0 (Or.inl hx)
  · rintro x ⟨y, hy, rfl⟩
    by_cases hEq : y = P
    · simp only [hEq, sub_self, E, mem_insert_iff, true_or]
    · apply mem_insert_of_mem
      apply Or.inr
      change y - P + P ∈ B \ Icc (0 : ℝ) P
      rw [sub_add_cancel]
      exact ⟨hy.1, fun h => hEq (le_antisymm h.2 hy.2.1)⟩
  · calc
      (∫ x in E, f x) = ∫ x in C ∪ D, f x :=
        setIntegral_congr_set (insert_ae_eq_self 0 (C ∪ D))
      _ ≤ (∫ x in C, f x) + ∫ x in D, f x := hunion
      _ = ∫ x in B, f x := by
        rw [hshift]
        exact integral_inter_add_sdiff measurableSet_Icc hBi
theorem uGm
    {f g : ℝ → ℝ} {P A τ : ℝ}
    (hf : Ql f) (hfpos : ∀ x, 0 < f x)
    (hg : Ql g) (eNo : ∀ x, 0 ≤ g x)
    (hfp : Function.Periodic f P) (hgp : Function.Periodic g P)
    (hP : 0 < P) (hA : 0 ≤ A) (hτ : 3 < τ)
    (T : Set (ℝ × ℝ))
    (hT : ∀ p ∈ T, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < P)
    (hfocus : ∀ p ∈ T,
      ((∫ x in p.1..p.2, f x) ≤ A * ∫ x in p.1..p.2, g x) ∨
      ((∫ x in p.2..p.1 + P, f x) ≤ A * ∫ x in p.2..p.1 + P, g x)) :
    ∃ E : Set ℝ, Qv E ∧ E ⊆ Icc (0 : ℝ) P ∧
      (∀ p ∈ T, Icc p.1 p.2 ⊆ E ∨ (Icc p.2 P ∪ Icc 0 p.1) ⊆ E) ∧
      (∫ x in E, f x) ≤ (2 * τ * A) * ∫ x in (0 : ℝ)..P, g x := by
  let Q : Set (ℝ × ℝ) := {q |
    (q ∈ T ∧ (∫ x in q.1..q.2, f x) ≤ A * ∫ x in q.1..q.2, g x) ∨
    ∃ p ∈ T, q = (p.2, p.1 + P) ∧
      (∫ x in p.2..p.1 + P, f x) ≤ A * ∫ x in p.2..p.1 + P, g x}
  have hQ (q : ℝ × ℝ) (hq : q ∈ Q) :
      0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 2 * P := by
    rcases hq with ⟨hq, _⟩ | ⟨p, hp, rfl, _⟩
    · obtain ⟨ha, hab, hb⟩ := hT q hq
      exact ⟨ha, hab, by linarith⟩
    · obtain ⟨ha, hab, hb⟩ := hT p hp
      exact ⟨ha.trans hab.le, by dsimp; linarith, by dsimp; linarith⟩
  have h8K (q : ℝ × ℝ) (hq : q ∈ Q) :
      (∫ x in q.1..q.2, f x) ≤ A * ∫ x in q.1..q.2, g x := by
    rcases hq with ⟨_, h⟩ | ⟨p, _, rfl, h⟩ <;> exact h
  obtain ⟨B, hB, hBsub, hcover, hbound⟩ :=
    oCV hf hfpos hg eNo
      (by positivity : 0 < 2 * P) hA hτ Q hQ h8K
  obtain ⟨E, hE, bai, hleft, hright, r8⟩ :=
    uGq hf (fun x => (hfpos x).le) hfp hP hB hBsub
  refine ⟨E, hE, bai, ?_, ?_⟩
  · intro p hp
    obtain ⟨ha, hab, hb⟩ := hT p hp
    rcases hfocus p hp with h | h
    · left
      intro x hx
      exact hleft ⟨hcover p (Or.inl ⟨hp, h⟩) hx,
        ⟨ha.trans hx.1, hx.2.trans hb.le⟩⟩
    · right
      have hq : (p.2, p.1 + P) ∈ Q := Or.inr ⟨p, hp, rfl, h⟩
      intro x hx
      rcases hx with hx | hx
      · exact hleft ⟨hcover _ hq ⟨hx.1, by linarith [hx.2]⟩,
          ⟨ha.trans (hab.le.trans hx.1), hx.2⟩⟩
      · apply hright
        refine ⟨x + P, ⟨hcover _ hq ?_, ?_⟩, by ring⟩
        · exact ⟨by dsimp; linarith [hx.1], by dsimp; linarith [hx.2]⟩
        · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have aEM : (∫ x in (0 : ℝ)..2 * P, g x) =
        2 * ∫ x in (0 : ℝ)..P, g x := by
      simpa only [two_mul, zero_add] using
        hgp.intervalIntegral_add_eq_add 0 P (fun a b => hg.intervalIntegrable a b)
    calc
      (∫ x in E, f x) ≤ ∫ x in B, f x := r8
      _ ≤ (τ * A) * ∫ x in (0 : ℝ)..2 * P, g x := hbound
      _ = (2 * τ * A) * ∫ x in (0 : ℝ)..P, g x := by rw [aEM]; ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT
theorem h9z
    {R kappa L T : ℝ} (hR : 0 < R) (aaS : 0 < kappa)
    (hangle : kappa * R ≤ Real.pi / 4) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (ao4 : Real.cos (kappa * R) * L ≤
      (Real.sin (kappa * R) / kappa) * T) :
    L ≤ 2 * R * T := by
  have hx : 0 ≤ kappa * R := (mul_pos aaS hR).le
  have hcos : (1 / 2 : ℝ) ≤ Real.cos (kappa * R) := by
    have hmono := Real.cos_le_cos_of_nonneg_of_le_pi hx
      (by nlinarith [Real.pi_pos] : Real.pi / 4 ≤ Real.pi) hangle
    have yT : (1 : ℝ) ≤ Real.sqrt 2 := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    rw [Real.cos_pi_div_four] at hmono
    linarith
  have hsin : Real.sin (kappa * R) / kappa ≤ R := by
    apply (div_le_iff₀ aaS).mpr
    simpa only [mul_comm] using Real.sin_le hx
  have hleft := mul_le_mul_of_nonneg_right hcos hL
  have hright := mul_le_mul_of_nonneg_right hsin hT
  nlinarith only [hleft, ao4, hright]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ENNReal Manifold ContDiff
namespace PoincareMT
theorem uMT
    (G : RiemannianMetric 2 d6) {K C : Set d6}
    (hK : IsClosed K) (hC : Qq C)
    {alpha : ℝ → d6} {a b p : ℝ}
    (hc : Qd alpha (Icc a b)) (hinj : InjOn alpha (Icc a b))
    (ow : G.og alpha (Ioo a b)) (hp : p ∈ Ioo a b)
    (cW : frontier K ⊆ alpha '' Icc a b ∪ C)
    (kH : MapsTo alpha (Icc a b) K) (hpC : alpha p ∉ C)
    {gamma : ℝ → d6} {L : ℝ}
    (abP : MapsTo gamma (Icc 0 L) K)
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ c ∈ Icc 0 L, ∀ d ∈ Icc 0 L, c ≤ d →
      ∀ tau : ℝ → d6, Qd tau (Icc 0 1) →
        tau 0 = gamma c → tau 1 = gamma d → MapsTo tau (Icc 0 1) K →
        ENNReal.ofReal (d - c) ≤ a7Q G tau 0 1)
    {u : ℝ} (hu : u ∈ Ioo 0 L) (hpoint : gamma u = alpha p) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ Icc (u - epsilon) (u + epsilon) ⊆ Icc 0 L ∧
      G.og gamma (Ioo (u - epsilon) (u + epsilon)) ∧
      Qm 𝓘(ℝ, ℝ) (𝓡 2) ∞ gamma (Ioo (u - epsilon) (u + epsilon)) := by
  obtain ⟨O, hO, hpO, eN4⟩ :=
    uMN G hc hinj ow hp
      cW kH hC hpC
  obtain ⟨epsilon, hepsilon, hJ, d7⟩ :=
    uMW
      G hK abP hlip hmin hu (by rw [hpoint]; exact hO.mem_nhds hpO) eN4
  obtain ⟨kN, hsmooth⟩ := G.erI
    (γ := gamma) (a := u - epsilon) (b := u + epsilon) (c := 1) zero_le_one (by
      intro s hs t ht
      simpa only [one_mul] using d7 s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht))
  exact ⟨epsilon, hepsilon, hJ, kN, hsmooth⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ENNReal Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uGy
    (G : RiemannianMetric 2 d6) {gamma : ℝ → d6}
    {u epsilon : ℝ} (hepsilon : 0 < epsilon)
    (ow : G.og gamma (Ioo (u - epsilon) (u + epsilon)))
    (d7 : ∀ s ∈ Icc (u - epsilon) (u + epsilon),
      ∀ t ∈ Icc (u - epsilon) (u + epsilon),
        G.edist (gamma s) (gamma t) = ENNReal.ofReal |s - t|) :
    G.cV (gamma u) (deriv gamma u) = 1 := by
  let d := epsilon / 3
  have hd : 0 < d := by dsimp only [d]; positivity
  have hdu : d < epsilon := by dsimp only [d]; linarith
  have hd2 : 2 * d < epsilon := by dsimp only [d]; linarith
  let eta := fun t : ℝ => gamma (d * t + u)
  have jh : G.og eta (Ioo (-1 : ℝ) (1 + 1)) := by
    intro t ht
    apply ow.bip d u
    constructor <;> nlinarith [ht.1, ht.2]
  have hu : u ∈ Ioo (u - epsilon) (u + epsilon) := ⟨by linarith, by linarith⟩
  have ldF : Qo gamma (deriv gamma u) u :=
    (contMDiffAt_iff_contDiffAt.mp (ow.contMDiffAt hu)).differentiableAt
      (by simp) |>.hasDerivAt
  have hdet : Qo eta (d • deriv gamma u) 0 := by
    have uGz : Qo gamma (deriv gamma u) (d * 0 + u) := by
      simpa only [mul_zero, zero_add] using ldF
    have hh := uGz.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul d).add_const u)
    simpa only [eta, Function.comp_def, id_eq, mul_zero, zero_add, mul_one] using! hh
  have u7 (t : ℝ) (ht : t ∈ Icc 0 1) : d * t + u ∈ Icc (u - epsilon) (u + epsilon) :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have j6 : G.edist (gamma u) (gamma (d + u)) = ENNReal.ofReal d := by
    have hh := d7 u (Ioo_subset_Icc_self hu) (d + u) (by
      simpa only [mul_one] using u7 1 ⟨zero_le_one, le_rfl⟩)
    simpa only [show u - (d + u) = -d by ring, abs_neg, abs_of_pos hd] using hh
  have hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      G.edist (eta s) (eta t) = ENNReal.ofReal |s - t| *
        G.edist (gamma u) (gamma (d + u)) := by
    intro s hs t ht
    rw [d7 _ (u7 s hs) _ (u7 t ht), j6,
      show d * s + u - (d * t + u) = d * (s - t) by ring,
      abs_mul, abs_of_pos hd, ENNReal.ofReal_mul hd.le, mul_comm]
  have oM := jh.bxn zero_lt_one
    (show eta 0 = gamma u by simp only [eta, mul_zero, zero_add])
    (show HasDerivAt (fun t => extChartAt (𝓡 2) (gamma u) (eta t))
        (d • deriv gamma u) 0 from by
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using hdet)
    hmin
  rw [j6] at oM
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) hd.le).mp oM
  change G.cV (gamma u) (d • deriv gamma u) = d at hreal
  have jg : G.cV (gamma u) (d • deriv gamma u) =
      d * G.cV (gamma u) (deriv gamma u) := by
    simp only [RiemannianMetric.cV, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  rw [jg] at hreal
  exact (mul_left_cancel₀ hd.ne' (hreal.trans (mul_one d).symm))
theorem oE8
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qq K) {gamma : ℝ → d6} {L : ℝ}
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      ∀ tau : ℝ → d6, Qd tau (Icc 0 1) →
        tau 0 = gamma a → tau 1 = gamma b → MapsTo tau (Icc 0 1) K →
        ENNReal.ofReal (b - a) ≤ a7Q G tau 0 1)
    {u : ℝ} (hu : u ∈ Ioo 0 L) (lU : gamma u ∈ interior K) :
    G.cV (gamma u) (deriv gamma u) = 1 := by
  obtain ⟨epsilon, hepsilon, _, d7⟩ :=
    oE7 G hK hlip hmin hu lU
  obtain ⟨ow, _⟩ := G.erI
    (γ := gamma) (a := u - epsilon) (b := u + epsilon) (c := 1) zero_le_one (by
      intro s hs t ht
      simpa only [one_mul] using d7 s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht))
  exact uGy G hepsilon ow d7
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem uF4
    {base alpha eta : ℝ → d6} {a b p A u L : ℝ}
    (hp : p ∈ Ioo a b) (hA : 0 < A) (huL : u < L)
    (hb : Qd base (Icc a b)) (ha : Ql alpha) (he : Ql eta)
    (hbi : InjOn base (Icc a b)) (hai : InjOn alpha (Icc 0 A))
    (hei : InjOn eta (Icc u L))
    (hstart : base a = alpha 0) (heu : eta u = base p) (heL : eta L = alpha A)
    (hba : ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 A, base x = alpha t → x = a ∧ t = 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V) (hd : Disjoint U V)
    (hcover : U ∪ V = (frontier U)ᶜ) (hfV : frontier V = frontier U)
    (hbase : MapsTo base (Icc a b) (frontier U))
    (kH : MapsTo alpha (Icc 0 A) (frontier U))
    (lU : MapsTo eta (Ioo u L) U) :
    ∃ U' V' : Set d6,
      IsOpen U' ∧ IsOpen V' ∧ IsPathConnected U' ∧ IsPathConnected V' ∧
      Bornology.IsBounded U' ∧ ¬ Bornology.IsBounded V' ∧ Disjoint U' V' ∧
      U' ∪ V' = (frontier U')ᶜ ∧ frontier V' = frontier U' ∧
      Qq (closure U') ∧ closure U' ⊆ closure U ∧
      (∀ x ∈ Icc a p, ∀ t ∈ Icc u L, base x = eta t → x = p ∧ t = u) ∧
      (∀ s ∈ Icc 0 A, ∀ t ∈ Icc u L, alpha s = eta t → s = A ∧ t = L) ∧
      frontier U' = base '' Icc a p ∪ (alpha '' Icc 0 A ∪ eta '' Icc u L) := by
  have hsub : Icc a p ⊆ Icc a b := Icc_subset_Icc le_rfl hp.2.le
  have kO (t : ℝ) (ht : t ∈ Ioo u L) : eta t ∉ frontier U := by
    intro hf
    exact (show eta t ∉ U by simpa only [hU.interior_eq] using hf.2) (lU ht)
  have hbc : ∀ x ∈ Icc a p, ∀ t ∈ Icc u L,
      base x = eta t → x = p ∧ t = u := by
    intro x hx t ht hxt
    by_cases htu : t = u
    · refine ⟨hbi (hsub hx) (Ioo_subset_Icc_self hp) ?_, htu⟩
      simpa only [htu, heu] using hxt
    by_cases htL : t = L
    · have h := hba x (hsub hx) A ⟨hA.le, le_rfl⟩
        (by simpa only [htL, heL] using hxt)
      exact False.elim (hA.ne' h.2)
    exact False.elim (kO t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm htu), lt_of_le_of_ne ht.2 htL⟩
      (hxt ▸ hbase (hsub hx)))
  have hac : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc u L,
      alpha s = eta t → s = A ∧ t = L := by
    intro s hs t ht hst
    by_cases htL : t = L
    · refine ⟨hai hs ⟨hA.le, le_rfl⟩ ?_, htL⟩
      simpa only [htL, heL] using hst
    by_cases htu : t = u
    · have h := hba p (Ioo_subset_Icc_self hp) s hs
        (by simpa only [htu, heu] using hst.symm)
      exact False.elim (hp.1.ne' h.1)
    exact False.elim (kO t
      ⟨lt_of_le_of_ne ht.1 (Ne.symm htu), lt_of_le_of_ne ht.2 htL⟩
      (hst ▸ kH hs))
  obtain ⟨U', V', hU', hV', dAL, dmU, dav, d67, hd', hc', daw, hK', bLD⟩ :=
    uKJ hp.1 hA huL (hb.mono hsub) ha he
      (hbi.mono hsub) hai hei hstart heu.symm heL.symm
      (fun x hx => hba x (hsub hx)) hbc hac
  have cW : frontier U' ⊆ closure U := by
    rw [bLD]
    rintro z (⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact frontier_subset_closure (hbase (hsub hx))
    · exact frontier_subset_closure (kH hs)
    · by_cases htu : t = u
      · rw [htu, heu]
        exact frontier_subset_closure (hbase (Ioo_subset_Icc_self hp))
      by_cases htL : t = L
      · rw [htL, heL]
        exact frontier_subset_closure (kH ⟨hA.le, le_rfl⟩)
      exact subset_closure (lU
        ⟨lt_of_le_of_ne ht.1 (Ne.symm htu), lt_of_le_of_ne ht.2 htL⟩)
  have ake := fKX hU hV hU' hV'
    hpV dav hbV hd hd' hcover hc' hfV.symm cW
  exact ⟨U', V', hU', hV', dAL, dmU, dav, d67, hd', hc', daw, hK',
    closure_mono ake, hbc, hac, bLD⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uOU
    {gamma : ℝ → d6} (hg : Qh ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    (hp : p ∈ Ioo (0 : ℝ) T) :
    ∃ (e : aVx d6) (W : Set d6),
      e.map (1 / 2) = gamma p ∧ InjOn e.map (Icc (0 : ℝ) 1) ∧
      e.map '' Icc (0 : ℝ) 1 ⊆ gamma '' Icc 0 T ∧
      IsOpen W ∧ gamma p ∈ W ∧
      W ∩ gamma '' Icc 0 T ⊆ e.map '' Icc (0 : ℝ) 1 := by
  let radius := min p (T - p) / 2
  have hr : 0 < radius := half_pos (lt_min hp.1 (sub_pos.mpr hp.2))
  have hrp : radius < p :=
    (half_lt_self (lt_min hp.1 (sub_pos.mpr hp.2))).trans_le (min_le_left _ _)
  have hrT : radius < T - p :=
    (half_lt_self (lt_min hp.1 (sub_pos.mpr hp.2))).trans_le (min_le_right _ _)
  let a := p - radius
  let b := p + radius
  have ha : 0 < a := sub_pos.mpr hrp
  have hb : b < T := by dsimp [b]; linarith
  have hap : a < p := sub_lt_self p hr
  have hpb : p < b := lt_add_of_pos_right p hr
  have hab : a < b := hap.trans hpb
  let parameter : ℝ → ℝ := fun t => a + t * (b - a)
  have apA (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : parameter t ∈ Icc a b := by
    constructor
    · dsimp [parameter]
      exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_pos.mpr hab).le)
    · have hmul := mul_le_mul_of_nonneg_right ht.2 (sub_pos.mpr hab).le
      dsimp [parameter]
      linarith
  have eNS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : parameter t ∈ Ioo (0 : ℝ) T :=
    ⟨ha.trans_le (apA t ht).1, (apA t ht).2.trans_lt hb⟩
  have lea (t : ℝ) : Qo parameter (b - a) t := by
    convert! ((hasDerivAt_id t).mul_const (b - a)).const_add a using 1
    simp
  have hderiv (t : ℝ) : Qo (gamma ∘ parameter)
      ((b - a) • deriv gamma (parameter t)) t :=
    ((hg.differentiable (by simp)) (parameter t)).hasDerivAt.scomp t (lea t)
  let e : aVx d6 := {
    map := gamma ∘ parameter
    smooth := (hg.comp (by dsimp [parameter]; fun_prop)).contMDiff.contMDiffOn
    regular := by
      intro t ht
      rw [mfderiv_eq_fderiv, (hderiv t).hasFDerivAt.fderiv]
      have hne : (b - a) • deriv gamma (parameter t) ≠ 0 :=
        smul_ne_zero (sub_pos.mpr hab).ne' (l7 _ (eNS t (Ioo_subset_Icc_self ht)))
      exact smul_left_injective ℝ hne }
  have heq (s : ℝ) : e.map s = gamma (parameter s) := rfl
  have kF : parameter (1 / 2) = p := by dsimp [parameter, a, b]; ring
  have himage : e.map '' Icc (0 : ℝ) 1 = gamma '' Icc a b := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨parameter t, apA t ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(t - a) / (b - a),
        ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le,
          (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)⟩, ?_⟩
      rw [heq]
      congr 1
      dsimp [parameter]
      rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne', add_sub_cancel]
  let tail := gamma '' (Icc (0 : ℝ) a ∪ Icc b T)
  have htail : IsClosed tail :=
    ((isCompact_Icc.union isCompact_Icc).image hg.continuous).isClosed
  have aSL : gamma p ∉ tail := by
    rintro ⟨t, ht, htp⟩
    have htI : t ∈ Icc (0 : ℝ) T := by
      rcases ht with ht | ht
      · exact ⟨ht.1, ht.2.trans (hab.le.trans hb.le)⟩
      · exact ⟨(ha.le.trans hab.le).trans ht.1, ht.2⟩
    have htT : t < T := by
      by_contra hn
      have ht' : t = T := le_antisymm htI.2 (le_of_not_gt hn)
      have h0p := hinj ⟨le_rfl, hp.1.trans hp.2⟩ ⟨hp.1.le, hp.2⟩
        (j6.trans (ht' ▸ htp))
      linarith [hp.1]
    have uHT := hinj ⟨htI.1, htT⟩ ⟨hp.1.le, hp.2⟩ htp
    subst t
    rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  refine ⟨e, tailᶜ, by rw [heq, kF], ?_, ?_, htail.isOpen_compl, aSL, ?_⟩
  · intro s hs t ht hst
    have h := hinj
      ⟨(eNS s hs).1.le, (eNS s hs).2⟩
      ⟨(eNS t ht).1.le, (eNS t ht).2⟩ hst
    dsimp [parameter] at h
    exact mul_right_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel h)
  · rw [himage]
    exact image_mono (fun _ ht => ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩)
  · rintro z ⟨bi6, t, ht, rfl⟩
    rw [himage]
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra hn
      exact bi6 ⟨t, Or.inl ⟨ht.1, (lt_of_not_ge hn).le⟩, rfl⟩
    · by_contra hn
      exact bi6 ⟨t, Or.inr ⟨(lt_of_not_ge hn).le, ht.2⟩, rfl⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem uGd
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hpV : IsPreconnected V) (hbV : ¬ Bornology.IsBounded V)
    (hUV : Disjoint U V) (hcover : U ∪ V = (frontier U)ᶜ)
    (cW : frontier U = frontier V)
    {alpha beta : ℝ → d6} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : Qd alpha (Icc 0 A)) (hb : Qd beta (Icc 0 B))
    (hai : InjOn alpha (Icc 0 A)) (hbi : InjOn beta (Icc 0 B))
    (hbase : beta 0 = alpha 0) (j6 : beta B = alpha A)
    (nZ : ∀ s ∈ Icc 0 A, ∀ t ∈ Icc 0 B,
      alpha s = beta t → (s = 0 ∧ t = 0) ∨ (s = A ∧ t = B))
    (cZ6 : MapsTo alpha (Icc 0 A) (closure U))
    (cZ7 : MapsTo beta (Icc 0 B) (closure U)) :
    ∃ W Y : Set d6,
      IsOpen W ∧ IsOpen Y ∧ IsPathConnected W ∧ IsPathConnected Y ∧
      Bornology.IsBounded W ∧ ¬ Bornology.IsBounded Y ∧ Disjoint W Y ∧
      W ∪ Y = (frontier W)ᶜ ∧
      frontier W = alpha '' Icc 0 A ∪ beta '' Icc 0 B ∧
      frontier Y = frontier W ∧ Qq (closure W) ∧
      W ⊆ U ∧ closure W ⊆ closure U ∧ closure W ∪ closure Y = univ := by
  obtain ⟨loop, hl, he, hi, himage⟩ := jxd
    hA hB ha hb hai hbi hbase.symm j6.symm nZ
  obtain ⟨W, Y, hW, hY, hpW, hpY, hbW, hbY, hWY, hcW, hfW, hfY, hkW⟩ :=
    lbX (by norm_num : (0 : ℝ) < 2) hl he hi
  have eNs : frontier W ⊆ closure U := by
    rw [hfW, himage]
    exact union_subset (mapsTo_iff_image_subset.mp cZ6) (mapsTo_iff_image_subset.mp cZ7)
  have aGe : W ⊆ U := fKX
    hU hV hW hY hpV hbW hbV hUV hWY hcover (by simpa only [hfW] using hcW)
      cW eNs
  have ldz : closure W ∪ closure Y = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ frontier W
    · exact Or.inl (frontier_subset_closure hp)
    · have hp' : p ∈ W ∪ Y := by
        simpa only [hcW, ← hfW, mem_compl_iff] using hp
      exact hp'.elim (fun h => Or.inl (subset_closure h))
        (fun h => Or.inr (subset_closure h))
  exact ⟨W, Y, hW, hY, hpW, hpY, hbW, hbY, hWY,
    by simpa only [hfW] using hcW,
    hfW.trans himage, hfY.trans hfW.symm, hkW, aGe, closure_mono aGe, ldz⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oDE
    {gamma : ℝ → d6} {a : ℝ} {v : d6}
    (hzero : gamma 0 = r9 1 a)
    (hderiv : Qo gamma v 0)
    (as2 : 0 < inner ℝ (r9 1 a) v) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ t ∈ Ioo (0 : ℝ) epsilon, 1 < ‖gamma t‖ ∧ ‖gamma t‖ < 2 := by
  have hnorm : ‖gamma 0‖ = 1 := by
    have h := feK 1 a
    rw [real_inner_self_eq_norm_sq] at h
    rw [hzero]
    nlinarith [norm_nonneg (r9 1 a)]
  have dz0 : Qo (fun t => ‖gamma t‖ ^ 2)
      (2 * inner ℝ (gamma 0) v) 0 := by
    convert! (hasStrictFDerivAt_norm_sq (gamma 0)).hasFDerivAt.comp_hasDerivAt
      (l := fun p : d6 => ‖p‖ ^ 2) (f := gamma) 0 hderiv using 1
    simp only [two_smul, add_apply, innerSL_apply_apply, two_mul]
  have hpos : 0 < 2 * inner ℝ (gamma 0) v := by rw [hzero]; positivity
  have hslope := dz0.tendsto_slope_zero_right
  have cQc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 < ‖gamma t‖ := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with t ht htp
    change 0 < t at htp
    simp only [zero_add, hnorm, one_pow, smul_eq_mul] at ht
    have hsq : 0 < ‖gamma t‖ ^ 2 - 1 := by
      have h := (mul_pos_iff_of_pos_left (inv_pos.mpr htp)).mp ht
      exact h
    nlinarith [norm_nonneg (gamma t)]
  have j4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖gamma t‖ < 2 := by
    exact (hderiv.continuousAt.norm.eventually (Iio_mem_nhds (by
      change ‖gamma 0‖ < 2
      rw [hnorm]
      norm_num))).filter_mono nhdsWithin_le_nhds
  obtain ⟨epsilon, hepsilon, hsub⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp (cQc.and j4)
  exact ⟨epsilon, hepsilon, fun t ht => hsub ⟨ht.1, ht.2.le⟩⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
theorem uE9
    {gamma : ℝ → d6} (hg : Qh ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hp : p ∈ Ioo (0 : ℝ) T) (l7 : deriv gamma p ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T) :
    ∃ (L : d6 ≃L[ℝ] (ℝ × ℝ)) (h : ℝ → ℝ) (X : Set ℝ) (x : ℝ),
      IsOpen X ∧ x ∈ X ∧ Qx ℝ ∞ h X ∧ L (gamma p) = (x, h x) ∧
      ∀ᶠ z in 𝓝 (x, h x),
        (L.symm z ∈ closure U ↔ h z.1 ≤ z.2) ∧
          (L.symm z ∈ frontier U ↔ z.2 = h z.1) := by
  obtain ⟨L, h, X, W, hX, hh, hW, hpW, dmR⟩ :=
    uFa hg j6 hinj hp l7
  obtain ⟨H, hsource, _, oA, _, _⟩ := lc9 L hX hh
  let x := (L (gamma p)).1
  have hxX : x ∈ X := (dmR (gamma p) hpW).1
  have cs7 : (L (gamma p)).2 = h x :=
    (dmR (gamma p) hpW).2.mp ⟨p, ⟨hp.1.le, hp.2.le⟩, rfl⟩
  have jU : L (gamma p) = (x, h x) := Prod.ext rfl cs7
  have hbase : L.symm (x, h x) = gamma p := by rw [← jU, L.symm_apply_apply]
  have hx : (x, 0) ∈ H.source := by rw [hsource]; exact ⟨hxX, mem_univ _⟩
  have bWF : H (x, 0) = gamma p := by rw [oA, add_zero, hbase]
  have cW : H (x, 0) ∈ frontier U := by
    rw [bWF, hfU]
    exact ⟨p, ⟨hp.1.le, hp.2.le⟩, rfl⟩
  have hpre : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ W :=
    (H.continuousAt hx).preimage_mem_nhds (by simpa only [bWF] using hW.mem_nhds hpW)
  have w8 : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), H z ∈ frontier U ↔ z.2 = 0 := by
    filter_upwards [hpre] with z hz
    rw [hfU, (dmR (H z) hz).2, oA, L.apply_symm_apply]
    simp only [add_eq_left]
  have kH := fK0 hU hV hdisj
    (hfU.trans hfV.symm) H hx cW w8
  have hhx : ContinuousAt h x :=
    (hh x hxX).continuousWithinAt.continuousAt (hX.mem_nhds hxX)
  have hshift : ContinuousAt (fun z : ℝ × ℝ => (z.1, z.2 - h z.1)) (x, h x) :=
    continuousAt_fst.prodMk (continuousAt_snd.sub (hhx.comp continuousAt_fst))
  have r7 : ∀ᶠ z in 𝓝 (x, h x), L.symm z ∈ frontier U ↔ z.2 = h z.1 := by
    have hw := L.symm.continuous.continuousAt.preimage_mem_nhds
      (show W ∈ 𝓝 (L.symm (x, h x)) by rw [hbase]; exact hW.mem_nhds hpW)
    filter_upwards [hw] with z hz
    rw [hfU, (dmR (L.symm z) hz).2, L.apply_symm_apply]
  rcases kH with kH | kH
  · have hs := hshift.eventually (by simpa only [sub_self] using kH)
    refine ⟨L, h, X, x, hX, hxX, hh, jU, ?_⟩
    filter_upwards [hs, r7] with z hz hzg
    rw [oA, add_sub_cancel] at hz
    exact ⟨hz.trans sub_nonneg, hzg⟩
  · have hs := hshift.eventually (by simpa only [sub_self] using kH)
    have hdown : ∀ᶠ z in 𝓝 (x, h x),
        (L.symm z ∈ closure U ↔ z.2 ≤ h z.1) ∧
          (L.symm z ∈ frontier U ↔ z.2 = h z.1) := by
      filter_upwards [hs, r7] with z hz hzg
      rw [oA, add_sub_cancel] at hz
      exact ⟨hz.trans sub_nonpos, hzg⟩
    let E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
    let K := L.trans E
    have hK (z : ℝ × ℝ) : K.symm z = L.symm (z.1, -z.2) := rfl
    have he : E (x, h x) = (x, -h x) := rfl
    have he' : E.symm (x, -h x) = (x, h x) := by
      change (x, - -h x) = (x, h x)
      rw [neg_neg]
    refine ⟨K, fun s => -h s, X, x, hX, hxX, hh.neg, ?_, ?_⟩
    · change E (L (gamma p)) = (x, -h x)
      rw [jU, he]
    · have hs' := E.symm.continuous.continuousAt.eventually
        (show ∀ᶠ z in 𝓝 (E.symm (x, -h x)),
          (L.symm z ∈ closure U ↔ z.2 ≤ h z.1) ∧
            (L.symm z ∈ frontier U ↔ z.2 = h z.1) by rw [he']; exact hdown)
      filter_upwards [hs'] with z hz
      change (L.symm (z.1, -z.2) ∈ closure U ↔ -z.2 ≤ h z.1) ∧
        (L.symm (z.1, -z.2) ∈ frontier U ↔ -z.2 = h z.1) at hz
      rw [hK]
      exact ⟨hz.1.trans (by constructor <;> intro h' <;> linarith),
        hz.2.trans (by constructor <;> intro h' <;> linarith)⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
omit [T2Space M] in
theorem uBf
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (polygon : aO2 g D N)
    {gamma : ℝ → M} {U : Set (M × M)} {H : ℝ × (M × M) → M}
    (hU : IsOpen U)
    (hH : Qm
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ U))
    (kN : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma Set.univ)
    (hpair : ∀ j : Fin N, ∀ p ∈ baj j,
      (gamma (p 0), (polygon.side j).map
        (p 0 - acv N j)) ∈ U)
    (j : Fin N) {x : aW} (hx : x ∈ baj j) :
    Qj (𝓡 2) (𝓡 n) 1
      (fun p : aW => H (p 1, gamma (p 0),
        (polygon.side j).map (p 0 - acv N j))) x := by
  change acv N j ≤ x 0 ∧
    x 0 ≤ acv N j + agY N ∧
      0 ≤ x 1 ∧ x 1 ≤ 1 at hx
  have htime : x 1 ∈ Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [hx.2.2.1, hx.2.2.2]
  have hleft : x 0 - acv N j ∈ (polygon.side j).domain := by
    apply (polygon.side j).adn
    constructor <;> linarith [hx.1, hx.2.1]
  have lbL : (gamma (x 0), (polygon.side j).map
      (x 0 - acv N j)) ∈ U := hpair j x ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩
  have hp0 : Qj (𝓡 2) 𝓘(ℝ, ℝ) 1
      (fun p : aW => p 0) x := by
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff
      (n := ∞) |>.of_le (m := 1) (by norm_num) |>.contMDiff.contMDiffAt
  have hp1 : Qj (𝓡 2) 𝓘(ℝ, ℝ) 1
      (fun p : aW => p 1) x := by
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff
      (n := ∞) |>.of_le (m := 1) (by norm_num) |>.contMDiff.contMDiffAt
  have h8M : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun p : aW => p 0) x := by
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff
      (n := ∞) |>.contMDiff.contMDiffAt
  let phi : aW → ℝ := fun p => p 0 - acv N j
  have jw : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ phi x := by
    have hc := h8M.add (contMDiffAt_const (x := x)
      (c := -(acv N j)))
    change ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun p : aW => p 0 + -(acv N j)) x
    exact hc
  have dmM : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma (x 0) :=
    kN.contMDiffAt (isOpen_univ.mem_nhds (mem_univ _))
  have d6J : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞
      (polygon.side j).map (x 0 - acv N j) :=
    (polygon.side j).smooth.contMDiffAt
      ((polygon.side j).aHN.mem_nhds hleft)
  have uBl : Qj (𝓡 2) (𝓡 n) 1
      (fun p : aW => gamma (p 0)) x := dmM.comp x hp0
  have uBm : Qj (𝓡 2) (𝓡 n) ∞
      (fun p : aW => (polygon.side j).map (phi p)) x :=
    d6J.comp x jw
  have uBn : Qj (𝓡 2) (𝓡 n) 1
      (fun p : aW => (polygon.side j).map (phi p)) x :=
    uBm.of_le (m := 1) (by norm_num)
  have anc : Qj (𝓡 2)
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) 1
      (fun p : aW => (p 1, (gamma (p 0),
        (polygon.side j).map (phi p)))) x := by
    exact hp1.prodMk (uBl.prodMk uBn)
  have hpoint : (x 1, (gamma (x 0), (polygon.side j).map
      (x 0 - acv N j))) ∈ Ioo (-1 : ℝ) 2 ×ˢ U :=
    ⟨htime, lbL⟩
  have cHA := hH.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds hpoint)
  have hcomp := (cHA.of_le (m := 1) (by norm_num)).comp x anc
  simpa only [Function.comp_def, phi] using hcomp
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
theorem uBS {N : ℕ} (j : Fin N) :
    Convex ℝ (baj j) := by
  intro x hx y hy a b ha hb hab
  change acv N j ≤ (a • x + b • y) 0 ∧
    (a • x + b • y) 0 ≤ acv N j + agY N ∧
      0 ≤ (a • x + b • y) 1 ∧ (a • x + b • y) 1 ≤ 1
  change acv N j ≤ x 0 ∧ x 0 ≤ acv N j + agY N ∧
    0 ≤ x 1 ∧ x 1 ≤ 1 at hx
  change acv N j ≤ y 0 ∧ y 0 ≤ acv N j + agY N ∧
    0 ≤ y 1 ∧ y 1 ≤ 1 at hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      acv N j = a * acv N j + b * acv N j := by
        rw [← add_mul, hab, one_mul]
      _ ≤ a * x 0 + b * y 0 := add_le_add
        (mul_le_mul_of_nonneg_left hx.1 ha)
        (mul_le_mul_of_nonneg_left hy.1 hb)
  · calc
      a * x 0 + b * y 0 ≤
          a * (acv N j + agY N) +
            b * (acv N j + agY N) :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
          (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = acv N j + agY N := by rw [← add_mul, hab, one_mul]
  · exact add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1)
  · calc
      a * x 1 + b * y 1 ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha)
          (mul_le_mul_of_nonneg_left hy.2.2.2 hb)
      _ = 1 := by rw [← add_mul, hab, one_mul]
theorem oC5 {N : ℕ} (hN : 0 < N) :
    ∀ p ∈ pJ, ∃ j : Fin N, p ∈ baj j := by
  intro p hp
  have hell : 0 < agY N := bve hN
  have cPB : (N : ℝ) * agY N = c9 :=
    bLm hN
  have hleft : 0 ≤ p 0 := hp.1
  rcases lt_or_eq_of_le hp.2.1 with hlt | p8
  · have hdiv : 0 ≤ p 0 / agY N := div_nonneg hleft hell.le
    have hj : Nat.floor (p 0 / agY N) < N :=
      (Nat.floor_lt hdiv).mpr ((div_lt_iff₀ hell).mpr (by simpa [cPB] using hlt))
    let j : Fin N := ⟨Nat.floor (p 0 / agY N), hj⟩
    refine ⟨j, ?_⟩
    change acv N j ≤ p 0 ∧
      p 0 ≤ acv N j + agY N ∧ 0 ≤ p 1 ∧ p 1 ≤ 1
    have hfloor : (Nat.floor (p 0 / agY N) : ℝ) ≤
        p 0 / agY N := Nat.floor_le hdiv
    have hnext := Nat.lt_floor_add_one (p 0 / agY N)
    refine ⟨?_, ?_, hp.2.2.1, hp.2.2.2⟩
    · exact (le_div_iff₀ hell).mp hfloor
    · dsimp [acv]
      have feP : p 0 / agY N <
          (Nat.floor (p 0 / agY N) : ℝ) + 1 := hnext
      apply (div_lt_iff₀ hell).mp at feP
      linarith
  · let j : Fin N := ⟨N - 1, by omega⟩
    refine ⟨j, ?_⟩
    change acv N j ≤ p 0 ∧
      p 0 ≤ acv N j + agY N ∧ 0 ≤ p 1 ∧ p 1 ≤ 1
    have hn : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      exact_mod_cast (by omega : N - 1 + 1 = N)
    refine ⟨?_, ?_, hp.2.2.1, hp.2.2.2⟩
    · have hle : acv N j ≤ c9 := by
        dsimp [j, acv]
        rw [← cPB]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.sub_le N 1)) hell.le
      exact hle.trans_eq p8.symm
    · dsimp [j, acv]
      calc
        p 0 = c9 := p8
        _ = ((N - 1 : ℕ) : ℝ) * agY N + agY N := by
          rw [← cPB, ← hn]
          ring
        _ ≤ ((N - 1 : ℕ) : ℝ) * agY N + agY N := le_rfl
theorem oC1 {N : ℕ} (hN : 0 < N) :
    ∀ᵐ p ∂volume.restrict pJ,
      ∃ j : Fin N, p ∈ interior (baj j) := by
  have cW : ∀ j : Fin N,
      volume (frontier (baj j)) = 0 := by
    intro j
    exact Convex.addHaar_frontier volume (uBS j)
  have uBT : volume (⋃ j : Fin N, frontier (baj j)) = 0 :=
    measure_iUnion_null cW
  let U : Set aW := ⋃ j : Fin N, interior (baj j)
  have hbad : volume (pJ \ U) = 0 := by
    apply measure_mono_null _ uBT
    intro p hp
    obtain ⟨j, hj⟩ := oC5 hN p hp.1
    have hnot : p ∉ interior (baj j) := by
      intro hi
      exact hp.2 (show p ∈ U from mem_iUnion.mpr ⟨j, hi⟩)
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    change p ∈ closure (baj j) \ interior (baj j)
    exact ⟨subset_closure hj, hnot⟩
  apply (ae_restrict_iff' cZR).2
  apply ae_iff.mpr
  have hcomp : {p : aW |
      ¬ (p ∈ pJ → ∃ j : Fin N,
        p ∈ interior (baj j))} =
      pJ \ U := by
    ext p
    simp [U]
  rw [hcomp]
  exact hbad
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {N : ℕ}
theorem oC8
    (polygon : aO2 g D N) (hN : 0 < N)
    (gamma : ℝ → M)
    (_hperiodic : Function.Periodic gamma c9)
    (_hgamma : Ja 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (aeu : ∀ j : Fin N,
      polygon.vertices j = gamma (acv N j)) :
    dmo polygon =
      ∑ j : Fin N,
        (g.edist (gamma (acv N j))
          (gamma (acv N (finRotate N j)))).toReal := by
  rw [jwL polygon hN]
  apply Finset.sum_congr rfl
  intro j hj
  let ell : ℝ := agY N
  have hell : 0 ≤ ell := (bve hN).le
  have oM : 0 ≤ (polygon.side j).speed :=
    (polygon.side j).eK1
  have hdist := (polygon.side j).gqV hell
  have be0 : g.edist (gamma (acv N j))
      (gamma (acv N (finRotate N j))) =
      ENNReal.ofReal (agY N * (polygon.side j).speed) := by
    calc
      g.edist (gamma (acv N j))
          (gamma (acv N (finRotate N j))) =
          g.edist (polygon.vertices j) (polygon.vertices (finRotate N j)) := by
            rw [aeu j, aeu (finRotate N j)]
      _ = ENNReal.ofReal (agY N * (polygon.side j).speed) := hdist
  have hnon : 0 ≤ ell * (polygon.side j).speed :=
    mul_nonneg hell oM
  symm
  rw [be0, ENNReal.toReal_ofReal hnon]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {D : aO g}
theorem oC3
    (hcompact : Qq (univ : Set M))
    (gamma : yW (M := M)) (N : ℕ) (hN : 0 < N) :
    ∃ polygon : aO2 g D N,
      csF gamma polygon ∧ Nonempty (eqS polygon) := by
  let vertices : Polygon M N :=
    ⟨fun j => qo gamma (acv N j)⟩
  let ad9 : ℝ → M := qo gamma
  have axj : Ja 𝓘(ℝ, ℝ) (𝓡 3) 1 ad9 := by
    exact Proofs.lT.bn9 gamma
  let speed : ℝ → ℝ := M04.aPt g ad9
  let radius : Fin N → ℝ := fun j =>
    (∫ x in acv N j..(acv N j + agY N), speed x) + 1
  have aao : ∀ j, 0 < radius j := by
    intro j
    dsimp [radius]
    have hnonneg : 0 ≤ ∫ x in acv N j..(acv N j + agY N),
        speed x := by
      apply intervalIntegral.integral_nonneg
      · linarith [bve hN]
      · intro x _
        exact M04.cGn g ad9 x
    linarith
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  have uBC : ∀ j, Qq (closure (g.ball (vertices j) (radius j))) := by
    intro j
    exact hcompact.of_isClosed_subset isClosed_closure (by
      intro x _
      exact mem_univ x)
  have hnext : ∀ j, vertices (finRotate N j) ∈ g.ball (vertices j) (radius j) := by
    intro j
    have hdist := g.crT axj.contMDiffOn
      (show acv N j + agY N ∈
          Icc (acv N j) (acv N j + agY N) by
        exact ⟨le_add_of_nonneg_right (bve hN).le, le_rfl⟩)
    rw [M04.cey g axj (by
      linarith [bve hN])] at hdist
    have hlt : (∫ x in acv N j..(acv N j + agY N),
        speed x) < (∫ x in acv N j..(acv N j + agY N),
        speed x) + 1 := by linarith
    have hnonneg : 0 ≤ ∫ x in acv N j..(acv N j + agY N),
        speed x := by
      apply intervalIntegral.integral_nonneg
      · linarith [bve hN]
      · intro x _
        exact M04.cGn g ad9 x
    have hball := hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by
      linarith)).mpr hlt)
    change g.edist (ad9 (acv N j))
      (ad9 (acv N (finRotate N j))) < ENNReal.ofReal (radius j)
    have ax8 : ad9 (acv N (finRotate N j)) =
        ad9 (acv N j + agY N) := by
      dsimp [ad9]
      exact fcy
        (Proofs.lT.bEE gamma) hN j
    rw [ax8]
    simpa only [radius, speed, ad9] using hball
  obtain ⟨polygon, aeu⟩ :=
    u9.tCF g D hN vertices radius
      aao uBC hnext
  refine ⟨polygon, ?_, bIv polygon⟩
  intro j
  simpa [vertices] using congrArg (fun p : Polygon M N => p.vertices j) aeu
theorem uBx
    (hcompact : Qq (univ : Set M)) :
    (∀ gamma : yW (M := M), ∀ N : ℕ, 0 < N →
      ∃ polygon : aO2 g D N,
        csF gamma polygon ∧ Nonempty (eqS polygon)) ∧
    (∀ N : ℕ, 0 < N → ∀ polygon : aO2 g D N,
      dmo polygon =
        ∑ j : Fin N, agY N * (polygon.side j).speed) := by
  constructor
  · intro gamma N hN
    exact oC3 hcompact gamma N hN
  · intro N hN polygon
    exact jwL polygon hN
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff intervalIntegral
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g}
theorem uBy {N : ℕ}
    (polygon : aO2 g D N) (hN : 0 < N) :
    (∫ x in (0 : ℝ)..c9,
      g.cV (aZx polygon x)
        (jV (n := n) (aZx polygon) x)) =
      ∑ j : Fin N, agY N * (polygon.side j).speed := by
  let ell := agY N
  let v : ℝ → ℝ := fun x => g.cV (aZx polygon x)
    (jV (n := n) (aZx polygon) x)
  have hell : 0 < ell := bve hN
  have hv : Ql v := M04.bR2 g
    ((gqY polygon hN).of_le (by simp))
  have hcell (j : Fin N) :
      (∫ x in acv N j..(acv N j + ell), v x) = ell * (polygon.side j).speed := by
    have hab : acv N j ≤ acv N j + ell := le_add_of_nonneg_right hell.le
    have heq : (∫ x in acv N j..(acv N j + ell), v x) =
        ∫ x in acv N j..(acv N j + ell),
          (polygon.side j).speed * aPH N x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      have hs : x - acv N j ∈ Icc 0 ell := by constructor <;> linarith [hx.1, hx.2]
      have h := kWy polygon hN j hs
      change v (acv N j + (x - acv N j)) =
        (polygon.side j).speed * aPH N (acv N j + (x - acv N j)) at h
      have gqZ : acv N j + (x - acv N j) = x := by ring
      simpa only [gqZ] using h
    rw [heq, intervalIntegral.integral_const_mul]
    have aDT : (∫ x in acv N j..(acv N j + ell), aPH N x) = ell := by
      have h := (hOX hN).intervalIntegral_add_eq (acv N j) 0
      simpa only [zero_add, joS hN] using h
    rw [aDT, mul_comm]
  have hsum : (∑ j : Fin N, ∫ x in acv N j..(acv N j + ell), v x) =
      ∫ x in (0 : ℝ)..c9, v x := by
    have bH9 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * ell) (n := N) (μ := MeasureTheory.volume)
      (fun _ _ => hv.intervalIntegrable _ _)
    rw [← Fin.sum_univ_eq_sum_range] at bH9
    simpa only [ell, acv, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Nat.cast_zero, zero_mul, bLm hN, c9] using bH9
  change (∫ x in (0 : ℝ)..c9, v x) = ∑ j : Fin N, ell * (polygon.side j).speed
  rw [← hsum]
  exact Finset.sum_congr rfl (fun j _ => hcell j)
theorem uBz
    {M : Type*} [Qb M] [Qe lQ M]
    [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} {D : aO g}
    {N : ℕ} (hN : 0 < N) (polygon : aO2 g D N)
    (gamma : yW (M := M))
    (heq : ∀ x : ℝ, qo gamma x = aZx polygon x) :
    ayZ g gamma = dmo polygon := by
  unfold ayZ
  rw [show qo gamma = aZx polygon from funext heq]
  rw [show acA = c9 from rfl]
  rw [uBy polygon hN, jwL polygon hN]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators intervalIntegral NNReal ENNReal
universe u
namespace PoincareMT
open Proofs.lT
theorem uB0
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M)
    (hcompact : IsCompact (univ : Set M))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (Gamma : Z → yW (M := M))
    (ahj : Continuous Gamma)
    {zeta : ℝ} (axi : 0 < zeta) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ z : Z,
      let chord := ∑ j : Fin N,
        (g.edist
          (qo (Gamma z) (acv N j))
          (qo (Gamma z) (acv N (finRotate N j)))).toReal
      0 ≤ ayZ g (Gamma z) - chord ∧
        ayZ g (Gamma z) - chord < zeta := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle lQ (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let Y := Z × Icc (0 : ℝ) c9
  let gamma : Z → ℝ → M := fun z => qo (Gamma z)
  let speed : Z → ℝ → ℝ := fun z t =>
    g.cV (gamma z t) (jV (gamma z) t)
  have hP : 0 < c9 := Real.two_pi_pos
  have kN (z : Z) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 (gamma z) :=
    bn9 (Gamma z)
  have p8 (z : Z) : Function.Periodic (gamma z) c9 :=
    bEE (Gamma z)
  have oM (z : Z) : Continuous (speed z) :=
    dxo g (Gamma z)
  have bHF (z : Z) (t : ℝ) : 0 ≤ speed z t := Real.sqrt_nonneg _
  have nQ : Continuous (fun w : Y => bsK (gamma w.1) w.2) :=
    fcw.comp
      ((ahj.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hvalue : Continuous (fun w : Y => gamma w.1 w.2) :=
    (FiberBundle.continuous_proj lQ (TangentSpace (𝓡 3))).comp nQ
  have fHB : Continuous (fun w : Y => speed w.1 w.2) :=
    (nQ.inner_bundle nQ).sqrt
  obtain ⟨S0, hS0⟩ := (isCompact_range fHB).bddAbove
  let S : ℝ := max S0 0
  let L : ℝ := S + 1
  have hS : 0 ≤ S := le_max_right _ _
  have hL : 0 < L := by dsimp only [L]; positivity
  have hSL : S ≤ L := le_add_of_nonneg_right zero_le_one
  have fHC (w : Y) : speed w.1 w.2 ≤ S :=
    (hS0 (mem_range_self w)).trans (le_max_left _ _)
  let sigma : ℝ := min 1 (zeta / (16 * c9 * L))
  have oO : 0 < sigma := lt_min zero_lt_one (div_pos axi (by positivity))
  have bCk : sigma ≤ 1 := min_le_left _ _
  let K : ℝ≥0 := ⟨1 + sigma, by positivity⟩
  have hK : 1 < K := by change 1 < 1 + sigma; linarith only [oO]
  have hK0 : 0 ≤ (K : ℝ) := K.2
  have hK2 : (K : ℝ) ≤ 2 := by change 1 + sigma ≤ 2; linarith only [bCk]
  let d : ℝ := sigma * L
  have hd : 0 < d := mul_pos oO hL
  have ajC : 7 * sigma * L * c9 < zeta := by
    have h := (le_div_iff₀ (show 0 < 16 * c9 * L by positivity)).mp
      (min_le_right (1 : ℝ) (zeta / (16 * c9 * L)))
    change sigma * (16 * c9 * L) ≤ zeta at h
    nlinarith only [h, axi]
  let q : M → (lQ ≃L[ℝ] lQ) → Z → ℝ → lQ :=
    fun p A z t => A ((chartAt lQ p) (gamma z t))
  let bqi : M → (lQ ≃L[ℝ] lQ) → Z → ℝ → lQ :=
    fun p A z t => A (mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p)
      (gamma z t) (jV (gamma z) t))
  have hder (p : M) (A : lQ ≃L[ℝ] lQ)
      (z : Z) (t : ℝ) (ht : gamma z t ∈ (chartAt lQ p).source) :
      HasDerivAt (q p A z) (bqi p A z t) t := by
    have hc := (mdifferentiable_chart (I := 𝓡 3) p).mdifferentiableAt ht
    have hg := (kN z t).mdifferentiableAt one_ne_zero
    have hdiff := mdifferentiableAt_iff_differentiableAt.mp (hc.comp t hg)
    have heq : deriv ((chartAt lQ p) ∘ gamma z) t =
        mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p) (gamma z t)
          (jV (gamma z) t) := by
      simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv, jV]
        using! mfderiv_comp_apply t hc hg (1 : ℝ)
    have hh := hdiff.hasDerivAt
    rw [heq] at hh
    simpa +instances only [q, bqi, Function.comp_def] using!
      A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh
  have hlocal (w : Y) :
      ∃ p : M, ∃ A : lQ ≃L[ℝ] lQ, ∃ V : Set Y,
        IsOpen V ∧ w ∈ V ∧
        (∀ v ∈ V, gamma v.1 v.2 ∈ (chartAt lQ p).source ∧
          speed v.1 v.2 ≤ (K : ℝ) * ‖bqi p A v.1 v.2‖) ∧
        (∀ v ∈ V, ∀ v' ∈ V,
          ENNReal.ofReal ‖q p A v.1 v.2 - q p A v'.1 v'.2‖ ≤
            (K : ℝ≥0∞) * g.edist (gamma v.1 v.2) (gamma v'.1 v'.2)) ∧
        (∀ v ∈ V, ∀ v' ∈ V, ‖bqi p A v.1 v.2 - bqi p A v'.1 v'.2‖ ≤ d) := by
    let p : M := gamma w.1 w.2
    let c := chartAt lQ p
    let x0 := c p
    have hp : p ∈ c.source := mem_chart_source lQ p
    have hx0 : x0 ∈ c.target := c.map_source hp
    have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c c.source := contMDiffOn_chart
    have hci : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm c.target := contMDiffOn_chart_symm
    have bbZ : Function.Injective (mfderiv (𝓡 3) (𝓡 3) c.symm x0) :=
      ((mdifferentiable_chart (I := 𝓡 3) p).symm.mfderiv_bijective hx0).1
    obtain ⟨A, hA, _hdet⟩ := g.dlk bbZ
    have iJ := g.eKt
      (hci.contMDiffAt (c.open_target.mem_nhds hx0)) A hA hK
    obtain ⟨U, hUopen, hxU, _hUsource, hdist⟩ :=
      g.fb5 c.symm hci hc hx0 A hK iJ
    obtain ⟨U1, kW3, kW4, kW5⟩ := _root_.mem_nhds_iff.mp iJ
    let T : Set M := c.source ∩ c ⁻¹' (U ∩ U1)
    have b9L : IsOpen T := c.isOpen_inter_preimage (hUopen.inter kW4)
    have hpT : p ∈ T := ⟨hp, hxU, kW5⟩
    have fHD : IsOpen {v : Y | gamma v.1 v.2 ∈ c.source} :=
      c.open_source.preimage hvalue
    have zW := (Proofs.M09.hP9 p).comp
      nQ.continuousOn (show MapsTo (fun v : Y => bsK (gamma v.1) v.2)
        {v : Y | gamma v.1 v.2 ∈ c.source}
        {v : TangentBundle (𝓡 3) M | v.proj ∈ c.source} from fun _ hv => hv)
    have hb : ContinuousOn (fun v : Y => bqi p A v.1 v.2)
        {v : Y | gamma v.1 v.2 ∈ c.source} :=
      A.continuous.comp_continuousOn zW.snd
    have kW6 : ContinuousAt (fun v : Y => bqi p A v.1 v.2) w :=
      hb.continuousAt (fHD.mem_nhds hp)
    have hnb : ∀ᶠ v : Y in 𝓝 w,
        ‖bqi p A v.1 v.2 - bqi p A w.1 w.2‖ < d / 2 := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp kW6 (d / 2) (half_pos hd)
    obtain ⟨V, asj, hVopen, hwV⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (hvalue.continuousAt.preimage_mem_nhds (b9L.mem_nhds hpT)) hnb)
    have hVT {v : Y} (hv : v ∈ V) : gamma v.1 v.2 ∈ T := (asj hv).1
    refine ⟨p, A, V, hVopen, hwV, ?_, ?_, ?_⟩
    · intro v hv
      have hvT := hVT hv
      refine ⟨hvT.1, ?_⟩
      have wL : mfderiv (𝓡 3) (𝓡 3) c.symm (c (gamma v.1 v.2))
          (mfderiv (𝓡 3) (𝓡 3) c (gamma v.1 v.2) (jV (gamma v.1) v.2)) =
            jV (gamma v.1) v.2 := by
        exact congrArg
          (fun L : TangentSpace (𝓡 3) (gamma v.1 v.2) →L[ℝ]
            TangentSpace (𝓡 3) (gamma v.1 v.2) => L (jV (gamma v.1) v.2))
          ((mdifferentiable_chart (I := 𝓡 3) p).symm_comp_deriv hvT.1)
      have azZ := (kW3 hvT.2.2
        (mfderiv (𝓡 3) (𝓡 3) c (gamma v.1 v.2) (jV (gamma v.1) v.2))).2
      rw [wL, c.left_inv hvT.1] at azZ
      exact azZ
    · intro v hv v' hv'
      have h := (hdist _ (hVT hv).2.1 _ (hVT hv').2.1).2
      simpa only [c.left_inv (hVT hv).1, c.left_inv (hVT hv').1,
        edist_dist, dist_eq_norm] using h
    · intro v hv v' hv'
      have h1 : ‖bqi p A v.1 v.2 - bqi p A w.1 w.2‖ < d / 2 := (asj hv).2
      have h2 : ‖bqi p A v'.1 v'.2 - bqi p A w.1 w.2‖ < d / 2 := (asj hv').2
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (bqi p A v.1 v.2) (bqi p A w.1 w.2) (bqi p A v'.1 v'.2)
      rw [norm_sub_rev (bqi p A w.1 w.2)] at htri
      linarith only [htri, h1, h2]
  choose p A V hVopen d5b hQ3 hM6 kW7 using hlocal
  obtain ⟨delta, hdelta, hcover⟩ := uBN
    (V := fun w : Y => V w) hVopen d5b
  have tO (z : Z) {s t : ℝ}
      (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ c9) (hell : t - s < delta) :
      let I := ∫ u in s..t, speed z u
      let D := (g.edist (gamma z s) (gamma z t)).toReal
      0 ≤ I - D ∧ I - D ≤ 7 * sigma * L * (t - s) := by
    let ws : Y := (z, ⟨s, hs, hst.trans ht⟩)
    obtain ⟨w, hw⟩ := hcover ws
    have hcell (u : ℝ) (hu : u ∈ Icc s t) :
        (z, (⟨u, hs.trans hu.1, hu.2.trans ht⟩ : Icc (0 : ℝ) c9)) ∈ V w := by
      have hdiff : |u - s| < delta := by
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
        exact (sub_le_sub_right hu.2 s).trans_lt hell
      apply hw
      change |u - s| < delta
      exact hdiff
    let Q : ℝ → lQ := q (p w) (A w) z
    let B : ℝ → lQ := bqi (p w) (A w) z
    have hQ (u : ℝ) (hu : u ∈ Icc s t) : HasDerivAt Q (B u) u :=
      hder (p w) (A w) z u (hQ3 w _ (hcell u hu)).1
    have hB (u : ℝ) (hu : u ∈ Icc s t) : ‖B u - B s‖ ≤ d := by
      simpa +instances only [B] using!
        kW7 w _ (hcell u hu) _ (hcell s ⟨le_rfl, hst⟩)
    have awd : ‖Q t - Q s - (t - s) • B s‖ ≤ d * (t - s) := by
      have aJx := norm_image_sub_le_of_norm_deriv_le_segment'
        (a := s) (b := t) (f := fun u => Q u - (u - s) • B s)
        (f' := fun u => B u - B s) (C := d)
        (fun u hu => by
          have hh := (hQ u hu).sub (((hasDerivAt_id u).sub_const s).smul_const (B s))
          simpa +instances only [one_smul, Pi.sub_apply, id_eq] using! hh.hasDerivWithinAt)
        (fun u hu => hB u (Ico_subset_Icc_self hu)) t ⟨hst, le_rfl⟩
      have heq : (Q t - (t - s) • B s) - (Q s - (s - s) • B s) =
          Q t - Q s - (t - s) • B s := by simp only [sub_self, zero_smul, sub_zero]; abel
      rwa [heq] at aJx
    let I : ℝ := ∫ u in s..t, speed z u
    let D : ℝ := (g.edist (gamma z s) (gamma z t)).toReal
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hst (fun u _ => bHF z u)
    have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
    have abf : g.edist (gamma z s) (gamma z t) ≤ ENNReal.ofReal I := by
      have h := g.crT (kN z).contMDiffOn
        (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
      rw [M04.cey g (kN z) hst] at h
      exact h
    have hfinite : g.edist (gamma z s) (gamma z t) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top abf
    have hDI : D ≤ I := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top abf
      simpa only [ENNReal.toReal_ofReal hI0] using h
    have hIS : I ≤ S * (t - s) := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hst
        ((oM z).intervalIntegrable s t) (continuous_const.intervalIntegrable s t)
        (fun u hu => fHC (z, ⟨u, hs.trans hu.1, hu.2.trans ht⟩))
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
    have jU : ‖Q t - Q s‖ ≤ (K : ℝ) * D := by
      have h := hM6 w _ (hcell t ⟨hst, le_rfl⟩) _ (hcell s ⟨le_rfl, hst⟩)
      have a49 : g.edist (gamma z t) (gamma z s) = g.edist (gamma z s) (gamma z t) :=
        Manifold.riemannianEDist_comm
      rw [a49] at h
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfinite) h
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.coe_toReal] using hr
    have hB0 : (t - s) * ‖B s‖ ≤ (K : ℝ) * D + d * (t - s) := by
      have htri := norm_add_le (Q t - Q s) ((t - s) • B s - (Q t - Q s))
      have heq : (Q t - Q s) + ((t - s) • B s - (Q t - Q s)) =
          (t - s) • B s := by abel
      rw [heq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hst)] at htri
      have zL : ‖(t - s) • B s - (Q t - Q s)‖ ≤ d * (t - s) := by
        calc
          _ = ‖Q t - Q s - (t - s) • B s‖ := norm_sub_rev _ _
          _ ≤ _ := awd
      exact htri.trans (add_le_add jU zL)
    have hvK (u : ℝ) (hu : u ∈ Icc s t) : speed z u ≤ (K : ℝ) * (‖B s‖ + d) := by
      have hn := norm_add_le (B u - B s) (B s)
      rw [sub_add_cancel] at hn
      have hb : ‖B u‖ ≤ ‖B s‖ + d := by linarith only [hn, hB u hu]
      exact (hQ3 w _ (hcell u hu)).2.trans (mul_le_mul_of_nonneg_left hb hK0)
    have hIK : I ≤ (K : ℝ) * (‖B s‖ + d) * (t - s) := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hst
        ((oM z).intervalIntegrable s t) (continuous_const.intervalIntegrable s t) hvK
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
    have cGi : I - D ≤ ((K : ℝ) ^ 2 - 1) * D + 2 * (K : ℝ) * d * (t - s) := by
      have h := mul_le_mul_of_nonneg_left hB0 hK0
      nlinarith only [hIK, h]
    have cr4 : (K : ℝ) ^ 2 - 1 ≤ 3 * sigma := by
      have hsq := mul_le_mul_of_nonneg_left bCk oO.le
      change (1 + sigma) ^ 2 - 1 ≤ 3 * sigma
      nlinarith only [hsq]
    have fO : ((K : ℝ) ^ 2 - 1) * D ≤ 3 * sigma * S * (t - s) := by
      calc
        _ ≤ (3 * sigma) * D := mul_le_mul_of_nonneg_right cr4 hD0
        _ ≤ (3 * sigma) * (S * (t - s)) :=
          mul_le_mul_of_nonneg_left (hDI.trans hIS) (by positivity)
        _ = _ := by ring
    have kJ : 2 * (K : ℝ) * d * (t - s) ≤ 4 * sigma * L * (t - s) := by
      have h := mul_le_mul_of_nonneg_right hK2 (mul_nonneg hd.le (sub_nonneg.mpr hst))
      dsimp only [d] at h ⊢
      nlinarith only [h]
    refine ⟨sub_nonneg.mpr hDI, cGi.trans ?_⟩
    have kW8 := mul_le_mul_of_nonneg_left hSL
      (show 0 ≤ 3 * sigma * (t - s) by positivity)
    nlinarith only [fO, kJ, kW8]
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max 1 (c9 / delta))
  have hQ5 : 0 < N0 := by
    have h : (0 : ℝ) < N0 := zero_lt_one.trans ((le_max_left _ _).trans_lt hN0)
    exact_mod_cast h
  refine ⟨N0, hQ5, ?_⟩
  intro N hN z
  have aF8 : 0 < N := hQ5.trans_le hN
  have hell : 0 < agY N := bve aF8
  have aIG : agY N < delta := by
    change c9 / (N : ℝ) < delta
    have h0 := (div_lt_iff₀ hdelta).mp ((le_max_right _ _).trans_lt hN0)
    have hcast : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    apply (div_lt_iff₀ (show (0 : ℝ) < N by exact_mod_cast aF8)).mpr
    exact h0.trans_le (by nlinarith only [mul_le_mul_of_nonneg_right hcast hdelta.le])
  have hcell (j : Fin N) :
      0 ≤ (∫ u in acv N j..acv N j + agY N, speed z u) -
        (g.edist (gamma z (acv N j))
          (gamma z (acv N (finRotate N j)))).toReal ∧
      (∫ u in acv N j..acv N j + agY N, speed z u) -
        (g.edist (gamma z (acv N j))
          (gamma z (acv N (finRotate N j)))).toReal ≤
        7 * sigma * L * agY N := by
    have hs : 0 ≤ acv N j := mul_nonneg (Nat.cast_nonneg _) hell.le
    have horder : acv N j ≤ acv N j + agY N :=
      le_add_of_nonneg_right hell.le
    have hright : acv N j + agY N ≤ c9 := by
      have hcast : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      calc
        _ = ((j.val : ℝ) + 1) * agY N := by dsimp only [acv]; ring
        _ ≤ (N : ℝ) * agY N := mul_le_mul_of_nonneg_right hcast hell.le
        _ = c9 := bLm aF8
    have hh := tO z hs horder hright (by simpa only [add_sub_cancel_left] using aIG)
    rw [fcy (p8 z) aF8 j]
    simpa only [add_sub_cancel_left] using hh
  have hsum : (∑ j : Fin N,
      ∫ u in acv N j..acv N j + agY N, speed z u) =
        ayZ g (Gamma z) := by
    have bH9 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * agY N) (n := N) (μ := volume)
      (fun _ _ => (oM z).intervalIntegrable _ _)
    rw [← Fin.sum_univ_eq_sum_range] at bH9
    simpa only [acv, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Nat.cast_zero, zero_mul, bLm aF8, c9,
      ayZ, acA, speed, gamma] using bH9
  have kW9 : (∑ _j : Fin N, agY N) = c9 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      c9]
      using bLm aF8
  have hnon := Finset.sum_nonneg (fun j (_hj : j ∈ (Finset.univ : Finset (Fin N))) =>
    (hcell j).1)
  have hle := Finset.sum_le_sum (fun j (_hj : j ∈ (Finset.univ : Finset (Fin N))) =>
    (hcell j).2)
  rw [Finset.sum_sub_distrib, hsum] at hnon hle
  rw [← Finset.mul_sum, kW9] at hle
  exact ⟨hnon, hle.trans_lt ajC⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g}
theorem oDi {ell : ℝ} (hell : 0 < ell)
    {p q : M} (side : cfk g D ell p q) :
    g.og (fun t => side.map (ell * t)) (Icc (0 : ℝ) 1) := by
  intro t ht
  apply (uAS side).comp_mul ell t
  change ell * t ∈ Icc (0 : ℝ) ell
  exact ⟨mul_nonneg hell.le ht.1, by nlinarith [ht.2]⟩
theorem oDj {ell : ℝ} (hell : 0 < ell)
    {p q : M} (side : cfk g D ell p q) :
    g.cV (side.map (ell * 0))
      (jV (fun t => side.map (ell * t)) 0) = (g.edist p q).toReal := by
  have hd : Qg 𝓘(ℝ, ℝ) (𝓡 n) side.map (ell * 0) := by
    rw [mul_zero]
    exact (side.smooth.contMDiffAt
      (side.aHN.mem_nhds (side.adn ⟨le_rfl, hell.le⟩))).mdifferentiableAt
        (by simp)
  have u7 : Qo (fun t : ℝ => ell * t) ell 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ell
  rw [u9.b47 hd u7, g.ckU, abs_of_pos hell,
    mul_zero, side.epr 0 ⟨le_rfl, hell.le⟩, side.gqV hell.le,
    ENNReal.toReal_ofReal (mul_nonneg hell.le side.eK1)]
theorem uB2
    [T2Space M]
    (g : RiemannianMetric n M) (hcompact : Qq (univ : Set M)) :
    ∃ r : ℝ, 0 < r ∧ ∀ {ell : ℝ}, 0 < ell → ∀ {D : aO g}
      {p q : M}, g.edist p q < ENNReal.ofReal r →
      ∀ side other : cfk g D ell p q,
        EqOn other.map side.map (Icc (0 : ℝ) ell) := by
  classical
  choose O bvf gvf uCe using uBo g
  let U : Set (M × M) := ⋃ p0 : M, O p0 ×ˢ O p0
  have hUopen : IsOpen U := isOpen_iUnion fun p0 => (bvf p0).prod (bvf p0)
  have kWI (p : M) : (p, p) ∈ U := mem_iUnion.mpr ⟨p, gvf p, gvf p⟩
  obtain ⟨r, hr, hrU⟩ :=
    Proofs.lT.g8k g hcompact hUopen kWI
  refine ⟨r, hr, ?_⟩
  intro ell hell D p q hpq side other
  obtain ⟨p0, hp, hq⟩ := mem_iUnion.mp (hrU p q hpq)
  have heq := uCe p0 p hp q hq
    (fun t => other.map (ell * t)) (fun t => side.map (ell * t))
    (oDi hell other)
    (oDi hell side)
    (by simpa only [mul_zero] using other.start)
    (by simpa only [mul_zero] using side.start)
    (by simpa only [mul_one] using other.finish)
    (by simpa only [mul_one] using side.finish)
    (oDj hell other)
    (oDj hell side)
  intro s hs
  have hunit : s / ell ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hell.le, (div_le_one hell).mpr hs.2⟩
  have jg : ell * (s / ell) = s := by field_simp [hell.ne']
  simpa only [jg] using heq hunit
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem uBt
    (g : RiemannianMetric n M) {f F : aW → M} {S : Set aW}
    {x : aW}
    (hF : Qj (𝓡 2) (𝓡 n) 1 F x)
    (hEq : EqOn f F S) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ S, ∀ z ∈ U ∩ S,
      g.edist (f y) (f z) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal ‖y - z‖ := by
  obtain ⟨K, U, hU, hK⟩ :=
    h6G g hF
  refine ⟨K, U, hU, ?_⟩
  intro y hy z hz
  rw [hEq hy.2, hEq hz.2]
  exact hK y hy.1 z hz.1
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem oB7
    (P : oY.ac5 F circumference) (q : P.circle.Point)
    {gamma : ℝ → M} (kN : Ja 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) :
    ∀ x, jV (n := n + 1) (anB P q ∘ gamma) x ≠ 0 := by
  intro x hx
  have hsplit := juE P q
    (kN.mdifferentiableAt (by norm_num) (x := x))
  rw [hx, map_zero] at hsplit
  exact ajq x (congrArg Prod.fst hsplit).symm
theorem uyo
    (P : oY.ac5 F circumference) (q : P.circle.Point) (time : ℝ)
    {gamma : ℝ → M} (kN : Ja 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) (x : ℝ) :
    ah2 P.flow (fun y _ => anB P q (gamma y)) time x =
      ah2 F (fun y _ => gamma y) time x := by
  unfold ah2 abB
  rw [k7H P q (fun y _ => gamma y) time kN ajq x]
  exact congrArg Real.sqrt (k7J P time q _ _ _)
theorem oB8
    (P : oY.ac5 F circumference) (q : P.circle.Point) (time : ℝ)
    {gamma : ℝ → M} (kN : Ja 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (alpha beta : ℝ) :
    akH P.flow (fun y _ => anB P q (gamma y))
        time alpha beta = akH F (fun y _ => gamma y) time alpha beta := by
  unfold akH
  apply intervalIntegral.integral_congr
  intro x _hx
  exact juH P q (fun y _ => gamma y) time x
    (kN.mdifferentiableAt (by norm_num))
theorem la8
    (P : oY.ac5 F circumference) (q : P.circle.Point) (time : ℝ)
    {gamma : ℝ → M} (kN : Ja 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma) :
    aik P.flow (fun y _ => anB P q (gamma y)) time =
      aik F (fun y _ => gamma y) time :=
  oB8 P q time kN 0 c9
theorem uyj
    (P : oY.ac5 F circumference) (q : P.circle.Point) (time : ℝ)
    {gamma : ℝ → M} (kN : Ja 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) (alpha beta : ℝ) :
    aNF P.flow (fun y _ => anB P q (gamma y))
        time alpha beta =
      aNF F (fun y _ => gamma y) time alpha beta := by
  unfold aNF
  apply intervalIntegral.integral_congr
  intro x _hx
  dsimp only
  rw [uyo P q time kN ajq x,
    juH P q (fun y _ => gamma y) time x
      (kN.mdifferentiableAt (by norm_num))]
end PoincareMT.M64.aES
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle intervalIntegral
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
omit [Qf (𝓡 n) ∞ M] in
theorem oCe {j : d6 → M} {radius x : ℝ}
    (hj : Qg (𝓡 2) (𝓡 n) j (r9 radius x)) :
    jV (j ∘ r9 radius) x =
      mfderiv (𝓡 2) (𝓡 n) j (r9 radius x)
        (jV (r9 radius) x) := by
  have hc := ((bqB radius).contMDiff.mdifferentiableAt
    (by simp) (x := x))
  exact congrArg (fun L => L (1 : ℝ)) (mfderiv_comp x hj hc)
theorem uyx (N : ajz) (g : RiemannianMetric n M)
    {j : d6 → M} {radius x : ℝ}
    (hj : Qg (𝓡 2) (𝓡 n) j (r9 radius x))
    (d7 : ∀ u v, N.metric.inner (r9 radius x) u v =
      g.inner (j (r9 radius x))
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) u)
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) v)) :
    aot N.metric radius x =
      g.cV (j (r9 radius x))
        (jV (j ∘ r9 radius) x) := by
  rw [oCe hj]
  exact congrArg Real.sqrt (d7 _ _)
variable {a b : ℝ}
theorem jwr (F : bY n M (Icc a b)) (time : ℝ)
    (N : ajz) {j : d6 → M} {radius x : ℝ}
    (hj : Qg (𝓡 2) (𝓡 n) j (r9 radius x))
    (d7 : ∀ u v, N.metric.inner (r9 radius x) u v =
      (F.metric time).inner (j (r9 radius x))
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) u)
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) v)) :
    aot N.metric radius x =
      oc F (fun y _ => j (r9 radius y)) time x :=
  uyx N (F.metric time) hj d7
theorem oBT (F : bY n M (Icc a b)) (time : ℝ)
    (N : ajz) {j : d6 → M} {radius : ℝ}
    (hj : ∀ x, Qg (𝓡 2) (𝓡 n) j (r9 radius x))
    (d7 : ∀ x u v, N.metric.inner (r9 radius x) u v =
      (F.metric time).inner (j (r9 radius x))
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) u)
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) v))
    (alpha beta : ℝ) :
    aki N.metric radius alpha beta =
      ∫ x in alpha..beta,
        oc F (fun y _ => j (r9 radius y)) time x := by
  apply intervalIntegral.integral_congr
  intro x _hx
  exact jwr F time N (hj x) (d7 x)
theorem uxZ (F : bY n M (Icc a b)) (time : ℝ)
    (N : ajz) {j : d6 → M} {radius : ℝ}
    (hj : ∀ x, Qg (𝓡 2) (𝓡 n) j (r9 radius x))
    (d7 : ∀ x u v, N.metric.inner (r9 radius x) u v =
      (F.metric time).inner (j (r9 radius x))
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) u)
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) v)) :
    aki N.metric radius 0 c9 =
      aik F (fun y _ => j (r9 radius y)) time :=
  oBT F time N hj d7 0 c9
private theorem ckU (g : RiemannianMetric n M) (p : M)
    (r : ℝ) (v : Qc (𝓡 n) p) :
    g.cV p (r • v) = |r| * g.cV p v := by
  simp only [RiemannianMetric.cV, map_smul, smul_apply, smul_eq_mul]
  rw [show r * (r * g.inner p v v) = r ^ 2 * g.inner p v v by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
theorem oCf (F : bY n M (Icc a b))
    (c : ℝ → ℝ → M) (time x : ℝ) (hs : 0 < oc F c time x) :
    ah2 F c time x * oc F c time x =
      (F.metric time).cV (c x time)
        (adf (F.connection time) (fun y => c y time)
          (afv F c time) x) := by
  change (F.metric time).cV (c x time)
      ((oc F c time x)⁻¹ •
        adf (F.connection time) (fun y => c y time)
          (afv F c time) x) * oc F c time x = _
  rw [ckU, abs_of_pos (inv_pos.mpr hs)]
  field_simp
theorem oCg (F : bY n M (Icc a b)) (time : ℝ)
    (N : ajz) {j : d6 → M} {radius : ℝ}
    (hj : ∀ x, Qg (𝓡 2) (𝓡 n) j (r9 radius x))
    (d7 : ∀ x u v, N.metric.inner (r9 radius x) u v =
      (F.metric time).inner (j (r9 radius x))
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) u)
        (mfderiv (𝓡 2) (𝓡 n) j (r9 radius x) v)) :
    afv F (fun y _ => j (r9 radius y)) time =
      fun x => mfderiv (𝓡 2) (𝓡 n) j (r9 radius x)
        (bFq N.metric radius x) := by
  funext x
  have hs := jwr F time N (hj x) (d7 x)
  change _⁻¹ • jV (j ∘ r9 radius) x = _
  rw [← hs, oCe (hj x), bFq, map_smul]
theorem uyy
    (F : bY n M (Icc a b)) (time : ℝ) (N : ajz)
    {j : d6 → M} {radius : ℝ} (aao : radius ≠ 0)
    (hj : ∀ x, ∀ᶠ q in 𝓝 (r9 radius x),
      Qj (𝓡 2) (𝓡 n) ∞ j q)
    (d7 : ∀ x, ∀ᶠ q in 𝓝 (r9 radius x), ∀ u v,
      N.metric.inner q u v = (F.metric time).inner (j q)
        (mfderiv (𝓡 2) (𝓡 n) j q u) (mfderiv (𝓡 2) (𝓡 n) j q v)) (x : ℝ) :
    aD1 N.metric N.connection radius x *
        aot N.metric radius x ≤
      ah2 F (fun y _ => j (r9 radius y)) time x *
        oc F (fun y _ => j (r9 radius y)) time x := by
  have hj' := fun y => (hj y).self_of_nhds.mdifferentiableAt (by simp)
  have aMg := fun y => (d7 y).self_of_nhds
  have hs := jwr F time N (hj' x) (aMg x)
  have hpos : 0 < oc F (fun y _ => j (r9 radius y)) time x := by
    rw [← hs]
    exact b5B N aao x
  have hunit := oCg F time N hj' aMg
  rw [gu5 N aao,
    oCf F _ time x hpos, hunit]
  exact uxI (F.connection time) N.connection
    (hj x) ((bqB radius).contDiffAt.of_le (by norm_cast))
    ((fKL N aao).contDiffAt.of_le (by norm_cast))
    (d7 x)
theorem uyz
    (F : bY n M (Icc a b)) (time : ℝ) (N : ajz)
    {j : d6 → M} {radius : ℝ} (aao : radius ≠ 0)
    (hj : ∀ x, ∀ᶠ q in 𝓝 (r9 radius x),
      Qj (𝓡 2) (𝓡 n) ∞ j q)
    (d7 : ∀ x, ∀ᶠ q in 𝓝 (r9 radius x), ∀ u v,
      N.metric.inner q u v = (F.metric time).inner (j q)
        (mfderiv (𝓡 2) (𝓡 n) j q u) (mfderiv (𝓡 2) (𝓡 n) j q v)) :
    Ql (fun x =>
      ah2 F (fun y _ => j (r9 radius y)) time x *
        oc F (fun y _ => j (r9 radius y)) time x) := by
  have hj' := fun y => (hj y).self_of_nhds.mdifferentiableAt (by simp)
  have aMg := fun y => (d7 y).self_of_nhds
  have hunit := oCg F time N hj' aMg
  have hcont := uw8 (F.connection time) hj
    (bqB radius)
    (fKL N aao)
  apply hcont.congr
  intro x
  have hs := jwr F time N (hj' x) (aMg x)
  have hpos : 0 < oc F (fun y _ => j (r9 radius y)) time x := by
    rw [← hs]
    exact b5B N aao x
  rw [oCf F _ time x hpos, hunit]
  rfl
theorem ux0
    (F : bY n M (Icc a b)) (time : ℝ) (N : ajz)
    {j : d6 → M} {radius : ℝ} (aao : radius ≠ 0)
    (hj : ∀ x, ∀ᶠ q in 𝓝 (r9 radius x),
      Qj (𝓡 2) (𝓡 n) ∞ j q)
    (d7 : ∀ x, ∀ᶠ q in 𝓝 (r9 radius x), ∀ u v,
      N.metric.inner q u v = (F.metric time).inner (j q)
        (mfderiv (𝓡 2) (𝓡 n) j q u) (mfderiv (𝓡 2) (𝓡 n) j q v))
    {alpha beta : ℝ} (hab : alpha ≤ beta) :
    aMs N.metric N.connection radius alpha beta ≤
      ∫ x in alpha..beta,
        ah2 F (fun y _ => j (r9 radius y)) time x *
          oc F (fun y _ => j (r9 radius y)) time x := by
  exact intervalIntegral.integral_mono_on hab
    ((dQa N aao).intervalIntegrable alpha beta)
    ((uyz F time N aao hj d7).intervalIntegrable
      alpha beta)
    (fun x _hx => uyy F time N aao hj d7 x)
end PoincareMT
end
end
section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff SchwartzMap ComplexConjugate
namespace Complex
theorem t6A (f : ℂ → ℂ) (hf : Qh ℝ ∞ f)
    (hlim : Tendsto (fderiv ℝ f) (cocompact ℂ) (𝓝 (ContinuousLinearMap.id ℝ ℂ))) :
    IsProperMap f := by
  have iJ : ∀ᶠ z in cocompact ℂ,
      ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ < (1 / 2 : ℝ) := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num)
  obtain ⟨r, hr⟩ := closedBall_compl_subset_of_mem_cocompact iJ (0 : ℂ)
  let R := max (r + 1) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrR : r < R := by dsimp [R]; linarith [le_max_left (r + 1) 1]
  have hbound (z : ℂ) (hz : R ≤ ‖z‖) :
      ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ (1 / 2 : ℝ) := by
    exact (hr (by
      simpa only [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le]
        using hrR.trans_le hz)).le
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hf.continuous.sub continuous_id).continuousOn
  have yJ (z : ℂ) (hz : R < ‖z‖) : ‖f z - z‖ ≤ (1 / 2 : ℝ) * ‖z‖ + C := by
    have hz0 : 0 < ‖z‖ := hR.trans hz
    let a := R / ‖z‖
    have ha0 : 0 ≤ a := div_nonneg hR.le hz0.le
    have ha1 : a ≤ 1 := (div_le_one hz0).mpr hz.le
    have gtC : a * ‖z‖ = R := div_mul_cancel₀ R hz0.ne'
    let p : ℝ → ℂ := fun t => f (t • z) - t • z
    let p' : ℝ → ℂ := fun t => (fderiv ℝ f (t • z) - ContinuousLinearMap.id ℝ ℂ) z
    have hpd (t : ℝ) : Qo p (p' t) t := by
      have w8 : Qo (fun s : ℝ => s • z) z t := by
        simpa only [one_smul, id_eq] using! (hasDerivAt_id t).smul_const z
      have hcomp := (hf.differentiable (by simp) (t • z)).hasFDerivAt.comp_hasDerivAt t w8
      convert! hcomp.sub w8 using 1
    have hpb (t : ℝ) (ht : t ∈ Ico a 1) : ‖p' t‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
      have ht0 : 0 ≤ t := ha0.trans ht.1
      have eqJ : R ≤ ‖t • z‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0]
        rw [← gtC]
        exact mul_le_mul_of_nonneg_right ht.1 hz0.le
      exact ((fderiv ℝ f (t • z) - ContinuousLinearMap.id ℝ ℂ).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hbound _ eqJ) hz0.le)
    have acW := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (hpd t).hasDerivWithinAt) hpb 1 ⟨ha1, le_rfl⟩
    have k5G : ‖p 1 - p a‖ ≤ (1 / 2 : ℝ) * ‖z‖ :=
      acW.trans (mul_le_of_le_one_right (by positivity) (by linarith))
    have cQ : ‖p a‖ ≤ C := hC (a • z) (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ha0, gtC])
    calc
      _ = ‖p 1‖ := by simp only [p, one_smul]
      _ ≤ ‖p 1 - p a‖ + ‖p a‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := _root_.add_le_add k5G cQ
  apply isProperMap_iff_tendsto_cocompact.mpr
  refine ⟨hf.continuous, tendsto_cocompact_cocompact_of_norm (fun B => ?_)⟩
  refine ⟨max R (2 * (B + C)), fun z hz => ?_⟩
  have hzR : R < ‖z‖ := (le_max_left _ _).trans_lt hz
  have hzB : 2 * (B + C) < ‖z‖ := (le_max_right _ _).trans_lt hz
  have htri : ‖z‖ ≤ ‖f z‖ + ‖f z - z‖ := by
    calc
      _ = ‖f z - (f z - z)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  linarith [yJ z hzR]
theorem t6B (μ : 𝓢(ℂ, ℂ))
    (hμ : Qi (μ : ℂ → ℂ)) {k : ℝ} (hk : k < 1)
    (hbound : ∀ z, ‖μ z‖ ≤ k) :
    ∃ f : ℂ → ℂ, Qh ℝ ∞ f ∧ IsProperMap f ∧
      Tendsto (fderiv ℝ f) (cocompact ℂ) (𝓝 (ContinuousLinearMap.id ℝ ℂ)) ∧
      (∀ z, Function.Bijective (fderiv ℝ f z)) ∧ ∀ z,
        fderiv ℝ f z 1 + I * fderiv ℝ f z I =
          μ z * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) := by
  obtain ⟨f, w, hf, _, jtP, _, oA, hbij⟩ :=
    t6C μ hμ hk hbound
  have hD : fderiv ℝ f = fun z => w z • ContinuousLinearMap.id ℝ ℂ +
      (μ z * w z) • (conjCLE : ℂ →L[ℝ] ℂ) := by
    funext z
    ext v
    rw [oA]
    change _ = w z * v + (μ z * w z) * conj v
    ring
  have hlim : Tendsto (fderiv ℝ f) (cocompact ℂ)
      (𝓝 (ContinuousLinearMap.id ℝ ℂ)) := by
    rw [hD]
    have jtQ : Tendsto (μ : ℂ → ℂ) (cocompact ℂ) (𝓝 0) := hμ.is_zero_at_infty
    have abE := (jtP.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
      ((jtQ.mul jtP).smul_const (conjCLE : ℂ →L[ℝ] ℂ))
    convert! abE using 1
    congr 1
    ext v
    simp
  refine ⟨f, hf, t6A f hf hlim, hlim, hbij, fun z => ?_⟩
  simp only [oA, map_one, conj_I]
  ring_nf
  simp only [I_sq]
  ring
end Complex
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
theorem onq (C : ℝ × (M × M) → M)
    (gamma eta : yW (M := M)) (p v : aW)
    (hC : Qj (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
      (Real.smoothTransition (p 1), qo eta (p 0),
        qo gamma (p 0))) :
    mfderiv (𝓡 2) (𝓡 3) (cZJ C gamma eta) p v =
      mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        (Real.smoothTransition (p 1), qo eta (p 0),
          qo gamma (p 0))
        (deriv Real.smoothTransition (p 1) * v 1,
          v 0 • jV (qo eta) (p 0),
          v 0 • jV (qo gamma) (p 0)) := by
  have jU (i : Fin 2) : Qg (𝓡 2) 𝓘(ℝ, ℝ)
      (fun q : aW => q i) p :=
    (show DifferentiableAt ℝ (fun q : aW => q i) p from
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt).mdifferentiableAt
  have h5c (i : Fin 2) : mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
      (fun q : aW => q i) p v = v i := by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun d : aW →L[ℝ] ℝ => d v)
      (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv
  have hsmooth : Qh ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hs : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      Real.smoothTransition (p 1) :=
    (hsmooth.differentiable one_ne_zero (p 1)).mdifferentiableAt
  have hsd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.smoothTransition (p 1) (v 1) =
      deriv Real.smoothTransition (p 1) * v 1 := by
    calc
      _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.smoothTransition (p 1) ((v 1) • (1 : ℝ)) :=
        by rw [smul_eq_mul, mul_one]
      _ = (v 1) • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.smoothTransition (p 1) 1 := map_smul _ _ _
      _ = _ := by
        rw [mfderiv_eq_fderiv]
        change v 1 * (fderiv ℝ Real.smoothTransition (p 1)) 1 = _
        rw [fderiv_apply_one_eq_deriv, mul_comm]
  have hg := (bn9 gamma).mdifferentiableAt one_ne_zero (x := p 0)
  have he := (bn9 eta).mdifferentiableAt one_ne_zero (x := p 0)
  have htime := hs.comp p (jU 1)
  have kN := hg.comp p (jU 0)
  have jh := he.comp p (jU 0)
  have hchain := mfderiv_comp_apply (f := fun q : aW =>
      (Real.smoothTransition (q 1), qo eta (q 0), qo gamma (q 0)))
    (g := C) p (hC.mdifferentiableAt one_ne_zero)
    (htime.prodMk (jh.prodMk kN)) v
  erw [mfderiv_prodMk htime (jh.prodMk kN), mfderiv_prodMk jh kN] at hchain
  have hangle (loop : yW (M := M)) :
      mfderiv (𝓡 2) (𝓡 3) (fun q : aW => qo loop (q 0)) p v =
        v 0 • jV (qo loop) (p 0) := by
    erw [mfderiv_comp_apply p
      ((bn9 loop).mdifferentiableAt one_ne_zero) (jU 0), h5c]
    calc
      _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (qo loop) (p 0) ((v 0) • (1 : ℝ)) :=
        by rw [smul_eq_mul, mul_one]
      _ = _ := map_smul _ _ _
  have tVM : mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
      (fun q : aW => Real.smoothTransition (q 1)) p v =
        deriv Real.smoothTransition (p 1) * v 1 := by
    erw [mfderiv_comp_apply p hs (jU 1), h5c, hsd]
  change mfderiv (𝓡 2) (𝓡 3) (cZJ C gamma eta) p v =
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (Real.smoothTransition (p 1), qo eta (p 0), qo gamma (p 0))
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : aW => Real.smoothTransition (q 1)) p v,
        mfderiv (𝓡 2) (𝓡 3) (fun q : aW => qo eta (q 0)) p v,
        mfderiv (𝓡 2) (𝓡 3) (fun q : aW => qo gamma (q 0)) p v) at hchain
  erw [tVM, hangle, hangle] at hchain
  exact hchain
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qe lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} (F : bY 3 M (Icc a b))
theorem t9Q (compact : Qq (univ : Set M))
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ G : ℝ, 0 < G ∧ ∀ f : ℝ → ℝ,
      (∀ t ∈ Icc a b, |f t| ≤ A) →
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ L * |t - s|) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        |bFm F f t - bFm F f s| ≤ G * |t - s| := by
  obtain ⟨U, hU, D, hD, aiL, hdiff, hint⟩ := osA F compact
  let G := U * L + D * A + 2 * Real.pi * U
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro f hbound hlip s hs t ht
  have ad7 : |aNI F t * f t - aNI F s * f s| ≤
      (U * L + D * A) * |t - s| := by
    have hsplit : aNI F t * f t - aNI F s * f s =
        aNI F t * (f t - f s) + (aNI F t - aNI F s) * f s := by
      ring
    rw [hsplit]
    calc
      _ ≤ |aNI F t * (f t - f s)| +
          |(aNI F t - aNI F s) * f s| := abs_add_le _ _
      _ = |aNI F t| * |f t - f s| +
          |aNI F t - aNI F s| * |f s| := by rw [abs_mul, abs_mul]
      _ ≤ U * (L * |t - s|) + (D * |t - s|) * A :=
        add_le_add (mul_le_mul (aiL t ht) (hlip s hs t ht) (abs_nonneg _) hU.le)
          (mul_le_mul (hdiff s hs t ht) (hbound s hs) (abs_nonneg _)
            (mul_nonneg hD.le (abs_nonneg _)))
      _ = _ := by ring
  have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  have afe := jsw F compact
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((afe.mono (uIcc_subset_Icc ha hs)).intervalIntegrable (μ := volume))
    ((afe.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ := volume))
  have hsplit : bFm F f t - bFm F f s =
      (aNI F t * f t - aNI F s * f s) +
        2 * Real.pi * ∫ r in s..t, aNI F r := by
    unfold bFm
    rw [← hadd]
    ring
  rw [hsplit]
  calc
    _ ≤ |aNI F t * f t - aNI F s * f s| +
        |2 * Real.pi * ∫ r in s..t, aNI F r| := abs_add_le _ _
    _ = |aNI F t * f t - aNI F s * f s| +
        (2 * Real.pi) * |∫ r in s..t, aNI F r| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)]
    _ ≤ (U * L + D * A) * |t - s| + (2 * Real.pi) * (U * |t - s|) :=
      add_le_add ad7 (mul_le_mul_of_nonneg_left (hint s hs t ht)
        (mul_nonneg (by norm_num) Real.pi_pos.le))
    _ = G * |t - s| := by dsimp [G]; ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
noncomputable def cao (F : bY n M (Icc a b))
    (c : ℝ → ℝ → M) : (i : ℕ) → (t x : ℝ) → Qc (𝓡 n) (c x t)
  | 0, t, x => afv F c t x
  | i + 1, t, x => abb F c i t x
theorem uba (c : ℝ → ℝ → M) (i : ℕ) (t x : ℝ) :
    cao F c (i + 1) t x =
      arh F c t (cao F c i t) x := by
  cases i <;> rfl
set_option maxHeartbeats 800000 in
theorem ubb [T2Space M] (c : ℝ → ℝ → M)
    (hc : aeE F c) (i : ℕ) :
    Qm 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ => (⟨c z.1 z.2, abb F c i z.2 z.1⟩ :
        Qn (𝓡 n) M)) (univ ×ˢ Ioo a b) := by
  induction i with
  | zero => exact oY.dlO F c hc
  | succ i ih =>
    exact oY.h3j F c hc
      (fun z => abb F c i z.2 z.1) ih
theorem juj [T2Space M] (c : ℝ → ℝ → M)
    (hc : aeE F c) (i : ℕ) :
    Qm 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ => (⟨c z.1 z.2, cao F c i z.2 z.1⟩ :
        Qn (𝓡 n) M)) (univ ×ˢ Ioo a b) := by
  cases i with
  | zero => exact oY.czy F c hc
  | succ i => exact ubb c hc i
theorem ote (c : ℝ → ℝ → M)
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Icc a b) (i : ℕ) (x : ℝ) :
    adf (F.connection t) (fun y => c y t)
      (cao F c i t) x =
      oc F c t x • cao F c (i + 1) t x := by
  rw [uba, arh, smul_smul,
    mul_inv_cancel₀ (oY.aDl F c hc ht x).ne', one_smul]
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
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem uaK {gamma : ℝ × ℝ → M}
    {Y : ∀ z, Qc (𝓡 n) (gamma z)} {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hY : Qd (fun z => (⟨gamma z, Y z⟩ : Qn (𝓡 n) M)) S)
    (hf : Qd f S) :
    Qd (fun z => (⟨gamma z, f z • Y z⟩ : Qn (𝓡 n) M)) S := by
  intro z hz
  have hYz := hY z hz
  rw [FiberBundle.continuousWithinAt_totalSpace] at hYz ⊢
  refine ⟨hYz.1, ?_⟩
  have hscalar := (hf z hz).smul hYz.2
  apply hscalar.congr_of_eventuallyEq_of_mem _ hz
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) (gamma z)
  have iJ : ∀ᶠ w in 𝓝[S] z, gamma w ∈ e.baseSet :=
    hYz.1 (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (gamma z)))
  filter_upwards [iJ] with w hw
  change (e ⟨gamma w, f w • Y w⟩).2 = f w • (e ⟨gamma w, Y w⟩).2
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hw,
    ← e.continuousLinearMapAt_apply_of_mem ℝ hw, map_smul]
theorem uaL (c : ℝ → ℝ → M)
    (hc : aeE F c) {phi : ℝ → ℝ}
    (jw : Qh ℝ ∞ phi) (hpos : ∀ x, 0 < deriv phi x)
    (p8 : ∀ x, phi (x + c9) = phi x + c9) :
    aeE F (fun y t => c (phi y) t) := by
  have hdiff : Differentiable ℝ phi := jw.differentiable (by simp)
  let relabel : ℝ × ℝ → ℝ × ℝ := fun z => (phi z.1, z.2)
  have hrel : Qh ℝ ∞ relabel := (jw.comp contDiff_fst).prodMk contDiff_snd
  have hmap (J : Set ℝ) : MapsTo relabel (univ ×ˢ J) (univ ×ˢ J) :=
    fun z hz => ⟨mem_univ _, hz.2⟩
  have aev (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      jV (n := n) (fun y => c (phi y) t) x =
        deriv phi x • jV (n := n) (fun y => c y t) (phi x) :=
    fJa ((hc.wA_regular t ht (phi x)).mdifferentiableAt (by norm_num))
      (hdiff x).hasDerivAt
  have bHN := hc.bbX.comp hrel.continuous.continuousOn (hmap (Icc a b))
  have abK := uaK bHN
    (((jw.continuous_deriv (by simp)).comp continuous_fst).continuousOn)
  refine {
    periodic := ?_
    wA_regular := ?_
    aoa := hc.aoa.comp hrel.contMDiff.contMDiffOn (hmap (Ioo a b))
    immersed := ?_
    continuous := hc.continuous.comp hrel.continuous.continuousOn (hmap (Icc a b))
    bbX := ?_
    bdC := ?_
    equation := ?_
  }
  · intro t ht x
    rw [p8, hc.periodic t ht]
  · intro t ht
    have cYv : Qh ℝ 2 phi :=
      jw.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    exact (hc.wA_regular t ht).comp cYv.contMDiff
  · intro t ht x
    rw [aev t ht x]
    exact smul_ne_zero (hpos x).ne' (hc.immersed t ht (phi x))
  · apply abK.congr
    intro z hz
    rw [TotalSpace.mk_inj]
    exact aev z.2 hz.2 z.1
  · apply (hc.bdC.comp hrel.continuous.continuousOn (hmap (Icc a b))).congr
    intro z hz
    dsimp only [Function.comp_apply, relabel]
    rw [TotalSpace.mk_inj]
    exact k6c c hc hdiff hpos hz.2 z.1
  · intro t ht x
    exact uaM c hc hdiff hpos ht x
theorem uad (c : ℝ → ℝ → M)
    (hc : aeE F c) {s : ℝ} (hs : s ∈ Ioo a b) :
    ∃ phi : ℝ ≃o ℝ, phi 0 = 0 ∧
      (∀ x, phi (x + c9) = phi x + c9) ∧
      Qh ℝ ∞ (phi : ℝ → ℝ) ∧
      (∀ x, 0 < deriv (phi : ℝ → ℝ) x) ∧
      aeE F (fun y t => c (phi y) t) ∧
      (∀ x, oc F (fun y t => c (phi y) t) s x =
        aik F c s / c9) := by
  obtain ⟨phi, hzero, p8, jw, hpos, oM⟩ :=
    uaJ c hc hs
  refine ⟨phi, hzero, p8, jw, hpos, ?_, ?_⟩
  · exact uaL c hc jw hpos p8
  · exact oM
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle BigOperators Topology intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem tUf
    {a b : ℝ} (F : bY n M (Icc a b)) (u : ℝ → aW → M)
    {U : Set (ℝ × aW)} (hU : IsOpen U)
    (hu : Qm ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (Function.uncurry u) U)
    {t : ℝ} (aj9 : ∀ z ∈ Metric.ball (0 : aW) 1, (t, z) ∈ U)
    (V : (z : aW) → Qc (𝓡 n) (u t z))
    (E A : (z : aW) → Fin 2 → Qc (𝓡 n) (u t z))
    (hV : Qd (fun z => (⟨u t z, V z⟩ : Qn (𝓡 n) M)) n7)
    (hE : ∀ i, Qd (fun z => (⟨u t z, E z i⟩ : Qn (𝓡 n) M))
      n7)
    (hA : ∀ i, Qd (fun z => (⟨u t z, A z i⟩ : Qn (𝓡 n) M))
      n7)
    (hVe : ∀ z ∈ Metric.ball (0 : aW) 1,
      V z = jV (fun s => u s z) t)
    (hEe : ∀ z ∈ Metric.ball (0 : aW) 1, ∀ i,
      E z i = mfderiv (𝓡 2) (𝓡 n) (u t) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (hAe : ∀ z ∈ Metric.ball (0 : aW) 1, ∀ i,
      A z i = adf (F.connection t) (fun s => u s z)
        (fun s => mfderiv (𝓡 2) (𝓡 n) (u s) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) t)
    (abP : ∀ z ∈ Metric.ball (0 : aW) 1,
      ∃ c : ℝ, xZ (F.metric t) (u t) z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (h4T : ∀ z ∈ Metric.ball (0 : aW) 1,
      b91 (F.connection t) (u t) z = 0) :
    IntegrableOn (fdC F u t) n7 volume ∧
      (∫ z in n7, fdC F u t z) =
        ∫ θ in (-Real.pi)..Real.pi,
          (F.metric t).inner (u t (Proofs.lT.lO θ))
            (V (Proofs.lT.lO θ))
            (∑ i : Fin 2, (Proofs.lT.lO θ) i • E (Proofs.lT.lO θ) i) := by
  let X := h4Z (F.metric t) (u t) V E
  let d : aW → ℝ := fun z => ∑ i : Fin 2, (F.metric t).inner (u t z) (A z i) (E z i)
  have aox (z : aW) (hz : z ∈ Metric.ball (0 : aW) 1) :
      Qj ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (Function.uncurry u) (t, z) :=
    (hu (t, z) (aj9 z hz)).contMDiffAt (hU.mem_nhds (aj9 z hz))
  have bLc (z : aW) (hz : z ∈ Metric.ball (0 : aW) 1) :
      X z = gsH (F.metric t) u t z := by
    ext i
    fin_cases i <;>
      simp only [X, h4Z, PiLp.toLp_apply, gsH,
        d5V, hVe z hz, hEe z hz] <;> rfl
  have onj (z : aW) (hz : z ∈ Metric.ball (0 : aW) 1) :
      X =ᶠ[𝓝 z] gsH (F.metric t) u t := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact bLc w hw
  have hXi (z : aW) (hz : z ∈ Metric.ball (0 : aW) 1) :
      Qw ℝ 1 X z :=
    (olh (F.metric t) u (aox z hz)).congr_of_eventuallyEq
      (onj z hz)
  have hMd (z : aW) (hz : z ∈ Metric.ball (0 : aW) 1) :
      fdC F u t z = d z := by
    obtain ⟨c, hc⟩ := abP z hz
    rw [k2E F u t z c hc]
    exact Finset.sum_congr rfl (fun i _ => by rw [← hAe z hz i, ← hEe z hz i])
  have hd : Qd d n7 := by
    simpa +instances only [d, Fin.sum_univ_two, Pi.add_apply] using!
      (fIS (F.metric t) (u t) (fun z => A z 0)
        (fun z => E z 0) (hA 0) (hE 0)).add
        (fIS (F.metric t) (u t) (fun z => A z 1)
          (fun z => E z 1) (hA 1) (hE 1))
  have hdiv (z : aW) (hz : z ∈ Metric.ball (0 : aW) 1) :
      (∑ i : Fin 2, inner ℝ ((fderiv ℝ X z) (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) = d z := by
    rw [(onj z hz).fderiv_eq,
      ← tQB (F.metric t) u (aox z hz)]
    obtain ⟨c, hc⟩ := abP z hz
    have h := tRg F u hU hu (aj9 z hz) c hc
    rw [h4T z hz, map_zero, sub_zero] at h
    exact h.symm.trans (hMd z hz)
  have heq : fdC F u t =ᵐ[volume.restrict n7] d := by
    filter_upwards [ep8] with z hz
    exact hMd z hz
  refine ⟨(hd.integrableOn_compact (isCompact_closedBall (0 : aW) 1)).congr
    heq.symm, ?_⟩
  rw [integral_congr_ae heq,
    tVA X d
      (tVB (F.metric t) (u t) V E hV hE) hXi hd hdiv]
  apply intervalIntegral.integral_congr
  intro θ _
  exact tVC (F.metric t) (u t) V E _ _
end PoincareMT
end
section
open Set MeasureTheory Complex Metric
open scoped Topology ContDiff SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.avb
set_option maxHeartbeats 800000 in
private theorem t2h {K : ℕ} (A : Fin K → aW → ℝ)
    (v : Fin K → aW) (f : aW → ℝ) {U : Set aW}
    (hA : ∀ i, LocallyIntegrable (A i) volume) (hf : LocallyIntegrable f volume)
    (aaj : ∀ φ : 𝓢(aW, ℝ), Qi φ → tsupport φ ⊆ U →
      (∫ z, ∑ i : Fin K, fderiv ℝ φ z (v i) * A i z) = -(∫ z, φ z * f z))
    (φ : 𝓢(aW, ℂ)) (hc : Qi φ) (hs : tsupport φ ⊆ U) :
    (∫ z, ∑ i : Fin K, fderiv ℝ φ z (v i) * (A i z : ℂ)) =
      -(∫ z, φ z * (f z : ℂ)) := by
  let pr : 𝓢(aW, ℝ) := SchwartzMap.postcompCLM reCLM φ
  let pi : 𝓢(aW, ℝ) := SchwartzMap.postcompCLM imCLM φ
  have opE : tsupport pr ⊆ tsupport φ := by
    apply closure_mono
    intro z hz hz0
    apply hz
    change (φ z).re = 0
    rw [hz0, zero_re]
  have h07 : tsupport pi ⊆ tsupport φ := by
    apply closure_mono
    intro z hz hz0
    apply hz
    change (φ z).im = 0
    rw [hz0, zero_im]
  have hpr : Qi pr := hc.of_isClosed_subset (isClosed_tsupport _) opE
  have hpi : Qi pi := hc.of_isClosed_subset (isClosed_tsupport _) h07
  have hrD (z w : aW) : fderiv ℝ pr z w = (fderiv ℝ φ z w).re := by
    exact congrArg (fun L : aW →L[ℝ] ℝ => L w)
      ((reCLM.hasFDerivAt.comp z (φ.differentiable z).hasFDerivAt).fderiv)
  have hiD (z w : aW) : fderiv ℝ pi z w = (fderiv ℝ φ z w).im := by
    exact congrArg (fun L : aW →L[ℝ] ℝ => L w)
      ((imCLM.hasFDerivAt.comp z (φ.differentiable z).hasFDerivAt).fderiv)
  have hleft : Integrable (fun z => ∑ i : Fin K, fderiv ℝ φ z (v i) * (A i z : ℂ)) := by
    apply integrable_finsetSum
    intro i _
    have hd : Qi (∂_{v i} φ : 𝓢(aW, ℂ)) :=
      hc.of_isClosed_subset (isClosed_tsupport _)
        (SchwartzMap.tsupport_lineDerivOp_subset (v i) φ)
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv, real_smul, mul_comm] using
      (hA i).integrable_smul_right_of_hasCompactSupport (∂_{v i} φ).continuous hd
  have hright : Integrable (fun z => φ z * (f z : ℂ)) := by
    simpa only [real_smul, mul_comm] using
      hf.integrable_smul_right_of_hasCompactSupport φ.continuous hc
  apply Complex.ext
  · have hL := reCLM.integral_comp_comm hleft
    have hR := reCLM.integral_comp_comm hright
    simp only [reCLM_apply] at hL hR
    rw [neg_re, ← hL, ← hR]
    simpa only [re_sum, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      hrD, pr, SchwartzMap.postcompCLM_apply, reCLM_apply] using aaj pr hpr (opE.trans hs)
  · have hL := imCLM.integral_comp_comm hleft
    have hR := imCLM.integral_comp_comm hright
    simp only [imCLM_apply] at hL hR
    rw [neg_im, ← hL, ← hR]
    simpa only [im_sum, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add,
      hiD, pi, SchwartzMap.postcompCLM_apply, imCLM_apply] using aaj pi hpi (h07.trans hs)
private theorem opF {K : ℕ} (A : Fin K → aW → ℝ)
    (v : Fin K → aW) (f : aW → ℝ) {U : Set aW}
    (hA : ∀ i, LocallyIntegrable (A i) volume) (hf : LocallyIntegrable f volume)
    (aaj : ∀ φ : 𝓢(aW, ℝ), Qi φ → tsupport φ ⊆ U →
      (∫ z, ∑ i : Fin K, fderiv ℝ φ z (v i) * A i z) = -(∫ z, φ z * f z))
    (φ : 𝓢(ℂ, ℂ)) (hc : Qi φ)
    (hs : tsupport φ ⊆ orthonormalBasisOneI.repr ⁻¹' U) :
    (∫ z, ∑ i : Fin K, fderiv ℝ φ z (orthonormalBasisOneI.repr.symm (v i)) *
      (A i (orthonormalBasisOneI.repr z) : ℂ)) =
      -(∫ z, φ z * (f (orthonormalBasisOneI.repr z) : ℂ)) := by
  let e := orthonormalBasisOneI.repr
  let ψ : 𝓢(aW, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv φ
  have hψc : Qi ψ := hc.comp_homeomorph e.symm.toHomeomorph
  have hψs : tsupport ψ ⊆ U := by
    have hsub : tsupport ψ ⊆ e.symm ⁻¹' tsupport φ := by
      apply closure_minimal
      · intro z hz
        exact subset_closure hz
      · exact (isClosed_tsupport _).preimage e.symm.continuous
    intro z hz
    have h := hs (hsub hz)
    change e (e.symm z) ∈ U at h
    simpa only [mem_preimage, LinearIsometryEquiv.apply_symm_apply] using h
  have hd (z w : aW) : fderiv ℝ ψ z w = fderiv ℝ φ (e.symm z) (e.symm w) := by
    exact congrArg (fun L : aW →L[ℝ] ℂ => L w)
      (((φ.differentiable (e.symm z)).hasFDerivAt.comp z
        e.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv)
  have h := t2h A v f hA hf aaj ψ hψc hψs
  have hL := orthonormalBasisOneI.measurePreserving_repr.integral_comp
    e.toHomeomorph.measurableEmbedding
    (fun z => ∑ i : Fin K, fderiv ℝ ψ z (v i) * (A i z : ℂ))
  have hR := orthonormalBasisOneI.measurePreserving_repr.integral_comp
    e.toHomeomorph.measurableEmbedding (fun z => ψ z * (f z : ℂ))
  rw [← hL, ← hR] at h
  simp_rw [hd] at h
  change (∫ z, ∑ i : Fin K, fderiv ℝ φ (e.symm (e z)) (e.symm (v i)) *
    (A i (e z) : ℂ)) = -(∫ z, φ (e.symm (e z)) * (f (e z) : ℂ)) at h
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h
theorem opG
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (f : aW → ℝ) (hf : Integrable f) {U : Set aW}
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ φ : 𝓢(aW, ℝ), Qi φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f z * φ z))
    (φ : 𝓢(ℂ, ℂ)) (hc : Qi φ)
    (hs : tsupport φ ⊆ orthonormalBasisOneI.repr ⁻¹' U) :
    (∫ z, amO.ahO φ z *
      ((d 0 (orthonormalBasisOneI.repr z) : ℂ) -
        I * (d 1 (orthonormalBasisOneI.repr z) : ℂ))) =
      -(∫ z, φ z * ((2 : ℂ)⁻¹ * (f (orthonormalBasisOneI.repr z) : ℂ))) := by
  let e := orthonormalBasisOneI.repr
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hd (i : Fin 2) := (Lp.memLp (d i)).locallyIntegrable (by norm_num)
  have hdc (i : Fin 2) : LocallyIntegrable (fun z : ℂ => (d i (e z) : ℂ)) volume :=
    ((Lp.memLp (d i)).comp_measurePreserving
      orthonormalBasisOneI.measurePreserving_repr).ofReal.locallyIntegrable (by norm_num)
  have fO (i : Fin 2) (ψ : 𝓢(ℂ, ℂ)) (hψ : Qi ψ)
      (hψs : tsupport ψ ⊆ e ⁻¹' U) :
      (∫ z, fderiv ℝ ψ z (orthonormalBasisOneI i) * (u (e z) : ℂ)) =
        -(∫ z, ψ z * (d i (e z) : ℂ)) := by
    have h := opF (K := 1) (fun _ => u)
      (fun _ => EuclideanSpace.single i 1) (d i) (fun _ => hu) (hd i)
      (fun θ _ _ => ?_) ψ hψ hψs
    · simpa only [Fin.sum_univ_one, OrthonormalBasis.repr_symm_single] using h
    · have hθ := hw i θ
      rw [bFo.bLz] at hθ
      simp only [Fin.sum_univ_one]
      have hleft : (∫ z, fderiv ℝ θ z (EuclideanSpace.single i 1) * u z) =
          ∫ z, u z * fderiv ℝ θ z (EuclideanSpace.single i 1) :=
        integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
      have hright : (∫ z, θ z * d i z) = ∫ z, d i z * θ z :=
        integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
      rw [hleft, hright]
      linarith only [hθ]
  apply t2i (u := fun z => (u (e z) : ℂ))
    (hdc 0) (hdc 1) ?_ ?_ φ hc hs
  · intro ψ hψ hψs
    have h0 := fO 0 ψ hψ hψs
    have h1 := fO 1 ψ hψ hψs
    simp only [coe_orthonormalBasisOneI, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    constructor
    · simpa only [neg_neg] using (congrArg Neg.neg h0).symm
    · simpa only [neg_neg] using (congrArg Neg.neg h1).symm
  · intro ψ hψ hψs
    have h := opF (fun i => d i) (fun i => EuclideanSpace.single i 1)
      f hd hf.locallyIntegrable (fun θ hθ hθs => ?_) ψ hψ hψs
    · simpa only [Fin.sum_univ_two, OrthonormalBasis.repr_symm_single,
        coe_orthonormalBasisOneI, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons] using h
    · have hi (i : Fin 2) : Integrable
          (fun z => d i z * fderiv ℝ θ z (EuclideanSpace.single i 1)) :=
        (Lp.memLp (d i)).integrable_mul
          ((∂_{EuclideanSpace.single i (1 : ℝ)} θ).memLp 2 volume)
      have eqA := heq θ hθ hθs
      simp only [bFo.bLz,
        SchwartzMap.lineDerivOp_apply_eq_fderiv, Fin.sum_univ_two] at eqA ⊢
      simp_rw [mul_comm (fderiv ℝ θ _ _) (d _ _), mul_comm (θ _) (f _)]
      rw [integral_add (hi 0) (hi 1)]
      exact eqA
theorem t2j
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (f : aW → ℝ) (hf : Integrable f) {U : Set aW} (hU : IsOpen U)
    {R : ℝ} (hfs : Function.support f ⊆ closedBall (0 : aW) R)
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ φ : 𝓢(aW, ℝ), Qi φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f z * φ z))
    {x : aW} (hx : x ∈ U) :
    ∃ r > 0, ∃ H : ℂ → ℂ, Qh ℝ ∞ H ∧
      DifferentiableOn ℂ H (ball (orthonormalBasisOneI.repr.symm x) r) ∧
      ∀ᵐ z ∂volume.restrict (ball (orthonormalBasisOneI.repr.symm x) r),
        (d 0 (orthonormalBasisOneI.repr z) : ℂ) -
          I * (d 1 (orthonormalBasisOneI.repr z) : ℂ) =
            amO.av2
              (fun w => (2 : ℂ)⁻¹ * (f (orthonormalBasisOneI.repr w) : ℂ)) z + H z := by
  let e := orthonormalBasisOneI.repr
  have hd (i : Fin 2) : LocallyIntegrable (fun z : ℂ => (d i (e z) : ℂ)) volume :=
    ((Lp.memLp (d i)).comp_measurePreserving
      orthonormalBasisOneI.measurePreserving_repr).ofReal.locallyIntegrable (by norm_num)
  have hW : LocallyIntegrable (fun z : ℂ => (d 0 (e z) : ℂ) - I * (d 1 (e z) : ℂ))
      volume := by
    simpa +instances only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using!
      (hd 0).sub ((hd 1).smul I)
  have hfc : Integrable (fun w : ℂ => (f (e w) : ℂ)) :=
    (orthonormalBasisOneI.measurePreserving_repr.integrable_comp_emb
      e.toHomeomorph.measurableEmbedding |>.mpr hf).ofReal
  apply opH hW (hfc.const_mul _) (R := R) ?_
    (hU.preimage e.continuous) (opG u d f hf hw heq) ?_
  · intro z hz
    have hfz : f (e z) ≠ 0 := by
      intro hzero
      apply hz
      simp only [hzero, ofReal_zero, mul_zero]
    have h := hfs hfz
    simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using h
  · change e (e.symm x) ∈ U
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hx
theorem t2k
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (f : aW → ℝ) (hf : Integrable f) {U : Set aW} (hU : IsOpen U)
    {R : ℝ} (hfs : Function.support f ⊆ closedBall (0 : aW) R)
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ φ : 𝓢(aW, ℝ), Qi φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f z * φ z))
    (v : aW → ℝ) (hv : Qd v U)
    (huv : (u : aW → ℝ) =ᵐ[volume.restrict U] v)
    {a B : ℝ} (ha : 1 < a)
    (aiL : ∀ x ∈ U, Integrable (fun z => |f z| * ‖x - z‖ ^ (-a)))
    (hbound : ∀ x ∈ U, (∫ z, |f z| * ‖x - z‖ ^ (-a)) ≤ B) :
    Qx ℝ 1 v U := by
  let e := orthonormalBasisOneI.repr
  let h : ℂ → ℂ := fun z => (2 : ℂ)⁻¹ * (f (e z) : ℂ)
  let k : ℝ := ‖(2 : ℂ)⁻¹‖
  have hfc : Integrable h :=
    ((orthonormalBasisOneI.measurePreserving_repr.integrable_comp_emb
      e.toHomeomorph.measurableEmbedding |>.mpr hf).ofReal).const_mul _
  have hwC (x : ℂ) (hx : x ∈ e ⁻¹' U) :
      Integrable (fun w => ‖h w‖ * ‖x - w‖ ^ (-a)) ∧
        (∫ w, ‖h w‖ * ‖x - w‖ ^ (-a)) ≤ k * B := by
    have hpoint (w : ℂ) : ‖h w‖ * ‖x - w‖ ^ (-a) =
        k * (|f (e w)| * ‖e x - e w‖ ^ (-a)) := by
      rw [← e.map_sub, e.norm_map]
      simp only [h, k, norm_mul, norm_real, Real.norm_eq_abs]
      ring
    have hi := orthonormalBasisOneI.measurePreserving_repr.integrable_comp_emb
      e.toHomeomorph.measurableEmbedding |>.mpr (aiL (e x) hx)
    have hid := orthonormalBasisOneI.measurePreserving_repr.integral_comp
      e.toHomeomorph.measurableEmbedding (fun z => |f z| * ‖e x - z‖ ^ (-a))
    constructor
    · exact (hi.const_mul k).congr (ae_of_all _ fun w => (hpoint w).symm)
    · simp_rw [hpoint]
      rw [integral_const_mul, hid]
      exact mul_le_mul_of_nonneg_left (hbound (e x) hx) (norm_nonneg _)
  have aQh : Qd (amO.av2 h) (e ⁻¹' U) :=
    t2l ha hfc
      (fun x hx => (hwC x hx).1) (fun x hx => (hwC x hx).2)
  intro p hp
  obtain ⟨r, hr, H, hH, _hhol, hAE⟩ :=
    t2j u d f hf hU hfs hw heq hp
  let V : Set aW := U ∩ e.symm ⁻¹' ball (e.symm p) r
  have hV : IsOpen V := hU.inter (isOpen_ball.preimage e.symm.continuous)
  have hpV : p ∈ V := ⟨hp, mem_ball_self hr⟩
  let W : aW → ℂ := fun z => amO.av2 h (e.symm z) + H (e.symm z)
  let g : Fin 2 → aW → ℝ := ![fun z => (W z).re, fun z => -(W z).im]
  have hW : Qd W V := by
    apply ContinuousOn.add
    · apply aQh.comp e.symm.continuous.continuousOn
      intro z hz
      change e (e.symm z) ∈ U
      simpa only [LinearIsometryEquiv.apply_symm_apply] using hz.1
    · exact (hH.continuous.comp e.symm.continuous).continuousOn
  have hg (i : Fin 2) : Qd (g i) V := by
    fin_cases i
    · exact continuous_re.comp_continuousOn hW
    · exact (continuous_im.comp_continuousOn hW).neg
  have ahv := (ae_restrict_iff' measurableSet_ball).mp hAE
  have aeF := orthonormalBasisOneI.measurePreserving_repr_symm.quasiMeasurePreserving.ae
    ahv
  have hdg (i : Fin 2) : (d i : aW → ℝ) =ᵐ[volume.restrict V] g i := by
    filter_upwards [ae_restrict_of_ae aeF, ae_restrict_mem hV.measurableSet]
      with z hz hzV
    have ayt := hz hzV.2
    change (d 0 (e (e.symm z)) : ℂ) - I * (d 1 (e (e.symm z)) : ℂ) = W z at ayt
    rw [e.apply_symm_apply] at ayt
    fin_cases i
    · change d 0 z = (W z).re
      have ht := congrArg Complex.re ayt
      simpa only [sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
        zero_mul, one_mul, sub_self, sub_zero] using ht
    · change d 1 z = -(W z).im
      have ht := congrArg (fun w : ℂ => -w.im) ayt
      simpa only [sub_im, ofReal_im, mul_im,
        I_re, I_im, ofReal_re,
        zero_mul, one_mul, zero_add, zero_sub, neg_neg] using ht
  have hC1 := (t2m u d
    (by simpa only [EuclideanSpace.basisFun_apply] using hw)
    hV v g (hv.mono inter_subset_left) hg
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left huv) hdg).1
  exact ((hC1 p hpV).contDiffAt (hV.mem_nhds hpV)).contDiffWithinAt
end PoincareMT.avb
end
section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PoincareMT.aqW
theorem tYb {u : aW → ℝ}
    (hu : LocallyIntegrable u volume) :
    ∀ᵐ x, Tendsto (fun r => a7L u r x) (𝓝[>] 0) (𝓝 (u x)) := by
  obtain ⟨B, _hB0, hB⟩ := onJ
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hu 0] with x hx
  have aJx := hx (fun _ : ℝ => x) (fun r => r) tendsto_id
    (Eventually.of_forall (fun r => by simp))
  have al5 : Tendsto (fun r : ℝ => ∫ z, a2Q r (x - z))
      (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [integral_sub_left_eq_self, k3v hr]
  have hsupp : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Function.support (fun z => a2Q r (x - z)) ⊆ closedBall x r := by
    filter_upwards [self_mem_nhdsWithin] with r hr z hz
    rw [mem_closedBall_iff_norm']
    exact mem_closedBall_zero_iff.mp (gs3 hr hz)
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z,
      |a2Q r (x - z)| ≤ (B * Real.pi) / volume.real (closedBall x r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr z
    have hvol : volume.real (closedBall x r) = r ^ 2 * Real.pi := by
      rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal Real.pi_nonneg]
    rw [hvol, abs_of_nonneg (jsG r (x - z))]
    calc
      a2Q r (x - z) ≤ r⁻¹ ^ 2 * B :=
        mul_le_mul_of_nonneg_left (hB (r⁻¹ • (x - z))) (sq_nonneg _)
      _ = (B * Real.pi) / (r ^ 2 * Real.pi) := by
        field_simp
  have h := tendsto_integral_smul_of_tendsto_average_norm_sub (B * Real.pi) aJx
    (Eventually.of_forall (fun r => hu.integrableOn_isCompact (isCompact_closedBall x r)))
    al5 hsupp hbound
  simpa only [a7L, smul_eq_mul, mul_comm] using h
theorem tXY {u v : aW → ℝ}
    (hu : LocallyIntegrable u volume) {S : Set aW} (hS : Qv S)
    (hlim : TendstoUniformlyOn (fun r x => a7L u r x) v (𝓝[>] 0) S) :
    v =ᵐ[volume.restrict S] u := by
  change ∀ᵐ x ∂volume.restrict S, v x = u x
  rw [ae_restrict_iff' hS]
  filter_upwards [tYb hu] with x hx hxS
  exact tendsto_nhds_unique (hlim.tendsto_at hxS) hx
end PoincareMT.aqW
end
section
open Set Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap InnerProductSpace
namespace PoincareMT.aqW
private theorem tWy
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW)) {r : ℝ} (hr : 0 < r)
    (x : aW) :
    MemLp (fun z => ∑ i : Fin 2, ((x i - z i) / r) * d i z) 2
      (volume.restrict (closedBall x r)) ∧
    ∀ z ∈ closedBall x r,
      (∑ i : Fin 2, ((x i - z i) / r) * d i z) ^ 2 ≤
        2 * ∑ i : Fin 2, (d i z) ^ 2 := by
  have aiL (i : Fin 2) (z : aW) (hz : z ∈ closedBall x r) :
      ‖(x i - z i) / r‖ ≤ 1 := by
    have hi := PiLp.norm_apply_le (x - z) i
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at hi
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact (div_le_one hr).mpr (hi.trans (mem_closedBall_iff_norm'.mp hz))
  have hterm (i : Fin 2) (z : aW) (hz : z ∈ closedBall x r) :
      ‖((x i - z i) / r) * d i z‖ ≤ ‖d i z‖ := by
    rw [norm_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (aiL i z hz) (norm_nonneg (d i z))
  have hm (i : Fin 2) : MemLp (fun z => ((x i - z i) / r) * d i z) 2
      (volume.restrict (closedBall x r)) := by
    apply ((Lp.memLp (d i)).mono_measure Measure.restrict_le_self).of_le
    · have hc : Continuous (fun z : aW => (x i - z i) / r) := by fun_prop
      exact hc.aestronglyMeasurable.mul
        ((Lp.memLp (d i)).1.mono_measure Measure.restrict_le_self)
    · exact ae_restrict_of_forall_mem isClosed_closedBall.measurableSet (hterm i)
  refine ⟨by
    simpa +instances only [Fin.sum_univ_two, Pi.add_apply] using! (hm 0).add (hm 1), ?_⟩
  intro z hz
  have hs (i : Fin 2) : (((x i - z i) / r) * d i z) ^ 2 ≤ (d i z) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hterm i z hz)
  simp only [Fin.sum_univ_two]
  nlinarith only [hs 0, hs 1,
    sq_nonneg (((x 0 - z 0) / r) * d 0 z - ((x 1 - z 1) / r) * d 1 z)]
theorem tWz {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, dmf z ≤ B)
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    {r : ℝ} (hr : 0 < r) (x : aW) :
    (∀ i : Fin 2,
      (fderiv ℝ (a7L u r) x (EuclideanSpace.basisFun (Fin 2) ℝ i)) ^ 2 ≤
        2 * B * r⁻¹ ^ 2 * ∫ z in closedBall x r, ∑ j : Fin 2, (d j z) ^ 2) ∧
    (deriv (fun s => a7L u s x) r) ^ 2 ≤
      2 * B * r⁻¹ ^ 2 * ∫ z in closedBall x r, ∑ j : Fin 2, (d j z) ^ 2 := by
  let E := ∫ z in closedBall x r, ∑ j : Fin 2, (d j z) ^ 2
  have hi (i : Fin 2) : MemLp (d i) 2 (volume.restrict (closedBall x r)) :=
    (Lp.memLp (d i)).mono_measure Measure.restrict_le_self
  have jsy : IntegrableOn (fun z => ∑ j : Fin 2, (d j z) ^ 2) (closedBall x r) := by
    simpa +instances only [Fin.sum_univ_two, Pi.add_apply, IntegrableOn] using!
      (hi 0).integrable_sq.add (hi 1).integrable_sq
  have hE0 : 0 ≤ E := integral_nonneg (fun z => Finset.sum_nonneg (fun i _ => sq_nonneg _))
  constructor
  · intro i
    have heq : fderiv ℝ (a7L u r) x (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        a7L (d i) r x := by
      rw [onF u d hw hr x i]
      exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
    rw [heq]
    have jU : (∫ z in closedBall x r, (d i z) ^ 2) ≤ E := by
      apply integral_mono_ae (hi i).integrable_sq jsy
      exact ae_of_all _ (fun z => Finset.single_le_sum
        (fun j _ => sq_nonneg (d j z)) (Finset.mem_univ i))
    have h := (onG hB hr x (hi i)).trans
      (mul_le_mul_of_nonneg_left jU (mul_nonneg hB0 (sq_nonneg _)))
    have hp : 0 ≤ B * r⁻¹ ^ 2 * E := by positivity
    change a7L (d i) r x ^ 2 ≤ 2 * B * r⁻¹ ^ 2 * E
    linarith only [h, hp]
  · let f : aW → ℝ := fun z => ∑ i : Fin 2, ((x i - z i) / r) * d i z
    obtain ⟨hf, eqb⟩ := tWy d hr x
    have heq : deriv (fun s => a7L u s x) r = -a7L f r x := by
      rw [(tWA u d hw hr x).deriv]
      congr 1
      exact integral_congr_ae (ae_of_all _ (fun _ => mul_comm _ _))
    rw [heq, neg_sq]
    have aaL : (∫ z in closedBall x r, f z ^ 2) ≤ 2 * E := by
      rw [show 2 * E = ∫ z in closedBall x r, 2 * ∑ i : Fin 2, (d i z) ^ 2 from
        (integral_const_mul _ _).symm]
      apply integral_mono_ae hf.integrable_sq (jsy.const_mul 2)
      exact ae_restrict_of_forall_mem isClosed_closedBall.measurableSet eqb
    have h := (onG hB hr x hf).trans
      (mul_le_mul_of_nonneg_left aaL (mul_nonneg hB0 (sq_nonneg _)))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
private theorem onH {B Λ β r v : ℝ} (hB : 0 ≤ B)
    (hΛ : 0 ≤ Λ) (hr : 0 < r)
    (hv : v ^ 2 ≤ 2 * B * r⁻¹ ^ 2 * (Λ * r ^ (2 * β))) :
    |v| ≤ (1 + B + Λ) * r ^ (β - 1) := by
  have hp : (r ^ (β - 1)) ^ 2 = r⁻¹ ^ 2 * r ^ (2 * β) := by
    rw [Real.rpow_sub_one hr.ne', div_pow]
    have hpβ : (r ^ β) ^ 2 = r ^ (2 * β) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr.le]
      congr 1
      ring
    rw [hpβ]
    ring
  have hC : 2 * B * Λ ≤ (1 + B + Λ) ^ 2 := by
    nlinarith only [sq_nonneg (B - Λ), hB, hΛ, mul_nonneg hB hΛ]
  apply abs_le_of_sq_le_sq _ (mul_nonneg (by linarith) (Real.rpow_nonneg hr.le _))
  calc
    v ^ 2 ≤ 2 * B * r⁻¹ ^ 2 * (Λ * r ^ (2 * β)) := hv
    _ = (2 * B * Λ) * (r ^ (β - 1)) ^ 2 := by rw [hp]; ring
    _ ≤ (1 + B + Λ) ^ 2 * (r ^ (β - 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    _ = ((1 + B + Λ) * r ^ (β - 1)) ^ 2 := by ring
theorem onI {Λ β : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Lp ℝ 2 (volume : Measure aW))
        (d : Fin 2 → Lp ℝ 2 (volume : Measure aW)),
      (∀ i (φ : 𝓢(aW, ℝ)),
        ⟪d i, φ.toLp 2 volume⟫_ℝ =
          -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i))) →
      ∀ (x : aW) (r : ℝ), 0 < r →
      (∫ z in closedBall x r, ∑ i : Fin 2, (d i z) ^ 2) ≤ Λ * r ^ (2 * β) →
      (∀ i : Fin 2,
        |fderiv ℝ (a7L u r) x (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤
          C * r ^ (β - 1)) ∧
        |deriv (fun s => a7L u s x) r| ≤ C * r ^ (β - 1) := by
  obtain ⟨B, hB0, hB⟩ := onJ
  refine ⟨1 + B + Λ, by linarith, ?_⟩
  intro u d hw x r hr hE
  obtain ⟨hs, ht⟩ := tWz hB0.le hB u d hw hr x
  have hE' := mul_le_mul_of_nonneg_left hE
    (show 0 ≤ 2 * B * r⁻¹ ^ 2 by positivity)
  exact ⟨fun i => onH hB0.le hΛ hr ((hs i).trans hE'),
    onH hB0.le hΛ hr (ht.trans hE')⟩
end PoincareMT.aqW
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap Manifold
namespace PoincareMT.aLT
private theorem tY3 {U : Set aW}
    {f : aW → ℝ} (hf : Qd f U)
    (φ : 𝓢(aW, ℝ)) (hc : Qi φ) (hs : tsupport φ ⊆ U) :
    IntegrableOn (fun z => φ z * f z) U := by
  have hI : Integrable (fun z => φ z * f z) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left _ _).trans (subset_tsupport φ))).mp
    exact (φ.continuous.continuousOn.mul (hf.mono hs)).integrableOn_compact hc
  exact hI.integrableOn
private theorem tY4 {N : ℕ}
    {u : aW → Qa ℝ (Fin N)} {x : aW}
    (hu : Qw ℝ ∞ u x) (v w : aW) (k : Fin N) :
    fderiv ℝ (fun z => (fderiv ℝ u z v) k) x w =
      (fderiv ℝ (fderiv ℝ u) x w v) k := by
  have hd : Qu ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hc := hd.clm_apply (differentiableAt_const v)
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hc.hasFDerivAt
  have r8 : fderiv ℝ (fun z => (fderiv ℝ u z v) k) x w =
      (fderiv ℝ (fun z => fderiv ℝ u z v) x w) k :=
    congrArg (fun L => L w) hp.fderiv
  rw [r8, fderiv_clm_apply hd (differentiableAt_const v)]
  simp
set_option maxHeartbeats 1800000 in
theorem tX0 {N : ℕ}
    {g : RiemannianMetric N (Qa ℝ (Fin N))} (D : aO g)
    {U : Set aW} (hU : IsOpen U)
    (u : aW → Qa ℝ (Fin N)) (hu : Qx ℝ ∞ u U)
    (aaj : ∀ (k : Fin N) (φ : 𝓢(aW, ℝ)), Qi φ → tsupport φ ⊆ U →
      (∫ z in U, ∑ i : Fin 2, fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) *
        (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i)) k) =
      ∫ z in U, φ z * ∑ i : Fin 2, (ak2.ajw D (u z)
        (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))) k)
    {x : aW} (hx : x ∈ U) :
    (∑ i : Fin 2, ak2.a5a D u x
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let W (i : Fin 2) (z : aW) := fderiv ℝ u z (b i)
  have hW (i : Fin 2) : Qx ℝ ∞ (W i) U :=
    (hu.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  let Γ (i : Fin 2) (z : aW) := ak2.ajw D (u z) (W i z) (W i z)
  have hcoeff : Qd (fun z => ak2.ajw D (u z)) U :=
    (ak2.bEz D).continuous.comp_continuousOn hu.continuousOn
  have hΓ (i : Fin 2) : Qd (Γ i) U :=
    (hcoeff.clm_apply (hW i).continuousOn).clm_apply (hW i).continuousOn
  ext k
  let row (i : Fin 2) (z : aW) := W i z k
  have hrow (i : Fin 2) : Qx ℝ ∞ (row i) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn (hW i)
  let Q (z : aW) := ∑ i : Fin 2, (fderiv ℝ (row i) z (b i) + Γ i z k)
  have hQ : Qd Q U := by
    apply continuousOn_finsetSum
    intro i _
    exact ((hrow i).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const |>.add
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn (hΓ i))
  have hAE : ∀ᵐ z ∂volume, z ∈ U → Q z = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hQ.locallyIntegrableOn hU.measurableSet)
    intro test af3 hc hs
    let φ : 𝓢(aW, ℝ) := hc.toSchwartzMap af3
    have hI (i : Fin 2) := jsD hU
      ((hrow i).of_le (by simp)) φ hc hs (b i)
    have hGI (i : Fin 2) : IntegrableOn (fun z => φ z * Γ i z k) U :=
      tY3
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn (hΓ i)) φ hc hs
    have jsX : (∑ i : Fin 2, ∫ z in U, row i z * fderiv ℝ φ z (b i)) =
        ∑ i : Fin 2, ∫ z in U, φ z * Γ i z k := by
      rw [← integral_finsetSum _ fun i _ => (hI i).2.1,
        ← integral_finsetSum _ fun i _ => hGI i]
      calc
        _ = ∫ z in U, ∑ i : Fin 2, fderiv ℝ φ z (b i) * row i z := by
          apply integral_congr_ae
          exact ae_of_all _ fun z => Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = ∫ z in U, φ z * ∑ i : Fin 2, Γ i z k := aaj k φ hc hs
        _ = _ := by simp only [Finset.mul_sum]
    have hpoint : (fun z => test z • Q z) = fun z =>
        ∑ i : Fin 2, (fderiv ℝ (row i) z (b i) * φ z + φ z * Γ i z k) := by
      funext z
      simp only [Q, smul_eq_mul, Finset.mul_sum, mul_add]
      apply Finset.sum_congr rfl
      intro i _
      change test z * fderiv ℝ (row i) z (b i) + test z * Γ i z k =
        fderiv ℝ (row i) z (b i) * test z + test z * Γ i z k
      ring
    have hterm (i : Fin 2) :
        (∫ z in U, fderiv ℝ (row i) z (b i) * φ z + φ z * Γ i z k) =
          -(∫ z in U, row i z * fderiv ℝ φ z (b i)) + ∫ z in U, φ z * Γ i z k := by
      rw [integral_add (hI i).1 (hGI i), (hI i).2.2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hs hm)), zero_smul])]
    have hTI (i : Fin 2) : IntegrableOn
        (fun z => fderiv ℝ (row i) z (b i) * φ z + φ z * Γ i z k) U :=
      (hI i).1.add (hGI i)
    rw [hpoint, integral_finsetSum _ fun i _ => hTI i]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, jsX, neg_add_cancel]
  have hz : Q x = 0 := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hU.measurableSet).mpr hAE) hU hQ continuousOn_const hx
  have hux : Qw ℝ ∞ u x := (hu x hx).contDiffAt (hU.mem_nhds hx)
  have aoW : Q x = (∑ i : Fin 2, ak2.a5a D u x (b i) (b i)) k := by
    change Q x = (EuclideanSpace.proj k)
      (∑ i : Fin 2, ak2.a5a D u x (b i) (b i))
    rw [map_sum]
    simp only [Q]
    apply Finset.sum_congr rfl
    intro i _
    rw [show fderiv ℝ (row i) x (b i) = (fderiv ℝ (fderiv ℝ u) x (b i) (b i)) k from
      tY4 hux (b i) (b i) k]
    rfl
  exact aoW.symm.trans hz
end PoincareMT.aLT
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold SchwartzMap
universe u
namespace PoincareMT.aLT
theorem h5r {N K : ℕ}
    {h : Qa ℝ (Fin N) → Qa ℝ (Fin K)}
    {a : Qa ℝ (Fin N)} (hh : Qw ℝ 1 h a) :
    ∃ (g : Qa ℝ (Fin N) → Qa ℝ (Fin K)) (C : NNReal),
      Qh ℝ 1 g ∧ (∀ y, ‖fderiv ℝ g y‖ ≤ (C : ℝ)) ∧ g =ᶠ[𝓝 a] h := by
  obtain ⟨r, hr, hrc⟩ := Metric.mem_nhds_iff.mp (hh.eventually (by simp))
  let χ : ContDiffBump a :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let g (y : Qa ℝ (Fin N)) := χ y • h y
  have hg : Qh ℝ 1 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ ball a r
    · exact χ.contDiff.contDiffAt.smul (hrc hy)
    · have hys : y ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun h => hy ((closedBall_subset_ball (by dsimp only [χ]; linarith)) h)
      have hz : g =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hys] with z hz
        change χ z • h z = 0
        simp only [hz, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hgc : Qi g := χ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  refine ⟨g, ⟨max C 0, le_max_right _ _⟩, hg, fun y => (hC y).trans (le_max_left _ _), ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  change χ y • h y = h y
  simp only [hy, Pi.one_apply, one_smul]
def tWD {M : Type u} {N : ℕ} {U : Set aW}
    (G : atO (fun y : Qa ℝ (Fin N) => y) U)
    (e : M → Qa ℝ (Fin N)) (q : aW → M)
    (hq : (fun z => e (q z)) =ᵐ[volume.restrict U] G.value) :
    atO e U where
  value := q
  derivative := G.derivative
  bmw K hK hKU := (G.bmw K hK hKU).ae_eq
    (ae_restrict_of_ae_restrict_of_subset hKU hq.symm)
  a0B := G.a0B
  aUg φ hc hs i j := by
    rw [G.aUg φ hc hs i j]
    congr 1
    apply integral_congr_ae
    filter_upwards [hq] with z hz
    rw [hz]
theorem tW9 {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {N : ℕ} (e : M → Qa ℝ (Fin N))
    (he : Ja (𝓡 3) (𝓡 N) ∞ e) (p : M) :
    ∃ (B : Qa ℝ (Fin 3) → Qa ℝ (Fin N)) (C : NNReal)
      (W : Set (Qa ℝ (Fin 3))),
      Qh ℝ 1 B ∧ (∀ y, ‖fderiv ℝ B y‖ ≤ (C : ℝ)) ∧
      IsOpen W ∧ extChartAt (𝓡 3) p p ∈ W ∧ W ⊆ (extChartAt (𝓡 3) p).target ∧
      ∀ y ∈ W, B y = e ((extChartAt (𝓡 3) p).symm y) ∧
        fderiv ℝ B y = fderiv ℝ (e ∘ (extChartAt (𝓡 3) p).symm) y := by
  let c := extChartAt (𝓡 3) p
  have k3C : Qj (𝓡 3) (𝓡 3) ∞ c.symm (c p) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p (mem_extChartAt_target p)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target p))
  have hb : Qw ℝ 1 (e ∘ c.symm) (c p) :=
    (contMDiffAt_iff_contDiffAt.mp (he.contMDiffAt.comp (c p) k3C)).of_le (by simp)
  obtain ⟨B, C, hB, hCb, heq⟩ := h5r hb
  have hmem : ∀ᶠ y in 𝓝 (c p), y ∈ c.target := extChartAt_target_mem_nhds (I := 𝓡 3) p
  have hnb : ∀ᶠ y in 𝓝 (c p), y ∈ c.target ∧ B =ᶠ[𝓝 y] e ∘ c.symm :=
    hmem.and heq.eventually_nhds
  obtain ⟨r, hr, hrc⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨B, C, ball (c p) r, hB, hCb, isOpen_ball, mem_ball_self hr,
    fun y hy => (hrc hy).1, ?_⟩
  intro y hy
  exact ⟨(hrc hy).2.eq_of_nhds, (hrc hy).2.fderiv_eq⟩
end PoincareMT.aLT
end
end
section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace PoincareMT.aqW
private theorem tWS {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ 2 (volume.restrict (Icc a b))}
    {u0 : Lp ℝ 2 (volume.restrict (Icc a b))}
    (hu : Tendsto u atTop (𝓝 u0)) :
    Tendsto (fun n => ∫ t in a..b, u n t) atTop (𝓝 (∫ t in a..b, u0 t)) := by
  let mu := volume.restrict (Icc a b)
  have hfin : mu (Ioc a b) ≠ ⊤ := measure_ne_top _ _
  have hpair (v : Lp ℝ 2 mu) :
      ⟪indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ), v⟫_ℝ =
        ∫ t in a..b, v t := by
    rw [L2.inner_indicatorConstLp_one, intervalIntegral.integral_of_le hab,
      Measure.restrict_restrict_of_subset Ioc_subset_Icc_self]
  have hconv : Tendsto (fun n =>
      ⟪indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ), u n⟫_ℝ) atTop
        (𝓝 ⟪indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ), u0⟫_ℝ) :=
    tendsto_const_nhds.inner hu
  simpa only [hpair] using hconv
theorem tWT
    {X : Type*} [Jc X] {mu : Measure X} [SFinite mu]
    {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → Lp ℝ 2 (mu.prod (volume.restrict (Icc a b)))}
    {u0 : Lp ℝ 2 (mu.prod (volume.restrict (Icc a b)))}
    (hu : Tendsto u atTop (𝓝 u0))
    (hzero : ∀ n, ∀ᵐ x ∂mu, (∫ t in a..b, u n (x, t)) = 0) :
    ∀ᵐ x ∂mu, (∫ t in a..b, u0 (x, t)) = 0 := by
  obtain ⟨σ, _, sO⟩ := eL9 hu
  filter_upwards [sO, ae_all_iff.mpr hzero] with x hx hz
  obtain ⟨hUn, hU0, hconv⟩ := hx
  have heq (v : Lp ℝ 2 (volume.restrict (Icc a b)))
      (f : ℝ → ℝ) (hv : v =ᵐ[volume.restrict (Icc a b)] f) :
      (∫ t in a..b, v t) = ∫ t in a..b, f t := by
    apply intervalIntegral.integral_congr_ae_restrict
    exact ae_restrict_of_ae_restrict_of_subset
      (by simpa only [uIoc_of_le hab] using Ioc_subset_Icc_self) hv
  have hn (n : ℕ) :
      (∫ t in a..b, (hUn n).toLp (fun t => u (σ n) (x, t)) t) = 0 := by
    rw [heq _ _ (hUn n).coeFn_toLp]
    exact hz (σ n)
  have aJx := (tWS hab hconv).congr hn
  have hlim : (∫ t in a..b, hU0.toLp (fun t => u0 (x, t)) t) = 0 :=
    tendsto_nhds_unique aJx tendsto_const_nhds
  rwa [heq _ _ hU0.coeFn_toLp] at hlim
end PoincareMT.aqW
end
section
noncomputable section
open Set MeasureTheory Complex
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT
def czF (β : C(q9, q9)) : Prop :=
  β ∈ closure (range (fun h : q9 ≃ₜ q9 =>
    (⟨h, h.continuous⟩ : C(q9, q9))))
def bmx {N : ℕ}
    (u : Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7))
    (j : Fin N) : Lp ℝ 2 (volume.restrict n7) :=
  ((Lp.memLp u).eval_piLp j).toLp (fun z => u z j)
theorem cHp {N : ℕ}
    (u : Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7))
    (j : Fin N) : bmx u j =ᵐ[volume.restrict n7]
      fun z => u z j := ((Lp.memLp u).eval_piLp j).coeFn_toLp
structure awE {M : Type u} {N : ℕ}
    (e : M → Qa ℝ (Fin N)) (γ : q9 → M) where
  value : aW → M
  bAb : Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7)
  czJ : bAb =ᵐ[volume.restrict n7] fun z => e (value z)
  derivative : Fin 2 → Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7)
  parameter : C(q9, q9)
  cZG : czF parameter
  boundary : Fin N → Lp ℝ 2 aER
  eqq : ∀ j, a5q (boundary j) =ᵐ[
      volume.restrict (Icc (-Real.pi) Real.pi)]
    fun t => e (γ (parameter ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩)) j
  d56 : ∀ j, bvq (bmx bAb j)
    (fun i => bmx (derivative i) j) (a5q (boundary j))
namespace awE
variable {M : Type u} {N : ℕ} {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
def Normalized (F : awE e γ) (a b c : q9) : Prop :=
  let p : q9 := ⟨orthonormalBasisOneI.repr 1, by simp⟩
  let n : q9 := ⟨orthonormalBasisOneI.repr (-1), by simp⟩
  let ip : q9 := ⟨orthonormalBasisOneI.repr I, by simp⟩
  let im : q9 := ⟨orthonormalBasisOneI.repr (-I), by simp⟩
  F.parameter p = a ∧ F.parameter n = b ∧ (F.parameter ip = c ∨ F.parameter im = c)
variable [Qb M] [Qe lQ M] [Qf (𝓡 3) ∞ M]
def energy (F : awE e γ) (g : RiemannianMetric 3 M) : ℝ :=
  ∫ z in n7, axJ g e F.value (fun i z => F.derivative i z) z
def eqo (F : awE e γ) (g : RiemannianMetric 3 M)
    (a b c : q9) : Prop :=
  F.Normalized a b c ∧ ∀ G : awE e γ, G.Normalized a b c → F.energy g ≤ G.energy g
def cQj (F : awE e γ) (g : RiemannianMetric 3 M) : Prop :=
  ∀ G : awE e γ, F.energy g ≤ G.energy g
theorem boa (F : awE e γ) (g : RiemannianMetric 3 M)
    (he : Ja (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qq (univ : Set M)) :
    IntegrableOn (axJ g e F.value (fun i z => F.derivative i z))
      n7 volume :=
  gs1 g e he hinj hemb compact
    ((Lp.memLp F.bAb).1.congr F.czJ) (fun i => Lp.memLp (F.derivative i))
end awE
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff ENNReal
namespace PoincareMT
noncomputable def aUq (r : ℝ) : ℝ := Real.arccos (r / 2)
theorem ooQ {r t : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ht : t ∈ Icc (-aUq r) (aUq r)) :
    aqW.ad2 (-EuclideanSpace.basisFun (Fin 2) ℝ 0) (r, t) ∈ n7 := by
  have kS4 : -1 ≤ r / 2 := by linarith
  have t1Y : r / 2 ≤ 1 := by linarith
  have hcos : r / 2 ≤ Real.cos t := by
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t)
      (Real.arccos_le_pi (r / 2)) (abs_le.mpr ht)
    simpa only [aUq, Real.cos_abs,
      Real.cos_arccos kS4 t1Y] using hc
  apply mem_closedBall_zero_iff.mpr
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, one_pow]
  simp [aqW.ad2, Proofs.lT.lO, EuclideanSpace.basisFun_apply]
  nlinarith [congrArg (fun x : ℝ => r ^ 2 * x) (Real.sin_sq_add_cos_sq t),
    mul_nonneg hr.le (sub_nonneg.mpr hcos)]
theorem ooS {r σ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hσ : σ = 1 ∨ σ = -1) :
    aqW.ad2 (-EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (r, σ * aUq r) =
        Proofs.lT.lO (σ * (2 * aUq r)) := by
  have hc : Real.cos (aUq r) = r / 2 :=
    Real.cos_arccos (by linarith) (by linarith)
  rcases hσ with rfl | rfl <;> ext i <;> fin_cases i <;>
    simp [aqW.ad2, Proofs.lT.lO,
      EuclideanSpace.basisFun_apply,
      Real.cos_two_mul, Real.sin_two_mul, hc] <;> ring
private theorem jtf {ε R σ : ℝ} (hε : 0 < ε) (hR : R ≤ 1)
    (hσ : σ = 1 ∨ σ = -1) :
    (volume.restrict (Icc ε R)).map (fun r => σ * (2 * aUq r)) ≤
      volume.restrict (Icc (-Real.pi) Real.pi) := by
  let a (r : ℝ) := σ * (2 * aUq r)
  let da (r : ℝ) := σ * (-(1 / Real.sqrt (1 - (r / 2) ^ 2)))
  have dPy : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have gtm : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hda (r : ℝ) (hr : r ∈ Icc ε R) : Qo a (da r) r := by
    have ha : r / 2 ≠ -1 := by linarith [hr.1]
    have hb : r / 2 ≠ 1 := by linarith [hr.2]
    have hh := (((Real.hasDerivAt_arccos ha hb).comp r
      ((hasDerivAt_id r).div_const 2)).const_mul 2).const_mul σ
    have he : σ * (2 * (-(1 / Real.sqrt (1 - (r / 2) ^ 2)) * (1 / 2))) = da r := by
      dsimp only [da]
      ring
    rw [he] at hh
    exact hh
  have hai : InjOn a (Icc ε R) := by
    intro r hr s hs heq
    have hac : Real.arccos (r / 2) = Real.arccos (s / 2) := by
      apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      exact mul_left_cancel₀ dPy heq
    have he := Real.arccos_injOn
      (show r / 2 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (show s / 2 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hs.1], by linarith [hs.2]⟩) hac
    linarith
  have ha : Ql a :=
    continuous_const.mul (continuous_const.mul
      (Real.continuous_arccos.comp (continuous_id.div_const 2)))
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar volume
    measurableSet_Icc.nullMeasurableSet
    (fun r hr => (hda r hr).hasFDerivAt.hasFDerivWithinAt) hai
  have aiL : volume.restrict (Icc ε R) ≤
      (volume.restrict (Icc ε R)).withDensity (fun r => ENNReal.ofReal |da r|) := by
    calc
      _ = (volume.restrict (Icc ε R)).withDensity (fun _ => (1 : ℝ≥0∞)) :=
        withDensity_one.symm
      _ ≤ _ := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        have hsq : 0 < 1 - (r / 2) ^ 2 := by nlinarith [hr.1, hr.2]
        have agR := Real.sqrt_pos.mpr hsq
        have hsle : Real.sqrt (1 - (r / 2) ^ 2) ≤ 1 := by
          apply (Real.sqrt_le_iff).mpr
          exact ⟨zero_le_one, by nlinarith [sq_nonneg (r / 2)]⟩
        have t1Z : 1 ≤ |da r| := by
          dsimp only [da]
          rw [abs_mul, gtm, one_mul, abs_neg, abs_div, abs_one,
            abs_of_pos agR]
          exact (le_div_iff₀ agR).mpr (by simpa using hsle)
        exact (ENNReal.ofReal_le_ofReal t1Z).trans_eq' (by norm_num)
  have himage : a '' Icc ε R ⊆ Icc (-Real.pi) Real.pi := by
    rintro _ ⟨r, hr, rfl⟩
    have hc0 := Real.arccos_nonneg (r / 2)
    have hc1 := (Real.arccos_le_pi_div_two).mpr (show 0 ≤ r / 2 by linarith [hr.1])
    rcases hσ with rfl | rfl <;> dsimp only [a, aUq] <;>
      constructor <;> nlinarith [Real.pi_pos]
  have hbound := Measure.map_mono aiL ha.measurable
  simp only [ContinuousLinearMap.det_toSpanSingleton] at hmap
  exact hbound.trans (hmap ▸ Measure.restrict_mono himage le_rfl)
noncomputable def js5 {ε R σ : ℝ}
    (hε : 0 < ε) (hR : R ≤ 1) (hσ : σ = 1 ∨ σ = -1) :
    Lp ℝ 2 aER →L[ℝ] Lp ℝ 2 (volume.restrict (Icc ε R)) :=
  (bg2.b98 (fun r => σ * (2 * aUq r))
    (continuous_const.mul (continuous_const.mul
      (Real.continuous_arccos.comp (continuous_id.div_const 2)))).measurable.aemeasurable
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    (by simpa only [one_smul] using jtf hε hR hσ)).comp
      a5q.toContinuousLinearMap
theorem js6 {ε R σ : ℝ}
    (hε : 0 < ε) (hR : R ≤ 1) (hσ : σ = 1 ∨ σ = -1)
    (b : Lp ℝ 2 aER) :
    js5 hε hR hσ b =ᵐ[volume.restrict (Icc ε R)]
      fun r => b (Proofs.lT.lO (σ * (2 * aUq r))) := by
  have ha : Measurable (fun r => σ * (2 * aUq r)) :=
    (continuous_const.mul (continuous_const.mul
      (Real.continuous_arccos.comp (continuous_id.div_const 2)))).measurable
  have hc := bg2.c9E
    (fun r => σ * (2 * aUq r)) ha.aemeasurable
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    (by simpa only [one_smul] using jtf hε hR hσ)
    (a5q b)
  apply hc.trans
  exact ae_of_ae_map ha.aemeasurable
    (ae_mono (jtf hε hR hσ) (d6a b))
theorem k37 {ε R σ : ℝ}
    (hε : 0 < ε) (hR : R ≤ 1) (hσ : σ = 1 ∨ σ = -1)
    (b : Lp ℝ 2 aER) (f : aW → ℝ)
    (hbf : b =ᵐ[aER] f) :
    js5 hε hR hσ b =ᵐ[volume.restrict (Icc ε R)]
      fun r => f (Proofs.lT.lO (σ * (2 * aUq r))) := by
  apply (js6 hε hR hσ b).trans
  have ha : Measurable (fun r => σ * (2 * aUq r)) :=
    (continuous_const.mul (continuous_const.mul
      (Real.continuous_arccos.comp (continuous_id.div_const 2)))).measurable
  exact ae_of_ae_map ha.aemeasurable
    (ae_mono (jtf hε hR hσ)
      (ae_of_ae_map Proofs.lT.aDi.continuous.measurable.aemeasurable hbf))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Complex
open scoped Topology
namespace PoincareMT
def bAc (θ : ℝ) : aW ≃ₗᵢ[ℝ] aW :=
  (orthonormalBasisOneI.repr.symm.trans (_root_.rotation (Circle.exp θ))).trans
    orthonormalBasisOneI.repr
private theorem opx (t : ℝ) :
    Proofs.lT.lO t = orthonormalBasisOneI.repr (Circle.exp t : ℂ) := by
  ext i
  fin_cases i <;> simp [Proofs.lT.lO, Circle.coe_exp, Complex.exp_mul_I,
    orthonormalBasisOneI_repr_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
theorem gth (θ t : ℝ) :
    bAc θ (Proofs.lT.lO t) = Proofs.lT.lO (θ + t) := by
  rw [opx t, opx (θ + t)]
  simp only [bAc, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, rotation_apply, Circle.exp_add,
    Circle.coe_mul]
theorem h5K (θ : ℝ) :
    MeasurePreserving (bAc θ) (volume.restrict n7)
      (volume.restrict n7) := by
  have hp : (bAc θ) ⁻¹' n7 = n7 := by
    ext z
    simp only [mem_preimage, n7, mem_closedBall_zero_iff,
      LinearIsometryEquiv.norm_map]
  have h := (bAc θ).measurePreserving.restrict_preimage
    (show MeasurableSet n7 from Metric.isClosed_closedBall.measurableSet)
  simpa only [hp] using h
private theorem opy : Function.Periodic Proofs.lT.lO (2 * Real.pi) := by
  intro t
  ext i
  fin_cases i <;> simp [Proofs.lT.lO, Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem h5H (θ : ℝ) :
    MeasurePreserving (bAc θ) aER aER := by
  let T : ℝ := 2 * Real.pi
  let : Fact (0 < T) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  let f : Qr T → aW := opy.lift
  have hf : Ql f := by
    unfold f Function.Periodic.lift
    exact Proofs.lT.aDi.continuous.quotient_liftOn' _
  have hq : MeasurePreserving (fun t : ℝ => (t : Qr T))
      (volume.restrict (Icc (-Real.pi) Real.pi)) volume := by
    have h := AddCircle.measurePreserving_mk T (-Real.pi)
    have he : -Real.pi + T = Real.pi := by dsimp only [T]; ring
    rw [he] at h
    have hm : volume.restrict (Icc (-Real.pi) Real.pi) =
        volume.restrict (Ioc (-Real.pi) Real.pi) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hm]
    exact h
  have hbase : Measure.map f volume = aER := by
    rw [← hq.map_eq, Measure.map_map hf.measurable hq.measurable]
    rfl
  have hact : (bAc θ) ∘ f = f ∘ (fun s : Qr T => (θ : Qr T) + s) := by
    funext s
    induction s using Quotient.inductionOn' with
    | h t =>
      change bAc θ (Proofs.lT.lO t) =
        opy.lift ((θ : Qr T) + (t : Qr T))
      rw [← AddCircle.coe_add, Function.Periodic.lift_coe]
      exact gth θ t
  refine ⟨(bAc θ).continuous.measurable, ?_⟩
  rw [← hbase, Measure.map_map (bAc θ).continuous.measurable hf.measurable,
    hact, ← Measure.map_map hf.measurable
      (show Measurable (fun s : AddCircle T => (θ : AddCircle T) + s) from by fun_prop),
    (measurePreserving_add_left (volume : Measure (AddCircle T)) (θ : AddCircle T)).map_eq]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Topology SchwartzMap ContDiff InnerProductSpace LineDeriv
namespace PoincareMT
open b99 bFo
private theorem h5F {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (w : Lp ℝ 2 (volume : Measure aW)) (f : aW → ℝ)
    (hw : w =ᵐ[volume] n7.indicator f) :
    c9K r hr w =ᵐ[volume.restrict n7] fun z => f (r • z) := by
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hcomp : (fun z => w (r • z)) =ᵐ[volume.restrict n7]
      fun z => n7.indicator f (r • z) := ae_restrict_of_ae
    ((Measure.quasiMeasurePreserving_smul volume hrpos.ne').ae hw)
  filter_upwards [h5G r hr w, hcomp,
    ae_restrict_mem (show MeasurableSet n7 from measurableSet_closedBall)]
    with z hz hc aj9
  rw [hz, hc, indicator_of_mem]
  apply mem_closedBall_zero_iff.mpr
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp aj9) hrpos.le).trans
    (by simpa only [mul_one] using hr1)
set_option maxHeartbeats 1600000 in
private theorem tZV
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))}
    (htrace : bvq u d b)
    (Zu : Lp ℝ 2 (volume : Measure aW))
    (Zd : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (hZu : Zu =ᵐ[volume] n7.indicator (u : aW → ℝ))
    (hZd : ∀ i, Zd i =ᵐ[volume] n7.indicator (d i : aW → ℝ))
    {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) {eps : ℝ} (oQ : 0 < eps) :
    ∃ (f : aW → ℝ) (A : Lp ℝ 2 (volume.restrict n7))
      (B : Fin 2 → Lp ℝ 2 (volume.restrict n7)),
      Qh ℝ ∞ f ∧ (A =ᵐ[volume.restrict n7] f) ∧
      (∀ i, B i =ᵐ[volume.restrict n7]
        fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) ∧
      dist A (c9K r hr Zu) < eps ∧
      ∀ i, dist (B i) (r • c9K r hr (Zd i)) < eps := by
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  let theta : ContDiffBump (0 : aW) :=
    { rIn := (r + 1) / 2
      rOut := (r + 3) / 4
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let θ : 𝓢(aW, ℝ) := theta.hasCompactSupport.toSchwartzMap theta.contDiff
  have hsupport : tsupport θ ⊆ ball (0 : aW) 1 := by
    change tsupport theta ⊆ _
    rw [theta.tsupport_eq]
    apply closedBall_subset_ball
    dsimp only [theta]
    linarith
  have hθ (z : aW) (hz : z ∈ n7) :
      θ (r • z) = 1 ∧ fderiv ℝ θ (r • z) = 0 := by
    have hnorm : ‖r • z‖ < theta.rIn := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
      have hh := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hrpos.le
      dsimp only [theta]
      nlinarith
    have heq : (θ : aW → ℝ) =ᶠ[𝓝 (r • z)] fun _ => 1 :=
      theta.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.mpr hnorm)
    refine ⟨heq.eq_of_nhds, ?_⟩
    rw [heq.fderiv_eq]
    exact fderiv_const_apply (1 : ℝ)
  obtain ⟨U, D, hU, hD, aaj⟩ := ooZ htrace θ hsupport
  let T := c9K r hr
  have hTU : T U = T Zu := by
    apply Lp.ext
    filter_upwards [h5F hr hr1.le U _ hU,
      h5F hr hr1.le Zu _ hZu,
      ae_restrict_mem (show MeasurableSet n7 from measurableSet_closedBall)]
      with z hu hz aj9
    rw [hu, hz, (hθ z aj9).1, one_mul]
  have hTD (i : Fin 2) : T (D i) = T (Zd i) := by
    apply Lp.ext
    filter_upwards [h5F hr hr1.le (D i) _ (hD i),
      h5F hr hr1.le (Zd i) _ (hZd i),
      ae_restrict_mem (show MeasurableSet n7 from measurableSet_closedBall)]
      with z hd hz aj9
    rw [hd, hz, (hθ z aj9).1, (hθ z aj9).2]
    simp only [one_mul, zero_apply, zero_mul, add_zero]
  have hpair (i : Fin 2) (test : 𝓢(aW, ℝ)) :
      ⟪D i, test.toLp 2 volume⟫_ℝ = -(∫ z, U z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
    have hh := aaj i test
    rw [bLz U] at hh
    exact hh
  let delta (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hdelta (k : ℕ) : 0 < delta k := by dsimp only [delta]; positivity
  have aPB : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (k : ℕ) (z : aW) := aW5 (hdelta k) U (r • z)
  let A (k : ℕ) := T (bCt (hdelta k) U)
  let B (k : ℕ) (i : Fin 2) := r • T (bCt (hdelta k) (D i))
  have jg : Qh ℝ ∞ (fun z : aW => r • z) :=
    contDiff_id.const_smul r
  have hf (k : ℕ) : Qh ℝ ∞ (f k) := by
    exact (eqm (hdelta k) U).comp jg
  have hdf (k : ℕ) (z : aW) (i : Fin 2) :
      fderiv ℝ (f k) z (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        r * aW5 (hdelta k) (D i) (r • z) := by
    have hmd := (eqm (hdelta k) U).differentiable (by simp)
    have hd := (hmd (r • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul r)
    have b4M : fderiv ℝ (f k) z =
        (fderiv ℝ (aW5 (hdelta k) U) (r • z)).comp
          (r • ContinuousLinearMap.id ℝ aW) := by
      simpa only [f, Function.comp_def, id_eq] using hd.fderiv
    rw [b4M, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul,
      fJn (hdelta k) U (D i) _ (hpair i)]
    rfl
  have hcomp {v w : aW → ℝ} (hvw : v =ᵐ[volume] w) :
      (fun z => v (r • z)) =ᵐ[volume.restrict n7] fun z => w (r • z) :=
    ae_restrict_of_ae ((Measure.quasiMeasurePreserving_smul volume hrpos.ne').ae hvw)
  have hA (k : ℕ) : A k =ᵐ[volume.restrict n7] f k :=
    (h5G r hr _).trans (hcomp (c9H (hdelta k) U))
  have hB (k : ℕ) (i : Fin 2) : B k i =ᵐ[volume.restrict n7]
      fun z => fderiv ℝ (f k) z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    filter_upwards [Lp.coeFn_smul r (T (bCt (hdelta k) (D i))),
      (h5G r hr _).trans
        (hcomp (c9H (hdelta k) (D i)))] with z hs hd
    rw [hs, Pi.smul_apply, hd, hdf]
    rfl
  have a0q : Tendsto A atTop (𝓝 (T Zu)) := by
    rw [← hTU]
    exact (T.continuous.tendsto U).comp (dzU delta hdelta aPB U)
  have a7x (i : Fin 2) : Tendsto (fun k => B k i) atTop (𝓝 (r • T (Zd i))) := by
    rw [← hTD i]
    exact tendsto_const_nhds.smul ((T.continuous.tendsto (D i)).comp
      (dzU delta hdelta aPB (D i)))
  have hAe : ∀ᶠ k in atTop, dist (A k) (T Zu) < eps :=
    a0q.eventually (ball_mem_nhds _ oQ)
  have hBe : ∀ᶠ k in atTop, ∀ i, dist (B k i) (r • T (Zd i)) < eps :=
    Filter.eventually_all.mpr (fun i => (a7x i).eventually (ball_mem_nhds _ oQ))
  obtain ⟨k, hkA, hkB⟩ := (hAe.and hBe).exists
  exact ⟨f k, A k, B k, hf k, hA k, hB k, hkA, hkB⟩
theorem tZX
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))}
    (htrace : bvq u d b) :
    ∃ (f : ℕ → aW → ℝ)
      (A : ℕ → Lp ℝ 2 (volume.restrict n7))
      (B : ℕ → Fin 2 → Lp ℝ 2 (volume.restrict n7)),
      (∀ n, Qh ℝ ∞ (f n)) ∧
      (∀ n, A n =ᵐ[volume.restrict n7] f n) ∧
      (∀ n i, B n i =ᵐ[volume.restrict n7]
        fun z => fderiv ℝ (f n) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) ∧
      Tendsto A atTop (𝓝 u) ∧ ∀ i, Tendsto (fun n => B n i) atTop (𝓝 (d i)) := by
  classical
  have hs : Qv n7 := measurableSet_closedBall
  let extend (w : Lp ℝ 2 (volume.restrict n7)) :
      Lp ℝ 2 (volume : Measure aW) :=
    ((memLp_indicator_iff_restrict hs).mpr (Lp.memLp w)).toLp
      (n7.indicator (w : aW → ℝ))
  have bLA (w : Lp ℝ 2 (volume.restrict n7)) :
      extend w =ᵐ[volume] n7.indicator (w : aW → ℝ) := MemLp.coeFn_toLp _
  have arT (w : Lp ℝ 2 (volume.restrict n7)) :
      c9K 1 (by norm_num) (extend w) = w := by
    apply Lp.ext
    simpa only [one_smul] using
      h5F (by norm_num) le_rfl (extend w) _ (bLA w)
  let r (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 3)
  have hr (n : ℕ) : 1 / 2 ≤ r n := by
    have hi : 1 / ((n : ℝ) + 3) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity : 0 < (n : ℝ) + 3) (by norm_num : (0 : ℝ) < 2)]
      linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    dsimp only [r]
    linarith
  have hr1 (n : ℕ) : r n < 1 := by
    dsimp only [r]
    have hp : 0 < 1 / ((n : ℝ) + 3) := by positivity
    linarith
  have bOW : Tendsto r atTop (𝓝 1) := by
    have hh := (tendsto_add_atTop_iff_nat 3).2
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [r, Nat.cast_add, Nat.cast_ofNat, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub hh
  let eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have oQ (n : ℕ) : 0 < eps n := by dsimp only [eps]; positivity
  have bfj : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f A B hf hA hB eMg k4e using fun n =>
    tZV htrace (extend u) (fun i => extend (d i))
      (bLA u) (fun i => bLA (d i)) (hr n) (hr1 n) (oQ n)
  refine ⟨f, A, B, hf, hA, hB, ?_, ?_⟩
  · have hlim := oo0 r hr bOW (extend u)
    rw [arT] at hlim
    apply hlim.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ bfj
    intro n
    rw [dist_comm]
    exact (eMg n).le
  · intro i
    have hlim := bOW.smul (oo0 r hr bOW (extend (d i)))
    rw [arT, one_smul] at hlim
    apply hlim.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ bfj
    intro n
    rw [dist_comm]
    exact (k4e n i).le
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem tVR (g : RiemannianMetric n M)
    (f : aW → M) (p : aW) :
    abV g f p ≤
      g.cV (f p) (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) *
        g.cV (f p) (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let u := mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let v := mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have aeW : abV g f p = Proofs.lT.bOf u v := by
    unfold abV xZ Proofs.lT.bOf
    dsimp only
    erw [Matrix.det_fin_two]
    change Real.sqrt (max 0 (inner ℝ u u * inner ℝ v v - inner ℝ u v * inner ℝ v u)) = _
    rw [real_inner_comm v u, pow_two]
  rw [aeW]
  exact Proofs.lT.g8l u v
variable {a b : ℝ} {F : bY n M (Set.Icc a b)}
theorem tVS {c : ℝ → ℝ → M} (hc : aeE F c)
    {s t : ℝ} (has : a < s) (hst : s ≤ t) (htb : t < b) (x y : ℝ) :
    abV (F.metric (s + (t - s) * Real.smoothTransition y))
        (d52 c s t) (g8 x y) ≤
      ((t - s) * deriv Real.smoothTransition y) *
        ah2 F c (s + (t - s) * Real.smoothTransition y) x *
          oc F c (s + (t - s) * Real.smoothTransition y) x := by
  let tau := s + (t - s) * Real.smoothTransition y
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric tau).toRiemannianMetric⟩
  have h := tVR (F.metric tau) (d52 c s t)
    (g8 x y)
  rw [tVT hc has hst htb,
    tVU hc has hst htb] at h
  change _ ≤ ‖jV (n := n) (fun r => c r tau) x‖ *
    ‖((t - s) * deriv Real.smoothTransition y) • adK F c tau x‖ at h
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.ons hst y)] at h
  change _ ≤ ((t - s) * deriv Real.smoothTransition y) *
    ‖adK F c tau x‖ * ‖jV (n := n) (fun r => c r tau) x‖
  exact h.trans_eq (by ring)
theorem tVV {K0 K1 K2 : ℝ}
    (bounds : awg F K0 K1 K2) (hK2 : 0 ≤ K2)
    {c : ℝ → ℝ → M} (hc : aeE F c)
    {s t q : ℝ} (has : a < s) (hst : s ≤ t) (htb : t < b)
    (hq : q ∈ Set.Icc a b) (x y : ℝ) :
    abV (F.metric q) (d52 c s t) (g8 x y) ≤
      Real.exp ((2 * K2) * (b - a)) *
        (((t - s) * deriv Real.smoothTransition y) *
          ah2 F c (s + (t - s) * Real.smoothTransition y) x *
            oc F c (s + (t - s) * Real.smoothTransition y) x) := by
  let tau := s + (t - s) * Real.smoothTransition y
  have kB : tau ∈ Set.Icc a b :=
    ⟨has.le.trans (eqa hst y).1, (eqa hst y).2.trans htb.le⟩
  have hdist : |q - tau| ≤ b - a := abs_le.mpr ⟨by linarith [kB.2, hq.1],
    by linarith [kB.1, hq.2]⟩
  have hexp : Real.exp ((2 * K2) * |q - tau|) ≤ Real.exp ((2 * K2) * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num) hK2))
  have hnonneg : 0 ≤ ((t - s) * deriv Real.smoothTransition y) *
      ah2 F c tau x * oc F c tau x :=
    mul_nonneg (mul_nonneg (Real.ons hst y)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact (onu F bounds kB hq (d52 c s t)
    (g8 x y)).trans
      ((mul_le_mul_of_nonneg_left (tVS hc has hst htb x y)
        (Real.exp_nonneg _)).trans (mul_le_mul_of_nonneg_right hexp hnonneg))
end PoincareMT
end
section
open Set MeasureTheory Filter
open scoped intervalIntegral
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
  {E : Type*} [Qp E] [NormedSpace ℝ E] [Jb E]
theorem tEp
    {σ t ν A B C : ℝ} (hσ : 0 < σ) (hσt : σ ≤ t) (hν : 0 < ν)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h h₁ h₂ aFr F F₁ G : ℝ → C(AddCircle L, E))
    (hh : ContinuousOn h (Icc σ t)) (hh₁ : ContinuousOn h₁ (Icc σ t))
    (hh₂ : ContinuousOn h₂ (Icc σ t)) (dOF : ContinuousOn aFr (Icc σ t))
    (hx : ∀ r ∈ Icc σ t, ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => h r (y : AddCircle L)) (h₁ r (x : AddCircle L)) x)
    (hxx : ∀ r ∈ Icc σ t, ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => h₁ r (y : AddCircle L)) (h₂ r (x : AddCircle L)) x)
    (htime : ∀ r ∈ Ioo σ t, ∀ x : ℝ,
      HasDerivAt (fun s => h s (x : AddCircle L)) (aFr r (x : AddCircle L)) r)
    (hF : ∀ r ∈ Ioo σ t, ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => F r (y : AddCircle L)) (F₁ r (x : AddCircle L)) x)
    (boc : ∀ r ∈ Ioo σ t, aFr r - ν • h₂ r = F₁ r + G r)
    (bEy : ∀ r ∈ Ioo σ t, ‖F r‖ ≤ A * Real.sqrt r)
    (buS : ∀ r ∈ Ioo σ t, ‖G r‖ ≤ B + C / Real.sqrt r) :
    let Cν := (∫ z : ℝ, ‖(-2 * z) * aKa 1 z‖) / (2 * Real.sqrt ν)
    ‖h t - aJI (ν * (t - σ)) (h σ)‖ ≤
      (2 * Cν * A + B) * t + 2 * C * Real.sqrt t := by
  dsimp only
  let D := ∫ z : ℝ, ‖(-2 * z) * aKa 1 z‖
  let Cν := D / (2 * Real.sqrt ν)
  let R : ℝ → C(AddCircle L, E) := fun r =>
    aJI (ν * (t - r)) (aFr r - ν • h₂ r)
  let M : ℝ → ℝ := fun r =>
    (Cν * A * Real.sqrt t) * (t - r) ^ (-(1 / 2 : ℝ)) +
      B + C * r ^ (-(1 / 2 : ℝ))
  have hD : 0 ≤ D := integral_nonneg fun _ => norm_nonneg _
  have hCν : 0 ≤ Cν := div_nonneg hD (by positivity)
  have ht : 0 < t := hσ.trans_le hσt
  have hpow (r : ℝ) (hr : 0 ≤ r) : r ^ (-(1 / 2 : ℝ)) = (Real.sqrt r)⁻¹ := by
    rw [Real.rpow_neg hr, ← Real.sqrt_eq_rpow]
  have hpoint (r : ℝ) (hr : r ∈ Ioo σ t) : ‖R r‖ ≤ M r := by
    have hr0 : 0 < r := hσ.trans hr.1
    have dzc : 0 < t - r := sub_pos.mpr hr.2
    have hcoef : D / (2 * Real.sqrt (ν * (t - r))) = Cν / Real.sqrt (t - r) := by
      rw [Real.sqrt_mul hν.le]
      dsimp only [Cν]
      ring
    have oR := (oia
      (mul_pos hν dzc) (F r) (F₁ r) (hF r hr)).2
    have ate := (hZ6 (G r)).1 (ν * (t - r))
    change ‖aJI (ν * (t - r)) (F₁ r)‖ ≤
      (D / (2 * Real.sqrt (ν * (t - r)))) * ‖F r‖ at oR
    rw [hcoef] at oR
    calc
      ‖R r‖ = ‖aJI (ν * (t - r)) (F₁ r) +
          aJI (ν * (t - r)) (G r)‖ := by
        dsimp only [R]
        rw [boc r hr, map_add]
      _ ≤ ‖aJI (ν * (t - r)) (F₁ r)‖ +
          ‖aJI (ν * (t - r)) (G r)‖ := norm_add_le _ _
      _ ≤ (Cν / Real.sqrt (t - r)) * ‖F r‖ + ‖G r‖ := add_le_add oR ate
      _ ≤ (Cν / Real.sqrt (t - r)) * (A * Real.sqrt r) +
          (B + C / Real.sqrt r) :=
        add_le_add (mul_le_mul_of_nonneg_left (bEy r hr) (by positivity)) (buS r hr)
      _ ≤ (Cν / Real.sqrt (t - r)) * (A * Real.sqrt t) +
          (B + C / Real.sqrt r) := by
        gcongr
        exact hr.2.le
      _ = M r := by
        dsimp only [M]
        rw [hpow (t - r) dzc.le, hpow r hr0.le]
        ring
  have hp1 : IntervalIntegrable (fun r : ℝ => (t - r) ^ (-(1 / 2 : ℝ))) volume σ t := by
    simpa only [sub_zero, sub_sub_cancel] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - σ)
        (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left t).symm
  have hp2 : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume σ t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hM : IntervalIntegrable M volume σ t :=
    ((hp1.const_mul _).add intervalIntegrable_const).add (hp2.const_mul _)
  have hnorm : ‖∫ r in σ..t, R r‖ ≤ ∫ r in σ..t, M r :=
    intervalIntegral.norm_integral_le_of_norm_le hσt (by
      filter_upwards [volume.ae_ne t] with r hrt
      intro hr
      exact hpoint r ⟨hr.1, lt_of_le_of_ne hr.2 hrt⟩) hM
  have tMU : (∫ r in σ..t, (t - r) ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt (t - σ) := by
    rw [intervalIntegral.integral_comp_sub_left
      (f := fun r : ℝ => r ^ (-(1 / 2 : ℝ))) t, sub_self,
      integral_rpow (Or.inl (by norm_num))]
    norm_num [← Real.sqrt_eq_rpow]
    ring
  have tMV : (∫ r in σ..t, r ^ (-(1 / 2 : ℝ))) =
      2 * (Real.sqrt t - Real.sqrt σ) := by
    rw [integral_rpow (Or.inl (by norm_num))]
    norm_num [← Real.sqrt_eq_rpow]
    ring
  have hMI : (∫ r in σ..t, M r) =
      2 * Cν * A * Real.sqrt t * Real.sqrt (t - σ) +
        B * (t - σ) + 2 * C * (Real.sqrt t - Real.sqrt σ) := by
    dsimp only [M]
    rw [intervalIntegral.integral_add
      ((hp1.const_mul _).add intervalIntegrable_const) (hp2.const_mul _),
      intervalIntegral.integral_add (hp1.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, tMU, tMV]
    simp only [smul_eq_mul]
    ring
  have fO : 2 * Cν * A * Real.sqrt t * Real.sqrt (t - σ) ≤ 2 * Cν * A * t := by
    calc
      _ ≤ 2 * Cν * A * Real.sqrt t * Real.sqrt t := by
        gcongr
        exact sub_le_self t hσ.le
      _ = _ := by rw [mul_assoc, ← sq, Real.sq_sqrt ht.le]
  have kJ : B * (t - σ) ≤ B * t :=
    mul_le_mul_of_nonneg_left (sub_le_self t hσ.le) hB
  have apq : 2 * C * (Real.sqrt t - Real.sqrt σ) ≤ 2 * C * Real.sqrt t :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) (by positivity)
  have tMW := tMO hσt hν
    h h₁ h₂ aFr hh hh₁ hh₂ dOF hx hxx htime (t := t) ⟨hσt, le_rfl⟩
  have heq : h t - aJI (ν * (t - σ)) (h σ) = ∫ r in σ..t, R r := by
    rw [tMW]
    dsimp only [R]
    abel
  change ‖h t - aJI (ν * (t - σ)) (h σ)‖ ≤
    (2 * Cν * A + B) * t + 2 * C * Real.sqrt t
  rw [heq]
  exact hnorm.trans (hMI.le.trans (by nlinarith only [fO, kJ, apq]))
end PoincareMT.u9
end
section
open Set
open scoped Topology
namespace PoincareMT.u9
theorem tEu
    {L : ℝ} [Fact (0 < L)] {E : Type*} [Qp E]
    [NormedSpace ℝ E] [Jb E]
    {K : Set C(Qr L, E)} (hK : Qq K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, |τ| < δ → ∀ f ∈ K,
      ‖aJI τ f - f‖ < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D : ℝ × K → C(Qr L, E) :=
    fun p => aJI p.1 p.2.1 - p.2.1
  have hD : Ql D :=
    (hV9.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sub
      (continuous_subtype_val.comp continuous_snd)
  have hzero (f : K) : D (0, f) ∈ Metric.ball (0 : C(Qr L, E)) ε := by
    simpa only [D, (hZ6 f.1).2.1, sub_self,
      Metric.mem_ball, dist_self] using hε
  obtain ⟨δ, hδ, iJ⟩ := jp7 hD Metric.isOpen_ball hzero
  refine ⟨δ, hδ, fun τ hτ f hf => ?_⟩
  simpa only [D, Metric.mem_ball, dist_zero_right] using
    iJ τ (by simpa only [Real.dist_eq, sub_zero] using hτ) ⟨f, hf⟩
end PoincareMT.u9
end
section
open MeasureTheory AddCircle Filter
open scoped NNReal ENNReal Topology
namespace PoincareMT.u9
theorem ofL
    {L : ℝ} [Fact (0 < L)]
    {E : Type*} [Qp E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : ℕ → C(Qr L, E)) {k : ℝ≥0}
    (hL2 : CauchySeq (fun j =>
      ContinuousMap.toLp 2 (haarAddCircle (T := L)) ℝ (f j)))
    (zO : ∀ j, LipschitzWith k (fun x : ℝ => f j (x : Qr L))) :
    CauchySeq f := by
  classical
  have bKX (g : ℕ → C(Qr L, ℂ)) (r : ℝ≥0)
      (hLp : CauchySeq (fun j => ContinuousMap.toLp 2 haarAddCircle ℝ (g j)))
      (hG : ∀ j, LipschitzWith r (fun x : ℝ => g j (x : Qr L))) :
      CauchySeq g := by
    have hscalar (u : C(Qr L, ℂ)) :
        ContinuousMap.toLp 2 haarAddCircle ℝ u = ContinuousMap.toLp 2 haarAddCircle ℂ u := by
      apply Lp.ext
      exact (ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) u).trans
        (ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℂ) u).symm
    have tL5 : CauchySeq (fun j => ContinuousMap.toLp 2 haarAddCircle ℂ (g j)) := by
      simpa only [hscalar] using hLp
    apply Metric.cauchySeq_iff.mpr
    intro eps oQ
    let C : ℝ := (r : ℝ) * ∫ z : ℝ, ‖(-2 * z) * aKa 1 z‖
    have hC : 0 ≤ C := mul_nonneg r.coe_nonneg (integral_nonneg fun _ => norm_nonneg _)
    let d : ℝ := eps / (8 * (C + 1))
    have hd : 0 < d := by dsimp [d]; positivity
    have b4M : 8 * (C + 1) * d = eps := by
      dsimp [d]
      field_simp
    have yJ : C * Real.sqrt (d ^ 2) < eps / 4 := by
      rw [Real.sqrt_sq hd.le]
      nlinarith [mul_nonneg hC hd.le]
    have htime : 0 < d ^ 2 := sq_pos_of_pos hd
    have hsmooth := (fc9 (L := L) (d ^ 2) htime).lipschitz.cauchySeq_comp tL5
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsmooth (eps / 2) (by positivity)
    refine ⟨N, fun j hj m hm => ?_⟩
    have hleft := (k0r (g j) (hG j)
      (sq_nonneg d)).trans_lt yJ
    have hright := (k0r (g m) (hG m)
      (sq_nonneg d)).trans_lt yJ
    have hmid : dist (aJI (d ^ 2) (g j))
        (aJI (d ^ 2) (g m)) < eps / 2 := by
      simpa only [Function.comp_def, oi8] using hN j hj m hm
    rw [← dist_eq_norm] at hleft hright
    have tL6 := dist_triangle (g j) (aJI (d ^ 2) (g j)) (g m)
    have tL7 := dist_triangle (aJI (d ^ 2) (g j))
      (aJI (d ^ 2) (g m)) (g m)
    rw [dist_comm (aJI (d ^ 2) (g j)) (g j)] at hleft
    linarith
  let Q := (Module.finBasis ℝ E).equivFunL
  let A (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj i).comp Q.toContinuousLinearMap)
  let g (i : Fin (Module.finrank ℝ E)) (j : ℕ) : C(Qr L, ℂ) :=
    (A i).compLeftContinuous ℝ (Qr L) (f j)
  have hmap (i : Fin (Module.finrank ℝ E)) (j : ℕ) :
      (A i).compLpL 2 haarAddCircle (ContinuousMap.toLp 2 haarAddCircle ℝ (f j)) =
        ContinuousMap.toLp 2 haarAddCircle ℝ (g i j) := by
    apply Lp.ext
    filter_upwards [(A i).coeFn_compLpL (ContinuousMap.toLp 2 haarAddCircle ℝ (f j)),
      ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (f j),
      ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (g i j)] with x hx hy hz
    rw [hx, hy, hz]
    rfl
  have jU (i : Fin (Module.finrank ℝ E)) : CauchySeq (g i) := by
    apply bKX (g i) (‖A i‖₊ * k)
    · have h := ((A i).compLpL 2 haarAddCircle).lipschitz.cauchySeq_comp hL2
      simpa only [Function.comp_def, hmap] using h
    · intro j
      exact (A i).lipschitz.comp (zO j)
  apply Metric.cauchySeq_iff.mpr
  intro eps oQ
  let B : ℝ := ‖Q.symm.toContinuousLinearMap‖
  have hB : 0 ≤ B := norm_nonneg _
  let d : ℝ := eps / (2 * (B + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have b4M : 2 * (B + 1) * d = eps := by dsimp [d]; field_simp
  have cQ : B * d < eps := by nlinarith [mul_nonneg hB hd.le]
  choose N hN using fun i => Metric.cauchySeq_iff.mp (jU i) d hd
  refine ⟨Finset.univ.sup N, fun j hj m hm => ?_⟩
  have hpoint (x : Qr L) : ‖Q (f j x - f m x)‖ ≤ d := by
    apply (pi_norm_le_iff_of_nonneg hd.le).mpr
    intro i
    have hni : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
    have hi := hN i j (hni.trans hj) m (hni.trans hm)
    rw [dist_eq_norm] at hi
    calc
      _ = ‖(g i j - g i m) x‖ := by
        change ‖Q (f j x - f m x) i‖ =
          ‖((Q (f j x) i : ℝ) : ℂ) - ((Q (f m x) i : ℝ) : ℂ)‖
        rw [← Complex.ofReal_sub, Complex.norm_real, map_sub]
        rfl
      _ ≤ ‖g i j - g i m‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ d := hi.le
  have hnorm : ‖f j - f m‖ ≤ B * d := by
    apply (ContinuousMap.norm_le _ (mul_nonneg hB hd.le)).mpr
    intro x
    change ‖f j x - f m x‖ ≤ _
    calc
      _ = ‖Q.symm (Q (f j x - f m x))‖ := by rw [Q.symm_apply_apply]
      _ ≤ B * ‖Q (f j x - f m x)‖ := Q.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ B * d := mul_le_mul_of_nonneg_left (hpoint x) hB
  exact (by simpa only [dist_eq_norm] using hnorm.trans_lt cQ)
end PoincareMT.u9
end
section
open Set Filter MeasureTheory AddCircle
open scoped Topology ContDiff NNReal
namespace PoincareMT.u9
theorem tEb
    {P a b : ℝ} [Fact (0 < P)] (hab : a < b)
    (psi : ℕ → ℝ → ℝ → ℝ) (w : ℕ → ℝ → C(AddCircle P, ℝ))
    (aad : ∀ j, ContDiffOn ℝ 1 (Function.uncurry (psi j)) (Icc a b ×ˢ univ))
    (hshift : ∀ j t, t ∈ Icc a b → ∀ x, psi j t (x + P) = psi j t x + P)
    (hw : ∀ j, ContinuousOn (w j) (Ioo a b))
    (htime : ∀ j t, t ∈ Ioo a b → ∀ x,
      HasDerivAt (fun r => psi j r x) (w j t (psi j t x : AddCircle P)) t)
    {ell B U : ℝ} (hell : 0 < ell) (hB : 0 ≤ B)
    (hjac : ∀ j t, t ∈ Icc a b → ∀ x, ell ≤ deriv (psi j t) x)
    (dMr : ∀ j t, t ∈ Ioo a b →
      ‖ContinuousMap.toLp 2 haarAddCircle ℝ (w j t)‖ ≤ B)
    (j4 : ∀ j t, t ∈ Icc a b → ∀ x, deriv (psi j t) x ≤ U)
    (z5 : ∀ j x, psi j a x = x) :
    ∃ (sigma : ℕ → ℕ) (d : ℝ → C(AddCircle P, ℝ)),
      StrictMono sigma ∧ ContinuousOn d (Icc a b) ∧ d a = 0 ∧
      let phi : ℝ → ℝ → ℝ := fun t x => x + d t (x : AddCircle P)
      ContinuousOn (Function.uncurry phi) (Icc a b ×ˢ univ) ∧
      (∀ t ∈ Icc a b, ∀ x, phi t (x + P) = phi t x + P) ∧
      (∀ t ∈ Icc a b, ∀ x y, x ≤ y →
        ell * (y - x) ≤ phi t y - phi t x ∧
          phi t y - phi t x ≤ U * (y - x)) ∧
      ∀ eps > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ t ∈ Icc a b, ∀ x : ℝ,
        |psi (sigma j) t x - phi t x| < eps := by
  classical
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hP : 0 < P := Fact.out
  have hU : 0 ≤ U := hell.le.trans ((hjac 0 a ha 0).trans (j4 0 a ha 0))
  let k : ℝ≥0 := ⟨U + 1, by positivity⟩
  let C := Real.sqrt ell⁻¹ * B
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hB
  obtain ⟨D, V, hDc, bvi, _hVc, _hVval, _hDder, _hVbound, hL2⟩ :=
    ofo hab psi w aad hshift hw htime hell hB hjac dMr
  let T : C(AddCircle P, ℝ) →L[ℝ] Lp ℝ 2 (haarAddCircle (T := P)) :=
    ContinuousMap.toLp 2 haarAddCircle ℝ
  have asP (j : ℕ) : D j a = 0 := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [bvi j a ha x, z5 j x, sub_self]
    rfl
  have sO (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : ContDiff ℝ 1 (psi j t) :=
    (aad j).comp_contDiff (f := fun x : ℝ => (t, x))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)
  have zO (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      LipschitzWith k (fun x : ℝ => D j t (x : AddCircle P)) := by
    have hl : LipschitzWith (⟨U, hU⟩ : ℝ≥0) (psi j t) :=
      lipschitzWith_of_nnnorm_deriv_le ((sO j t ht).differentiable (by norm_num))
        (fun x => by
          change ‖deriv (psi j t) x‖ ≤ U
          rw [Real.norm_eq_abs, abs_of_nonneg (hell.le.trans (hjac j t ht x))]
          exact j4 j t ht x)
    have heq : (fun x : ℝ => D j t (x : AddCircle P)) = fun x => psi j t x - x :=
      funext (bvi j t ht)
    rw [heq]
    exact hl.sub LipschitzWith.id
  let G := ∫ z : ℝ, ‖(-2 * z) * aKa 1 z‖
  have hG : 0 ≤ G := integral_nonneg fun _ => norm_nonneg _
  have alz (f : C(AddCircle P, ℝ)) {r : ℝ≥0}
      (hf : LipschitzWith r (fun x : ℝ => f (x : AddCircle P)))
      (tau : ℝ) (kB : 0 < tau) :
      ‖f‖ ≤ (r : ℝ) * G * Real.sqrt tau +
        ‖fc9 (L := P) tau kB‖ * ‖T f‖ := by
    let u : C(AddCircle P, ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle P) f
    have hfu : ‖f‖ ≤ ‖u‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro z
      have hz := ContinuousMap.norm_coe_le_norm u z
      change ‖(f z : ℂ)‖ ≤ ‖u‖ at hz
      simpa only [Complex.norm_real] using hz
    have hu : LipschitzWith r (fun x : ℝ => u (x : AddCircle P)) := by
      change LipschitzWith r (fun x : ℝ => (f (x : AddCircle P) : ℂ))
      simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitz.comp hf
    have hmap : Complex.ofRealCLM.compLpL 2 haarAddCircle (T f) =
        ContinuousMap.toLp 2 haarAddCircle ℂ u := by
      apply Lp.ext
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (T f),
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) f,
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℂ) u] with z hz hy hwz
      rw [hz, hy, hwz]
      rfl
    have hnorm : ‖ContinuousMap.toLp 2 haarAddCircle ℂ u‖ ≤ ‖T f‖ := by
      rw [← hmap]
      calc
        _ ≤ ‖Complex.ofRealCLM.compLpL 2 haarAddCircle‖ * ‖T f‖ :=
          (Complex.ofRealCLM.compLpL 2 haarAddCircle).le_opNorm _
        _ ≤ ‖Complex.ofRealCLM‖ * ‖T f‖ :=
          mul_le_mul_of_nonneg_right Complex.ofRealCLM.norm_compLpL_le (norm_nonneg _)
        _ = _ := by rw [Complex.ofRealCLM_norm, one_mul]
    have yJ := k0r u hu kB.le
    have hterm : ‖aJI tau u‖ ≤
        ‖fc9 (L := P) tau kB‖ * ‖T f‖ := by
      rw [← oi8 tau kB u]
      exact ((fc9 tau kB).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    have htri := norm_sub_le (aJI tau u)
      (aJI tau u - u)
    rw [sub_sub_cancel] at htri
    linarith only [hfu, htri, yJ, hterm]
  have tMJ : ∀ eps > 0, ∃ delta > 0, ∀ j s, s ∈ Icc a b →
      ∀ t, t ∈ Icc a b → |t - s| < delta → ‖D j t - D j s‖ < eps := by
    intro eps oQ
    let A := ((k + k : ℝ≥0) : ℝ) * G
    have hA : 0 ≤ A := mul_nonneg (k + k).coe_nonneg hG
    let q := eps / (4 * (A + 1))
    have hq : 0 < q := by dsimp only [q]; positivity
    have hqe : 4 * (A + 1) * q = eps := by dsimp only [q]; field_simp
    have cQ : A * Real.sqrt (q ^ 2) < eps / 2 := by
      rw [Real.sqrt_sq hq.le]
      nlinarith only [hqe, hq, mul_nonneg hA hq.le]
    let H := ‖fc9 (L := P) (q ^ 2) (sq_pos_of_pos hq)‖
    have hH : 0 ≤ H := norm_nonneg _
    let delta := eps / (4 * (H * C + 1))
    have hd : 0 < delta := by dsimp only [delta]; positivity
    have hde : 4 * (H * C + 1) * delta = eps := by dsimp only [delta]; field_simp
    have aEn : H * C * delta < eps / 2 := by
      nlinarith only [hde, hd, mul_nonneg (mul_nonneg hH hC) hd.le]
    refine ⟨delta, hd, ?_⟩
    intro j s hs t ht hst
    have h := alz (D j t - D j s) ((zO j t ht).sub (zO j s hs))
      (q ^ 2) (sq_pos_of_pos hq)
    have hnorm := hL2 j s hs t ht
    have hprod : H * ‖T (D j t - D j s)‖ ≤ H * C * delta := by
      calc
        _ ≤ H * (C * |t - s|) := mul_le_mul_of_nonneg_left hnorm hH
        _ ≤ H * (C * delta) := by gcongr
        _ = _ := (mul_assoc _ _ _).symm
    linarith only [h, hprod, cQ, aEn]
  let R := (k : ℝ) * G + ‖fc9 (L := P) 1 (by norm_num)‖ * C * (b - a)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have bfd (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : ‖D j t‖ ≤ R := by
    have h := alz (D j t) (zO j t ht) 1 (by norm_num)
    have hnorm := hL2 j a ha t ht
    rw [asP, sub_zero, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hnorm
    have hb : ‖T (D j t)‖ ≤ C * (b - a) :=
      hnorm.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hC)
    simp only [Real.sqrt_one, mul_one] at h
    apply h.trans
    dsimp only [R]
    rw [mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  let Q (j : ℕ) : C(Icc a b, C(AddCircle P, ℝ)) :=
    ⟨fun t => D j t, continuousOn_iff_continuous_domRestrict.mp (hDc j)⟩
  let X := ↥(Icc a b) × ↥(Icc (0 : ℝ) P)
  let f (j : ℕ) : C(X, ℝ) :=
    ⟨fun z => Q j z.1 (z.2.1 : AddCircle P),
      continuous_eval.comp ((Q j).continuous.comp continuous_fst |>.prodMk
        ((AddCircle.continuous_mk' P).comp (continuous_subtype_val.comp continuous_snd)))⟩
  have hmod : UniformEquicontinuous (fun j => (f j : X → ℝ)) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro eps oQ
    obtain ⟨delta, hd, hdt⟩ := tMJ (eps / 2) (by positivity)
    let eta := eps / (4 * ((k : ℝ) + 1))
    have jh : 0 < eta := by dsimp only [eta]; positivity
    have he : 4 * ((k : ℝ) + 1) * eta = eps := by dsimp only [eta]; field_simp
    refine ⟨min delta eta, lt_min hd jh, ?_⟩
    intro z y hzy j
    have ht : |(y.1 : ℝ) - (z.1 : ℝ)| < delta := by
      have h := (le_max_left (dist z.1 y.1) (dist z.2 y.2)).trans_lt hzy
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using h.trans_le (min_le_left _ _)
    have hx : |(z.2 : ℝ) - (y.2 : ℝ)| < eta := by
      have h := (le_max_right (dist z.1 y.1) (dist z.2 y.2)).trans_lt hzy
      simpa only [Subtype.dist_eq, Real.dist_eq] using h.trans_le (min_le_right _ _)
    have h1Q : dist (D j z.1 (z.2.1 : AddCircle P))
        (D j y.1 (z.2.1 : AddCircle P)) < eps / 2 := by
      have h := hdt j z.1 z.1.2 y.1 y.1.2 ht
      have hp := ContinuousMap.norm_coe_le_norm (D j y.1 - D j z.1) (z.2.1 : AddCircle P)
      rw [dist_comm]
      exact (by simpa only [dist_eq_norm, ContinuousMap.sub_apply] using hp.trans_lt h)
    have hsp : dist (D j y.1 (z.2.1 : AddCircle P))
        (D j y.1 (y.2.1 : AddCircle P)) < eps / 2 := by
      have h := (zO j y.1 y.1.2).dist_le_mul z.2.1 y.2.1
      rw [Real.dist_eq] at h
      have cQ : (k : ℝ) * eta < eps / 2 := by
        nlinarith only [he, jh, mul_nonneg k.coe_nonneg jh.le]
      exact h.trans_lt ((mul_le_mul_of_nonneg_left hx.le k.coe_nonneg).trans_lt cQ)
    change dist (D j z.1 (z.2.1 : AddCircle P)) (D j y.1 (y.2.1 : AddCircle P)) < eps
    have htri := dist_triangle (D j z.1 (z.2.1 : AddCircle P))
      (D j y.1 (z.2.1 : AddCircle P)) (D j y.1 (y.2.1 : AddCircle P))
    linarith only [htri, h1Q, hsp]
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  let fb (j : ℕ) : BoundedContinuousFunction X ℝ := e (f j)
  have bVS : Equicontinuous ((↑) : range fb → X → ℝ) := by
    intro z
    apply Metric.equicontinuousAt_iff.mpr
    intro eps oQ
    obtain ⟨delta, hd, hdt⟩ := Metric.uniformEquicontinuous_iff.mp hmod eps oQ
    refine ⟨delta, hd, ?_⟩
    intro y hy g
    obtain ⟨j, hj⟩ := g.property
    rw [← hj]
    exact hdt z y (by simpa only [dist_comm] using hy) j
  have hcompact : IsCompact (closure (range fb)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) R)
      (isCompact_closedBall 0 R) (range fb)
      (fun g z hg => by
        obtain ⟨j, rfl⟩ := hg
        change dist (D j z.1 (z.2.1 : AddCircle P)) 0 ≤ R
        rw [dist_zero_right]
        exact (ContinuousMap.norm_coe_le_norm _ _).trans (bfd j z.1 z.1.2)) bVS
  obtain ⟨g, _hg, sigma, oO, hconv⟩ := hcompact.tendsto_subseq
    (fun j => subset_closure (mem_range_self j))
  have tMK (j m : ℕ) : dist (Q j) (Q m) ≤ dist (fb j) (fb m) := by
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro t
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro z
    let x := equivIco P 0 z
    have hx : (x : ℝ) ∈ Icc 0 P :=
      ⟨x.property.1, by simpa only [zero_add] using x.property.2.le⟩
    have hzx : ((x : ℝ) : AddCircle P) = z := coe_equivIco
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := fb j) (g := fb m)
      (t, ⟨x, hx⟩)
    change dist (Q j t z) (Q m t z) ≤ _
    rw [← hzx]
    exact h
  have hqc : CauchySeq (fun j => Q (sigma j)) := by
    apply Metric.cauchySeq_iff.mpr
    intro eps oQ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hconv.cauchySeq eps oQ
    exact ⟨N, fun j hj m hm => (tMK _ _).trans_lt (hN j hj m hm)⟩
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hqc
  let d : ℝ → C(AddCircle P, ℝ) := fun t => if ht : t ∈ Icc a b then q ⟨t, ht⟩ else 0
  have aSG (t : ℝ) (ht : t ∈ Icc a b) : d t = q ⟨t, ht⟩ := dif_pos ht
  have hdc : ContinuousOn d (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact q.continuous.congr (fun t => (aSG t t.property).symm)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) :
      Tendsto (fun j => psi (sigma j) t x) atTop (𝓝 (x + d t (x : AddCircle P))) := by
    have hev : Tendsto (fun j => Q (sigma j) ⟨t, ht⟩ (x : AddCircle P))
        atTop (𝓝 (q ⟨t, ht⟩ (x : AddCircle P))) :=
      ((continuous_eval_const (x : AddCircle P)).comp
        (continuous_eval_const (⟨t, ht⟩ : Icc a b))).continuousAt.tendsto.comp hq
    have h : Tendsto (fun j => x + Q (sigma j) ⟨t, ht⟩ (x : AddCircle P))
        atTop (𝓝 (x + q ⟨t, ht⟩ (x : AddCircle P))) := tendsto_const_nhds.add hev
    have heq : (fun j => x + Q (sigma j) ⟨t, ht⟩ (x : AddCircle P)) =
        fun j => psi (sigma j) t x := by
      funext j
      change x + D (sigma j) t (x : AddCircle P) = psi (sigma j) t x
      rw [bvi (sigma j) t ht x]
      ring
    rw [heq] at h
    simpa only [aSG t ht] using h
  have hd0 : d a = 0 := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hlim := hpoint a ha x
    simp only [z5] at hlim
    have heq : x = x + d a (x : AddCircle P) := tendsto_nhds_unique tendsto_const_nhds hlim
    change d a (x : AddCircle P) = 0
    linarith only [heq]
  refine ⟨sigma, d, oO, hdc, hd0, ?_, ?_, ?_, ?_⟩
  · have hp : ContinuousOn (fun z : ℝ × ℝ => (d z.1, (z.2 : AddCircle P)))
        (Icc a b ×ˢ univ) :=
      (hdc.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
        ((AddCircle.continuous_mk' P).comp continuous_snd).continuousOn
    exact continuousOn_snd.add (continuous_eval.comp_continuousOn hp)
  · intro t ht x
    change x + P + d t ((x + P : ℝ) : AddCircle P) = x + d t (x : AddCircle P) + P
    rw [AddCircle.coe_add_period]
    ring
  · intro t ht x y hxy
    have hlim := (hpoint t ht y).sub (hpoint t ht x)
    constructor
    · exact ge_of_tendsto hlim (Eventually.of_forall fun j =>
        mul_sub_le_image_sub_of_le_deriv ((sO (sigma j) t ht).differentiable (by norm_num))
          (hjac (sigma j) t ht) hxy)
    · exact le_of_tendsto hlim (Eventually.of_forall fun j =>
        image_sub_le_mul_sub_of_deriv_le ((sO (sigma j) t ht).differentiable (by norm_num))
          (j4 (sigma j) t ht) hxy)
  · intro eps oQ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq eps oQ
    refine ⟨N, ?_⟩
    intro j hj t ht x
    have h := hN j hj
    have a0p := ContinuousMap.dist_apply_le_dist (f := Q (sigma j)) (g := q) ⟨t, ht⟩
    have hxbound := ContinuousMap.dist_apply_le_dist
      (f := Q (sigma j) ⟨t, ht⟩) (g := q ⟨t, ht⟩)
      (x : AddCircle P)
    have cQ := hxbound.trans a0p |>.trans_lt h
    change dist (D (sigma j) t (x : AddCircle P)) (q ⟨t, ht⟩ (x : AddCircle P)) < eps at cQ
    rw [Real.dist_eq, bvi (sigma j) t ht x, ← aSG t ht] at cQ
    simpa only [sub_sub] using cQ
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff intervalIntegral
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b))
theorem od3 (t : ℝ) {N : ℕ}
    (polygon : aO2 (F.metric t) (F.connection t) N) (hN : 0 < N) :
    aik F (fun x _ => aZx polygon x) t =
      ∑ j : Fin N, agY N * (polygon.side j).speed := by
  let ell := agY N
  let v : ℝ → ℝ := fun x => oc F (fun y _ => aZx polygon y) t x
  have hell : 0 < ell := bve hN
  have hv : Ql v := M04.bR2 (F.metric t)
    ((gqY polygon hN).of_le (by simp))
  have hcell (j : Fin N) :
      (∫ x in acv N j..(acv N j + ell), v x) = ell * (polygon.side j).speed := by
    have hab : acv N j ≤ acv N j + ell := le_add_of_nonneg_right hell.le
    have heq : (∫ x in acv N j..(acv N j + ell), v x) =
        ∫ x in acv N j..(acv N j + ell),
          (polygon.side j).speed * aPH N x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      have hs : x - acv N j ∈ Icc 0 ell := by constructor <;> linarith [hx.1, hx.2]
      have h := kWy polygon hN j hs
      change v (acv N j + (x - acv N j)) =
        (polygon.side j).speed * aPH N (acv N j + (x - acv N j)) at h
      have gqZ : acv N j + (x - acv N j) = x := by ring
      simpa only [gqZ] using h
    rw [heq, intervalIntegral.integral_const_mul]
    have aDT : (∫ x in acv N j..(acv N j + ell), aPH N x) = ell := by
      have h := (hOX hN).intervalIntegral_add_eq (acv N j) 0
      simpa only [zero_add, joS hN] using h
    rw [aDT, mul_comm]
  have hsum : (∑ j : Fin N, ∫ x in acv N j..(acv N j + ell), v x) =
      ∫ x in (0 : ℝ)..c9, v x := by
    have bH9 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * ell) (n := N) (μ := MeasureTheory.volume)
      (fun _ _ => hv.intervalIntegrable _ _)
    rw [← Fin.sum_univ_eq_sum_range] at bH9
    simpa only [ell, acv, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Nat.cast_zero, zero_mul, bLm hN, c9] using bH9
  change (∫ x in (0 : ℝ)..c9, v x) = ∑ j : Fin N, ell * (polygon.side j).speed
  rw [← hsum]
  exact Finset.sum_congr rfl (fun j _ => hcell j)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem tCV (P : oY.ac5 F circumference)
    (t : ℝ) {N : ℕ} (polygon : aO2 (F.metric t) (F.connection t) N)
    (hN : 0 < N) (j : Fin N) {x : ℝ}
    (hx : x ∈ Ioo (acv N j) (acv N j + agY N)) :
    let gamma := aOo P (aZx polygon)
    let A := (polygon.side j).speed
    let B := circumference / c9
    ah2 P.flow (fun s _ => gamma s) t x *
      oc P.flow (fun s _ => gamma s) t x =
        A * B * |deriv (aPH N) x| / (A ^ 2 * aPH N x ^ 2 + B ^ 2) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  let side := polygon.side j
  let phi : ℝ → ℝ := fun s => aM1 N s - acv N j
  let U := Ioo (acv N j) (acv N j + agY N)
  let beta : ℝ → M := fun s => side.map (phi s)
  let gamma := aOo P beta
  let A := side.speed
  let B := circumference / c9
  have hU : IsOpen U := isOpen_Ioo
  have jw : ContDiff ℝ ∞ phi := (gqR N).sub contDiff_const
  have d5a (s : ℝ) : HasDerivAt phi (aPH N s) s :=
    (fcv N s).sub_const _
  have hcell (s : ℝ) (hs : s ∈ U) : phi s ∈ Ioo 0 (agY N) := by
    have hs' : s - acv N j ∈ Ioo 0 (agY N) := by
      have hs'' : acv N j < s ∧ s < acv N j + agY N := hs
      constructor <;> linarith [hs''.1, hs''.2]
    have h := tCj hN (j.val : ℤ) hs'
    simpa only [Int.cast_natCast, acv, ← add_sub_assoc, add_sub_cancel_left,
      phi] using h
  have hmap : MapsTo phi U side.domain :=
    fun s hs => side.adn (Ioo_subset_Icc_self (hcell s hs))
  have hbase : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ beta U :=
    side.smooth.comp jw.contMDiff.contMDiffOn hmap
  have oer : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s => (⟨side.map s, jV side.map s⟩ : TangentBundle (𝓡 n) M))
      side.domain := by
    have hone : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
        (fun s : ℝ => (⟨s, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have ht := side.smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      side.aHN.uniqueMDiffOn
    have h := ht.comp hone.contMDiffOn (fun s (hs : s ∈ side.domain) => hs)
    apply h.congr
    intro s hs
    change (⟨side.map s, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) side.map s 1⟩ :
      TangentBundle (𝓡 n) M) =
        ⟨side.map s, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) side.map side.domain s 1⟩
    rw [mfderivWithin_of_isOpen side.aHN hs]
  have kN : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ gamma U := by
    have lX : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun s : ℝ => circumference * s / c9) :=
      contMDiff_iff_contDiff.mpr ((contDiff_const.mul contDiff_id).div_const _)
    exact P.charts.bvg.comp_contMDiffOn
      (hbase.prodMk (P.circle.cr3.comp lX).contMDiffOn)
  let Z := fun s => jV (n := n) side.map (phi s)
  have hZ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s => (⟨(gamma s).1, Z s⟩ : TangentBundle (𝓡 n) M)) U :=
    oer.comp jw.contMDiff.contMDiffOn hmap
  let X := fun s => (P.charts.split (gamma s)).symm (Z s, 0)
  let Y := fun s => P.charts.aWi (gamma s)
  have oes := u9.tCD (F.metric t) (F.connection t)
    P.charts (P.flow.metric t) (P.flow.connection t) (P.ahN t) hU kN hZ
  have hP := oY.ck1 P
  have hYs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent ∞
      (fun s => (⟨gamma s, Y s⟩ : TangentBundle (𝓡 (n + 1)) P.charts.Point)) U :=
    hP.c8V.comp_contMDiffOn kN
  have kW2 (s : ℝ) : P.charts.split (gamma s) (X s) = (Z s, 0) :=
    (P.charts.split (gamma s)).apply_symm_apply _
  have hP7 (s : ℝ) : P.charts.split (gamma s) (Y s) =
      (0, P.circle.frame (gamma s).2) := (P.charts.split (gamma s)).apply_symm_apply _
  have hDZ : adf (F.connection t)
      (fun s => (gamma s).1) Z x = 0 := by
    change adf (F.connection t)
      (fun s => side.map (phi s)) (fun s => jV side.map (phi s)) x = 0
    rw [u9.pullback_comp (F.connection t)
      ((oer.contMDiffAt (side.aHN.mem_nhds (hmap hx))).mdifferentiableAt
        (by simp)) (d5a x), side.equation (phi x) (hmap hx), smul_zero]
  have hDX : adf (P.flow.connection t) gamma X x = 0 := by
    apply (P.charts.split (gamma x)).injective
    rw [oes.2 x hx, hDZ, map_zero]
    rfl
  have hDY : adf (P.flow.connection t) gamma Y x = 0 :=
    u9.oek P t
      ((kN.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  have abx : ∀ᶠ s in 𝓝 x,
      jV (n := n + 1) gamma s = aPH N s • X s + B • Y s := by
    filter_upwards [hU.mem_nhds hx] with s hs
    apply (P.charts.split (gamma s)).injective
    rw [u9.kWV P
      ((hbase.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt (by simp)),
      map_add, map_smul, map_smul, kW2, hP7]
    have kH : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) side.map (phi s) :=
      (side.smooth.contMDiffAt (side.aHN.mem_nhds (hmap hs))).mdifferentiableAt (by simp)
    rw [u9.b47 kH (d5a s)]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add]
    rfl
  have hXX : ∀ᶠ s in 𝓝 x, (P.flow.metric t).inner (gamma s) (X s) (X s) = A ^ 2 := by
    filter_upwards [hU.mem_nhds hx] with s hs
    rw [P.ahN, kW2]
    simp only [map_zero, add_zero]
    have hnorm := side.epr (phi s) (Ioo_subset_Icc_self (hcell s hs))
    have hsq := congrArg (fun r : ℝ => r ^ 2) hnorm
    unfold RiemannianMetric.cV at hsq
    have hnonneg : 0 ≤ (F.metric t).inner (side.map (phi s))
        (jV side.map (phi s)) (jV side.map (phi s)) := by
      by_cases hz : jV (n := n) side.map (phi s) = 0
      · simp [hz]
      · exact ((F.metric t).pos _ _ hz).le
    rw [Real.sq_sqrt hnonneg] at hsq
    exact hsq
  have hYY : ∀ᶠ s in 𝓝 x, (P.flow.metric t).inner (gamma s) (Y s) (Y s) = 1 :=
    Filter.Eventually.of_forall (fun s => hP.hP8 t (gamma s))
  have hXY : ∀ᶠ s in 𝓝 x, (P.flow.metric t).inner (gamma s) (X s) (Y s) = 0 := by
    filter_upwards [] with s
    rw [P.ahN, kW2, hP7]
    simp only [map_zero, zero_apply, add_zero]
  have hdensity := u9.tCH P.flow t
    (gamma := gamma) (X := X) (Y := Y) (A := A) (B := B) side.eK1
    (div_pos P.circle.positive Real.two_pi_pos)
    (((d45 N).differentiable (by simp) x).hasDerivAt)
    ((oes.1.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    ((hYs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    hDX hDY abx hXX hYY hXY
  have hEq : aOo P (aZx polygon) =ᶠ[𝓝 x] gamma := by
    filter_upwards [hU.mem_nhds hx] with s hs
    apply Prod.ext
    · have hs' : s - acv N j ∈ Icc 0 (agY N) := by
        have hs'' : acv N j < s ∧ s < acv N j + agY N := hs
        constructor <;> linarith [hs''.1, hs''.2]
      have h := hO4 polygon hN j hs'
      simpa only [← add_sub_assoc, add_sub_cancel_left, phi, side, gamma, beta,
        aOo] using h
    · rfl
  dsimp only
  rw [u9.tB0 P.flow t hEq, u9.kWt P.flow t hEq]
  exact hdensity
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators intervalIntegral NNReal ENNReal
universe u
namespace PoincareMT.u9
open Proofs.lT
theorem od1
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace lQ M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M)
    (hcompact : IsCompact (univ : Set M))
    (Gamma : ContinuousMap abk (yW (M := M)))
    {zeta : ℝ} (axi : 0 < zeta) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N → ∀ z : abk,
      let chord := ∑ j : Fin N,
        (g.edist
          (qo (Gamma z) (acv N j))
          (qo (Gamma z) (acv N (finRotate N j)))).toReal
      0 ≤ ayZ g (Gamma z) - chord ∧
        ayZ g (Gamma z) - chord < zeta := by
  classical
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle lQ (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let fHA : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  let : CompactSpace abk := fHA.compactSpace
  let X := abk × Icc (0 : ℝ) c9
  let gamma : abk → ℝ → M := fun z => qo (Gamma z)
  let speed : abk → ℝ → ℝ := fun z t =>
    g.cV (gamma z t) (jV (gamma z) t)
  have hP : 0 < c9 := Real.two_pi_pos
  have kN (z : abk) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 (gamma z) :=
    bn9 (Gamma z)
  have p8 (z : abk) : Function.Periodic (gamma z) c9 :=
    bEE (Gamma z)
  have oM (z : abk) : Continuous (speed z) :=
    dxo g (Gamma z)
  have bHF (z : abk) (t : ℝ) : 0 ≤ speed z t := Real.sqrt_nonneg _
  have nQ : Continuous (fun w : X => bsK (gamma w.1) w.2) :=
    fcw.comp
      ((Gamma.continuous.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hvalue : Continuous (fun w : X => gamma w.1 w.2) :=
    (FiberBundle.continuous_proj lQ (TangentSpace (𝓡 3))).comp nQ
  have fHB : Continuous (fun w : X => speed w.1 w.2) :=
    (nQ.inner_bundle nQ).sqrt
  obtain ⟨S0, hS0⟩ := (isCompact_range fHB).bddAbove
  let S : ℝ := max S0 0
  let L : ℝ := S + 1
  have hS : 0 ≤ S := le_max_right _ _
  have hL : 0 < L := by dsimp only [L]; positivity
  have hSL : S ≤ L := le_add_of_nonneg_right zero_le_one
  have fHC (w : X) : speed w.1 w.2 ≤ S :=
    (hS0 (mem_range_self w)).trans (le_max_left _ _)
  let sigma : ℝ := min 1 (zeta / (16 * c9 * L))
  have oO : 0 < sigma := lt_min zero_lt_one (div_pos axi (by positivity))
  have bCk : sigma ≤ 1 := min_le_left _ _
  let K : ℝ≥0 := ⟨1 + sigma, by positivity⟩
  have hK : 1 < K := by change 1 < 1 + sigma; linarith only [oO]
  have hK0 : 0 ≤ (K : ℝ) := K.2
  have hK2 : (K : ℝ) ≤ 2 := by change 1 + sigma ≤ 2; linarith only [bCk]
  let d : ℝ := sigma * L
  have hd : 0 < d := mul_pos oO hL
  have ajC : 7 * sigma * L * c9 < zeta := by
    have h := (le_div_iff₀ (show 0 < 16 * c9 * L by positivity)).mp
      (min_le_right (1 : ℝ) (zeta / (16 * c9 * L)))
    change sigma * (16 * c9 * L) ≤ zeta at h
    nlinarith only [h, axi]
  let q : M → (lQ ≃L[ℝ] lQ) → abk → ℝ → lQ :=
    fun p A z t => A ((chartAt lQ p) (gamma z t))
  let bqi : M → (lQ ≃L[ℝ] lQ) → abk → ℝ → lQ :=
    fun p A z t => A (mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p)
      (gamma z t) (jV (gamma z) t))
  have hder (p : M) (A : lQ ≃L[ℝ] lQ)
      (z : abk) (t : ℝ) (ht : gamma z t ∈ (chartAt lQ p).source) :
      HasDerivAt (q p A z) (bqi p A z t) t := by
    have hc := (mdifferentiable_chart (I := 𝓡 3) p).mdifferentiableAt ht
    have hg := (kN z t).mdifferentiableAt one_ne_zero
    have hdiff := mdifferentiableAt_iff_differentiableAt.mp (hc.comp t hg)
    have heq : deriv ((chartAt lQ p) ∘ gamma z) t =
        mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p) (gamma z t)
          (jV (gamma z) t) := by
      simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv, jV]
        using! mfderiv_comp_apply t hc hg (1 : ℝ)
    have hh := hdiff.hasDerivAt
    rw [heq] at hh
    simpa +instances only [q, bqi, Function.comp_def] using!
      A.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh
  have hlocal (w : X) :
      ∃ p : M, ∃ A : lQ ≃L[ℝ] lQ, ∃ V : Set X,
        IsOpen V ∧ w ∈ V ∧
        (∀ v ∈ V, gamma v.1 v.2 ∈ (chartAt lQ p).source ∧
          speed v.1 v.2 ≤ (K : ℝ) * ‖bqi p A v.1 v.2‖) ∧
        (∀ v ∈ V, ∀ v' ∈ V,
          ENNReal.ofReal ‖q p A v.1 v.2 - q p A v'.1 v'.2‖ ≤
            (K : ℝ≥0∞) * g.edist (gamma v.1 v.2) (gamma v'.1 v'.2)) ∧
        (∀ v ∈ V, ∀ v' ∈ V, ‖bqi p A v.1 v.2 - bqi p A v'.1 v'.2‖ ≤ d) := by
    let p : M := gamma w.1 w.2
    let c := chartAt lQ p
    let x0 := c p
    have hp : p ∈ c.source := mem_chart_source lQ p
    have hx0 : x0 ∈ c.target := c.map_source hp
    have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c c.source := contMDiffOn_chart
    have hci : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm c.target := contMDiffOn_chart_symm
    have bbZ : Function.Injective (mfderiv (𝓡 3) (𝓡 3) c.symm x0) :=
      ((mdifferentiable_chart (I := 𝓡 3) p).symm.mfderiv_bijective hx0).1
    obtain ⟨A, hA, _hdet⟩ := g.dlk bbZ
    have iJ := g.eKt
      (hci.contMDiffAt (c.open_target.mem_nhds hx0)) A hA hK
    obtain ⟨U, hUopen, hxU, _hUsource, hdist⟩ :=
      g.fb5 c.symm hci hc hx0 A hK iJ
    obtain ⟨U1, kW3, kW4, kW5⟩ := _root_.mem_nhds_iff.mp iJ
    let T : Set M := c.source ∩ c ⁻¹' (U ∩ U1)
    have b9L : IsOpen T := c.isOpen_inter_preimage (hUopen.inter kW4)
    have hpT : p ∈ T := ⟨hp, hxU, kW5⟩
    have fHD : IsOpen {v : X | gamma v.1 v.2 ∈ c.source} :=
      c.open_source.preimage hvalue
    have zW := (Proofs.M09.hP9 p).comp
      nQ.continuousOn (show MapsTo (fun v : X => bsK (gamma v.1) v.2)
        {v : X | gamma v.1 v.2 ∈ c.source}
        {v : TangentBundle (𝓡 3) M | v.proj ∈ c.source} from fun _ hv => hv)
    have hb : ContinuousOn (fun v : X => bqi p A v.1 v.2)
        {v : X | gamma v.1 v.2 ∈ c.source} :=
      A.continuous.comp_continuousOn zW.snd
    have kW6 : ContinuousAt (fun v : X => bqi p A v.1 v.2) w :=
      hb.continuousAt (fHD.mem_nhds hp)
    have hnb : ∀ᶠ v : X in 𝓝 w,
        ‖bqi p A v.1 v.2 - bqi p A w.1 w.2‖ < d / 2 := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp kW6 (d / 2) (half_pos hd)
    obtain ⟨V, asj, hVopen, hwV⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (hvalue.continuousAt.preimage_mem_nhds (b9L.mem_nhds hpT)) hnb)
    have hVT {v : X} (hv : v ∈ V) : gamma v.1 v.2 ∈ T := (asj hv).1
    refine ⟨p, A, V, hVopen, hwV, ?_, ?_, ?_⟩
    · intro v hv
      have hvT := hVT hv
      refine ⟨hvT.1, ?_⟩
      have wL : mfderiv (𝓡 3) (𝓡 3) c.symm (c (gamma v.1 v.2))
          (mfderiv (𝓡 3) (𝓡 3) c (gamma v.1 v.2) (jV (gamma v.1) v.2)) =
            jV (gamma v.1) v.2 := by
        exact congrArg
          (fun L : TangentSpace (𝓡 3) (gamma v.1 v.2) →L[ℝ]
            TangentSpace (𝓡 3) (gamma v.1 v.2) => L (jV (gamma v.1) v.2))
          ((mdifferentiable_chart (I := 𝓡 3) p).symm_comp_deriv hvT.1)
      have azZ := (kW3 hvT.2.2
        (mfderiv (𝓡 3) (𝓡 3) c (gamma v.1 v.2) (jV (gamma v.1) v.2))).2
      rw [wL, c.left_inv hvT.1] at azZ
      exact azZ
    · intro v hv v' hv'
      have h := (hdist _ (hVT hv).2.1 _ (hVT hv').2.1).2
      simpa only [c.left_inv (hVT hv).1, c.left_inv (hVT hv').1,
        edist_dist, dist_eq_norm] using h
    · intro v hv v' hv'
      have h1 : ‖bqi p A v.1 v.2 - bqi p A w.1 w.2‖ < d / 2 := (asj hv).2
      have h2 : ‖bqi p A v'.1 v'.2 - bqi p A w.1 w.2‖ < d / 2 := (asj hv').2
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (bqi p A v.1 v.2) (bqi p A w.1 w.2) (bqi p A v'.1 v'.2)
      rw [norm_sub_rev (bqi p A w.1 w.2)] at htri
      linarith only [htri, h1, h2]
  choose p A V hVopen d5b hQ3 hM6 kW7 using hlocal
  obtain ⟨delta, hdelta, hcover⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set X)) isCompact_univ hVopen
    (fun w _ => mem_iUnion.mpr ⟨w, d5b w⟩)
  have tO (z : abk) {s t : ℝ}
      (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ c9) (hell : t - s < delta) :
      let I := ∫ u in s..t, speed z u
      let D := (g.edist (gamma z s) (gamma z t)).toReal
      0 ≤ I - D ∧ I - D ≤ 7 * sigma * L * (t - s) := by
    let ws : X := (z, ⟨s, hs, hst.trans ht⟩)
    obtain ⟨w, hw⟩ := hcover ws (mem_univ _)
    have hcell (u : ℝ) (hu : u ∈ Icc s t) :
        (z, (⟨u, hs.trans hu.1, hu.2.trans ht⟩ : Icc (0 : ℝ) c9)) ∈ V w := by
      apply hw
      have hdiff : |u - s| < delta := by
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
        exact (sub_le_sub_right hu.2 s).trans_lt hell
      change max (dist z z) (dist u s) < delta
      simpa only [dist_self, Real.dist_eq, max_eq_right (abs_nonneg (u - s))] using hdiff
    let Q : ℝ → lQ := q (p w) (A w) z
    let B : ℝ → lQ := bqi (p w) (A w) z
    have hQ (u : ℝ) (hu : u ∈ Icc s t) : HasDerivAt Q (B u) u :=
      hder (p w) (A w) z u (hQ3 w _ (hcell u hu)).1
    have hB (u : ℝ) (hu : u ∈ Icc s t) : ‖B u - B s‖ ≤ d := by
      simpa +instances only [B] using!
        kW7 w _ (hcell u hu) _ (hcell s ⟨le_rfl, hst⟩)
    have awd : ‖Q t - Q s - (t - s) • B s‖ ≤ d * (t - s) := by
      have aJx := norm_image_sub_le_of_norm_deriv_le_segment'
        (a := s) (b := t) (f := fun u => Q u - (u - s) • B s)
        (f' := fun u => B u - B s) (C := d)
        (fun u hu => by
          have hh := (hQ u hu).sub (((hasDerivAt_id u).sub_const s).smul_const (B s))
          simpa +instances only [one_smul, Pi.sub_apply, id_eq] using! hh.hasDerivWithinAt)
        (fun u hu => hB u (Ico_subset_Icc_self hu)) t ⟨hst, le_rfl⟩
      have heq : (Q t - (t - s) • B s) - (Q s - (s - s) • B s) =
          Q t - Q s - (t - s) • B s := by simp only [sub_self, zero_smul, sub_zero]; abel
      rwa [heq] at aJx
    let I : ℝ := ∫ u in s..t, speed z u
    let D : ℝ := (g.edist (gamma z s) (gamma z t)).toReal
    have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hst (fun u _ => bHF z u)
    have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
    have abf : g.edist (gamma z s) (gamma z t) ≤ ENNReal.ofReal I := by
      have h := g.crT (kN z).contMDiffOn
        (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
      rw [M04.cey g (kN z) hst] at h
      exact h
    have hfinite : g.edist (gamma z s) (gamma z t) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top abf
    have hDI : D ≤ I := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top abf
      simpa only [ENNReal.toReal_ofReal hI0] using h
    have hIS : I ≤ S * (t - s) := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hst
        ((oM z).intervalIntegrable s t) (continuous_const.intervalIntegrable s t)
        (fun u hu => fHC (z, ⟨u, hs.trans hu.1, hu.2.trans ht⟩))
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
    have jU : ‖Q t - Q s‖ ≤ (K : ℝ) * D := by
      have h := hM6 w _ (hcell t ⟨hst, le_rfl⟩) _ (hcell s ⟨le_rfl, hst⟩)
      have a49 : g.edist (gamma z t) (gamma z s) = g.edist (gamma z s) (gamma z t) :=
        Manifold.riemannianEDist_comm
      rw [a49] at h
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfinite) h
      simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.coe_toReal] using hr
    have hB0 : (t - s) * ‖B s‖ ≤ (K : ℝ) * D + d * (t - s) := by
      have htri := norm_add_le (Q t - Q s) ((t - s) • B s - (Q t - Q s))
      have heq : (Q t - Q s) + ((t - s) • B s - (Q t - Q s)) =
          (t - s) • B s := by abel
      rw [heq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hst)] at htri
      have zL : ‖(t - s) • B s - (Q t - Q s)‖ ≤ d * (t - s) := by
        calc
          _ = ‖Q t - Q s - (t - s) • B s‖ := norm_sub_rev _ _
          _ ≤ _ := awd
      exact htri.trans (add_le_add jU zL)
    have hvK (u : ℝ) (hu : u ∈ Icc s t) : speed z u ≤ (K : ℝ) * (‖B s‖ + d) := by
      have hn := norm_add_le (B u - B s) (B s)
      rw [sub_add_cancel] at hn
      have hb : ‖B u‖ ≤ ‖B s‖ + d := by linarith only [hn, hB u hu]
      exact (hQ3 w _ (hcell u hu)).2.trans (mul_le_mul_of_nonneg_left hb hK0)
    have hIK : I ≤ (K : ℝ) * (‖B s‖ + d) * (t - s) := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hst
        ((oM z).intervalIntegrable s t) (continuous_const.intervalIntegrable s t) hvK
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
    have cGi : I - D ≤ ((K : ℝ) ^ 2 - 1) * D + 2 * (K : ℝ) * d * (t - s) := by
      have h := mul_le_mul_of_nonneg_left hB0 hK0
      nlinarith only [hIK, h]
    have cr4 : (K : ℝ) ^ 2 - 1 ≤ 3 * sigma := by
      have hsq := mul_le_mul_of_nonneg_left bCk oO.le
      change (1 + sigma) ^ 2 - 1 ≤ 3 * sigma
      nlinarith only [hsq]
    have fO : ((K : ℝ) ^ 2 - 1) * D ≤ 3 * sigma * S * (t - s) := by
      calc
        _ ≤ (3 * sigma) * D := mul_le_mul_of_nonneg_right cr4 hD0
        _ ≤ (3 * sigma) * (S * (t - s)) :=
          mul_le_mul_of_nonneg_left (hDI.trans hIS) (by positivity)
        _ = _ := by ring
    have kJ : 2 * (K : ℝ) * d * (t - s) ≤ 4 * sigma * L * (t - s) := by
      have h := mul_le_mul_of_nonneg_right hK2 (mul_nonneg hd.le (sub_nonneg.mpr hst))
      dsimp only [d] at h ⊢
      nlinarith only [h]
    refine ⟨sub_nonneg.mpr hDI, cGi.trans ?_⟩
    have kW8 := mul_le_mul_of_nonneg_left hSL
      (show 0 ≤ 3 * sigma * (t - s) by positivity)
    nlinarith only [fO, kJ, kW8]
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max 1 (c9 / delta))
  have hQ5 : 0 < N0 := by
    have h : (0 : ℝ) < N0 := zero_lt_one.trans ((le_max_left _ _).trans_lt hN0)
    exact_mod_cast h
  refine ⟨N0, hQ5, ?_⟩
  intro N hN z
  have aF8 : 0 < N := hQ5.trans_le hN
  have hell : 0 < agY N := bve aF8
  have aIG : agY N < delta := by
    change c9 / (N : ℝ) < delta
    have h0 := (div_lt_iff₀ hdelta).mp ((le_max_right _ _).trans_lt hN0)
    have hcast : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    apply (div_lt_iff₀ (show (0 : ℝ) < N by exact_mod_cast aF8)).mpr
    exact h0.trans_le (by nlinarith only [mul_le_mul_of_nonneg_right hcast hdelta.le])
  have hcell (j : Fin N) :
      0 ≤ (∫ u in acv N j..acv N j + agY N, speed z u) -
        (g.edist (gamma z (acv N j))
          (gamma z (acv N (finRotate N j)))).toReal ∧
      (∫ u in acv N j..acv N j + agY N, speed z u) -
        (g.edist (gamma z (acv N j))
          (gamma z (acv N (finRotate N j)))).toReal ≤
        7 * sigma * L * agY N := by
    have hs : 0 ≤ acv N j := mul_nonneg (Nat.cast_nonneg _) hell.le
    have horder : acv N j ≤ acv N j + agY N :=
      le_add_of_nonneg_right hell.le
    have hright : acv N j + agY N ≤ c9 := by
      have hcast : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      calc
        _ = ((j.val : ℝ) + 1) * agY N := by dsimp only [acv]; ring
        _ ≤ (N : ℝ) * agY N := mul_le_mul_of_nonneg_right hcast hell.le
        _ = c9 := bLm aF8
    have hh := tO z hs horder hright (by simpa only [add_sub_cancel_left] using aIG)
    rw [fcy (p8 z) aF8 j]
    simpa only [add_sub_cancel_left] using hh
  have hsum : (∑ j : Fin N,
      ∫ u in acv N j..acv N j + agY N, speed z u) =
        ayZ g (Gamma z) := by
    have bH9 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * agY N) (n := N) (μ := volume)
      (fun _ _ => (oM z).intervalIntegrable _ _)
    rw [← Fin.sum_univ_eq_sum_range] at bH9
    simpa only [acv, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Nat.cast_zero, zero_mul, bLm aF8, c9,
      ayZ, acA, speed, gamma] using bH9
  have kW9 : (∑ _j : Fin N, agY N) = c9 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      c9]
      using bLm aF8
  have hnon := Finset.sum_nonneg (fun j (_hj : j ∈ (Finset.univ : Finset (Fin N))) =>
    (hcell j).1)
  have hle := Finset.sum_le_sum (fun j (_hj : j ∈ (Finset.univ : Finset (Fin N))) =>
    (hcell j).2)
  rw [Finset.sum_sub_distrib, hsum] at hnon hle
  rw [← Finset.mul_sum, kW9] at hle
  exact ⟨hnon, hle.trans_lt ajC⟩
end PoincareMT.u9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) {c d : ℝ → ℝ → M}
  {phi : ℝ → ℝ} {t x : ℝ}
theorem ojD (hd : aeE F d)
    (jw : Qz ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (ht : t ∈ Icc a b) {f : ℝ → ℝ} (hf : Qh ℝ 2 f) :
    am2 F (fun y s => d (phi y) s) t (fun y => f (phi y)) x =
      am2 F d t f (phi x) := by
  have hv : Qz ℝ (fun y => (oc F d t y)⁻¹) :=
    ((oY.c8U F d hd ht).inv
      (fun y => (oY.aDl F d hd ht y).ne')).differentiable (by norm_num)
  have hf' : Qh ℝ 1 (deriv f) := hf.deriv'
  exact tPL F d
    ((hd.wA_regular t ht).mdifferentiable (by norm_num)) jw hpos
    (fun y => hf.differentiable (by norm_num) (phi y))
    ((hv (phi x)).mul (hf'.differentiable (by norm_num) (phi x)))
theorem k1S (hd : aeE F d)
    (jw : Qz ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (ht : t ∈ Icc a b) (hcd : ∀ y, c y t = d (phi y) t) (epsilon : ℝ) :
    ati F c epsilon t x =
      ati F d epsilon t (phi x) := by
  rw [tPM F hcd]
  exact tPN F d
    ((hd.wA_regular t ht).mdifferentiable (by norm_num)) jw hpos
    ((oY.dO3 F d hd ht (phi x)).mdifferentiableAt (by simp)) epsilon
theorem okO (hd : aeE F d)
    (jw : Qz ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hcd : ∀ s ∈ Icc a b, ∀ y, c y s = d (phi y) s)
    (ht : t ∈ Ioo a b) (epsilon : ℝ) :
    (fun s => ati F c epsilon s x) =ᶠ[𝓝 t]
      (fun s => ati F d epsilon s (phi x)) := by
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact k1S F hd jw hpos hs (hcd s hs) epsilon
theorem tPv (hd : aeE F d)
    (jw : Qz ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hcd : ∀ s ∈ Icc a b, ∀ y, c y s = d (phi y) s)
    {K0 K1 K2 epsilon : ℝ} (hE : epu F d K0 K1 K2)
    (hepsilon : 0 < epsilon) (ht : t ∈ Ioo a b) :
    Qu ℝ (fun s => ati F c epsilon s x) t := by
  have h := (hE.dPa epsilon hepsilon).contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (phi x, t) ∈ univ ×ˢ Ioo a b from ⟨mem_univ _, ht⟩))
  have htime := (h.comp t (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt
    (by simp)
  exact (htime.hasDerivAt.congr_of_eventuallyEq
    (okO F hd jw hpos hcd ht epsilon)).differentiableAt
theorem tPw (hd : aeE F d)
    (jw : Qz ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hcd : ∀ s ∈ Icc a b, ∀ y, c y s = d (phi y) s)
    {K0 K1 K2 epsilon : ℝ} (hE : epu F d K0 K1 K2)
    (hepsilon : 0 < epsilon) (ht : t ∈ Ioo a b) :
    deriv (fun s => ati F c epsilon s x) t ≤
      am2 F c t (ati F c epsilon t) x +
        ah2 F c t x ^ 3 +
        aAS K0 K1 K2 * (ati F c epsilon t x + 1) := by
  have ht' := Ioo_subset_Icc_self ht
  have hscalar : ati F c epsilon t =
      fun y => ati F d epsilon t (phi y) :=
    funext fun _ => k1S F hd jw hpos ht' (hcd t ht') epsilon
  have hf : Qh ℝ 2 (ati F d epsilon t) :=
    ((hE.dPa epsilon hepsilon).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)).of_le (by decide)
  have kJ : am2 F c t (ati F c epsilon t) x =
      am2 F d t (ati F d epsilon t) (phi x) := by
    rw [ojC F (hcd t ht'), hscalar]
    exact ojD F hd jw hpos ht' hf
  have hk : ah2 F c t x = ah2 F d t (phi x) := by
    rw [oeM F (hcd t ht')]
    exact kZm F d
      ((hd.wA_regular t ht').mdifferentiable (by norm_num)) jw hpos
      ((oY.dO3 F d hd ht' (phi x)).mdifferentiableAt (by simp))
  rw [(okO F hd jw hpos hcd ht epsilon).deriv_eq,
    kJ, hk, k1S F hd jw hpos ht' (hcd t ht') epsilon]
  exact hE.hOw epsilon hepsilon t ht (phi x)
theorem h3V (hd : aeE F d)
    (jw : Qh ℝ 1 phi) (hpos : ∀ y, 0 < deriv phi y)
    (hshift : ∀ y, phi (y + c9) = phi y + c9)
    (ht : t ∈ Icc a b) (hcd : ∀ y, c y t = d (phi y) t) :
    aik F c t = aik F d t :=
  (oeB F hcd).trans (tPO F d hd jw hpos hshift ht)
theorem oky (hd : aeE F d)
    (jw : Qh ℝ 1 phi) (hpos : ∀ y, 0 < deriv phi y)
    (hshift : ∀ y, phi (y + c9) = phi y + c9)
    (ht : t ∈ Icc a b) (hcd : ∀ y, c y t = d (phi y) t) :
    aDk F c t = aDk F d t :=
  (oeC F hcd).trans
    (tPP F d hd jw hpos hshift ht)
theorem tPx (hd : aeE F d)
    (jw : Qh ℝ 1 phi) (hpos : ∀ y, 0 < deriv phi y)
    (hshift : ∀ y, phi (y + c9) = phi y + c9)
    (hcd : ∀ s ∈ Icc a b, ∀ y, c y s = d (phi y) s)
    {K0 K1 K2 : ℝ} (hE : epu F d K0 K1 K2)
    (ht : t ∈ Ioo a b) :
    Qo (aik F c)
      (-(∫ y in (0 : ℝ)..c9,
        (abB F c t y + ajm F c t y) * oc F c t y)) t := by
  have heq : aik F c =ᶠ[𝓝 t] aik F d := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact h3V F hd jw hpos hshift hs (hcd s hs)
  have sO := hcd t (Ioo_subset_Icc_self ht)
  have hint : (∫ y in (0 : ℝ)..c9,
      (abB F c t y + ajm F c t y) * oc F c t y) =
      ∫ y in (0 : ℝ)..c9,
        (abB F d t y + ajm F d t y) * oc F d t y := by
    calc
      _ = ∫ y in (0 : ℝ)..c9,
          (abB F (fun z s => d (phi z) s) t y +
            ajm F (fun z s => d (phi z) s) t y) *
              oc F (fun z s => d (phi z) s) t y := by
        apply intervalIntegral.integral_congr
        intro y _
        dsimp only
        rw [fH7 F sO, k0F F sO,
          d5e F sO]
      _ = _ := tPQ F d hd jw hpos hshift ht
  rw [hint]
  exact (hE.joI t ht).congr_of_eventuallyEq heq
theorem tPz (hd : aeE F d)
    (jw : Qh ℝ 1 phi) (hpos : ∀ y, 0 < deriv phi y)
    (hshift : ∀ y, phi (y + c9) = phi y + c9)
    (hcd : ∀ r ∈ Icc a b, ∀ y, c y r = d (phi y) r)
    {K0 K1 K2 : ℝ} (hE : epu F d K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    aDk F c t - aDk F c s ≤
      ∫ r in s..t, (aAS K0 K1 K2 + K2) * aDk F c r +
        aAS K0 K1 K2 * aik F c r := by
  have hL (r : ℝ) (hr : r ∈ Icc a b) :=
    h3V F hd jw hpos hshift hr (hcd r hr)
  have c9k (r : ℝ) (hr : r ∈ Icc a b) :=
    oky F hd jw hpos hshift hr (hcd r hr)
  rw [c9k t ht, c9k s hs]
  calc
    _ ≤ ∫ r in s..t, (aAS K0 K1 K2 + K2) * aDk F d r +
        aAS K0 K1 K2 * aik F d r := hE.joJ s t hs ht hst
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hst] at hr
      have hr' : r ∈ Icc a b := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
      dsimp only
      rw [c9k r hr', hL r hr']
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tNq [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let J := abb F c i t x
    let T := adf D (fun r => c x r)
      (fun r => abb F c i r x) t
    HasDerivAt (fun r => aiN F c i r x)
      (-2 * D.e4 (c x t) J J + 2 * (F.metric t).inner (c x t) T J) t := by
  let D := F.connection t
  let J := abb F c i t x
  let T := adf D (fun r => c x r)
    (fun r => abb F c i r x) t
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have htime : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun r : ℝ => (x, r)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have aak : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (fun r => c x r) t :=
    ((hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp t htime
  have aox := u9.bsO F c hc i
  have nQ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun r => (⟨c x r, abb F c i r x⟩ : TangentBundle (𝓡 n) M)) t :=
    ((aox.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp t htime
  apply (fcP F ht aak nQ nQ).congr_deriv
  change -2 * D.e4 (c x t) J J + (F.metric t).inner (c x t) T J +
    (F.metric t).inner (c x t) J T =
      -2 * D.e4 (c x t) J J + 2 * (F.metric t).inner (c x t) T J
  rw [(F.metric t).symm (c x t) J T]
  ring
theorem k0L [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let J := abb F c i t x
    let T := adf D (fun r => c x r)
      (fun r => abb F c i r x) t
    let Q := T - abb F c (i + 2) t x
    deriv (fun r => aiN F c i r x) t -
        am2 F c t (aiN F c i t) x =
      -2 * aiN F c (i + 1) t x -
        2 * D.e4 (c x t) J J + 2 * (F.metric t).inner (c x t) Q J := by
  have htime := (tNq F c hc i ht x).deriv
  dsimp only at htime ⊢
  rw [htime, k0N F c hc i ht x]
  simp only [map_sub, sub_apply]
  ring
theorem tNr [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (Z : TangentSpace (𝓡 n) (c x t)) :
    let D := F.connection t
    let J : (j : ℕ) → (y : ℝ) → TangentSpace (𝓡 n) (c y t) :=
      fun j y => abb F c j t y
    let T : (j : ℕ) → (y : ℝ) → TangentSpace (𝓡 n) (c y t) :=
      fun j y => adf D (fun r => c y r)
        (fun r => abb F c j r y) t
    let Q : (j : ℕ) → (y : ℝ) → TangentSpace (𝓡 n) (c y t) :=
      fun j y => T j y - J (j + 2) y
    let S := afv F c t x
    let H := adK F c t x
    let A := ajm F c t x + abB F c t x
    (F.metric t).inner (c x t) (Q (i + 1) x) Z =
      (F.metric t).inner (c x t) (arh F c t (Q i) x) Z +
        A * (F.metric t).inner (c x t) (J (i + 1) x) Z +
        D.jW (c x t) H S Z (J i x) -
        D.j7 D.v9 (c x t) ![S, J i x, Z] -
        D.j7 D.v9 (c x t) ![J i x, S, Z] +
        D.j7 D.v9 (c x t) ![Z, S, J i x] := by
  let D := F.connection t
  let J : (j : ℕ) → (y : ℝ) → TangentSpace (𝓡 n) (c y t) :=
    fun j y => abb F c j t y
  let T : (j : ℕ) → (y : ℝ) → TangentSpace (𝓡 n) (c y t) :=
    fun j y => adf D (fun r => c y r)
      (fun r => abb F c j r y) t
  let Q : (j : ℕ) → (y : ℝ) → TangentSpace (𝓡 n) (c y t) :=
    fun j y => T j y - J (j + 2) y
  let S := afv F c t x
  let H := adK F c t x
  let A := ajm F c t x + abB F c t x
  let Y : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c i z.2 z.1
  have hY := u9.bsO F c hc i
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have oD : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y : ℝ => (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have k0O := h2J D c Y hopen hc.aoa hY
  have b0B : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨c y t, T i y⟩ : TangentBundle (𝓡 n) M)) x :=
    ((k0O.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD
  have tNs := u9.bsO F c hc (i + 2)
  have a1w : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨c y t, J (i + 2) y⟩ : TangentBundle (𝓡 n) M)) x :=
    ((tNs.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x oD
  have tNt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨c y t, -J (i + 2) y⟩ : TangentBundle (𝓡 n) M)) x := by
    have jU := a1w
    rw [mdifferentiableAt_totalSpace] at jU ⊢
    refine ⟨jU.1, ?_⟩
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (c x t)
    have iJ : ∀ᶠ y in 𝓝 x, c y t ∈ e.baseSet :=
      jU.1.continuousAt (e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (c x t)))
    apply jU.2.neg.congr_of_eventuallyEq
    filter_upwards [iJ] with y hy
    change (e ⟨c y t, -J (i + 2) y⟩).2 = -(e ⟨c y t, J (i + 2) y⟩).2
    simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hy] using
      (e.continuousLinearMapAt ℝ (c y t)).map_neg (J (i + 2) y)
  have tNu :
      adf D (fun y => c y t)
        (fun y => -J (i + 2) y) x =
      -adf D (fun y => c y t) (J (i + 2)) x := by
    simpa only [neg_one_smul, zero_smul, zero_add] using
      dy2 D (hasDerivAt_const x (-1 : ℝ)) a1w
  have k0P : arh F c t (Q i) x =
      arh F c t (T i) x - J (i + 3) x := by
    change arh F c t (fun y => T i y - J (i + 2) y) x =
      arh F c t (T i) x -
        arh F c t (J (i + 2)) x
    simp only [arh, sub_eq_add_neg]
    rw [jo5 D b0B tNt, tNu]
    simp only [smul_add, smul_neg, D]
  have hcomm := h2N F c hc Y hY ht x Z
  change (F.metric t).inner (c x t) (T (i + 1) x) Z =
    (F.metric t).inner (c x t) (arh F c t (T i) x) Z +
      A * (F.metric t).inner (c x t) (J (i + 1) x) Z +
      D.jW (c x t) H S Z (J i x) -
      D.j7 D.v9 (c x t) ![S, J i x, Z] -
      D.j7 D.v9 (c x t) ![J i x, S, Z] +
      D.j7 D.v9 (c x t) ![Z, S, J i x] at hcomm
  change (F.metric t).inner (c x t) (Q (i + 1) x) Z =
    (F.metric t).inner (c x t) (arh F c t (Q i) x) Z +
      A * (F.metric t).inner (c x t) (J (i + 1) x) Z +
      D.jW (c x t) H S Z (J i x) -
      D.j7 D.v9 (c x t) ![S, J i x, Z] -
      D.j7 D.v9 (c x t) ![J i x, S, Z] +
      D.j7 D.v9 (c x t) ![Z, S, J i x]
  rw [k0P]
  change (F.metric t).inner (c x t) (T (i + 1) x - J (i + 3) x) Z = _
  simp only [map_sub, sub_apply]
  rw [hcomm]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem k0R [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (i j m : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let K : ℕ → (y : ℝ) → TangentSpace (𝓡 n) (c y t) := fun k =>
      match k with
      | 0 => afv F c t
      | k + 1 => abb F c k t
    ((ab4 F c t)^[m])
      (fun y => (F.metric t).inner (c y t) (K i y) (K j y)) x =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (m.choose p.1 : ℝ) *
        (F.metric t).inner (c x t) (K (i + p.1) x) (K (j + p.2) x) := by
  let K : ℕ → (y : ℝ) → TangentSpace (𝓡 n) (c y t) := fun k =>
    match k with
    | 0 => afv F c t
    | k + 1 => abb F c k t
  let Y : ℕ → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := fun k =>
    match k with
    | 0 => fun z => afv F c z.2 z.1
    | k + 1 => fun z => abb F c k z.2 z.1
  let P : ℕ → ℕ → ℝ → ℝ := fun r s y =>
    (F.metric t).inner (c y t) (K r y) (K s y)
  have hY (k : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Y k z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    cases k with
    | zero => exact czy F c hc
    | succ k => exact u9.bsO F c hc k
  have hYK (r : ℕ) (y : ℝ) : Y r (y, t) = K r y := by
    cases r <;> rfl
  have hP (r s : ℕ) : ContDiff ℝ ∞ (P r s) := by
    have h := (clf F c hc.aoa
      (Y r) (Y s) (hY r) (hY s)).comp_contDiff
        (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
    simpa only [Function.comp_def, hYK, id_eq, P] using h
  have hnext (r : ℕ) (y : ℝ) :
      arh F c t (K r) y = K (r + 1) y := by
    cases r <;> rfl
  have hpair (r s : ℕ) (y : ℝ) :
      ab4 F c t (P r s) y = P (r + 1) s y + P r (s + 1) y := by
    have h := cPY F c hc (Y r) (Y s) (hY r) (hY s) ht y
    simp only [hYK] at h
    change ab4 F c t (P r s) y =
      (F.metric t).inner (c y t) (arh F c t (K r) y) (K s y) +
        (F.metric t).inner (c y t) (K r y) (arh F c t (K s) y) at h
    simpa only [hnext] using h
  change ((ab4 F c t)^[m]) (P i j) x =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (m.choose p.1 : ℝ) * P (i + p.1) (j + p.2) x
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rw [show ((ab4 F c t)^[m]) (P i j) =
      (fun y => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (m.choose p.1 : ℝ) * P (i + p.1) (j + p.2) y) from funext ih]
    have hd : HasDerivAt
        (fun y => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          (m.choose p.1 : ℝ) * P (i + p.1) (j + p.2) y)
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          (m.choose p.1 : ℝ) * deriv (P (i + p.1) (j + p.2)) x) x :=
      HasDerivAt.fun_sum fun p _ =>
        ((hP (i + p.1) (j + p.2)).differentiable (by simp) x).hasDerivAt.const_mul _
    rw [ab4, hd.deriv, Finset.mul_sum]
    calc
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (oc F c t x)⁻¹ *
          ((m.choose p.1 : ℝ) * deriv (P (i + p.1) (j + p.2)) x)) =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (m.choose p.1 : ℝ) *
            ab4 F c t (P (i + p.1) (j + p.2)) x := by
        apply Finset.sum_congr rfl
        intro p _
        dsimp only [ab4]
        ring
      _ = (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (m.choose p.1 : ℝ) *
            P (i + p.1) (j + p.2 + 1) x) +
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (m.choose p.1 : ℝ) *
            P (i + p.1 + 1) (j + p.2) x := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rw [hpair]
        ring
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 1), ((m + 1).choose p.1 : ℝ) *
          P (i + p.1) (j + p.2) x := by
        rw [Finset.sum_antidiagonal_choose_succ_mul
          (fun r s => P (i + r) (j + s) x) m]
        simp only [Nat.add_assoc]
        congr 1
        apply Finset.sum_congr rfl
        intro p hp
        rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm]
theorem tNx [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (m : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    (F.metric t).inner (c x t) (abb F c (m + 1) t x)
      (afv F c t x) =
      -(∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℝ) *
        (F.metric t).inner (c x t) (abb F c j t x)
          (abb F c (m - j) t x)) := by
  let K : ℕ → (y : ℝ) → Qc (𝓡 n) (c y t) := fun k =>
    match k with
    | 0 => afv F c t
    | k + 1 => abb F c k t
  have h := k0R F c hc 1 0 (m + 1) ht x
  change ((ab4 F c t)^[m + 1])
    (fun y => (F.metric t).inner (c y t) (K 1 y) (K 0 y)) x =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 1), ((m + 1).choose p.1 : ℝ) *
        (F.metric t).inner (c x t) (K (1 + p.1) x) (K (0 + p.2) x) at h
  have horth : (fun y => (F.metric t).inner (c y t) (K 1 y) (K 0 y)) =
      (fun _ : ℝ => 0) := by
    funext y
    exact gsm F c hc (Ioo_subset_Icc_self ht) y
  have hzero (r : ℕ) : ((ab4 F c t)^[r]) (fun _ : ℝ => 0) =
      (fun _ : ℝ => 0) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y
      simp only [ab4, deriv_const, mul_zero]
  rw [horth, hzero, Finset.Nat.sum_antidiagonal_succ'] at h
  simp only [Nat.add_comm 1, Nat.zero_add, K, Nat.choose_self,
    Nat.cast_one, one_mul] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  linarith only [h]
theorem ojI [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (m : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    |(F.metric t).inner (c x t) (abb F c (m + 1) t x)
      (afv F c t x)| ≤
      ∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℝ) *
        (F.metric t).cV (c x t) (abb F c j t x) *
        (F.metric t).cV (c x t) (abb F c (m - j) t x) := by
  let g := F.metric t
  let p := c x t
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hn (Z : Qc (𝓡 n) p) : ‖Z‖ = g.cV p Z := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hinner (U V : Qc (𝓡 n) p) :
      |g.inner p U V| ≤ g.cV p U * g.cV p V := by
    change |inner ℝ U V| ≤ g.cV p U * g.cV p V
    simpa only [hn] using abs_real_inner_le_norm U V
  rw [tNx F c hc m ht x, abs_neg]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h := mul_le_mul_of_nonneg_left
    (hinner (abb F c j t x) (abb F c (m - j) t x))
    (Nat.cast_nonneg ((m + 1).choose j) : (0 : ℝ) ≤ _)
  simpa only [mul_assoc] using h
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY Proofs.M09
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem dlM {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ} (T : r6 n M k)
    (hT : vX T) {gamma : ℝ → M} {x : ℝ}
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma x)
    (Y : Fin k → (s : ℝ) → Qc (𝓡 n) (gamma s))
    (hY : ∀ i, Qg 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun s => (⟨gamma s, Y i s⟩ : Qn (𝓡 n) M)) x) :
    Qo (fun s => T (gamma s) (fun i => Y i s))
      (D.j7 T (gamma x)
        (Fin.cons (jV gamma x) (fun i => Y i x)) +
        ∑ i, T (gamma x) (Function.update (fun j => Y j x) i
          (adf D gamma (Y i) x))) x := by
  classical
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let p := gamma x
  let : FiniteDimensional ℝ (Qc (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) p
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let y : Fin k → ℝ → Qa ℝ (Fin n) :=
    fun i s => (e ⟨gamma s, Y i s⟩).2
  let v : Fin k → ℝ → Qc (𝓡 n) p :=
    fun i s => e.symmL ℝ p (y i s)
  have hy (i : Fin k) : Qu ℝ (y i) x := by
    have h := hY i
    rw [mdifferentiableAt_totalSpace] at h
    exact h.2.differentiableAt
  have hv (i : Fin k) : Qo (v i) (e.symmL ℝ p (deriv (y i) x)) x :=
    (e.symmL ℝ p).hasFDerivAt.comp_hasDerivAt x (hy i).hasDerivAt
  have hvx (i : Fin k) : v i x = Y i x := by
    change e.symmL ℝ p (e ⟨p, Y i x⟩).2 = Y i x
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hp]
    exact e.symmL_continuousLinearMapAt hp _
  let A : ℝ → aei (Qc (𝓡 n) p) k := fun s =>
    aei.toMultilinear.symm ((hT.1 (gamma s)).choose.compLinearMap
      (fun _ => (aO4 p (gamma s)).toLinearMap))
  have dzz (s : ℝ) (w : Fin k → Qc (𝓡 n) p) :
      A s w = T (gamma s) (fun i => aO4 p (gamma s) (w i)) :=
    ((hT.1 (gamma s)).choose_spec _).symm
  have tNH (w : Fin k → Qc (𝓡 n) p) : A x w = T p w := by
    rw [dzz]
    change T p (fun i => aO4 p p (w i)) = T p w
    simp only [fII, ContinuousLinearMap.id_apply]
  have aaL (w : Fin k → Qc (𝓡 n) p) :
      Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (fun q => T q (fun i => aO4 p q (w i))) p :=
    (hT.2 e.baseSet e.open_baseSet (fun i q => aO4 p q (w i))
      (fun i => eLR p (w i))).contMDiffAt (e.open_baseSet.mem_nhds hp)
  have cQa : Qw ℝ ∞ A x := by
    apply aei.kVR
    intro w
    simpa only [dzz, Function.comp_def] using ((aaL w).comp x kN).contDiffAt
  have hl6 := cQa.differentiableAt (by simp)
  have hDA (w : Fin k → Qc (𝓡 n) p) :
      (fderiv ℝ A x 1) w =
        D.j7 T p (Fin.cons (jV gamma x) w) +
          ∑ i, T p (Function.update w i
            (bsW D p (jV gamma x) (w i))) := by
    have hchain : Qo
        (fun s => T (gamma s) (fun i => aO4 p (gamma s) (w i)))
        (mvfderiv (𝓡 n) (fun q => T q (fun i => aO4 p q (w i)))
          p (jV gamma x)) x := by
      have hsmooth : Qw ℝ ∞
          (fun s => T (gamma s) (fun i => aO4 p (gamma s) (w i))) x := by
        simpa only [Function.comp_def] using ((aaL w).comp x kN).contDiffAt
      apply ((hsmooth.differentiableAt (by simp)).hasDerivAt).congr_deriv
      have hcomp := mvfderiv_comp_apply x ((aaL w).mdifferentiableAt (by simp))
        (kN.mdifferentiableAt (by simp)) (1 : ℝ)
      simpa only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
        ContinuousLinearMap.comp_apply, Function.comp_def, jV, p,
        fderiv_apply_one_eq_deriv] using! hcomp
    have tNI : Qo (fun s => A s w)
        (mvfderiv (𝓡 n) (fun q => T q (fun i => aO4 p q (w i)))
          p (jV gamma x)) x :=
      hchain.congr_of_eventuallyEq (Eventually.of_forall fun s => dzz s w)
    calc
      (fderiv ℝ A x 1) w = fderiv ℝ (fun s => A s w) x 1 :=
        (aei.gom hl6 w (1 : ℝ)).symm
      _ = deriv (fun s => A s w) x := rfl
      _ = _ := tNI.deriv
      _ = _ := jrb D T p (jV gamma x) w
  have hC := (aei.eJm
    (E := Qc (𝓡 n) p) (k := k)).hasFDerivAt.comp x hl6.hasFDerivAt
  have tNJ : Qu ℝ (fun s => A s (fun i => v i s)) x :=
    (hC.continuousMultilinearMap_apply (fun i => (hv i).hasFDerivAt)).differentiableAt
  have hprod := aei.fderiv_apply hl6 (fun i => (hv i).differentiableAt) (1 : ℝ)
  rw [hDA] at hprod
  have tNK (i : Fin k) : deriv (v i) x = e.symmL ℝ p (deriv (y i) x) := (hv i).deriv
  simp only [fderiv_apply_one_eq_deriv, tNK, tNH, hvx] at hprod
  have iJ : ∀ᶠ s in 𝓝 x, gamma s ∈ e.baseSet :=
    kN.continuousAt (e.open_baseSet.mem_nhds hp)
  have hrep (s : ℝ) (hs : gamma s ∈ e.baseSet) (i : Fin k) :
      aO4 p (gamma s) (v i s) = Y i s := by
    change e.symmL ℝ (gamma s)
      (e.continuousLinearMapAt ℝ p (e.symmL ℝ p (e ⟨gamma s, Y i s⟩).2)) = Y i s
    rw [e.continuousLinearMapAt_symmL hp,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hs]
    exact e.symmL_continuousLinearMapAt hs _
  have heq : (fun s => T (gamma s) (fun i => Y i s)) =ᶠ[𝓝 x]
      (fun s => A s (fun i => v i s)) := by
    filter_upwards [iJ] with s hs
    rw [dzz]
    simp only [hrep s hs]
  have aFt (i : Fin k) :
      T p (Function.update (fun j => Y j x) i
        (adf D gamma (Y i) x)) =
      T p (Function.update (fun j => Y j x) i (e.symmL ℝ p (deriv (y i) x))) +
        T p (Function.update (fun j => Y j x) i
          (bsW D p (jV gamma x) (Y i x))) := by
    obtain ⟨L, hL⟩ := hT.1 p
    change T p (Function.update (fun j => Y j x) i
      (e.symmL ℝ p (deriv (y i) x) +
        bsW D p (jV gamma x) (Y i x))) = _
    simp only [hL, L.map_update_add]
  apply (tNJ.hasDerivAt.congr_of_eventuallyEq heq).congr_deriv
  change deriv (fun s => A s (fun i => v i s)) x =
    D.j7 T p (Fin.cons (jV gamma x) (fun i => Y i x)) +
      ∑ i, T p (Function.update (fun j => Y j x) i
        (adf D gamma (Y i) x))
  rw [hprod]
  simp_rw [aFt]
  rw [Finset.sum_add_distrib]
  ring
theorem dO6
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {k : ℕ} (T : r6 n M k)
    (hT : vX T)
    (Y : Fin k → (z : ℝ × ℝ) → Qc (𝓡 n) (c z.1 z.2))
    (hY : ∀ i, Qm 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Y i z⟩ : Qn (𝓡 n) M))
      (univ ×ˢ Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    ab4 F c t (fun y => T (c y t) (fun i => Y i (y, t))) x =
      (F.connection t).j7 T (c x t)
        (Fin.cons (afv F c t x) (fun i => Y i (x, t))) +
        ∑ i, T (c x t) (Function.update (fun j => Y j (x, t)) i
          (arh F c t (fun y => Y i (y, t)) x)) := by
  classical
  let D := F.connection t
  let p := c x t
  let theta := (oc F c t x)⁻¹
  let X := jV (n := n) (fun y => c y t) x
  let S := afv F c t x
  let V := fun i => Y i (x, t)
  let W := fun i => adf D (fun y => c y t)
    (fun y => Y i (y, t)) x
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hs : Qj 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y : ℝ => (y, t)) x :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have aak : Qj 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x hs
  have hYs (i : Fin k) : Qg 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨c y t, Y i (y, t)⟩ : Qn (𝓡 n) M)) x :=
    (((hY i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt (by simp)
  have z8 := dlM D T hT aak
    (fun i y => Y i (y, t)) hYs
  obtain ⟨L, hL⟩ := hT.1 p
  have aFt (i : Fin k) :
      T p (Function.update V i (arh F c t (fun y => Y i (y, t)) x)) =
        theta * T p (Function.update V i (W i)) := by
    change T p (Function.update V i (theta • W i)) = theta * T p (Function.update V i (W i))
    simpa only [← hL, smul_eq_mul] using L.map_update_smul V i theta (W i)
  obtain ⟨L', hL'⟩ := (M04.aBA D hT).1 p
  have hlead : D.j7 T p (Fin.cons S V) =
      theta * D.j7 T p (Fin.cons X V) := by
    change D.j7 T p (Fin.cons (theta • X) V) = _
    simpa only [Fin.update_cons_zero, ← hL', smul_eq_mul] using
      L'.map_update_smul (Fin.cons X V) 0 theta X
  rw [ab4, z8.deriv]
  change theta * (D.j7 T p (Fin.cons X V) +
      ∑ i, T p (Function.update V i (W i))) =
    D.j7 T p (Fin.cons S V) +
      ∑ i, T p (Function.update V i (arh F c t (fun y => Y i (y, t)) x))
  rw [hlead]
  simp_rw [aFt]
  rw [mul_add, Finset.mul_sum]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem k0I [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (N : ℕ) {A B R H : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (kq : ∀ s ∈ Ioo a b, s - a ≤ H →
      ∀ y, aiN F c 0 s y ≤ R)
    (eLN : ∀ i ≤ N, ∀ s ∈ Ioo a b, s - a ≤ H → ∀ y,
      deriv (fun r => aiN F c i r y) s -
          am2 F c s (aiN F c i s) y ≤
        -aiN F c (i + 1) s y +
          A * aiN F c i s y + B / (s - a) ^ i) :
    let C := (N : ℝ) + 1 + A * H
    let D := A * C ^ N * R + B * ∑ i ∈ Finset.range (N + 1), C ^ (N - i)
    ∀ x t, t ∈ Ioo a b → t - a ≤ H →
      aiN F c N t x ≤ (C ^ N * R + D * (t - a)) / (t - a) ^ N := by
  let C := (N : ℝ) + 1 + A * H
  let w : ℕ → ℝ := fun i => C ^ (N - i)
  let D := A * C ^ N * R + B * ∑ i ∈ Finset.range (N + 1), w i
  let q : ℕ → ℝ → ℝ → ℝ := fun i y s => aiN F c i s y
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hw (i : ℕ) : 0 ≤ w i := pow_nonneg hC _
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact add_nonneg (mul_nonneg (mul_nonneg hA (pow_nonneg hC _)) hR)
      (mul_nonneg hB (Finset.sum_nonneg (fun i _ => hw i)))
  have hq (i : ℕ) (y s : ℝ) : 0 ≤ q i y s :=
    ((F.metric s).toRiemannianMetric.toCore (c y s)).re_inner_nonneg _
  have d5N (i : ℕ) : ContDiffOn ℝ ∞ (Function.uncurry (q i))
      (univ ×ˢ Ioo a b) := k0S F c hc i
  have hqs (i : ℕ) (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ ∞ (fun y => q i y s) :=
    (d5N i).comp_contDiff (contDiff_id.prodMk contDiff_const)
      (fun _ => ⟨mem_univ _, hs⟩)
  have hvs (s : ℝ) (hs : s ∈ Ioo a b) :
      ContDiff ℝ ∞ (fun y => (oc F c s y)⁻¹) :=
    ((bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, hs⟩)).inv
        (fun y => (aDl F c hc (Ioo_subset_Icc_self hs) y).ne')
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hqt (i : ℕ) (y s : ℝ) (hs : s ∈ Ioo a b) : DifferentiableAt ℝ (q i y) s :=
    (((d5N i).contDiffAt (hopen.mem_nhds ⟨mem_univ y, hs⟩)).comp s
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  change ∀ x t, t ∈ Ioo a b → t - a ≤ H →
    q N x t ≤ (C ^ N * R + D * (t - a)) / (t - a) ^ N
  intro x t ht tO
  have bql (sigma : ℝ) (oO : sigma ∈ Ioo a t) :
      (t - sigma) ^ N * q N x t ≤ C ^ N * R + D * (t - sigma) := by
    let Q : ℝ → ℝ → ℝ := fun y s =>
      ∑ i ∈ Finset.range (N + 1), w i * ((s - sigma) ^ i * q i y s)
    let V : ℝ → ℝ → ℝ := fun y s =>
      ∑ i ∈ Finset.range (N + 1), w i *
        ((i : ℝ) * (s - sigma) ^ (i - 1) * q i y s +
          (s - sigma) ^ i * deriv (q i y) s)
    have hclosed (s : ℝ) (hs : s ∈ Icc sigma t) : s ∈ Ioo a b :=
      ⟨lt_of_lt_of_le oO.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hinner (s : ℝ) (hs : s ∈ Ioo sigma t) : s ∈ Ioo a b :=
      hclosed s (Ioo_subset_Icc_self hs)
    have htime (s : ℝ) (hs : s ∈ Icc sigma t) : s - a ≤ H := by
      linarith only [hs.2, tO]
    have fc3 : ContDiffOn ℝ ∞ (Function.uncurry Q) (univ ×ˢ Ioo a b) := by
      apply ContDiffOn.sum
      intro i _
      exact contDiffOn_const.mul
        (((contDiff_snd.sub contDiff_const).contDiffOn.pow i).mul (d5N i))
    have hQs (s : ℝ) (hs : s ∈ Ioo a b) : ContDiff ℝ ∞ (fun y => Q y s) :=
      fc3.comp_contDiff (contDiff_id.prodMk contDiff_const)
        (fun _ => ⟨mem_univ _, hs⟩)
    have cPx (y s : ℝ) (hs : s ∈ Ioo sigma t) : HasDerivAt (Q y) (V y s) s := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa only [id_eq, mul_one] using!
        (((((hasDerivAt_id s).sub_const sigma).fun_pow i).fun_mul
          (hqt i y s (hinner s hs)).hasDerivAt).const_mul (w i))
    have b0x (y s : ℝ) (hs : s ∈ Ioo a b) :
        am2 F c s (fun z => Q z s) y =
          ∑ i ∈ Finset.range (N + 1), w i * (s - sigma) ^ i *
            am2 F c s (fun z => q i z s) y := by
      have hqa (i : ℕ) : ContDiff ℝ ∞ (ab4 F c s (fun z => q i z s)) :=
        (hvs s hs).mul (contDiff_infty_iff_deriv.mp (hqs i s hs)).2
      have fO (z : ℝ) : ab4 F c s (fun u => Q u s) z =
          ∑ i ∈ Finset.range (N + 1), w i * (s - sigma) ^ i *
            ab4 F c s (fun u => q i u s) z := by
        have hd : HasDerivAt (fun u => Q u s)
            (∑ i ∈ Finset.range (N + 1), w i *
              ((s - sigma) ^ i * deriv (fun u => q i u s) z)) z :=
          HasDerivAt.fun_sum fun i _ =>
            ((((hqs i s hs).differentiable (by simp) z).hasDerivAt.const_mul
              ((s - sigma) ^ i)).const_mul (w i))
        rw [ab4, hd.deriv, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [ab4]
        ring
      have hd : HasDerivAt
          (fun z => ∑ i ∈ Finset.range (N + 1), w i * (s - sigma) ^ i *
            ab4 F c s (fun u => q i u s) z)
          (∑ i ∈ Finset.range (N + 1), w i * (s - sigma) ^ i *
            deriv (ab4 F c s (fun u => q i u s)) y) y :=
        HasDerivAt.fun_sum fun i _ =>
          ((hqa i).differentiable (by simp) y).hasDerivAt.const_mul _
      change ab4 F c s
        (fun z => ab4 F c s (fun u => Q u s) z) y = _
      rw [show (fun z => ab4 F c s (fun u => Q u s) z) =
        (fun z => ∑ i ∈ Finset.range (N + 1), w i * (s - sigma) ^ i *
          ab4 F c s (fun u => q i u s) z) from funext fO]
      rw [ab4, hd.deriv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [am2, ab4]
      ring
    have tOp (y s : ℝ) (hs : s ∈ Ioo sigma t) :
        V y s ≤ am2 F c s (fun z => Q z s) y + D := by
      let delta := s - sigma
      let L : ℕ → ℝ := fun i => w i *
        ((i : ℝ) * delta ^ (i - 1) * q i y s + delta ^ i *
          (deriv (q i y) s - am2 F c s (fun z => q i z s) y))
      let T : ℕ → ℝ := fun i => w i * delta ^ i * q (i + 1) y s
      have hdelta : 0 ≤ delta := sub_nonneg.mpr hs.1.le
      have aoM : 0 < s - a := sub_pos.mpr (hinner s hs).1
      have okm : delta ≤ s - a := by dsimp only [delta]; linarith only [oO.1]
      have hOY : delta ≤ H := okm.trans (htime s (Ioo_subset_Icc_self hs))
      have tOq (i : ℕ) : 0 ≤ T i :=
        mul_nonneg (mul_nonneg (hw i) (pow_nonneg hdelta i)) (hq (i + 1) y s)
      have boc (i : ℕ) : delta ^ i * (B / (s - a) ^ i) ≤ B := by
        calc
          _ = (delta ^ i * B) / (s - a) ^ i := by ring
          _ ≤ B := (div_le_iff₀ (pow_pos aoM i)).mpr (by
            have h := mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hdelta okm i) hB
            simpa only [mul_comm] using h)
      have hterm (i : ℕ) (hi : i ≤ N) :
          L i ≤ w i * ((i : ℝ) * delta ^ (i - 1) * q i y s +
            delta ^ i * (-q (i + 1) y s + A * q i y s)) + w i * B := by
        have z8 := mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left
            (eLN i hi s (hinner s hs) (htime s (Ioo_subset_Icc_self hs)) y)
            (pow_nonneg hdelta i)) ((i : ℝ) * delta ^ (i - 1) * q i y s)) (hw i)
        have hf := mul_le_mul_of_nonneg_left (boc i) (hw i)
        change w i * (delta ^ i *
          (deriv (q i y) s - am2 F c s (fun z => q i z s) y) +
            (i : ℝ) * delta ^ (i - 1) * q i y s) ≤ _ at z8
        dsimp only [L]
        nlinarith only [z8, hf]
      have hbase : L 0 ≤ A * C ^ N * R + B * w 0 - T 0 := by
        have h0 := hterm 0 (Nat.zero_le N)
        have hqR := kq s (hinner s hs) (htime s (Ioo_subset_Icc_self hs)) y
        have aQ9 := mul_le_mul_of_nonneg_left hqR
          (mul_nonneg hA (pow_nonneg hC N))
        simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul,
          w, Nat.sub_zero] at h0
        dsimp only [T, w]
        simp only [pow_zero, mul_one, Nat.sub_zero]
        change A * C ^ N * q 0 y s ≤ A * C ^ N * R at aQ9
        nlinarith only [h0, aQ9]
      have hstep (i : ℕ) (hi : i + 1 ≤ N) :
          L (i + 1) ≤ T i - T (i + 1) + B * w (i + 1) := by
        have tOr : w i = C * w (i + 1) := by
          dsimp only [w]
          rw [show N - i = N - (i + 1) + 1 by omega, pow_succ]
          ring
        have hiR : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
        have hcoef : ((i + 1 : ℕ) : ℝ) + A * delta ≤ C := by
          have h := mul_le_mul_of_nonneg_left hOY hA
          dsimp only [C]
          linarith only [hiR, h]
        have aQ9 : w (i + 1) *
            (((i + 1 : ℕ) : ℝ) * delta ^ i * q (i + 1) y s +
              delta ^ (i + 1) * (A * q (i + 1) y s)) ≤ T i := by
          calc
            _ = (w (i + 1) * delta ^ i * q (i + 1) y s) *
                (((i + 1 : ℕ) : ℝ) + A * delta) := by rw [pow_succ]; ring
            _ ≤ (w (i + 1) * delta ^ i * q (i + 1) y s) * C :=
              mul_le_mul_of_nonneg_left hcoef
                (mul_nonneg (mul_nonneg (hw (i + 1)) (pow_nonneg hdelta i))
                  (hq (i + 1) y s))
            _ = T i := by dsimp only [T]; rw [tOr]; ring
        have h := hterm (i + 1) hi
        simp only [Nat.add_sub_cancel] at h
        dsimp only [T] at *
        nlinarith only [h, aQ9]
      have hfinite : ∀ k ≤ N,
          ∑ i ∈ Finset.range (k + 1), L i ≤
            A * C ^ N * R + B * ∑ i ∈ Finset.range (k + 1), w i - T k := by
        intro k
        induction k with
        | zero =>
          intro _
          simpa only [Nat.zero_add, Finset.sum_range_one] using hbase
        | succ k ih =>
          intro hk
          have aeH := ih (Nat.le_trans (Nat.le_succ k) hk)
          have hnext := hstep k hk
          rw [Finset.sum_range_succ L (k + 1), Finset.sum_range_succ w (k + 1)]
          linarith only [aeH, hnext]
      have aro : V y s - am2 F c s (fun z => Q z s) y =
          ∑ i ∈ Finset.range (N + 1), L i := by
        rw [b0x y s (hinner s hs)]
        dsimp only [V]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [L, delta]
        ring
      have hbound := hfinite N le_rfl
      have hnon := tOq N
      dsimp only [D]
      linarith only [aro, hbound, hnon]
    have tOs (y : ℝ) : Q y sigma = C ^ N * q 0 y sigma := by
      dsimp only [Q]
      rw [Finset.sum_eq_single 0]
      · simp [w]
      · intro i _ hi
        simp [hi]
      · intro hi
        exact False.elim (hi (by simp))
    have acM := Poincare.acI.jqY
      (F := Q) (V := V) (w := fun y s => (oc F c s y)⁻¹)
      (B := fun _ _ => 0) (p := c9) (K := 0) (d := D) (R := C ^ N * R)
      (by unfold c9; positivity) oO.2 (by norm_num) hD
      (fc3.continuousOn.mono (fun z hz => ⟨hz.1, hclosed z.2 hz.2⟩))
      (fun s hs y => by
        dsimp only [Q]
        apply Finset.sum_congr rfl
        intro i _
        have h := h3i F c hc i (hclosed s hs) y
        change q i (y + c9) s = q i y s at h
        rw [h])
      cPx
      (fun y s hs => (hvs s (hinner s hs)).differentiable (by simp) y)
      (fun y s hs => (contDiff_infty_iff_deriv.mp (hQs s (hinner s hs))).2.differentiable
        (by simp) y)
      (fun y s hs => by
        simp only [zero_mul, add_zero]
        change V y s ≤ am2 F c s (fun z => Q z s) y + D
        exact tOp y s hs)
      (fun y => by
        rw [tOs]
        exact mul_le_mul_of_nonneg_left
          (kq sigma (hclosed sigma ⟨le_rfl, oO.2.le⟩)
            (htime sigma ⟨le_rfl, oO.2.le⟩) y) (pow_nonneg hC N))
    have h := acM x t ⟨oO.2.le, le_rfl⟩
    simp only [zero_mul, Real.exp_zero, mul_one] at h
    have htop : w N * ((t - sigma) ^ N * q N x t) ≤ Q x t :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hw i)
        (mul_nonneg (pow_nonneg (sub_nonneg.mpr oO.2.le) i) (hq i x t)))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
    simpa only [w, Nat.sub_self, pow_zero, one_mul] using htop.trans h
  have ae3 : ∀ᶠ sigma in 𝓝[>] a,
      (t - sigma) ^ N * q N x t ≤ C ^ N * R + D * (t - sigma) := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with sigma oO
    exact bql sigma oO
  have hleft : Tendsto (fun sigma => (t - sigma) ^ N * q N x t) (𝓝[>] a)
      (𝓝 ((t - a) ^ N * q N x t)) :=
    (show Continuous (fun sigma : ℝ => (t - sigma) ^ N * q N x t) by
      fun_prop).continuousAt.tendsto |>.mono_left nhdsWithin_le_nhds
  have hright : Tendsto (fun sigma => C ^ N * R + D * (t - sigma)) (𝓝[>] a)
      (𝓝 (C ^ N * R + D * (t - a))) :=
    (show Continuous (fun sigma : ℝ => C ^ N * R + D * (t - sigma)) by
      fun_prop).continuousAt.tendsto |>.mono_left nhdsWithin_le_nhds
  have abE := le_of_tendsto_of_tendsto hleft hright ae3
  exact (le_div_iff₀ (pow_pos (sub_pos.mpr ht.1) N)).mpr
    (by simpa only [mul_comm] using abE)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
theorem tNX (hc : aeE F c)
    {K0 K1 K2 : ℝ} (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {alpha beta x0 : ℝ} (hab : alpha ≤ beta) (hx0 : x0 ∈ Icc alpha beta)
    {t ε r B P1 P2 : ℝ} (ht : t ∈ Ioo a b) (hε : 0 < ε) (hr : 0 < r)
    (hB : 0 ≤ B) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hcap : ∀ x ∈ Icc alpha beta, ah2 F c t x ≤ B)
    (psi : ℝ → ℝ) (aad : ContDiff ℝ 2 psi)
    (d5O : ∀ z, 0 ≤ psi z ∧ psi z ≤ 1)
    (b9W : tsupport psi ⊆ Ioo (-(9 / 20 : ℝ)) (9 / 20 : ℝ))
    (dzs : ∀ z, |deriv psi z| ≤ P1)
    (fdl : ∀ z, |deriv (deriv psi) z| ≤ P2)
    (clh : (9 / 20 : ℝ) * r ≤ akH F c t alpha x0)
    (b9X : (9 / 20 : ℝ) * r ≤ akH F c t x0 beta) :
    let I : ℝ → ℝ := fun tau => ∫ x in alpha..beta,
      psi (akH F c tau x0 x / r) *
        ati F c ε tau x * oc F c tau x
    DifferentiableAt ℝ I t ∧ deriv I t ≤
      (P2 / r ^ 2 + (P1 / r) * (K2 * akH F c t alpha beta +
        B * aNF F c t alpha beta)) *
          (aNF F c t alpha beta + ε * akH F c t alpha beta) +
        (aAS K0 K1 K2 + K2) * I t + aAS K0 K1 K2 * akH F c t alpha beta := by
  dsimp only
  let phi := fun x => psi (akH F c t x0 x / r)
  let h := ati F c ε t
  let v := oc F c t
  let I : ℝ → ℝ := fun tau => ∫ x in alpha..beta,
    psi (akH F c tau x0 x / r) *
      ati F c ε tau x * oc F c tau x
  let Zt := fun x => deriv (fun tau => psi (akH F c tau x0 x / r) *
    ati F c ε tau x * oc F c tau x) t
  let L := akH F c t alpha beta
  let Theta := aNF F c t alpha beta
  let C1 := aAS K0 K1 K2
  let A := C1 + K2
  let C := (P1 / r) * (K2 * L + B * Theta)
  let J := ∫ x in alpha..beta, h x * v x
  let G := ∫ x in alpha..beta, phi x * am2 F c t h x * v x
  let k1h := ∫ x in alpha..beta, phi x * v x
  change DifferentiableAt ℝ I t ∧ deriv I t ≤
    (P2 / r ^ 2 + C) * (Theta + ε * L) + A * I t + C1 * L
  have hclosed := Ioo_subset_Icc_self ht
  obtain ⟨_hIc, tN0, _hZtime, dO9⟩ :=
    ojZ F c hc alpha beta x0 r hε psi aad
  have hIt : HasDerivAt I (∫ x in alpha..beta, Zt x) t := dO9 t ht
  refine ⟨hIt.differentiableAt, ?_⟩
  have hZt : Continuous Zt := tN0.comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hv : ContDiff ℝ ∞ v := (bqj F c hc).comp_contDiff
    (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hh : ContDiff ℝ 2 h :=
    ((dPa F c hε (cG9 F c hc)).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have jw : ContDiff ℝ 2 phi := tN1 F c hc hclosed x0 r psi aad
  have alA (x : ℝ) : 0 < v x := aDl F c hc hclosed x
  have hh0 (x : ℝ) : 0 ≤ h x := (d5I F c hε t x).le
  have aW0 (x : ℝ) : 0 ≤ phi x := (d5O _).1
  have fO {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
      ContDiff ℝ 1 (ab4 F c t f) :=
    ((hv.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).inv (fun x => (alA x).ne')).mul hf.deriv'
  have kJ {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
      Continuous (am2 F c t f) :=
    (hv.continuous.inv₀ (fun x => (alA x).ne')).mul (fO hf).continuous_deriv_one
  have hJi : IntervalIntegrable (fun x => h x * v x) volume alpha beta :=
    (hh.continuous.mul hv.continuous).intervalIntegrable alpha beta
  have hGi : IntervalIntegrable
      (fun x => phi x * am2 F c t h x * v x) volume alpha beta :=
    ((jw.continuous.mul (kJ hh)).mul hv.continuous).intervalIntegrable alpha beta
  have hIi : IntervalIntegrable (fun x => phi x * h x * v x) volume alpha beta :=
    ((jw.continuous.mul hh.continuous).mul hv.continuous).intervalIntegrable alpha beta
  have hLi : IntervalIntegrable (fun x => phi x * v x) volume alpha beta :=
    (jw.continuous.mul hv.continuous).intervalIntegrable alpha beta
  have hpoint (x : ℝ) (hx : x ∈ Icc alpha beta) :
      Zt x ≤ C * (h x * v x) + phi x * am2 F c t h x * v x +
        A * (phi x * h x * v x) + C1 * (phi x * v x) := by
    have hp := (tN2 F c hc h0 h1 h2 af6
      hab hx0 hx ht hε hr hB hcap psi hP1 aad (d5O _).1 (dzs _)).2
    calc
      _ ≤ (C * h x + phi x * am2 F c t h x +
          A * phi x * h x + C1 * phi x) * v x := hp
      _ = _ := by ring
  have hstart : deriv I t ≤ C * J + G + A * I t + C1 * k1h := by
    rw [hIt.deriv]
    calc
      _ ≤ ∫ x in alpha..beta,
          C * (h x * v x) + phi x * am2 F c t h x * v x +
            A * (phi x * h x * v x) + C1 * (phi x * v x) :=
        intervalIntegral.integral_mono_on hab (hZt.intervalIntegrable alpha beta)
          ((((hJi.const_mul C).add hGi).add (hIi.const_mul A)).add (hLi.const_mul C1)) hpoint
      _ = _ := by
        rw [intervalIntegral.integral_add (((hJi.const_mul C).add hGi).add (hIi.const_mul A))
            (hLi.const_mul C1),
          intervalIntegral.integral_add ((hJi.const_mul C).add hGi) (hIi.const_mul A),
          intervalIntegral.integral_add (hJi.const_mul C) hGi,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  obtain ⟨k1i, h3E, hDA, hDB⟩ :=
    tN3 F c hc hclosed hr alpha beta x0 psi aad b9W clh b9X
  have aE3 : G = ∫ x in alpha..beta,
      h x * am2 F c t phi x * v x :=
    tN4 F c hc ht phi h jw hh alpha beta k1i h3E hDA hDB
  have alh : G ≤ (P2 / r ^ 2) * J := by
    rw [aE3]
    calc
      _ ≤ ∫ x in alpha..beta, (P2 / r ^ 2) * (h x * v x) := by
        apply intervalIntegral.integral_mono_on hab
          (((hh.continuous.mul (kJ jw)).mul hv.continuous).intervalIntegrable alpha beta)
          (hJi.const_mul (P2 / r ^ 2))
        intro x _hx
        have j8 : am2 F c t phi x ≤ P2 / r ^ 2 :=
          (le_abs_self _).trans (tN5 F c hc hclosed hr x0 x
            psi aad (dzs _) (fdl _)).2
        calc
          _ ≤ h x * (P2 / r ^ 2) * v x := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left j8 (hh0 x)) (alA x).le
          _ = _ := by ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  have tN6 : k1h ≤ L := by
    apply intervalIntegral.integral_mono_on hab hLi (hv.continuous.intervalIntegrable alpha beta)
    intro x _hx
    exact mul_le_of_le_one_left (alA x).le (d5O _).2
  have hk : Continuous (ah2 F c t) :=
    (dl5 F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, hclosed⟩)
  have hJ : J ≤ Theta + ε * L := by
    calc
      _ ≤ ∫ x in alpha..beta, (ah2 F c t x + ε) * v x := by
        apply intervalIntegral.integral_mono_on hab hJi
          (((hk.add continuous_const).mul hv.continuous).intervalIntegrable alpha beta)
        intro x _hx
        change h x * v x ≤ (ah2 F c t x + ε) * v x
        have zL : h x - ah2 F c t x ≤ ε :=
          k1j F c hε.le t x
        exact mul_le_mul_of_nonneg_right
          (by linarith only [zL]) (alA x).le
      _ = Theta + ε * L := by
        have hki : IntervalIntegrable (fun x => ah2 F c t x * v x)
            volume alpha beta := (hk.mul hv.continuous).intervalIntegrable alpha beta
        have hvi : IntervalIntegrable (fun x => ε * v x) volume alpha beta :=
          (hv.continuous.const_mul ε).intervalIntegrable alpha beta
        simp_rw [add_mul]
        rw [intervalIntegral.integral_add hki hvi, intervalIntegral.integral_const_mul]
        rfl
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg_of_forall hab (aPJ F c t)
  have c9k : 0 ≤ Theta := intervalIntegral.integral_nonneg_of_forall hab
    (fun x => mul_nonneg (bIe F c t x) (aPJ F c t x))
  have hC1 : 0 ≤ C1 := by
    dsimp only [C1, aAS, aPK]
    positivity
  have hcoef : 0 ≤ P2 / r ^ 2 + C := add_nonneg (div_nonneg hP2 (sq_nonneg r))
    (mul_nonneg (div_nonneg hP1 hr.le)
      (add_nonneg (mul_nonneg h2 hL) (mul_nonneg hB c9k)))
  calc
    deriv I t ≤ C * J + G + A * I t + C1 * k1h := hstart
    _ ≤ C * J + (P2 / r ^ 2) * J + A * I t + C1 * L := by
      linarith [mul_le_mul_of_nonneg_left tN6 hC1]
    _ = (P2 / r ^ 2 + C) * J + A * I t + C1 * L := by ring
    _ ≤ (P2 / r ^ 2 + C) * (Theta + ε * L) + A * I t + C1 * L := by
      linarith only [mul_le_mul_of_nonneg_left hJ hcoef]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem kYn
    (F : bY n M (Icc a b)) {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J)
    (hH : Qm 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × ℝ => (⟨c z.1 z.2, adK F c z.2 z.1⟩ :
        Qn (𝓡 n) M)) (univ ×ˢ interior J))
    {s t : ℝ} (hst : s ≤ t) (hsub : Icc s t ⊆ J) (x : ℝ) :
    oc F c t x = oc F c s x *
      Real.exp (-(∫ r in s..t, ajm F c r x +
        abB F c r x)) := by
  obtain ⟨hv, hA⟩ := jpK F hc
  have hmaps : MapsTo (fun r : ℝ => (x, r)) (Icc s t) (univ ×ˢ J) :=
    fun _ hr => ⟨mem_univ _, hsub hr⟩
  have bHN : Qd (fun r => oc F c r x) (Icc s t) :=
    hv.comp (s := Icc s t) (f := fun r : ℝ => (x, r))
      (continuous_const.prodMk continuous_id).continuousOn hmaps
  have fH3 : Qd
      (fun r => ajm F c r x + abB F c r x) (Icc s t) :=
    hA.comp (s := Icc s t) (f := fun r : ℝ => (x, r))
      (continuous_const.prodMk continuous_id).continuousOn hmaps
  have hpos (r : ℝ) (hr : r ∈ Icc s t) : 0 < oc F c r x :=
    Real.sqrt_pos.mpr ((F.metric r).pos _ _ (hc.immersed r (hsub hr) x))
  have hlog := bHN.log (fun r hr => (hpos r hr).ne')
  have hio : Ioo s t ⊆ interior J :=
    isOpen_Ioo.subset_interior_iff.mpr (Ioo_subset_Icc_self.trans hsub)
  have hderiv (r : ℝ) (hr : r ∈ Ioo s t) :
      Qo (fun u => Real.log (oc F c u x))
        (-(ajm F c r x + abB F c r x)) r := by
    have aZy := (hpos r (Ioo_subset_Icc_self hr)).ne'
    convert! (tEX F hc hH
      (hio hr) x).log aZy using 1
    field_simp
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hlog hderiv
    (ContinuousOn.intervalIntegrable_of_Icc hst fH3).neg
  rw [intervalIntegral.integral_neg] at avp
  have tFS : Real.log (oc F c t x) = Real.log (oc F c s x) -
      ∫ r in s..t, ajm F c r x + abB F c r x := by
    linarith
  calc
    _ = Real.exp (Real.log (oc F c t x)) :=
      (Real.exp_log (hpos t ⟨hst, le_rfl⟩)).symm
    _ = _ := by
      rw [tFS, sub_eq_add_neg, Real.exp_add, Real.exp_log (hpos s ⟨le_rfl, hst⟩)]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L S : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle L, W)
local notation "XR" => C(AddCircle L, ℝ)
local notation "Y" => C(AddCircle c9, W)
theorem tDT
    [Fact (0 < L)]
    (F : bY n M (Icc a b)) (_hS : 0 < S) (hab : a + S ≤ b)
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ z, ρ (e z) = z)
    (Q P : ℕ → C(Icc (0 : ℝ) S, X)) (q p : C(Icc (0 : ℝ) S, X))
    (D : ℕ → C(Icc (0 : ℝ) S, XR)) (d : C(Icc (0 : ℝ) S, XR))
    (psi : ℕ → ℝ → ℝ → ℝ) (c : ℕ → ℝ → ℝ → M)
    (hQ : Tendsto Q atTop (𝓝 q)) (hP : Tendsto P atTop (𝓝 p))
    (hD : Tendsto D atTop (𝓝 d))
    (hder : ∀ j (t : Icc (0 : ℝ) S) (x : ℝ),
      HasDerivAt (fun y : ℝ => Q j t (y : AddCircle L)) (P j t (x : AddCircle L)) x)
    (anG : ∀ j (t : Icc (0 : ℝ) S) z, Q j t z ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (Q j t z) (P j t z) ≠ 0)
    (c8Z : ∀ (t : Icc (0 : ℝ) S) z, q t z ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q t z) (p t z) ≠ 0)
    (nT : ∀ j (t : Icc (0 : ℝ) S) z, Q j t z = e (ρ (Q j t z)))
    (aad : ∀ j (t : Icc (0 : ℝ) S), ContDiff ℝ 1 (psi j t))
    (hpos : ∀ j (t : Icc (0 : ℝ) S) x, 0 < deriv (psi j t) x)
    (ck3 : ∀ j (t : Icc (0 : ℝ) S) (x : ℝ),
      D j t (x : AddCircle L) = psi j t x - x)
    (sO : ∀ j (t : Icc (0 : ℝ) S) x,
      c j x (a + t) = ρ (Q j t ((psi j t ((L / c9) * x) : ℝ) : AddCircle L))) :
    ∃ (R ofW : ℕ → C(Icc (0 : ℝ) S, Y)) (r s : C(Icc (0 : ℝ) S, Y)),
      Tendsto R atTop (𝓝 r) ∧ Tendsto ofW atTop (𝓝 s) ∧
      (∀ j (t : Icc (0 : ℝ) S) (x : ℝ),
        R j t (x : AddCircle c9) = e (c j x (a + t))) ∧
      (∀ j (t : Icc (0 : ℝ) S) (x : ℝ), ofW j t (x : AddCircle c9) =
        mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x (a + t))
          (afv F (c j) (a + t) x)) ∧
      ∀ (t : Icc (0 : ℝ) S) (x : ℝ),
        let y : AddCircle L := ((L / c9) * x +
          d t (((L / c9) * x : ℝ) : AddCircle L) : ℝ)
        let z := q t y
        let v := mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z (p t y)
        let ell := Real.sqrt ((F.metric (a + t)).inner (ρ z) v v)
        r t (x : AddCircle c9) = z ∧
          s t (x : AddCircle c9) = ell⁻¹ • p t y := by
  classical
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  let κ := L / c9
  have hκ : 0 < κ := div_pos (Fact.out : 0 < L) (Fact.out : 0 < c9)
  let Z := Icc (0 : ℝ) S × AddCircle L
  let Ω : Set (W × W) := {z | z.1 ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1 z.2 ≠ 0}
  let A := Icc a b × Ω
  have d7 := (cG1 F hU hρ
    (f := fun _ => 0) contMDiff_const).1.continuousOn
  have hmap : Continuous (fun z : A => ((z.1.1, z.2.1.1), z.2.1.2)) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd).fst).prodMk
      (continuous_subtype_val.comp continuous_snd).snd
  have hsq : Continuous (fun z : A => (F.metric z.1).inner (ρ z.2.1.1)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.2.1.1 z.2.1.2)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.2.1.1 z.2.1.2)) :=
    d7.comp_continuous hmap (fun z => ⟨⟨z.1.2, z.2.2.1⟩, mem_univ _⟩)
  let N : C(A, W) := ⟨fun z =>
    (Real.sqrt ((F.metric z.1).inner (ρ z.2.1.1)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.2.1.1 z.2.1.2)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.2.1.1 z.2.1.2)))⁻¹ • z.2.1.2,
    (hsq.sqrt.inv₀ (fun z =>
      (Real.sqrt_pos.mpr ((F.metric z.1).pos _ _ z.2.2.2)).ne')).smul
        (continuous_subtype_val.comp continuous_snd).snd⟩
  let bundle (w : C(Z, W) × C(Z, W)) : C(Z, W × W) := w.1.prodMk w.2
  have d5h : Continuous bundle := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.fst.eval continuous_snd).prodMk
      (continuous_fst.snd.eval continuous_snd)
  let J (j : ℕ) : C(Z, W × W) := bundle ((Q j).uncurry, (P j).uncurry)
  let J0 : C(Z, W × W) := bundle (q.uncurry, p.uncurry)
  have hQu := (ContinuousMap.continuous_uncurry.tendsto q).comp hQ
  have hPu := (ContinuousMap.continuous_uncurry.tendsto p).comp hP
  have hDu := (ContinuousMap.continuous_uncurry.tendsto d).comp hD
  have hJ : Tendsto J atTop (𝓝 J0) :=
    (d5h.tendsto _).comp (hQu.prodMk_nhds hPu)
  let Jn (j : ℕ) : C(Z, Ω) :=
    ⟨fun z => ⟨J j z, anG j z.1 z.2⟩, (J j).continuous.subtype_mk _⟩
  let j0 : C(Z, Ω) :=
    ⟨fun z => ⟨J0 z, c8Z z.1 z.2⟩, J0.continuous.subtype_mk _⟩
  let inc : C(Ω, W × W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hJn : Tendsto Jn atTop (𝓝 j0) := by
    apply (inc.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    exact hJ
  have htime (z : Z) : a + (z.1 : ℝ) ∈ Icc a b :=
    ⟨le_add_of_nonneg_right z.1.2.1, (add_le_add le_rfl z.1.2.2).trans hab⟩
  let T : C(Z, Icc a b) := ⟨fun z => ⟨a + z.1, htime z⟩,
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).subtype_mk htime⟩
  let timed (w : C(Z, Ω)) : C(Z, A) := T.prodMk w
  have fHZ : Continuous timed := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (T.continuous.comp continuous_snd).prodMk (continuous_fst.eval continuous_snd)
  let Sn (j : ℕ) : C(Z, W) := N.comp (timed (Jn j))
  let s0 : C(Z, W) := N.comp (timed j0)
  have hSn : Tendsto Sn atTop (𝓝 s0) :=
    (N.continuous_postcomp.tendsto _).comp ((fHZ.tendsto _).comp hJn)
  let labels (w : C(Z, ℝ)) : C(Z, Z) := ⟨fun z => (z.1, z.2 + (w z : AddCircle L)),
    continuous_fst.prodMk
      (continuous_snd.add (continuous_quotient_mk'.comp w.continuous))⟩
  have ae0 : Continuous labels := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.fst.prodMk (continuous_snd.snd.add
      (continuous_quotient_mk'.comp (continuous_fst.eval continuous_snd)))
  let Ln (j : ℕ) := labels (D j).uncurry
  let l0 := labels d.uncurry
  have hLn : Tendsto Ln atTop (𝓝 l0) := (ae0.tendsto _).comp hDu
  let d5p := AddCircle.homeomorphAddCircle c9 L
    (Fact.out : 0 < c9).ne' (Fact.out : 0 < L).ne'
  let scale : C(AddCircle c9, AddCircle L) := ⟨d5p, d5p.continuous⟩
  have jg (x : ℝ) : scale (x : AddCircle c9) = ((κ * x : ℝ) : AddCircle L) := by
    change ((x * (c9⁻¹ * L) : ℝ) : AddCircle L) = _
    congr 1
    dsimp only [κ]
    ring
  let dOK : C(Icc (0 : ℝ) S × AddCircle c9, Z) :=
    ⟨fun z => (z.1, scale z.2), continuous_fst.prodMk (scale.continuous.comp continuous_snd)⟩
  let Rn (j : ℕ) := (((Q j).uncurry.comp (Ln j)).comp dOK).curry
  let rn := ((q.uncurry.comp l0).comp dOK).curry
  let Sfn (j : ℕ) := (((Sn j).comp (Ln j)).comp dOK).curry
  let sf := ((s0.comp l0).comp dOK).curry
  have hRn : Tendsto Rn atTop (𝓝 rn) :=
    (ContinuousMap.continuous_curry.tendsto _).comp
      ((dOK.continuous_precomp.tendsto _).comp (hQu.compCM hLn))
  have tE5 : Tendsto Sfn atTop (𝓝 sf) :=
    (ContinuousMap.continuous_curry.tendsto _).comp
      ((dOK.continuous_precomp.tendsto _).comp (hSn.compCM hLn))
  have agN (j : ℕ) (t : Icc (0 : ℝ) S) (x : ℝ) :
      Ln j (dOK (t, (x : AddCircle c9))) =
        (t, ((psi j t (κ * x) : ℝ) : AddCircle L)) := by
    change (t, scale (x : AddCircle c9) +
      ((D j t (scale (x : AddCircle c9)) : ℝ) : AddCircle L)) =
        (t, ((psi j t (κ * x) : ℝ) : AddCircle L))
    apply congrArg (fun z : AddCircle L => (t, z))
    rw [jg, ck3, ← AddCircle.coe_add]
    congr 1
    ring
  have ad5 (j : ℕ) (t : Icc (0 : ℝ) S) (x : ℝ) :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x (a + t))
        (afv F (c j) (a + t) x) =
        Sn j (t, ((psi j t (κ * x) : ℝ) : AddCircle L)) := by
    let f : ℝ → W := fun y => Q j t (y : AddCircle L)
    let f' : ℝ → W := fun y => P j t (y : AddCircle L)
    let gamma : ℝ → M := fun y => ρ (f y)
    let kX4 := fun y (_ : ℝ) => gamma y
    let phi : ℝ → ℝ := fun y => psi j t (κ * y)
    have fcS (y : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) gamma y :=
      ((hρ.contMDiffAt (hU.mem_nhds (anG j t (y : AddCircle L)).1)).mdifferentiableAt
        (by simp)).comp y (hder j t y).differentiableAt.mdifferentiableAt
    have abx (y : ℝ) : jV (n := n) gamma y =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f y) (f' y) := by
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ f) y) 1 = _
      erw [mfderiv_comp y
        ((hρ.contMDiffAt (hU.mem_nhds (anG j t (y : AddCircle L)).1)).mdifferentiableAt
          (by simp)) (hder j t y).differentiableAt.mdifferentiableAt,
        ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
        (hder j t y).hasFDerivAt.fderiv]
      exact congrArg (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f y))
        (ContinuousLinearMap.toSpanSingleton_apply_one ℝ (f' y))
    obtain ⟨hret, tE6, _⟩ := boq he hU heU hρ hρe
    have hpush (y : ℝ) : mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma y)
        (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (f y) (f' y)) = f' y := by
      have hchain := ((hret.contDiffAt
        (hU.mem_nhds (anG j t (y : AddCircle L)).1)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt y (hder j t y)
      have heq : (fun z : ℝ => (e ∘ ρ) (f z)) = f :=
        funext fun z => (nT j t (z : AddCircle L)).symm
      change HasDerivAt (fun z : ℝ => (e ∘ ρ) (f z))
        (fderiv ℝ (e ∘ ρ) (f y) (f' y)) y at hchain
      rw [heq] at hchain
      rw [← tE6 (f y) (anG j t (y : AddCircle L)).1 (f' y)]
      exact hchain.unique (hder j t y)
    have hlin : HasDerivAt (fun y : ℝ => κ * y) κ x := by
      simpa +instances only [id_eq, mul_one] using! (hasDerivAt_id x).const_mul κ
    have jw : HasDerivAt phi (deriv (psi j t) (κ * x) * κ) x := by
      simpa only [phi, Function.comp_def, smul_eq_mul, mul_comm] using
        ((aad j t).differentiable (by norm_num) (κ * x)).hasDerivAt.scomp x hlin
    have mo : 0 < deriv (psi j t) (κ * x) * κ := mul_pos (hpos j t _) hκ
    have c8R : (fun y => c j y (a + t)) = fun y => gamma (phi y) :=
      funext (sO j t)
    have ofY := congrArg (fun g : ℝ → M =>
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (g x)
        (((F.metric (a + t)).cV (g x) (jV (n := n) g x))⁻¹ •
          jV (n := n) g x) : W)) c8R
    change mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x (a + t))
        (afv F (c j) (a + t) x) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma (phi x))
        (afv F (fun y s => kX4 (phi y) s) (a + t) x) at ofY
    rw [ofY, hW7 F kX4 (fcS (phi x)) jw mo]
    simp only [afv, map_smul]
    change (oc F kX4 (a + t) (phi x))⁻¹ •
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma (phi x)) (jV gamma (phi x)) = _
    rw [abx, hpush]
    change ((F.metric (a + t)).cV (gamma (phi x))
      (jV gamma (phi x)))⁻¹ • f' (phi x) = _
    rw [abx]
    rfl
  refine ⟨Rn, Sfn, rn, sf, hRn, tE5, ?_, ?_, ?_⟩
  · intro j t x
    change (Q j).uncurry (Ln j (dOK (t, (x : AddCircle c9)))) = _
    rw [agN]
    change Q j t ((psi j t (κ * x) : ℝ) : AddCircle L) = _
    rw [sO]
    exact nT j t _
  · intro j t x
    change Sn j (Ln j (dOK (t, (x : AddCircle c9)))) = _
    rw [agN]
    exact (ad5 j t x).symm
  · intro t x
    dsimp only
    have heval : l0 (dOK (t, (x : AddCircle c9))) =
        (t, ((κ * x + d t ((κ * x : ℝ) : AddCircle L) : ℝ) : AddCircle L)) := by
      change (t, scale (x : AddCircle c9) +
        ((d t (scale (x : AddCircle c9)) : ℝ) : AddCircle L)) = _
      rw [jg, ← AddCircle.coe_add]
    change q.uncurry (l0 (dOK (t, (x : AddCircle c9)))) = _ ∧
      s0 (l0 (dOK (t, (x : AddCircle c9)))) = _
    rw [heval]
    exact ⟨rfl, rfl⟩
end PoincareMT.u9
end
section
open PoincareMT.amv
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
theorem tIp
    (f : ℝ × ((Fin 2 × ι) → ℝ) → ℝ)
    (hf : Qh ℝ 2 f) (hc : Qi f) :
    ∃ G : ℝ × State ((ℤ × Fin 2) × ι) → lp (fun _ : ℤ => ℂ) 2,
      Qh ℝ 1 G ∧
      (∀ t u x, aAw (L := L) 0 0 (by omega) (G (t, u)) x =
        (f (t, fun j : Fin 2 × ι =>
          akB (L := L) 1 j.1 (by omega) u x j.2) : ℂ)) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ K : NNReal, ∀ t u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
        ‖G (t, u) - G (t, v)‖ ≤ K * ‖u - v‖ := by
  let J := Fin 2 × ι
  let f1 := fun t z => (fderiv ℝ f (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (J → ℝ))
  obtain ⟨hfc, A, B, hfd, hfL⟩ := kXR hf hc
  obtain ⟨D, _hDcont, kZn, kZo⟩ := ogU (L := L)
    (fun t z => f (t, z)) f1 hf.continuous hfc (fun t z => (hfd t z).1)
    A.coe_nonneg B.coe_nonneg (fun t z => (hfd t z).2)
    (fun t z w => by simpa only [dist_eq_norm] using (hfL t).dist_le_mul z w)
  obtain ⟨G, hG, dzj⟩ := kZp (L := L) 1 f
    (by simpa only [Nat.cast_one, one_add_one_eq_two] using hf)
  have hGD (t : ℝ) (u : State ((ℤ × Fin 2) × ι)) : G (t, u) = D t u := by
    apply c9e (L := L)
    apply ContinuousMap.ext
    intro x
    rw [dzj, kZn]
  refine ⟨G, hG, dzj, ?_⟩
  intro R hR
  let d := ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
    csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖
  let c : ℝ := 4 * (1 + (Fintype.card J : ℝ))
  have hK : 0 ≤ c * ((A : ℝ) + B * d * R) := by dsimp [c, d]; positivity
  refine ⟨⟨c * ((A : ℝ) + B * d * R), hK⟩, ?_⟩
  intro t u v _hu hv
  rw [hGD, hGD]
  apply (kZo t u v).trans
  change c * ((A : ℝ) + B * d * ‖v‖) * ‖u - v‖ ≤
    c * ((A : ℝ) + B * d * R) * ‖u - v‖
  dsimp only [c, d]
  gcongr
theorem tIq
    (f : ℝ × ((Fin 2 × ι) → ℝ) → (ι → ℝ))
    (hf : Qh ℝ 2 f) (hc : Qi f) :
    ∃ G : ℝ × State ((ℤ × Fin 2) × ι) → State ((ℤ × Fin 2) × ι),
      Qh ℝ 1 G ∧
      (∀ t u x i, aAw (L := L) 0 0 (by omega)
        (aDm.symm (aC4 ℝ (G (t, u)) i)) x =
        (f (t, fun j : Fin 2 × ι =>
          akB (L := L) 1 j.1 (by omega) u x j.2) i : ℂ)) ∧
      ∀ R : ℝ, 0 ≤ R → ∃ K : NNReal, ∀ t u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
        ‖G (t, u) - G (t, v)‖ ≤ K * ‖u - v‖ := by
  let J := Fin 2 × ι
  let f1 := fun t z => (fderiv ℝ f (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ (J → ℝ))
  obtain ⟨hfc, A, B, hfd, hfL⟩ := kXR hf hc
  obtain ⟨D, _hDcont, kZn, kZo⟩ := tGO (L := L)
    (fun t z => f (t, z)) f1 hf.continuous hfc (fun t z => (hfd t z).1)
    A.coe_nonneg B.coe_nonneg (fun t z => (hfd t z).2)
    (fun t z w => by simpa only [dist_eq_norm] using (hfL t).dist_le_mul z w)
  obtain ⟨G, hG, dzj⟩ := ohA (L := L) 1 f
    (by simpa only [Nat.cast_one, one_add_one_eq_two] using hf)
  have hGD (t : ℝ) (u : State ((ℤ × Fin 2) × ι)) : G (t, u) = D t u := by
    apply (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).injective
    funext i
    apply aDm.symm.injective
    apply c9e (L := L)
    apply ContinuousMap.ext
    intro x
    rw [dzj, kZn]
  refine ⟨G, hG, dzj, ?_⟩
  intro R hR
  let d := ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
    csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖
  let c : ℝ := (1 + (Fintype.card ι : ℝ)) * (4 * (1 + (Fintype.card J : ℝ)))
  have hK : 0 ≤ c * ((A : ℝ) + B * d * R) := by dsimp [c, d]; positivity
  refine ⟨⟨c * ((A : ℝ) + B * d * R), hK⟩, ?_⟩
  intro t u v _hu hv
  rw [hGD, hGD]
  apply (kZo t u v).trans
  change c * ((A : ℝ) + B * d * ‖v‖) * ‖u - v‖ ≤
    c * ((A : ℝ) + B * d * R) * ‖u - v‖
  dsimp only [c, d]
  gcongr
end PoincareMT.u9
end
