/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Connected
import PoincareCore.Part289
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => ContinuousOn
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => Continuous
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContDiff
local notation:max "Qg" => IsManifold
local notation:max "Qh" => HasDerivAt
local notation:max "Qi" => AddCircle
local notation:max "Qj" => TangentBundle
local notation:max "Qk" => TangentSpace
local notation:max "Ql" => MDifferentiableAt
local notation:max "Qm" => NormedAddCommGroup
local notation:max "Qn" => ContDiffOn
local notation:max "Qo" => ContMDiffOn
local notation:max "Qp" => ContDiffAt
local notation:max "Qq" => ContMDiffAt
local notation:max "Qr" => IsCompact
local notation:max "Qs" => ContMDiff
local notation:max "Qt" => IsContinuousRiemannianBundle
local notation:max "Qu" => NormedSpace
local notation:max "Qv" => ContinuousAt
local notation:max "Qw" => CompleteSpace
local notation:max "Qx" => TendstoUniformlyOn
local notation:max "Qy" => MeasurableSpace
local notation:max "Qz" => OpenPartialHomeomorph
local notation:max "Ja" => LocallyCompactSpace
local notation:max "Jb" => HasCompactSupport
local notation:max "Jc" => HasFDerivAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
private theorem eqI {X : Type*} [Qy X] {mu : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 mu) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
private theorem utp
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {u : ℕ → X} {v : ℕ → Y} {C : ℝ} (hC : 0 ≤ C)
    (hu : CauchySeq u)
    (h : ∀ delta : ℝ, 0 < delta → delta ≤ 1 → ∀ j k,
      dist (v j) (v k) ^ 2 ≤ (2 / delta) * dist (u j) (u k) ^ 2 + 8 * delta * C) :
    CauchySeq v := by
  apply Metric.cauchySeq_iff.mpr
  intro epsilon hepsilon
  let delta := min 1 (epsilon ^ 2 / (32 * (C + 1)))
  have hd : 0 < delta := lt_min zero_lt_one (div_pos (sq_pos_of_pos hepsilon) (by positivity))
  have hd1 : delta ≤ 1 := min_le_left _ _
  have aZL : delta * (32 * (C + 1)) ≤ epsilon ^ 2 :=
    (le_div_iff₀ (by positivity : 0 < 32 * (C + 1))).mp (min_le_right _ _)
  let eta := Real.sqrt (epsilon ^ 2 * delta / 8)
  have jh : 0 < eta := Real.sqrt_pos.mpr (by positivity)
  have feG : eta ^ 2 = epsilon ^ 2 * delta / 8 := Real.sq_sqrt (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu eta jh
  refine ⟨N, fun j hj k hk => ?_⟩
  have ui0 : dist (u j) (u k) ^ 2 < eta ^ 2 :=
    (sq_lt_sq₀ dist_nonneg jh.le).mpr (hN j hj k hk)
  have jvR : (2 / delta) * dist (u j) (u k) ^ 2 ≤ epsilon ^ 2 / 4 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    nlinarith
  have fq := h delta hd hd1 j k
  have ad6 : 8 * delta * C ≤ epsilon ^ 2 / 4 := by nlinarith
  apply (sq_lt_sq₀ dist_nonneg hepsilon.le).mp
  nlinarith [sq_pos_of_pos hepsilon]
theorem utq
    (f : ℕ → aW → ℝ) (hf : ∀ j, Qf ℝ 1 (f j))
    {C : ℝ} (hC : ∀ j, (∫ p in interior pJ,
      (fderiv ℝ (f j) p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2) ≤ C)
    (hU : ∀ j, MemLp (f j) 2 (volume.restrict (interior pJ)))
    (jvR : CauchySeq (fun j => (hU j).toLp (f j))) :
    ∃ hT : ∀ j, MemLp (fun x => f j (g8 x 0)) 2
        (volume.restrict (Icc (0 : ℝ) c9)),
      CauchySeq (fun j => (hT j).toLp (fun x => f j (g8 x 0))) := by
  have hc (j : ℕ) : Qd (fun x => f j (g8 x 0)) := by
    apply (hf j).continuous.comp
    unfold g8
    fun_prop
  have hT (j : ℕ) : MemLp (fun x => f j (g8 x 0)) 2
      (volume.restrict (Icc (0 : ℝ) c9)) := by
    apply (memLp_two_iff_integrable_sq (hc j).aestronglyMeasurable).mpr
    have hc2 : Qd (fun x => f j (g8 x 0) ^ 2) := (hc j).pow 2
    exact hc2.integrableOn_Icc
  have hD (j : ℕ) : IntegrableOn
      (fun p => (fderiv ℝ (f j) p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2)
      (interior pJ) volume :=
    ((((hf j).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).continuousOn
      |>.integrableOn_compact aR3 |>.mono_set interior_subset
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => sq_nonneg _).trans (hC 0)
  refine ⟨hT, utp hC0 jvR ?_⟩
  intro delta hd hd1 j k
  have zQ : (∫ p in interior pJ,
      (fderiv ℝ (fun p => f j p - f k p) p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2)
      ≤ 4 * C := by
    have hfd (p : aW) :
        fderiv ℝ (fun p => f j p - f k p) p (EuclideanSpace.single (1 : Fin 2) 1) =
        fderiv ℝ (f j) p (EuclideanSpace.single (1 : Fin 2) 1) -
          fderiv ℝ (f k) p (EuclideanSpace.single (1 : Fin 2) 1) := by
      rw [fderiv_fun_sub ((hf j).differentiable (by simp) p)
        ((hf k).differentiable (by simp) p), sub_apply]
    have hdiff : IntegrableOn (fun p =>
        (fderiv ℝ (fun p => f j p - f k p) p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2)
        (interior pJ) volume :=
      (((((hf j).sub (hf k)).continuous_fderiv (by simp)).clm_apply
        continuous_const).pow 2).continuousOn
        |>.integrableOn_compact aR3 |>.mono_set interior_subset
    calc
      _ ≤ ∫ p in interior pJ,
          (2 * (fderiv ℝ (f j) p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2 +
            2 * (fderiv ℝ (f k) p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2) := by
        apply integral_mono hdiff (((hD j).const_mul 2).add ((hD k).const_mul 2))
        intro p
        simp only [Pi.add_apply, hfd]
        nlinarith [sq_nonneg (fderiv ℝ (f j) p (EuclideanSpace.single (1 : Fin 2) 1) +
          fderiv ℝ (f k) p (EuclideanSpace.single (1 : Fin 2) 1))]
      _ = 2 * (∫ p in interior pJ,
          (fderiv ℝ (f j) p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2) +
          2 * (∫ p in interior pJ,
          (fderiv ℝ (f k) p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2) := by
        rw [integral_add ((hD j).const_mul 2) ((hD k).const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ 4 * C := by linarith [hC j, hC k]
  have htrace := utr ((hf j).sub (hf k)) hd hd1
  have jg := mul_le_mul_of_nonneg_left zQ (by positivity : 0 ≤ 2 * delta)
  simp only [dist_eq_norm, ← MemLp.toLp_sub, eqI]
  change (∫ x in Icc (0 : ℝ) c9,
      (f j (g8 x 0) - f k (g8 x 0)) ^ 2) ≤
    (2 / delta) * (∫ p in interior pJ, (f j p - f k p) ^ 2) +
      8 * delta * C
  linarith
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
variable {E : Type*} [Qm E] [Qu ℝ E] [Qw E]
theorem uey
    (w d : ℝ → E) (hd : Qd d) (hw : ∀ t, Qh w (d t) t)
    {T x : ℝ} (hT : 0 < T) (hx : x ∈ Icc (0 : ℝ) T) :
    ‖w x‖ ^ 2 ≤ (2 / T) * (∫ t in Icc (0 : ℝ) T, ‖w t‖ ^ 2) +
      8 * T * ∫ t in Icc (0 : ℝ) T, ‖d t‖ ^ 2 := by
  have hwc : Qd w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  let Q := ∫ t in Icc (0 : ℝ) T, ‖d t‖ ^ 2
  have hpoint (y : ℝ) (hy : y ∈ Icc (0 : ℝ) T) :
      ‖w x‖ ^ 2 ≤ 2 * ‖w y‖ ^ 2 + 8 * T * Q := by
    have aE5 := uex w d hd hw hx hy
    have ht : ‖w x‖ ≤ ‖w x - w y‖ + ‖w y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w x - w y) (w y)
    have hs := (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
    change ‖w x - w y‖ ^ 2 ≤ 4 * T * Q at aE5
    nlinarith [sq_nonneg (‖w x - w y‖ - ‖w y‖)]
  have hconst : IntegrableOn (fun _ : ℝ => ‖w x‖ ^ 2) (Icc (0 : ℝ) T) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hval : IntegrableOn (fun t => ‖w t‖ ^ 2) (Icc (0 : ℝ) T) volume :=
    (hwc.norm.pow 2).integrableOn_Icc
  have hq : IntegrableOn (fun _ : ℝ => 8 * T * Q) (Icc (0 : ℝ) T) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hi := setIntegral_mono_on hconst ((hval.const_mul 2).add hq) measurableSet_Icc hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (hval.const_mul 2) hq, integral_const_mul] at hi
  simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hT.le, sub_zero] at hi
  calc
    _ ≤ ((2 * ∫ t in Icc (0 : ℝ) T, ‖w t‖ ^ 2) + T * (8 * T * Q)) / T :=
      (le_div_iff₀ hT).mpr (by nlinarith only [hi])
    _ = _ := by dsimp only [Q]; field_simp
theorem ouD
    (w d : ℕ → ℝ → E) (hd : ∀ j, Qd (d j))
    (hw : ∀ j t, Qh (w j) (d j t) t) {T : ℝ} (hT : 0 < T)
    (hv : Tendsto (fun p : ℕ × ℕ => ∫ t in Icc (0 : ℝ) T,
      ‖w p.1 t - w p.2 t‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0))
    (hp : Tendsto (fun p : ℕ × ℕ => ∫ t in Icc (0 : ℝ) T,
      ‖d p.1 t - d p.2 t‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0)) :
    UniformCauchySeqOn w atTop (Icc (0 : ℝ) T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro epsilon hepsilon
  have hlim := (hv.const_mul (2 / T)).add (hp.const_mul (8 * T))
  simp only [mul_zero, add_zero] at hlim
  apply (Filter.eventually_atTop_prod_self'
    (p := fun p : ℕ × ℕ => ∀ x ∈ Icc (0 : ℝ) T, dist (w p.1 x) (w p.2 x) < epsilon)).mp
  rw [← prod_atTop_atTop_eq]
  filter_upwards [hlim.eventually (gt_mem_nhds (sq_pos_of_pos hepsilon))] with p hp'
  intro x hx
  have hbound := uey
    (fun t => w p.1 t - w p.2 t) (fun t => d p.1 t - d p.2 t)
    ((hd p.1).sub (hd p.2)) (fun t => (hw p.1 t).sub (hw p.2 t)) hT hx
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (w p.1 x - w p.2 x)]
theorem uez
    (w d : ℕ → ℝ → E) (hd : ∀ j, Qd (d j))
    (hw : ∀ j t, Qh (w j) (d j t) t) {T : ℝ} (hT : 0 < T)
    (hv : Tendsto (fun p : ℕ × ℕ => ∫ t in Icc (0 : ℝ) T,
      ‖w p.1 t - w p.2 t‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0))
    (hp : Tendsto (fun p : ℕ × ℕ => ∫ t in Icc (0 : ℝ) T,
      ‖d p.1 t - d p.2 t‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0))
    (u : ℝ → E)
    (hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      Tendsto (fun j => w j t) atTop (𝓝 (u t))) :
    ∃ W : ℝ → E, Qb W (Icc (0 : ℝ) T) ∧
      W =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u ∧
      Qx w W atTop (Icc (0 : ℝ) T) := by
  classical
  have hc := ouD w d hd hw hT hv hp
  have hpoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) :
      ∃ y : E, Tendsto (fun j => w j x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hc.cauchy_map hx)
  let W : ℝ → E := fun x => if hx : x ∈ Icc (0 : ℝ) T then
    Classical.choose (hpoint x hx) else 0
  have hW (x : ℝ) (hx : x ∈ Icc (0 : ℝ) T) :
      Tendsto (fun j => w j x) atTop (𝓝 (W x)) := by
    simp only [W, dif_pos hx]
    exact Classical.choose_spec (hpoint x hx)
  have huniform := hc.tendstoUniformlyOn_of_tendsto hW
  have hcont (j : ℕ) : Qb (w j) (Icc (0 : ℝ) T) :=
    (continuous_iff_continuousAt.mpr fun t => (hw j t).continuousAt).continuousOn
  refine ⟨W, huniform.continuousOn (Eventually.of_forall hcont).frequently, ?_, huniform⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with x hx hxu
  exact tendsto_nhds_unique (hW x hx) hxu
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Proofs.lT Poincare.Analysis.Sobolev.bgM
variable {E : Type*} [Qm E] [InnerProductSpace ℝ E] [Qw E]
theorem uim
    (a : aW) {r : ℝ} (hr : 0 < r)
    (f : ℕ → aW → E) (hf : ∀ j, Qf ℝ 1 (f j))
    (U D : ℕ → Lp E 2 (volume.restrict (Metric.ball a r)))
    (u v : Lp E 2 (volume.restrict (Metric.ball a r)))
    (hu : aLL U u) (hv : aLL D v) (i : Fin 2)
    (hU : ∀ j, (U j : aW → E) =ᵐ[volume.restrict (Metric.ball a r)] f j)
    (hD : ∀ j, (D j : aW → E) =ᵐ[volume.restrict (Metric.ball a r)]
      (fun p => fderiv ℝ (f j) p (EuclideanSpace.single i 1)))
    (gamma : ℝ → E)
    (htrace : Qx (fun j t => f j (a + r • lO t)) gamma
      atTop (Icc (-Real.pi) Real.pi))
    (phi : aW → ℝ) (jw : Qf ℝ 1 phi) :
    (∫ p in Metric.ball a r, phi p • v p) +
      (∫ p in Metric.ball a r, fderiv ℝ phi p (EuclideanSpace.single i 1) • u p) =
      r • ∫ t in Icc (-Real.pi) Real.pi,
        lO t i • (phi (a + r • lO t) • gamma t) := by
  let azE := fun p => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hdc : Qd azE :=
    (jw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hp : MemLp phi 2 (volume.restrict (Metric.ball a r)) := by
    apply (memLp_two_iff_integrable_sq_norm jw.continuous.aestronglyMeasurable).mpr
    exact (jw.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall a r) |>.mono_set Metric.ball_subset_closedBall
  have hdp : MemLp azE 2 (volume.restrict (Metric.ball a r)) := by
    apply (memLp_two_iff_integrable_sq_norm hdc.aestronglyMeasurable).mpr
    exact (hdc.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall a r) |>.mono_set Metric.ball_subset_closedBall
  have hc : Qd (fun t : ℝ => a + r • lO t) :=
    continuous_const.add (aDi.continuous.const_smul r)
  let w := fun t : ℝ => lO t i * phi (a + r • lO t)
  have hw : Qd w :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp aDi.continuous).mul
      (jw.continuous.comp hc)
  have fq := (k8R
    (neg_le_self Real.pi_pos.le) (fun j => ((hf j).continuous.comp hc).continuousOn)
    htrace w hw.continuousOn).const_smul r
  have hseq (j : ℕ) :
      bqv phi hp (D j) + bqv azE hdp (U j) =
        r • ∫ t in Icc (-Real.pi) Real.pi, w t • f j (a + r • lO t) := by
    rw [dmu, dmu]
    have h0 : (∫ p in Metric.ball a r, phi p • D j p) =
        ∫ p in Metric.ball a r, phi p • fderiv ℝ (f j) p (EuclideanSpace.single i 1) :=
      integral_congr_ae ((hD j).mono fun p hp => congrArg (fun z => phi p • z) hp)
    have h1 : (∫ p in Metric.ball a r, azE p • U j p) =
        ∫ p in Metric.ball a r, azE p • f j p :=
      integral_congr_ae ((hU j).mono fun p hp => congrArg (fun z => azE p • z) hp)
    rw [h0, h1,
      setIntegral_congr_set (q6.cYd volume a r),
      setIntegral_congr_set (q6.cYd volume a r)]
    simpa only [azE, w, mul_smul] using
      oyh (hf j) jw a hr i
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  have hl := (hv (L.comp (bqv phi hp))).add
    (hu (L.comp (bqv azE hdp)))
  have hrhs := (L.continuous.tendsto _).comp fq
  have heq (j : ℕ) : L (bqv phi hp (D j)) + L (bqv azE hdp (U j)) =
      L (r • ∫ t in Icc (-Real.pi) Real.pi, w t • f j (a + r • lO t)) := by
    rw [← map_add, hseq]
  have k8S : Tendsto
      (fun j => L (bqv phi hp (D j)) + L (bqv azE hdp (U j))) atTop
      (𝓝 (L (r • ∫ t in Icc (-Real.pi) Real.pi, w t • gamma t))) := by
    simpa +instances only [Function.comp_def, heq] using! hrhs
  simpa only [ContinuousLinearMap.comp_apply, ← map_add, dmu, azE,
    w, mul_smul] using tendsto_nhds_unique hl k8S
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Proofs.lT
variable {E : Type*} [Qm E] [InnerProductSpace ℝ E] [Qw E]
theorem um4
    (a : aW) {r : ℝ} (hr : 0 < r)
    (f : ℕ → aW → E) (hf : ∀ j, Qf ℝ 1 (f j))
    (u : aW → E) (V : Fin 2 → aW → E) (gamma : ℝ → E)
    (hu : MemLp u 2 (volume.restrict (Metric.closedBall a r)))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (Metric.closedBall a r)))
    (hval : Tendsto (fun j => ∫ p in Metric.closedBall a r, ‖f j p - u p‖ ^ 2)
      atTop (𝓝 0))
    (hcol : ∀ i, Tendsto (fun j => ∫ p in Metric.closedBall a r,
      ‖fderiv ℝ (f j) p (EuclideanSpace.single i 1) - V i p‖ ^ 2) atTop (𝓝 0))
    (htrace : Qx (fun j t => f j (a + r • lO t)) gamma
      atTop (Icc (-Real.pi) Real.pi))
    (phi : aW → ℝ) (jw : Qf ℝ 1 phi) (i : Fin 2) :
    (∫ p in Metric.closedBall a r, phi p • V i p) +
      (∫ p in Metric.closedBall a r,
        fderiv ℝ phi p (EuclideanSpace.single i 1) • u p) =
      r • ∫ t in Icc (-Real.pi) Real.pi,
        lO t i • (phi (a + r • lO t) • gamma t) := by
  let K := Metric.closedBall a r
  let D := fun j p => fderiv ℝ (f j) p (EuclideanSpace.single i 1)
  let azE := fun p => fderiv ℝ phi p (EuclideanSpace.single i 1)
  have hcD (j : ℕ) : Qd (D j) :=
    ((hf j).continuous_fderiv (by simp)).clm_apply continuous_const
  have oyj : Qd azE :=
    (jw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfl (j : ℕ) : MemLp (f j) 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq_norm (hf j).continuous.aestronglyMeasurable).mpr
    exact ((hf j).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall a r)
  have hDl (j : ℕ) : MemLp (D j) 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq_norm (hcD j).aestronglyMeasurable).mpr
    exact ((hcD j).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall a r)
  have hpl : MemLp phi 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq_norm jw.continuous.aestronglyMeasurable).mpr
    exact (jw.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall a r)
  have un6 : MemLp azE 2 (volume.restrict K) := by
    apply (memLp_two_iff_integrable_sq_norm oyj.aestronglyMeasurable).mpr
    exact (oyj.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall a r)
  have hl := (oxI D (V i) hDl (hV i) (hcol i) phi hpl).add
    (oxI f u hfl hu hval azE un6)
  have hc : Qd (fun t : ℝ => a + r • lO t) :=
    continuous_const.add (aDi.continuous.const_smul r)
  let w := fun t : ℝ => lO t i * phi (a + r • lO t)
  have hw : Qd w :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp aDi.continuous).mul
      (jw.continuous.comp hc)
  have hb := k8R (neg_le_self Real.pi_pos.le)
    (fun j => ((hf j).continuous.comp hc).continuousOn) htrace w hw.continuousOn
  have hrhs := hb.const_smul r
  have heq (j : ℕ) :
      (∫ p in K, phi p • D j p) + (∫ p in K, azE p • f j p) =
        r • ∫ t in Icc (-Real.pi) Real.pi, w t • f j (a + r • lO t) := by
    simpa only [K, D, azE, w, mul_smul] using
      oyh (hf j) jw a hr i
  have k8S : Tendsto
      (fun j => (∫ p in K, phi p • D j p) + (∫ p in K, azE p • f j p)) atTop
      (𝓝 (r • ∫ t in Icc (-Real.pi) Real.pi,
        lO t i • (phi (a + r • lO t) • gamma t))) := by
    simpa +instances only [heq, w, mul_smul, Function.comp_def] using! hrhs
  exact tendsto_nhds_unique hl k8S
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem k9o
    (P : oY.ac5 F circumference) (t : ℝ)
    (f : aW → P.charts.Point) (L : aW → ℝ) (p : aW)
    (hf : Ql (𝓡 2) (𝓡 (n + 1)) f p)
    (hL : DifferentiableAt ℝ L p)
    (hquot : P.circle.quotient ∘ L =ᶠ[𝓝 p] Prod.snd ∘ f) (i : Fin 2) :
    (fderiv ℝ L p (EuclideanSpace.basisFun (Fin 2) ℝ i)) ^ 2 ≤
      xZ (P.flow.metric t) f p i i := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  let v : aW := EuclideanSpace.basisFun (Fin 2) ℝ i
  let W := mfderiv (𝓡 2) (𝓡 (n + 1)) f p v
  have hsnd : MDifferentiable (𝓡 (n + 1)) (𝓡 1)
      (Prod.snd : P.charts.Point → P.circle.Point) :=
    (contMDiff_snd.comp P.charts.aI7).mdifferentiable (by simp)
  have hpr := mfderiv_comp_apply (f := f)
    (g := (Prod.snd : P.charts.Point → P.circle.Point)) p (hsnd (f p)) hf v
  have hl := mfderiv_comp_apply (f := L) (g := P.circle.quotient) p
    (P.circle.cr3.mdifferentiableAt (by simp))
    hL.hasFDerivAt.hasMFDerivAt.mdifferentiableAt v
  rw [hquot.mfderiv_eq, mfderiv_eq_fderiv] at hl
  have hv : (P.charts.split (f p) W).2 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) P.circle.quotient (L p) (fderiv ℝ L p v) := by
    rw [P.charts.cG2]
    exact hpr.symm.trans hl
  have hpoint : P.circle.quotient (L p) = (f p).2 := hquot.eq_of_nhds
  have agL : P.circle.abN.inner (f p).2
      (P.charts.split (f p) W).2 (P.charts.split (f p) W).2 = (fderiv ℝ L p v) ^ 2 := by
    rw [hv, ← hpoint]
    simpa +instances only [oY.a37.quotient, oY.a37.abN,
      pow_two] using! P.circle.epV (L p) (fderiv ℝ L p v) (fderiv ℝ L p v)
  have hbase : 0 ≤ (F.metric t).inner (f p).1
      (P.charts.split (f p) W).1 (P.charts.split (f p) W).1 :=
    (F.metric t).toRiemannianMetric.toCore (f p).1 |>.re_inner_nonneg _
  change (fderiv ℝ L p v) ^ 2 ≤ (P.flow.metric t).inner (f p) W W
  rw [P.ahN, agL]
  linarith
theorem urI
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → P.charts.Point} (A : agw (P.flow.metric t) c0 c1)
    (hA : Qo (𝓡 2) (𝓡 (n + 1)) 1 A.map (interior pJ))
    (L0 : ℝ → ℝ) (hL0 : Qd L0)
    (hzero : ∀ x ∈ Icc (0 : ℝ) c9, P.circle.quotient (L0 x) = (c0 x).2) :
    ∃ L : aW → ℝ, Qd L ∧
      Qn ℝ 1 L (interior pJ) ∧
      (∀ p ∈ pJ, P.circle.quotient (L p) = (A.map p).2) ∧
      (∀ x ∈ Icc (0 : ℝ) c9, L (g8 x 0) = L0 x) ∧
      ∀ p ∈ interior pJ, ∀ i : Fin 2,
        (fderiv ℝ L p (EuclideanSpace.basisFun (Fin 2) ℝ i)) ^ 2 ≤
          xZ (P.flow.metric t) A.map p i i := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  have hsnd : Qs (𝓡 (n + 1)) (𝓡 1) 1
      (Prod.snd : P.charts.Point → P.circle.Point) :=
    (contMDiff_snd.comp P.charts.aI7).of_le (by simp)
  obtain ⟨L, hL, hL1, hq, hb⟩ := ury P.circle
    (fun p => (A.map p).2) (hsnd.continuous.comp_continuousOn A.d54)
    (hsnd.comp_contMDiffOn hA) L0 hL0 (fun x hx => by rw [A.bFl]; exact hzero x hx)
  refine ⟨L, hL, hL1, hq, hb, ?_⟩
  intro p hp i
  apply k9o P t A.map L p
    (((hA p hp).contMDiffAt (isOpen_interior.mem_nhds hp)).mdifferentiableAt one_ne_zero)
    (((hL1 p hp).contDiffAt (isOpen_interior.mem_nhds hp)).differentiableAt one_ne_zero) _ i
  filter_upwards [isOpen_interior.mem_nhds hp] with q hq'
  exact hq q (interior_subset hq')
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace PoincareMT
def czV (a : aW) (r : ℝ) (p : aW) : aW :=
  r⁻¹ • (p - a)
theorem uhS (a : aW) (r : ℝ) :
    Qd (czV a r) :=
  (continuous_id.sub continuous_const).const_smul r⁻¹
theorem k7R (a : aW) (r : ℝ) :
    (fun p : aW => -(r⁻¹ • a) + r⁻¹ • p) = czV a r := by
  funext p
  dsimp only [czV]
  module
theorem h7c (a : aW) {r : ℝ} (hr : 0 < r) (p : aW) :
    czV a r (a + r • p) = p := by
  rw [czV, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
theorem ovR (a : aW) {r : ℝ} (hr : 0 < r) :
    czV a r ⁻¹' ball 0 1 = ball a r := by
  ext p
  simp only [mem_preimage, czV, mem_ball, dist_eq_norm, sub_zero, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  rw [← div_eq_inv_mul, div_lt_iff₀ hr, one_mul]
theorem juQ
    {E : Type*} [Qm E] {f : aW → E} {p : ℝ≥0∞}
    (hf : MemLp f p (volume.restrict (ball (0 : aW) 1)))
    (a : aW) {r : ℝ} (hr : 0 < r) :
    MemLp (f ∘ czV a r) p (volume.restrict (ball a r)) := by
  have hh := q6.dxB hf (-(r⁻¹ • a)) (inv_pos.mpr hr)
  rw [k7R, ovR a hr] at hh
  change MemLp (f ∘ (fun x : aW => -(r⁻¹ • a) + r⁻¹ • x)) p
    (volume.restrict (ball a r)) at hh
  rwa [k7R] at hh
theorem uhT (a : aW) {r : ℝ} (hr : 0 < r) :
    Measure.QuasiMeasurePreserving (czV a r)
      (volume.restrict (ball a r)) (volume.restrict (ball (0 : aW) 1)) := by
  have hmap := q6.jhH (-(r⁻¹ • a)) (inv_pos.mpr hr)
    (ball (0 : aW) 1)
  rw [k7R, ovR a hr] at hmap
  refine ⟨(uhS a r).measurable, ?_⟩
  rw [hmap]
  exact Measure.smul_absolutelyContinuous
theorem h7d
    {E : Type*} [Qm E] [Qu ℝ E] [Qw E]
    (f : aW → E) (a : aW) {r : ℝ} (hr : 0 < r) :
    (∫ p in ball a r, f p) =
      ∫ z in ball (0 : aW) 1, r ^ 2 • f (a + r • z) := by
  have hh := ovS f a hr (ball (0 : aW) 1)
  rw [q6.g8P a hr, mul_one] at hh
  exact hh.symm
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem uii
    (g : RiemannianMetric n M) (e : M → E) (he : Qs (𝓡 n) (𝓡 m) 1 e)
    (yA : q6.aKE (n := n) e) (p : M) :
    ∃ (U : Set M) (r B : ℝ) (T : E → M), IsOpen U ∧ p ∈ U ∧ 0 < r ∧ 0 ≤ B ∧
      (∀ q ∈ U, T (e q) = q ∧ dist (e q) (e p) < r / 2) ∧
      (∀ y ∈ closedBall (e p) r, Qq (𝓡 m) (𝓡 n) 1 T y) ∧
      ∀ y ∈ closedBall (e p) r, ∀ v : E,
        g.cV (T y) (mfderiv (𝓡 m) (𝓡 n) T y v) ≤ B * ‖v‖ := by
  obtain ⟨b, hb, L, hL⟩ := yA p
  let c := chartAt (Qa ℝ (Fin n)) b
  have hp : p ∈ c.source := by simpa only [extChartAt_source] using hb
  have gud : (L ∘ e) =ᶠ[𝓝 p] c := by
    change (fun q => L (e q)) =ᶠ[𝓝 p] c
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using hL
  have hLp : L (e p) = c p := gud.self_of_nhds
  have hpre : L ⁻¹' c.target ∈ 𝓝 (e p) :=
    (c.open_target.preimage L.continuous).mem_nhds (by
      rw [mem_preimage, hLp]
      exact c.map_source hp)
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let r := a / 2
  have hr : 0 < r := half_pos ha
  have hclosed : closedBall (e p) r ⊆ L ⁻¹' c.target := by
    intro y hy
    apply hball
    exact (mem_closedBall.mp hy).trans_lt (by dsimp only [r]; linarith)
  let T : E → M := c.symm ∘ L
  have hT (y : E) (hy : y ∈ closedBall (e p) r) :
      Qq (𝓡 m) (𝓡 n) 1 T y := by
    have hc : Qq (𝓡 n) (𝓡 n) 1 c.symm (L y) :=
      (contMDiffOn_chart_symm : Qo (𝓡 n) (𝓡 n) 1 c.symm c.target).contMDiffAt
        (c.open_target.mem_nhds (hclosed hy))
    exact hc.comp y L.contDiff.contMDiff.contMDiffAt
  obtain ⟨B, hB, hbound⟩ := uij g
    (isCompact_closedBall (e p) r) T hT
  obtain ⟨V, asj, hVopen, hpV⟩ := mem_nhds_iff.mp
    (inter_mem (c.open_source.mem_nhds hp) gud)
  let U := V ∩ e ⁻¹' ball (e p) (r / 2)
  refine ⟨U, r, B, T, hVopen.inter (isOpen_ball.preimage he.continuous),
    ⟨hpV, mem_ball_self (half_pos hr)⟩, hr, hB, ?_, hT, hbound⟩
  intro q hq
  refine ⟨?_, hq.2⟩
  change c.symm (L (e q)) = q
  have hh : L (e q) = c q := (asj hq.1).2
  rw [hh, c.left_inv (asj hq.1).1]
theorem uih
    (g : RiemannianMetric n M) (e : M → E) (he : Qs (𝓡 n) (𝓡 m) 1 e)
    (yA : q6.aKE (n := n) e) (p : M)
    (O : Set M) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (U : Set M) (r B : ℝ) (T : E → M), IsOpen U ∧ p ∈ U ∧ 0 < r ∧ 0 ≤ B ∧
      (∀ q ∈ U, T (e q) = q ∧ dist (e q) (e p) < r / 2) ∧
      MapsTo T (closedBall (e p) r) O ∧
      (∀ y ∈ closedBall (e p) r, Qq (𝓡 m) (𝓡 n) 1 T y) ∧
      ∀ y ∈ closedBall (e p) r, ∀ v : E,
        g.cV (T y) (mfderiv (𝓡 m) (𝓡 n) T y v) ≤ B * ‖v‖ := by
  obtain ⟨U, r, B, T, hU, hp, hr, hB, hfix, hT, hbound⟩ :=
    uii g e he yA p
  have hTp : T (e p) = p := (hfix p hp).1
  have hpre : T ⁻¹' O ∈ 𝓝 (e p) :=
    ((hT _ (mem_closedBall_self hr.le)).continuousAt).preimage_mem_nhds
      (hO.mem_nhds (hTp.symm ▸ hpO))
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let r' := min r (a / 2)
  have hr' : 0 < r' := lt_min hr (half_pos ha)
  have hsub : closedBall (e p) r' ⊆ closedBall (e p) r :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hmap : MapsTo T (closedBall (e p) r') O := by
    intro y hy
    exact hball ((mem_closedBall.mp hy).trans_lt
      ((min_le_right r (a / 2)).trans_lt (by linarith)))
  let V := U ∩ e ⁻¹' ball (e p) (r' / 2)
  refine ⟨V, r', B, T, hU.inter (isOpen_ball.preimage he.continuous),
    ⟨hp, mem_ball_self (half_pos hr')⟩, hr', hB,
    fun q hq => ⟨(hfix q hq.1).1, hq.2⟩, hmap,
    fun y hy => hT y (hsub hy), fun y hy => hbound y (hsub hy)⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
variable {E : Type*} [Qm E] [Qu ℝ E]
theorem juR
    (u v : ℝ → E) {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc (0 : ℝ) T)))
    (avp : ∀ x ∈ Icc (0 : ℝ) T, u x - u 0 = ∫ t in (0 : ℝ)..x, v t)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) T) :
    ‖u x - u 0‖ ^ 2 ≤ T * ∫ t in Icc (0 : ℝ) T, ‖v t‖ ^ 2 := by
  have hi : IntegrableOn v (Icc (0 : ℝ) T) := hv.integrable (by norm_num)
  have kOa : IntegrableOn (fun t => ‖v t‖) (Icc (0 : ℝ) T) := hi.norm
  have hsq : IntegrableOn (fun t => ‖v t‖ ^ 2) (Icc (0 : ℝ) T) :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hsub : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) T := fun _ ht => ⟨ht.1, ht.2.trans hx.2⟩
  have hi' : IntervalIntegrable (fun t => ‖v t‖) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr (kOa.mono_set hsub)
  have gue : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr (hsq.mono_set hsub)
  have hnorm : ‖∫ t in (0 : ℝ)..x, v t‖ ≤ ∫ t in (0 : ℝ)..x, ‖v t‖ :=
    intervalIntegral.norm_integral_le_integral_norm hx.1
  have bz3 : 0 ≤ ∫ t in (0 : ℝ)..x, ‖v t‖ :=
    intervalIntegral.integral_nonneg hx.1 fun _ _ => norm_nonneg _
  have hCS := amv.fJ8 hx.1 hi' gue
  have cQ : (∫ t in (0 : ℝ)..x, ‖v t‖ ^ 2) ≤
      ∫ t in Icc (0 : ℝ) T, ‖v t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hx.1]
    exact setIntegral_mono_set hsq (Eventually.of_forall fun t => sq_nonneg ‖v t‖)
      (Eventually.of_forall fun t ht => ⟨ht.1.le, ht.2.trans hx.2⟩)
  rw [avp x hx]
  exact ((sq_le_sq₀ (norm_nonneg _) bz3).mpr hnorm).trans
    (hCS.trans ((mul_le_mul_of_nonneg_left cQ hx.1).trans
      (mul_le_mul_of_nonneg_right hx.2 (integral_nonneg fun t => sq_nonneg ‖v t‖))))
theorem ovV
    (u v : ℝ → E) {T : ℝ}
    (hv : MemLp v 2 (volume.restrict (Icc (0 : ℝ) T)))
    (avp : ∀ x ∈ Icc (0 : ℝ) T, u x - u 0 = ∫ t in (0 : ℝ)..x, v t)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) T) (hy : y ∈ Icc (0 : ℝ) T) :
    ‖u x - u y‖ ^ 2 ≤ 4 * T * ∫ t in Icc (0 : ℝ) T, ‖v t‖ ^ 2 := by
  have hx0 := juR u v hv avp hx
  have hy0 := juR u v hv avp hy
  have ht : ‖u x - u y‖ ≤ ‖u x - u 0‖ + ‖u y - u 0‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (u x - u 0) (u y - u 0)
  have hs := (sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
  nlinarith [sq_nonneg (‖u x - u 0‖ - ‖u y - u 0‖)]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
variable {F : Type*} [Qm F] [Qu ℝ F] [Qw F]
theorem ox8
    {f : aW → F} (hf : Qf ℝ 1 f) :
    (∫ p in interior pJ,
      fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1)) =
      ∫ s in Icc (0 : ℝ) 1,
        f (g8 c9 s) - f (g8 0 s) := by
  let D : aW → F := fun p => fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1)
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hprod : Qd (fun q : ℝ × ℝ => D (g8 q.1 q.2)) := by
    apply hD.comp
    unfold g8
    fun_prop
  have hInt : Integrable (fun q : ℝ × ℝ => D (g8 q.1 q.2))
      ((volume.restrict (Icc (0 : ℝ) c9)).prod
        (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hprod.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [ouM D hD, integral_integral_swap hInt]
  apply integral_congr_ae
  filter_upwards [] with s
  have hd : Qd (fun x => D (g8 x s)) := by
    apply hD.comp
    unfold g8
    fun_prop
  have hder (x : ℝ) : Qh (fun y => f (g8 y s))
      (D (g8 x s)) x :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
      (c9W s x)
  have hp : 0 ≤ c9 := by unfold c9; positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (hd.intervalIntegrable 0 c9)
theorem k8U
    {f : aW → F} {phi : aW → ℝ}
    (hf : Qf ℝ 1 f) (jw : Qf ℝ 1 phi) :
    (∫ p in interior pJ,
      phi p • fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1)) +
      (∫ p in interior pJ,
        fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) • f p) =
      ∫ s in Icc (0 : ℝ) 1,
        phi (g8 c9 s) • f (g8 c9 s) -
          phi (g8 0 s) • f (g8 0 s) := by
  let v : aW := EuclideanSpace.single (0 : Fin 2) 1
  have hdf : Qd (fun p => fderiv ℝ f p v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdp : Qd (fun p => fderiv ℝ phi p v) :=
    (jw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hleft : IntegrableOn (fun p => phi p • fderiv ℝ f p v)
      (interior pJ) volume :=
    (jw.continuous.smul hdf).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  have hright : IntegrableOn (fun p => fderiv ℝ phi p v • f p)
      (interior pJ) volume :=
    (hdp.smul hf.continuous).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  rw [← integral_add hleft hright]
  have hprod (p : aW) :
      fderiv ℝ (fun q => phi q • f q) p v =
        phi p • fderiv ℝ f p v + fderiv ℝ phi p v • f p := by
    rw [fderiv_fun_smul (jw.differentiable (by simp) p)
      (hf.differentiable (by simp) p), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
  calc
    _ = ∫ p in interior pJ, fderiv ℝ (fun q => phi q • f q) p v :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => (hprod p).symm)
    _ = _ := ox8 (jw.smul hf)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem k7g
    (g : RiemannianMetric n M) {c0 c1 : ℝ → M}
    (hc0 : Function.Periodic c0 c9)
    (hc1 : Function.Periodic c1 c9)
    (f : aW → M)
    (afe : Qb f pJ)
    (ajN : ∀ s ∈ Icc (0 : ℝ) 1,
      f (g8 c9 s) = f (g8 0 s))
    (jG : ∀ x ∈ Icc (0 : ℝ) c9, f (g8 x 0) = c0 x)
    (j4 : ∀ x ∈ Icc (0 : ℝ) c9, f (g8 x 1) = c1 x)
    {L : ℝ} (hL : 0 ≤ L)
    (zO : ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        ENNReal.ofReal L * ENNReal.ofReal ‖(x : aW) - y‖) :
    ∃ B : agw g c0 c1, EqOn B.map f pJ := by
  have hP : 0 < c9 := by unfold c9; positivity
  let F : aW → M := fun p =>
    f (g8 (toIcoMod hP 0 (p 0)) (p 1))
  have hF : EqOn F f pJ := by
    intro p hp
    have c93 : g8 (p 0) (p 1) = p := by
      ext i
      fin_cases i <;> rfl
    by_cases hx : p 0 < c9
    · have hm : toIcoMod hP 0 (p 0) = p 0 :=
        (toIcoMod_eq_self hP).mpr (by simpa using And.intro hp.1 hx)
      simp only [F, hm, c93]
    · have hx' : p 0 = c9 := le_antisymm hp.2.1 (le_of_not_gt hx)
      have hm : toIcoMod hP 0 c9 = 0 := by
        calc
          _ = toIcoMod hP 0 0 := by
            simpa only [zero_add] using toIcoMod_add_right hP 0 0
          _ = 0 := (toIcoMod_eq_self hP).mpr (by simp [hP])
      change f (g8 (toIcoMod hP 0 (p 0)) (p 1)) = f p
      rw [hx', hm, ← c93, hx']
      exact (ajN (p 1) ⟨hp.2.2.1, hp.2.2.2⟩).symm
  have aDY (x s : ℝ) :
      F (g8 (x + c9) s) = F (g8 x s) := by
    change f (g8 (toIcoMod hP 0 (x + c9)) s) =
      f (g8 (toIcoMod hP 0 x) s)
    rw [toIcoMod_add_right]
  have hmod (c : ℝ → M) (hc : Function.Periodic c c9) (x : ℝ) :
      c (toIcoMod hP 0 x) = c x := by
    have h := hc.zsmul (toIcoDiv hP 0 x) (toIcoMod hP 0 x)
    rw [toIcoMod_add_toIcoDiv_zsmul] at h
    exact h.symm
  have uop (x : ℝ) : F (g8 x 0) = c0 x := by
    change f (g8 (toIcoMod hP 0 x) 0) = c0 x
    rw [jG _ (Ico_subset_Icc_self (toIcoMod_mem_Ico' hP x)), hmod c0 hc0]
  have uoq (x : ℝ) : F (g8 x 1) = c1 x := by
    change f (g8 (toIcoMod hP 0 x) 1) = c1 x
    rw [j4 _ (Ico_subset_Icc_self (toIcoMod_mem_Ico' hP x)), hmod c1 hc1]
  have k8T : ∀ x y : pJ,
      g.edist (F x) (F y) ≤
        ENNReal.ofReal L * ENNReal.ofReal ‖(x : aW) - y‖ := by
    intro x y
    rw [hF x.property, hF y.property]
    exact zO x y
  have hfinite : volume ay3 ≠ (⊤ : ENNReal) := by
    rw [← MeasureTheory.measure_congr cfM]
    exact dmp
  obtain ⟨B, hB, _⟩ := eMJ g F
    (afe.congr hF) aDY uop uoq hL k8T hfinite
    (lt_add_one (∫ p in pJ, abV g F p))
  exact ⟨B, hB ▸ hF⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
namespace PoincareMT
open Proofs.lT
theorem dAh :
    volume.restrict pJ = volume.restrict (interior pJ) := by
  apply Measure.restrict_congr_set
  apply ae_eq_set.mpr
  exact ⟨ouw, by rw [sdiff_eq_empty.mpr interior_subset]; simp⟩
theorem bO0 :
    MeasurePreserving (fun q : ℝ × ℝ => g8 q.1 q.2)
      ((volume.restrict (Icc (0 : ℝ) c9)).prod (volume.restrict (Icc (0 : ℝ) 1)))
      (volume.restrict (interior pJ)) := by
  have heq : (fun q : ℝ × ℝ => g8 q.1 q.2) = bl5.symm := by
    funext q
    ext i
    fin_cases i <;> rfl
  have hpre : bl5.symm ⁻¹' pJ =
      Icc (0 : ℝ) c9 ×ˢ Icc (0 : ℝ) 1 := by
    ext q
    rw [← heq]
    change (0 ≤ q.1 ∧ q.1 ≤ c9 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1) ↔
      (0 ≤ q.1 ∧ q.1 ≤ c9) ∧ (0 ≤ q.2 ∧ q.2 ≤ 1)
    tauto
  have h := d3n.symm.restrict_preimage_emb
    bl5.symm.measurableEmbedding pJ
  rw [hpre, dAh] at h
  rw [heq, Measure.prod_restrict]
  exact h
theorem fej
    {F : Type*} [Qm F] [Qu ℝ F] [Qw F]
    (f : aW → F) (hf : IntegrableOn f (interior pJ) volume) :
    (∫ p in interior pJ, f p) =
      ∫ x in Icc (0 : ℝ) c9, ∫ s in Icc (0 : ℝ) 1, f (g8 x s) := by
  have hi := bO0.integrable_comp_of_integrable hf
  calc
    _ = ∫ q : ℝ × ℝ, f (g8 q.1 q.2)
        ∂((volume.restrict (Icc (0 : ℝ) c9)).prod
          (volume.restrict (Icc (0 : ℝ) 1))) :=
      (bO0.integral_comp
        (by
          have heq : (fun q : ℝ × ℝ => g8 q.1 q.2) = bl5.symm := by
            funext q
            ext i
            fin_cases i <;> rfl
          rw [heq]
          exact bl5.symm.measurableEmbedding) f).symm
    _ = _ := integral_prod _ hi
theorem fKa
    {F : Type*} [Qm F] [Qu ℝ F] [Qw F]
    (f : aW → F) (hf : IntegrableOn f (interior pJ) volume) :
    (∫ p in interior pJ, f p) =
      ∫ s in Icc (0 : ℝ) 1, ∫ x in Icc (0 : ℝ) c9, f (g8 x s) := by
  rw [fej f hf]
  exact integral_integral_swap (bO0.integrable_comp_of_integrable hf)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem juF
    (P : oY.ac5 F circumference) (q : P.circle.Point)
    {gamma : ℝ → M} {x : ℝ} (kN : Ql 𝓘(ℝ, ℝ) (𝓡 n) gamma x) :
    jV (anB P q ∘ gamma) x =
      mfderiv (𝓡 n) (𝓡 (n + 1)) (anB P q) (gamma x)
        (jV gamma x) :=
  mfderiv_comp_apply x ((csI P q).mdifferentiableAt
    (by simp)) kN 1
theorem juE
    (P : oY.ac5 F circumference) (q : P.circle.Point)
    {gamma : ℝ → M} {x : ℝ} (kN : Ql 𝓘(ℝ, ℝ) (𝓡 n) gamma x) :
    P.charts.split (anB P q (gamma x))
      (jV (anB P q ∘ gamma) x) = (jV gamma x, 0) := by
  rw [juF P q kN]
  exact juG P q _ _
theorem juH
    (P : oY.ac5 F circumference) (q : P.circle.Point)
    (c : ℝ → ℝ → M) (time x : ℝ)
    (hc : Ql 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y time) x) :
    oc P.flow (fun y t => anB P q (c y t)) time x =
      oc F c time x := by
  unfold oc RiemannianMetric.cV
  erw [juF P q hc]
  exact congrArg Real.sqrt (k7J P time q _ _ _)
theorem ufY
    (P : oY.ac5 F circumference) (q : P.circle.Point)
    (c : ℝ → ℝ → M) (time x : ℝ)
    (hc : Ql 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y time) x) :
    P.charts.split (anB P q (c x time))
      (afv P.flow (fun y t => anB P q (c y t)) time x) =
        (afv F c time x, 0) := by
  unfold afv
  rw [juH P q c time x hc, map_smul]
  erw [juE P q hc]
  simp only [Prod.smul_mk, smul_zero]
theorem ufZ
    (P : oY.ac5 F circumference) (q : P.circle.Point)
    (c : ℝ → ℝ → M) (time : ℝ)
    (hc : Qs 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => c y time))
    (ajq : ∀ x, jV (n := n) (fun y => c y time) x ≠ 0) (x : ℝ) :
    P.charts.split (anB P q (c x time))
      (adK P.flow (fun y t => anB P q (c y t)) time x) =
        (adK F c time x, 0) := by
  let d := fun y t => anB P q (c y t)
  have hdiff (y : ℝ) : Ql 𝓘(ℝ, ℝ) (𝓡 n) (fun z => c z time) y :=
    hc.mdifferentiableAt (by norm_num)
  have hd : Qs 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 1 (fun y => d y time) :=
    ((csI P q).of_le (by simp)).comp
      (hc.of_le (by norm_num))
  have hY := u9.b9M F c hc ajq
  have heq : afv P.flow d time =
      (fun y => (P.charts.split (d y time)).symm (afv F c time y, 0)) := by
    funext y
    apply (P.charts.split (d y time)).injective
    rw [(P.charts.split (d y time)).apply_symm_apply]
    exact ufY P q c time y (hdiff y)
  change P.charts.split (d x time) (adK P.flow d time x) = _
  unfold adK arh
  rw [show oc P.flow d time x = oc F c time x from
    juH P q c time x (hdiff x), map_smul, heq,
    uf0 P time hd hY x]
  simp only [Prod.smul_mk, smul_zero]
  rfl
theorem k7H
    (P : oY.ac5 F circumference) (q : P.circle.Point)
    (c : ℝ → ℝ → M) (time : ℝ)
    (hc : Qs 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => c y time))
    (ajq : ∀ x, jV (n := n) (fun y => c y time) x ≠ 0) (x : ℝ) :
    adK P.flow (fun y t => anB P q (c y t)) time x =
      mfderiv (𝓡 n) (𝓡 (n + 1)) (anB P q) (c x time)
        (adK F c time x) := by
  apply (P.charts.split (anB P q (c x time))).injective
  rw [ufZ P q c time hc ajq x]
  exact (juG P q _ _).symm
end PoincareMT.M64
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
def cHD (P : oY.ac5 F circumference)
    (f : aW → M) (delta : ℝ) : aW → P.charts.Point :=
  fun z => (f z, P.circle.quotient (delta * z 1))
theorem ugn
    (P : oY.ac5 F circumference) (time : ℝ)
    {c0 c1 : ℝ → M} (A : agw (F.metric time) c0 c1) (delta : ℝ)
    (x y : pJ) :
    (P.flow.metric time).edist (cHD P A.map delta x)
        (cHD P A.map delta y) ≤
      ENNReal.ofReal (A.axD + |delta|) *
        ENNReal.ofReal ‖(x : aW) - y‖ := by
  have jU : |(x : aW) 1 - (y : aW) 1| ≤ ‖(x : aW) - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le ((x : aW) - (y : aW)) (1 : Fin 2)
  have haux : ENNReal.ofReal |delta * (x : aW) 1 - delta * (y : aW) 1| ≤
      ENNReal.ofReal |delta| * ENNReal.ofReal ‖(x : aW) - y‖ := by
    rw [← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg delta)]
    gcongr
  calc
    (P.flow.metric time).edist (cHD P A.map delta x)
        (cHD P A.map delta y) ≤
        (F.metric time).edist (A.map x) (A.map y) +
          ENNReal.ofReal |delta * (x : aW) 1 - delta * (y : aW) 1| :=
      ugo P time _ _ _ _
    _ ≤ ENNReal.ofReal A.axD * ENNReal.ofReal ‖(x : aW) - y‖ +
        ENNReal.ofReal |delta| * ENNReal.ofReal ‖(x : aW) - y‖ :=
      add_le_add (A.dme x y) haux
    _ = ENNReal.ofReal (A.axD + |delta|) *
        ENNReal.ofReal ‖(x : aW) - y‖ := by
      rw [ENNReal.ofReal_add A.aLK (abs_nonneg delta), add_mul]
theorem juI [T2Space M]
    (P : oY.ac5 F circumference) (time : ℝ)
    {c0 c1 : ℝ → M} (A : agw (F.metric time) c0 c1) (delta : ℝ) :
    ∃ B : agw (P.flow.metric time)
      (anB P (P.circle.quotient 0) ∘ c0)
      (anB P (P.circle.quotient delta) ∘ c1),
      B.map = cHD P A.map delta := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let := P.circle.chartedSpace
  have hcont : Continuous (fun z : aW => P.circle.quotient (delta * z 1)) := by
    exact P.circle.cr3.continuous.comp (by fun_prop)
  have hfinite : volume ay3 ≠ (⊤ : ENNReal) := by
    rw [← measure_congr cfM]
    exact dmp
  obtain ⟨B, hB, -⟩ := eMJ (P.flow.metric time)
    (c0 := anB P (P.circle.quotient 0) ∘ c0)
    (c1 := anB P (P.circle.quotient delta) ∘ c1)
    (cHD P A.map delta)
    (A.d54.prodMk hcont.continuousOn)
    (fun x s => by
      change (A.map (g8 (x + c9) s), P.circle.quotient (delta * s)) =
        (A.map (g8 x s), P.circle.quotient (delta * s))
      rw [A.periodic])
    (fun x => by
      change (A.map (g8 x 0), P.circle.quotient (delta * 0)) =
        (c0 x, P.circle.quotient 0)
      rw [A.bFl, mul_zero])
    (fun x => by
      change (A.map (g8 x 1), P.circle.quotient (delta * 1)) =
        (c1 x, P.circle.quotient delta)
      rw [A.bLx, mul_one])
    (add_nonneg A.aLK (abs_nonneg delta))
    (ugn P time A delta) hfinite
    (lt_add_one (∫ z in pJ,
      abV (P.flow.metric time) (cHD P A.map delta) z))
  exact ⟨B, hB⟩
theorem ugp
    (P : oY.ac5 F circumference) (c0 c1 : ℝ → M)
    {delta : ℝ} (hdelta : 0 < delta) (cQ : delta < circumference) :
    Disjoint (range (anB P (P.circle.quotient 0) ∘ c0))
      (range (anB P (P.circle.quotient delta) ∘ c1)) := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hxy⟩
  have hq := congrArg Prod.snd hxy
  have hz : (delta : AddCircle circumference) = 0 := hq
  exact hdelta.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨hdelta.le, cQ⟩).mp hz)
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => Set.preimage (fun p : Plane => p 0) (Ioi (0 : ℝ))
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ujl
    {H : Plane → ℝ} (hHc : Qd H)
    (hHs : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (x : closure aaP) (hxnorm : ‖(x : Plane)‖ = 1 ∨ ‖(x : Plane)‖ = 2) :
    ∃ (e : Qz Plane Plane) (O : Set Plane)
      (J : Plane → Plane →L[ℝ] ℝ),
      (x : Plane) ∈ e.target ∧ e.symm x ∈ closure O ∧ IsOpen O ∧ Convex ℝ O ∧
      Qr (closure O) ∧ closure O ⊆ e.source ∧
      Qo (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qo (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      (∀ z ∈ e.source, e z ∈ aaP ↔ 0 < z 0) ∧
      (∃ r : ℝ, 0 < r ∧ O = Metric.ball (e.symm (x : Plane)) r ∩ Half) ∧
      Qb J e.source ∧ EqOn (fderiv ℝ (H ∘ e)) J O ∧
      (∀ z ∈ closure O, HasFDerivWithinAt (H ∘ e) (J z) (closure O) z) ∧
      J (e.symm x) ≠ 0 := by
  obtain ⟨K, hKc, hKs, gul, ujm, ujn, fq⟩ :=
    ujo D
  have hHK : EqOn H K {p : Plane | 0 ≤ a2T p} := by
    apply ujp D hHc hKc hHs hKs ab7 gul
    intro p hp
    rcases (fKk p).mp hp with hp | hp
    · rw [hinner p hp, ujm p hp]
    · rw [o9 p hp, ujn p hp]
  have hclosed : closure aaP ⊆ {p : Plane | 0 ≤ a2T p} :=
    closure_minimal (fun p hp => ((csL p).mpr hp).le)
      (isClosed_le continuous_const eq8.continuous)
  obtain ⟨e, O, J, hx, xQ, hO, hconv, hOc, hOs, he, hei, hflat, hshape,
    hJc, bi1, d23, bWx⟩ := fq x hxnorm
  have hOH : O ⊆ Half := by
    obtain ⟨r, -, hr⟩ := hshape
    rw [hr]
    exact inter_subset_right
  have heO : e '' O ⊆ aaP := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hflat z (hOs (subset_closure hz))).mpr (hOH hz)
  have hcomp : EqOn (H ∘ e) (K ∘ e) (closure O) := by
    intro z hz
    have hec := e.continuousOn.continuousAt (e.open_source.mem_nhds (hOs hz))
    exact hHK (hclosed (closure_mono heO (mem_closure_image hec hz)))
  refine ⟨e, O, J, hx, xQ, hO, hconv, hOc, hOs, he, hei, hflat,
    hshape, hJc, ?_, ?_, bWx⟩
  · intro z hz
    have hloc : H ∘ e =ᶠ[𝓝 z] K ∘ e := by
      filter_upwards [hO.mem_nhds hz] with y hy
      exact hcomp (subset_closure hy)
    exact hloc.fderiv_eq.trans (bi1 hz)
  · intro z hz
    exact (d23 z hz).congr (fun y hy => hcomp hy) (hcomp hz)
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.agK
theorem oxh {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : IntegrableOn F (Ioo a b)) (hnon : ∀ r ∈ Ioo a b, 0 ≤ F r) :
    ∃ r ∈ Ioo a b,
      (r - a) * F r ≤ ∫ s in Ioo a b, F s ∧
      (b - r) * F r ≤ ∫ s in Ioo a b, F s := by
  have hvol : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
  obtain ⟨r, hr, havg⟩ := exists_le_setAverage hvol (by simp) hF
  have aJx : F r ≤ (∫ s in Ioo a b, F s) / (b - a) := by
    simpa only [setAverage_eq, Real.volume_real_Ioo_of_le hab.le,
      smul_eq_mul, div_eq_mul_inv, mul_comm] using havg
  have hbound := (le_div_iff₀ (sub_pos.mpr hab)).mp aJx
  refine ⟨r, hr, ?_, ?_⟩
  · calc
      (r - a) * F r ≤ (b - a) * F r :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2.le a) (hnon r hr)
      _ ≤ _ := by simpa only [mul_comm] using hbound
  · calc
      (b - r) * F r ≤ (b - a) * F r :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hr.1.le b) (hnon r hr)
      _ ≤ _ := by simpa only [mul_comm] using hbound
theorem ujK {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : IntegrableOn F (Ioo a b)) (hnon : ∀ r ∈ Ioo a b, 0 ≤ F r)
    {epsilon delta : ℝ} (hepsilon : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ r ∈ Ioo a b, r - a < delta ∧ (r - a) * F r < epsilon := by
  let G : ℝ → ℝ := (Ioo a b).indicator F
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioo).mpr hF
  have hc := hG.continuous_primitive a
  obtain ⟨eta, jh, cQ⟩ := Metric.continuousAt_iff.mp hc.continuousAt epsilon hepsilon
  let ell := min (b - a) (min delta eta)
  have hell : 0 < ell := lt_min (sub_pos.mpr hab) (lt_min hdelta jh)
  have hz5 : ell ≤ b - a := min_le_left _ _
  have oxi : ell ≤ delta := (min_le_right _ _).trans (min_le_left _ _)
  have ulo : ell ≤ eta := (min_le_right _ _).trans (min_le_right _ _)
  let c := a + ell / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  have glw : dist c a < eta := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hac)]
    dsimp only [c]
    linarith
  have k8t : |∫ s in a..c, G s| < epsilon := by
    simpa only [intervalIntegral.integral_same, dist_zero_right, Real.norm_eq_abs]
      using cQ glw
  have hsub : Ioo a c ⊆ Ioo a b := fun r hr => ⟨hr.1, hr.2.trans hcb⟩
  have hident : (∫ s in Ioo a c, F s) = ∫ s in a..c, G s := by
    rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    exact (indicator_of_mem (hsub hr) F).symm
  obtain ⟨r, hr, hbound, -⟩ := oxh hac (hF.mono_set hsub)
    (fun r hr => hnon r (hsub hr))
  refine ⟨r, hsub hr, ?_, ?_⟩
  · dsimp only [c] at hr
    linarith [hr.2]
  · exact hbound.trans_lt (hident ▸ (le_abs_self _).trans_lt k8t)
theorem ujL {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : IntegrableOn F (Ioo a b)) (hnon : ∀ r ∈ Ioo a b, 0 ≤ F r)
    {epsilon delta : ℝ} (hepsilon : 0 < epsilon) (hdelta : 0 < delta) :
    ∃ r ∈ Ioo a b, b - r < delta ∧ (b - r) * F r < epsilon := by
  let G : ℝ → ℝ := (Ioo a b).indicator F
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioo).mpr hF
  have hc := hG.continuous_primitive b
  obtain ⟨eta, jh, cQ⟩ := Metric.continuousAt_iff.mp hc.continuousAt epsilon hepsilon
  let ell := min (b - a) (min delta eta)
  have hell : 0 < ell := lt_min (sub_pos.mpr hab) (lt_min hdelta jh)
  have hz5 : ell ≤ b - a := min_le_left _ _
  have oxi : ell ≤ delta := (min_le_right _ _).trans (min_le_left _ _)
  have ulo : ell ≤ eta := (min_le_right _ _).trans (min_le_right _ _)
  let c := b - ell / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  have glw : dist c b < eta := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hcb)]
    dsimp only [c]
    linarith
  have k8t : |∫ s in c..b, G s| < epsilon := by
    rw [intervalIntegral.integral_symm, abs_neg]
    simpa only [intervalIntegral.integral_same, dist_zero_right, Real.norm_eq_abs]
      using cQ glw
  have hsub : Ioo c b ⊆ Ioo a b := fun r hr => ⟨hac.trans hr.1, hr.2⟩
  have hident : (∫ s in Ioo c b, F s) = ∫ s in c..b, G s := by
    rw [intervalIntegral.integral_of_le hcb.le, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    exact (indicator_of_mem (hsub hr) F).symm
  obtain ⟨r, hr, -, hbound⟩ := oxh hcb (hF.mono_set hsub)
    (fun r hr => hnon r (hsub hr))
  refine ⟨r, hsub hr, ?_, ?_⟩
  · dsimp only [c] at hr
    linarith [hr.1]
  · exact hbound.trans_lt (hident ▸ (le_abs_self _).trans_lt k8t)
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Cover" => ℝ × ℝ
private theorem oxk {f : ℝ → ℝ} (hf : Function.Periodic f 1)
    (a b : ℝ) :
    (∫ t in Ioo a (a + 1), f t) = ∫ t in Ioo b (b + 1), f t := by
  have h := hf.intervalIntegral_add_eq a b
  simpa only [intervalIntegral.integral_of_le (show a ≤ a + 1 by linarith),
    intervalIntegral.integral_of_le (show b ≤ b + 1 by linarith),
    integral_Ioc_eq_integral_Ioo] using h
theorem owE {Q : Cover → ℝ}
    (hQc : Qb Q ajY)
    (hper : ∀ r : ℝ, Function.Periodic (fun t => Q (r, t)) 1)
    (a b : ℝ) (hI : IntegrableOn Q (Ioo (1 : ℝ) 2 ×ˢ Ioo a (a + 1))) :
    IntegrableOn Q (Ioo (1 : ℝ) 2 ×ˢ Ioo b (b + 1)) ∧
      (∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo a (a + 1), Q z) =
        ∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo b (b + 1), Q z := by
  have ha : Integrable Q
      ((volume.restrict (Ioo (1 : ℝ) 2)).prod (volume.restrict (Ioo a (a + 1)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hI
  have hms : AEStronglyMeasurable Q
      ((volume.restrict (Ioo (1 : ℝ) 2)).prod (volume.restrict (Ioo b (b + 1)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hQc.mono (fun _ hz => hz.1)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have hb : Integrable Q
      ((volume.restrict (Ioo (1 : ℝ) 2)).prod (volume.restrict (Ioo b (b + 1)))) := by
    apply (integrable_prod_iff hms).mpr
    constructor
    · filter_upwards [ha.prod_right_ae] with r hr
      have hi : IntervalIntegrable (fun t => Q (r, t)) volume a (a + 1) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hr
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp
        ((hper r).intervalIntegrable (by norm_num) hi b (b + 1))
    · apply ha.integral_norm_prod_left.congr
      exact ae_of_all _ (fun r => oxk
        (show Function.Periodic (fun t => ‖Q (r, t)‖) 1 from
          fun t => congrArg norm (hper r t)) a b)
  constructor
  · rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hb
    exact hb
  · rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← Measure.prod_restrict, integral_prod Q ha, integral_prod Q hb]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r _
    exact oxk (hper r) a b
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem ju1 (w : aeI D aaP)
    {H : Plane → ℝ} (hHs : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 w : Plane → ℝ)) :
    IntegrableOn (b5y D H) (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) ∧
      (∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, b5y D H z) =
        (∫ x in aaP, g.inner x (D.gradient H x) (D.gradient H x)
          ∂g.e6) ∧
      0 < ∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, b5y D H z := by
  let E : Plane → ℝ := fun x => g.inner x (D.gradient H x) (D.gradient H x)
  let rho := g.zR id
  let Q : Cover → ℝ := fun z => (2 * Real.pi * z.1) * rho (afM z) *
    E (afM z)
  have ulH : Qd rho := continuous_iff_continuousAt.mpr fun x =>
    (g.aFq (f := id) (x := x) contMDiffAt_id
      (by simpa using Function.injective_id)).1.continuousAt
  have hQc : Qb Q ajY :=
    (((continuous_const.mul continuous_fst).mul
      (ulH.comp bfx.continuous)).continuousOn).mul
      ((k8w D hHs).comp
        bfx.continuous.continuousOn (fun _ hz => bWw hz))
  have hper (r : ℝ) : Function.Periodic (fun t => Q (r, t)) 1 := by
    intro t
    have hp := d6s (r, t)
    simp only [Prod.mk_add_mk, add_zero] at hp
    dsimp only [Q]
    rw [hp]
  have hI : IntegrableOn Q
      (Ioo (1 : ℝ) 2 ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :=
    ulI (oxl D w hHs aXS)
  obtain ⟨hunit, hshift⟩ := owE hQc hper (-(1 / 2 : ℝ)) 0 (by
    convert! hI using 1
    norm_num)
  norm_num only [neg_add_cancel, zero_add] at hunit hshift
  have bHE : IntegrableOn Q (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) := hunit
  have cZy : (∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2), Q z) =
      ∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, Q z := hshift
  have hJQ (z : Cover) (hz : z ∈ ajY) : b5y D H z = Q z :=
    k8a D hHs hz
  have zQ : (∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, b5y D H z) =
      ∫ x in aaP, E x ∂g.e6 := by
    calc
      _ = ∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1, Q z := by
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        exact fun z hz => hJQ z hz.1
      _ = ∫ z in Ioo (1 : ℝ) 2 ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2), Q z := cZy.symm
      _ = _ := (ulJ (g := g) E).symm
  refine ⟨?_, zQ, ?_⟩
  · apply bHE.congr_fun ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
    exact fun z hz => (hJQ z hz.1).symm
  · rw [zQ]
    exact ulK D w hHs aXS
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
local notation "S" => interior pJ
theorem um1
    (u : ℕ → aW → ℝ) (hw : ∀ j, aLN 2 (u j) S)
    {A C : ℝ} (hA : ∀ j p, ‖u j p‖ ≤ A)
    (hC : ∀ j (i : Fin 2), (∫ p in S, ((hw j).ak8 p i) ^ 2) ≤ C) :
    ∃ hU : ∀ j, MemLp ((S).indicator (u j)) 2 volume,
      Qr (closure (range (fun j => (hU j).toLp ((S).indicator (u j))))) := by
  have hfinite : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top dmp (measure_mono interior_subset)
  have hA0 : 0 ≤ A := (norm_nonneg (u 0 0)).trans (hA 0 0)
  have hv (j : ℕ) : (∫ p in S, u j p ^ 2) ≤ volume.real S * A ^ 2 := by
    calc
      _ ≤ ∫ _p in S, A ^ 2 := by
        apply integral_mono (hw j).memLp.integrable_sq (integrableOn_const hfinite)
        intro p
        simpa only [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (norm_nonneg _) hA0).mpr (hA j p)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  apply umD u (fun j => (hw j).memLp) hA
  intro phi jw hc hs
  exact oxT isOpen_interior u hw hv hC phi jw hc hs
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ot3
    (F : bY n M (Icc a b)) (hcompact : Qr (univ : Set M)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).iQ x ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (k6L (F := F) hcompact)
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro t ht x
  exact (otS
    (jur hcompact ht) x).trans
      ((hK ⟨t, ht, rfl⟩).trans (le_max_left _ _))
theorem ot2
    (F : bY n M (Icc a b)) {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ t ∈ Icc a b, ∀ x : M, (F.connection t).iQ x ≤ K)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x : M) (v : Qk (𝓡 n) x) :
    (F.metric t).cV x v ≤
      Real.exp ((n : ℝ) * K * |t - s|) * (F.metric s).cV x v := by
  rcases le_total s t with hst | hts
  · have h := (M04.tangentNorm_comparison_at_of_curvature_bound F hs ht hst hK x
      (fun tau kB => kq tau ⟨hs.1.trans kB.1, kB.2.trans ht.2⟩ x) v).2
    simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using h
  · have h := (M04.tangentNorm_comparison_at_of_curvature_bound F ht hs hts hK x
      (fun tau kB => kq tau ⟨ht.1.trans kB.1, kB.2.trans hs.2⟩ x) v).1
    have hmul := mul_le_mul_of_nonneg_left h
      (Real.exp_pos ((n : ℝ) * K * (s - t))).le
    have he : Real.exp ((n : ℝ) * K * (s - t)) *
        Real.exp (-(n : ℝ) * K * (s - t)) = 1 := by
      rw [← Real.exp_add]
      rw [show (n : ℝ) * K * (s - t) + -(n : ℝ) * K * (s - t) = 0 by ring,
        Real.exp_zero]
    rw [← mul_assoc, he, one_mul] at hmul
    simpa only [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using hmul
theorem udq
    (F : bY n M (Icc a b)) {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ t ∈ Icc a b, ∀ x : M, (F.connection t).iQ x ≤ K)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x y : M) :
    (F.metric t).edist x y ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * K * |t - s|)) * (F.metric s).edist x y := by
  apply RiemannianMetric.d36
    (F.metric s) (F.metric t) (F := id) contMDiff_id (Real.exp_pos _)
  intro q v
  simpa only [id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using
    ot2 F hK kq hs ht q v
theorem ot0 [T2Space M]
    (g h : RiemannianMetric n M) {c0 c1 : ℝ → M}
    (A : agw g c0 c1) {C : ℝ} (hC : 0 ≤ C)
    (acM : ∀ x y : M, h.edist x y ≤ ENNReal.ofReal C * g.edist x y) :
    ∃ B : agw h c0 c1, B.map = A.map := by
  have zO : ∀ x y : pJ,
      h.edist (A.map x) (A.map y) ≤
        ENNReal.ofReal (C * A.axD) * ENNReal.ofReal ‖(x : aW) - y‖ := by
    intro x y
    calc
      _ ≤ ENNReal.ofReal C * g.edist (A.map x) (A.map y) := acM _ _
      _ ≤ ENNReal.ofReal C *
          (ENNReal.ofReal A.axD * ENNReal.ofReal ‖(x : aW) - y‖) :=
        by gcongr; exact A.dme x y
      _ = _ := by rw [ENNReal.ofReal_mul hC, mul_assoc]
  have hfinite : volume ay3 ≠ (⊤ : ENNReal) := by
    rw [← measure_congr cfM]
    exact dmp
  obtain ⟨B, hmap, _⟩ := eMJ h A.map A.d54
    A.periodic A.bFl A.bLx
    (mul_nonneg hC A.aLK) zO hfinite
    (show cfH h A.map < cfH h A.map + 1 by linarith)
  exact ⟨B, hmap⟩
theorem ude [T2Space M]
    (F : bY n M (Icc a b)) (hcompact : Qr (univ : Set M))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {c0 c1 : ℝ → M} (A : agw (F.metric s) c0 c1) :
    ∃ B : agw (F.metric t) c0 c1, B.map = A.map := by
  obtain ⟨K, hK, kq⟩ := ot3 F hcompact
  exact ot0 (F.metric s) (F.metric t) A
    (Real.exp_pos _).le (udq F hK kq hs ht)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT
theorem ucF
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M} (A : agw g c0 c1) :
    (∫ z in (closedBall (0 : aW) (1 / 2))ᶜ ∩ n7,
      abV g (cQo A.map) z) ≤ A.area := by
  let F := cQo A.map
  have hderiv : ∀ p ∈ cZO,
      HasFDerivWithinAt bx0 (fderiv ℝ bx0 p)
        cZO p := by
    intro p _
    exact (k6w p).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have bzV : IntegrableOn (abV g F)
      (bx0 '' cZO) volume :=
    (otw A).mono_set otz
  have adx := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    k6y.measurableSet hderiv otx
      (abV g F)).mp bzV
  simp only [smul_eq_mul] at adx
  have hpoint (p : aW) (hp : p ∈ cZO) :
      |(fderiv ℝ bx0 p).det| *
        abV g F (bx0 p) ≤ abV g A.map p := by
    have hp1 : -1 < p 1 := by linarith [hp.2.2.1]
    let r : ℝ := (1 / 2 : ℝ) * (p 1 + 1)
    have hr : 0 < r := by dsimp only [r]; linarith
    have afm : g8 (p 0) (2 * r - 1) = p := by
      ext i
      fin_cases i
      · rfl
      · change 2 * ((1 / 2 : ℝ) * (p 1 + 1)) - 1 = p 1
        ring
    have h := ucp g A.periodic hr (p 0)
    rw [afm] at h
    change r * abV g F (bx0 p) ≤
      2 * abV g A.map p at h
    rw [ucC hp1]
    dsimp only [r] at h
    nlinarith only [h]
  have hbound : ∀ᵐ p ∂volume.restrict cZO,
      |(fderiv ℝ bx0 p).det| *
        abV g F (bx0 p) ≤ abV g A.map p := by
    filter_upwards [ae_restrict_mem k6y.measurableSet] with p hp
    exact hpoint p hp
  calc
    _ = ∫ z in bx0 '' cZO, abV g F z :=
      setIntegral_congr_set ucA.symm
    _ = ∫ p in cZO, |(fderiv ℝ bx0 p).det| *
        abV g F (bx0 p) := by
      simpa only [smul_eq_mul] using
        integral_image_eq_integral_abs_det_fderiv_smul volume
          k6y.measurableSet hderiv otx
          (abV g F)
    _ ≤ ∫ p in cZO, abV g A.map p :=
      integral_mono_ae adx (A.a2y.mono_set ucw) hbound
    _ = A.area := setIntegral_congr_set ucx
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem oFu
    {gamma : ℝ → d6} (hg : Qf ℝ ∞ gamma) {a b p : ℝ}
    (hinj : InjOn gamma (Icc a b)) (hp : p ∈ Ioo a b) (l7 : deriv gamma p ≠ 0)
    {K : Set d6} (hK : Qr K) (hpK : gamma p ∉ K) :
    ∃ (L : d6 ≃L[ℝ] (ℝ × ℝ)) (h : ℝ → ℝ)
      (X : Set ℝ) (W : Set d6),
      IsOpen X ∧ Qn ℝ ∞ h X ∧ IsOpen W ∧ gamma p ∈ W ∧
      ∀ z ∈ W, (L z).1 ∈ X ∧
        (z ∈ gamma '' Icc a b ∪ K ↔ (L z).2 = h (L z).1) := by
  obtain ⟨l, r, G, L, h, hlp, hpr, hsource, _, _, _,
    _, hGi, _, hh, r7, _, _, _⟩ :=
    feU hg (le_refl p)
      (v := deriv gamma p) (by
        intro x hx
        have hx' : x = p := le_antisymm hx.2 hx.1
        subst x
        exact real_inner_self_pos.mpr l7)
  have hpG : p ∈ G.source := by rw [hsource]; exact ⟨hlp, hpr⟩
  let tail := gamma '' (Icc a b \ G.source)
  have htail : IsClosed tail :=
    ((isCompact_Icc.diff G.open_source).image hg.continuous).isClosed
  have leD : gamma p ∉ tail := by
    rintro ⟨s, hs, hsp⟩
    exact hs.2 ((hinj hs.1 (Ioo_subset_Icc_self hp) hsp) ▸ hpG)
  have gvP : (L (gamma p)).1 ∈ G.target := by
    rw [r7 p hpG]
    exact G.map_source hpG
  let phi := fun z : d6 => G.symm (L z).1
  have jw : Qv phi (gamma p) :=
    (hGi.contDiffAt (G.open_target.mem_nhds gvP)).continuousAt.comp
      (f := fun z : d6 => (L z).1)
      L.continuous.fst.continuousAt
  have d7c : phi (gamma p) = p := by
    dsimp only [phi]
    rw [r7 p hpG]
    exact G.left_inv hpG
  have htarget : ∀ᶠ z in 𝓝 (gamma p), (L z).1 ∈ G.target :=
    L.continuous.fst.continuousAt.eventually (G.open_target.mem_nhds gvP)
  have u7 : ∀ᶠ z in 𝓝 (gamma p), phi z ∈ Ioo a b :=
    jw.eventually (by rw [d7c]; exact isOpen_Ioo.mem_nhds hp)
  have iJ : {z : d6 | (L z).1 ∈ G.target ∧
      phi z ∈ Ioo a b ∧ z ∉ tail ∧ z ∉ K} ∈ 𝓝 (gamma p) := by
    filter_upwards [htarget, u7, htail.isOpen_compl.mem_nhds leD,
      hK.isClosed.isOpen_compl.mem_nhds hpK] with z hz hp' ht hk
    exact ⟨hz, hp', ht, hk⟩
  obtain ⟨W, hWsub, hW, hpW⟩ := mem_nhds_iff.mp iJ
  refine ⟨L, h, G.target, W, G.open_target, hh, hW, hpW, ?_⟩
  intro z hz
  obtain ⟨eNU, uId, leE, hzK⟩ := hWsub hz
  refine ⟨eNU, ?_⟩
  constructor
  · rintro (⟨s, hs, hsz⟩ | hzk)
    · have hsG : s ∈ G.source := by
        by_contra h
        exact leE ⟨s, ⟨hs, h⟩, hsz⟩
      rw [← hsz, r7 s hsG]
    · exact False.elim (hzK hzk)
  · intro hzg
    refine Or.inl ⟨phi z, Ioo_subset_Icc_self uId, ?_⟩
    apply L.injective
    change L (gamma (G.symm (L z).1)) = L z
    rw [r7 _ (G.map_target eNU), G.right_inv eNU]
    exact Prod.ext rfl hzg.symm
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
theorem fK3
    {gamma : ℝ → d6} (hg : Qf ℝ ∞ gamma)
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : Qz ℝ ℝ) {f : ℝ → ℝ}
    (hG : Qn ℝ ∞ G G.source) (hf : Qn ℝ ∞ f G.target)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    {t : ℝ} (ht : t ∈ G.source) :
    L (deriv gamma t) = deriv G t • ((1 : ℝ), deriv f (G t)) := by
  have hdG := (hG.contDiffAt (G.open_source.mem_nhds ht)).differentiableAt (by simp)
  have hdf := (hf.contDiffAt (G.open_target.mem_nhds (G.map_source ht))).differentiableAt
    (by simp)
  have hleft : Qh (fun s => L (gamma s)) (L (deriv gamma t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t ((hg.differentiable (by simp)) t).hasDerivAt
  have hright := hdG.hasDerivAt.prodMk (hdf.hasDerivAt.comp t hdG.hasDerivAt)
  have heq : (fun s => L (gamma s)) =ᶠ[𝓝 t] fun s => (G s, f (G s)) := by
    filter_upwards [G.open_source.mem_nhds ht] with s hs using r7 s hs
  have hderiv := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  change L (deriv gamma t) = (deriv G t * 1, deriv G t * deriv f (G t))
  simpa only [mul_one, one_mul, mul_comm] using hderiv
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
theorem uH9
    {gamma eta : ℝ → d6} (hg : Qf ℝ ∞ gamma) {a b : ℝ}
    (hinj : InjOn gamma (Icc a b))
    (l7 : ∀ p ∈ Icc a b, deriv gamma p ≠ 0)
    (jh : ∀ t ∈ Icc (0 : ℝ) 1, Qp ℝ ∞ eta t)
    (uIa : InjOn eta (Icc (0 : ℝ) 1))
    (h9Z : ∀ t ∈ Icc (0 : ℝ) 1, deriv eta t ≠ 0)
    (himage : eta '' Icc (0 : ℝ) 1 ⊆ gamma '' Icc a b) :
    ∃ phi : ℝ → ℝ,
      Qb phi (Icc (0 : ℝ) 1) ∧
      MapsTo phi (Icc (0 : ℝ) 1) (Icc a b) ∧
      EqOn eta (gamma ∘ phi) (Icc (0 : ℝ) 1) ∧
      InjOn phi (Icc (0 : ℝ) 1) ∧
      (StrictMonoOn phi (Icc (0 : ℝ) 1) ∨ StrictAntiOn phi (Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, Qp ℝ ∞ phi t ∧ deriv phi t ≠ 0) ∧
      phi '' Icc (0 : ℝ) 1 = Icc (min (phi 0) (phi 1)) (max (phi 0) (phi 1)) ∧
      phi '' Ioo (0 : ℝ) 1 = Ioo (min (phi 0) (phi 1)) (max (phi 0) (phi 1)) := by
  let phi : ℝ → ℝ := fun t => Function.invFunOn gamma (Icc a b) (eta t)
  have hpre (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ p ∈ Icc a b, gamma p = eta t := himage ⟨t, ht, rfl⟩
  have hmap : MapsTo phi (Icc (0 : ℝ) 1) (Icc a b) :=
    fun t ht => Function.invFunOn_mem (hpre t ht)
  have heq : EqOn eta (gamma ∘ phi) (Icc (0 : ℝ) 1) :=
    fun t ht => (Function.invFunOn_eq (hpre t ht)).symm
  let H : Icc a b ≃ₜ gamma '' Icc a b :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn gamma (Icc a b) hinj)
      ((hg.continuous.comp continuous_subtype_val).subtype_mk _)
  let d7b : Icc (0 : ℝ) 1 → gamma '' Icc a b :=
    fun t => ⟨eta t, himage ⟨t, t.property, rfl⟩⟩
  have leA : Qb eta (Icc (0 : ℝ) 1) :=
    fun t ht => (jh t ht).continuousAt.continuousWithinAt
  have leB : Qd d7b := leA.domRestrict.subtype_mk _
  have leC (t : Icc (0 : ℝ) 1) : phi t = (H.symm (d7b t)).val := by
    apply hinj (hmap t.property) (H.symm (d7b t)).property
    have hH := congrArg Subtype.val (H.apply_symm_apply (d7b t))
    exact (heq t.property).symm.trans hH.symm
  have hcont : Qb phi (Icc (0 : ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hfun : (Icc (0 : ℝ) 1).domRestrict phi =
        fun t => (H.symm (d7b t)).val := funext leC
    rw [hfun]
    exact continuous_subtype_val.comp (H.symm.continuous.comp leB)
  have h90 : InjOn phi (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    apply uIa hs ht
    exact (heq hs).trans ((congrArg gamma hst).trans (heq ht).symm)
  have horder : StrictMonoOn phi (Icc (0 : ℝ) 1) ∨
      StrictAntiOn phi (Icc (0 : ℝ) 1) :=
    hcont.strictMonoOn_of_injOn_Icc' zero_le_one h90
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have lU (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : phi t ∈ Ioo a b := by
    have ht' := Ioo_subset_Icc_self ht
    rcases horder with hmono | hanti
    · exact ⟨(hmap hzero).1.trans_lt (hmono hzero ht' ht.1),
        (hmono ht' hone ht.2).trans_le (hmap hone).2⟩
    · exact ⟨(hmap hone).1.trans_lt (hanti ht' hone ht.2),
        (hanti hzero ht' ht.1).trans_le (hmap hzero).2⟩
  have hsmooth (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Qp ℝ ∞ phi t ∧ deriv phi t ≠ 0 := by
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨psi, aad, uIb, c9d, hlocal⟩ :=
      oFC hg hinj (hmap ht')
        (l7 _ (hmap ht')) (jh t ht') (heq ht')
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
          (fun s hs => himage ⟨s, Ioo_subset_Icc_self hs, rfl⟩))
        (h9Z t ht')
    have uIc : psi t ∈ Ioo a b := by rw [uIb]; exact lU t ht
    have hagree : phi =ᶠ[𝓝 t] psi := by
      filter_upwards [isOpen_Ioo.mem_nhds ht, hlocal,
        aad.continuousAt.eventually (isOpen_Ioo.mem_nhds uIc)] with s hs he hps
      exact hinj (hmap (Ioo_subset_Icc_self hs)) (Ioo_subset_Icc_self hps)
        ((heq (Ioo_subset_Icc_self hs)).symm.trans he)
    refine ⟨aad.congr_of_eventuallyEq hagree, ?_⟩
    rw [hagree.deriv_eq]
    exact c9d
  have a6E :
      phi '' Icc (0 : ℝ) 1 = Icc (min (phi 0) (phi 1)) (max (phi 0) (phi 1)) ∧
      phi '' Ioo (0 : ℝ) 1 = Ioo (min (phi 0) (phi 1)) (max (phi 0) (phi 1)) := by
    rcases horder with hmono | hanti
    · have hle := hmono.monotoneOn hzero hone zero_le_one
      rw [min_eq_left hle, max_eq_right hle]
      exact ⟨hcont.image_Icc_of_monotoneOn zero_le_one hmono.monotoneOn,
        hcont.image_Ioo_of_strictMonoOn zero_le_one hmono⟩
    · have hle := hanti.antitoneOn hzero hone zero_le_one
      rw [min_eq_right hle, max_eq_left hle]
      exact ⟨hcont.image_Icc_of_antitoneOn zero_le_one hanti.antitoneOn,
        hcont.image_Ioo_of_strictAntiOn zero_le_one hanti⟩
  exact ⟨phi, hcont, hmap, heq, h90, horder, hsmooth, a6E⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ENNReal NNReal Manifold ContDiff Bundle
namespace PoincareMT
theorem uMW
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : IsClosed K) {gamma : ℝ → d6} {L : ℝ}
    (abP : MapsTo gamma (Icc 0 L) K)
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      ∀ tau : ℝ → d6, Qb tau (Icc 0 1) →
        tau 0 = gamma a → tau 1 = gamma b → MapsTo tau (Icc 0 1) K →
        ENNReal.ofReal (b - a) ≤ a7Q G tau 0 1)
    {u : ℝ} (hu : u ∈ Ioo 0 L) {O : Set d6}
    (hO : O ∈ 𝓝 (gamma u))
    (kH : ∀ p ∈ frontier K ∩ O, ∀ q ∈ frontier K ∩ O,
      ∃ g : ℝ → d6, Qb g (Icc 0 1) ∧
        g 0 = p ∧ g 1 = q ∧ MapsTo g (Icc 0 1) K ∧
        a7Q G g 0 1 ≤ G.edist p q) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ Icc (u - epsilon) (u + epsilon) ⊆ Icc 0 L ∧
      ∀ s ∈ Icc (u - epsilon) (u + epsilon),
        ∀ t ∈ Icc (u - epsilon) (u + epsilon),
          G.edist (gamma s) (gamma t) = ENNReal.ofReal |s - t| := by
  let : Bundle.RiemannianBundle (Qk (𝓡 2) : d6 → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin 2))
      (Qk (𝓡 2) : d6 → Type _) :=
    ⟨⟨G.inner, G.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  obtain ⟨V, dkB, cze, hVO⟩ :=
    exists_mem_nhds_isCompact_mapsTo continuous_id hO
  obtain ⟨c, hc, hcV⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 2) dkB
  let R : ℝ := c
  have hR : 0 < R := by exact_mod_cast hc
  let epsilon := min (min (u / 2) ((L - u) / 2)) (R / 10)
  have hepsilon : 0 < epsilon :=
    lt_min (lt_min (half_pos hu.1) (half_pos (sub_pos.mpr hu.2))) (by positivity)
  have uGw : epsilon ≤ u / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have fLs : epsilon ≤ (L - u) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have dQm : epsilon ≤ R / 10 := min_le_right _ _
  have hJ : Icc (u - epsilon) (u + epsilon) ⊆ Icc 0 L := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
  have iJ (s : ℝ) (hs : s ∈ Icc (u - epsilon) (u + epsilon)) :
      G.edist (gamma u) (gamma s) ≤ ENNReal.ofReal epsilon := by
    apply (hlip u ⟨hu.1.le, hu.2.le⟩ s (hJ hs)).trans
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hball (s : ℝ) (hs : s ∈ Icc (u - epsilon) (u + epsilon)) :
      G.ball (gamma s) (R / 2) ⊆ V := by
    intro z hz
    apply hcV
    have hdist : G.edist (gamma u) z < ENNReal.ofReal R := calc
      G.edist (gamma u) z ≤ G.edist (gamma u) (gamma s) + G.edist (gamma s) z :=
        Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal epsilon + G.edist (gamma s) z := add_le_add (iJ s hs) le_rfl
      _ < ENNReal.ofReal epsilon + ENNReal.ofReal (R / 2) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hz
      _ = ENNReal.ofReal (epsilon + R / 2) :=
        (ENNReal.ofReal_add hepsilon.le (half_pos hR).le).symm
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by linarith)
    change G.edist (gamma u) z < (c : ℝ≥0∞)
    simpa only [R, ENNReal.ofReal_coe_nnreal] using hdist
  refine ⟨epsilon, hepsilon, hJ, ?_⟩
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · have hcomm : G.edist (gamma s) (gamma t) = G.edist (gamma t) (gamma s) :=
      Manifold.riemannianEDist_comm
    rw [hcomm, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  apply le_antisymm (hlip s (hJ hs) t (hJ ht))
  have hcompact : Qr (closure (G.ball (gamma s) (R / 2))) :=
    cze.of_isClosed_subset isClosed_closure
      (closure_minimal (hball s hs) cze.isClosed)
  have bxE : gamma t ∈ G.ball (gamma s) (R / 2) := by
    apply (hlip s (hJ hs) t (hJ ht)).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (half_pos hR)).mpr
    rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    linarith [hs.1, ht.2]
  obtain ⟨eta, aqQ, a0o, uQ3, oIW⟩ :=
    G.hF3 (gamma s) (gamma t)
      (half_pos hR) hcompact bxE
  have eIB := G.hG6 (G.edist_ne_top _ _) oIW
  obtain ⟨tau, eOd, bSO, btj, uQ4, uQ5⟩ :=
    uGJ G hK eIB
      (by simpa only [aqQ] using abP (hJ hs))
      (by simpa only [a0o] using abP (hJ ht))
      (fun x hx => hVO (hball s hs (uQ3 hx)))
      (C := (G.edist (gamma s) (gamma t)).toReal) ENNReal.toReal_nonneg (by
        intro x hx y hy
        rw [oIW x hx y hy, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (G.edist_ne_top _ _), mul_comm]) kH
  have h := (hmin s (hJ hs) t (hJ ht) hst tau eOd
    (bSO.trans aqQ) (btj.trans a0o) uQ4).trans uQ5
  simpa only [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub,
    ENNReal.ofReal_toReal (G.edist_ne_top _ _)] using h
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
namespace PoincareMT
theorem oDI
    (N : ajz) {a b q : ℝ} (hab : a < b) (hq : 0 < q)
    (atN : 2 * q < aki N.metric 1 a b) :
    ∃ l u : ℝ, a < l ∧ l < u ∧ u < b ∧
      aki N.metric 1 l u = q ∧
      ∀ p ∈ Icc l u, q / 10 ≤ aki N.metric 1 a p ∧
        q / 10 ≤ aki N.metric 1 p b := by
  obtain ⟨l, hl, hleft⟩ := oIM N one_ne_zero
    hab (by positivity : 0 < q / 10) (by linarith : q / 10 <
      aki N.metric 1 a b)
  have hsplit := jxg N one_ne_zero
    (a := a) (b := b) (c := l) (d := l)
  have hzero : aki N.metric 1 l l = 0 := by
    simp only [aki, intervalIntegral.integral_same]
  rw [hzero, hleft] at hsplit
  obtain ⟨u, hu, uj⟩ := oIM N one_ne_zero
    hl.2 hq (by linarith : q < aki N.metric 1 l b)
  have jyx := jxg N one_ne_zero
    (a := a) (b := b) (c := l) (d := u)
  rw [hleft, uj] at jyx
  refine ⟨l, u, hl.1, hu.1, hu.2, uj, ?_⟩
  intro p hp
  have jrn := (fLD N one_ne_zero
    (a := a) (b := p) (c := a) (d := l) le_rfl hl.1.le hp.1).1
  have k1C := (fLD N one_ne_zero
    (a := p) (b := b) (c := u) (d := b) hp.2 hu.2.le le_rfl).2
  have haa : aki N.metric 1 a a = 0 := by
    simp only [aki, intervalIntegral.integral_same]
  have hbb : aki N.metric 1 b b = 0 := by
    simp only [aki, intervalIntegral.integral_same]
  rw [haa, sub_zero, hleft] at jrn
  rw [hbb, sub_zero] at k1C
  exact ⟨jrn, by linarith⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ENNReal Manifold ContDiff
namespace PoincareMT
private theorem oEG
    (N : ajz) {K : Set d6} {p q A : ℝ} (hA : 0 ≤ A)
    {alpha : ℝ → d6} (ha : Qf ℝ ∞ alpha)
    (hunit : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (hstart : alpha 0 = r9 1 q)
    (kH : MapsTo alpha (Icc 0 A) K)
    (hbase : MapsTo (r9 1) (Icc (min p q) (max p q)) K) :
    ∃ tau : ℝ → d6, Qb tau (Icc 0 1) ∧
      tau 0 = r9 1 p ∧ tau 1 = alpha A ∧ MapsTo tau (Icc 0 1) K ∧
      a7Q N.metric tau 0 1 ≤
        ENNReal.ofReal (aki N.metric 1 (min p q) (max p q) + A) := by
  let f := fun t : ℝ => r9 1 (p + (q - p) * t)
  let g := fun t : ℝ => alpha (A * t)
  have hf : Qb f (Icc 0 1) :=
    ((bqB 1).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hg : Qb g (Icc 0 1) :=
    (ha.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  have hj : f 1 = g 0 := by simpa only [f, g, mul_one, add_sub_cancel, mul_zero] using hstart.symm
  have hfp (t : ℝ) (ht : t ∈ Icc 0 1) : p + (q - p) * t ∈ Icc (min p q) (max p q) := by
    rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq, max_eq_right hpq]
      constructor <;> nlinarith [ht.1, ht.2]
    · rw [min_eq_right hqp, max_eq_left hqp]
      constructor <;> nlinarith [ht.1, ht.2]
  have hgp (t : ℝ) (ht : t ∈ Icc 0 1) : A * t ∈ Icc (0 : ℝ) A := by
    constructor <;> nlinarith [ht.1, ht.2]
  have uFq : a7Q N.metric f 0 1 ≤
      ENNReal.ofReal (aki N.metric 1 (min p q) (max p q)) := by
    rw [show f = (fun t => r9 1 (p + (q - p) * t)) from rfl,
      oEH]
    exact uFr N one_ne_zero (min_le_max)
  have ldk : a7Q N.metric g 0 1 ≤ ENNReal.ofReal A := by
    have aRK := oEH N.metric alpha 0 A
    simp only [zero_add, sub_zero, min_eq_left hA, max_eq_right hA] at aRK
    rw [show g = (fun t => alpha (A * t)) from rfl, aRK]
    simpa only [sub_zero] using uFs N ha hunit
  obtain ⟨tau, htc, ht0, ht1, bAn, eNz⟩ :=
    ldl N.metric hf hg hj
  refine ⟨tau, htc, ?_, ?_, ?_, ?_⟩
  · simpa only [f, mul_zero, add_zero] using ht0
  · simpa only [g, mul_one] using ht1
  · intro t ht
    rcases bAn t ht with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩
    · exact heq ▸ hbase (hfp s hs)
    · exact heq ▸ kH (hgp s hs)
  · rw [eNz]
    have uj := c0d N 1 (min p q) (max p q) min_le_max
    exact (add_le_add uFq ldk).trans_eq (ENNReal.ofReal_add uj hA).symm
theorem uDG
    (N : ajz) {K : Set d6}
    {a b A B p : ℝ} (hp : p ∈ Icc a b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {alpha beta : ℝ → d6}
    (ha : Qf ℝ ∞ alpha) (hb : Qf ℝ ∞ beta)
    (aUs : ∀ t ∈ Icc 0 A, N.metric.inner (alpha t) (deriv alpha t) (deriv alpha t) = 1)
    (aXb : ∀ t ∈ Icc 0 B, N.metric.inner (beta t) (deriv beta t) (deriv beta t) = 1)
    (ha0 : alpha 0 = r9 1 a)
    (hb0 : beta 0 = r9 1 b) (nZ : alpha A = beta B)
    (dai : MapsTo alpha (Icc 0 A) K) (dmO : MapsTo beta (Icc 0 B) K)
    (hbase : MapsTo (r9 1) (Icc a b) K) :
    ∃ tau : ℝ → d6, Qb tau (Icc 0 1) ∧
      tau 0 = r9 1 p ∧ tau 1 = alpha A ∧ MapsTo tau (Icc 0 1) K ∧
      a7Q N.metric tau 0 1 ≤
        ENNReal.ofReal (aki N.metric 1 a b / 2 + max A B) := by
  have hsum : aki N.metric 1 a b =
      aki N.metric 1 a p + aki N.metric 1 p b := by
    have h := jxg N
      (a := a) (b := b) (c := p) (d := p) one_ne_zero
    simpa only [aki, intervalIntegral.integral_same, add_zero] using h
  by_cases hleft : aki N.metric 1 a p ≤ aki N.metric 1 p b
  · have aYT : MapsTo (r9 1) (Icc (min p a) (max p a)) K := by
      rw [min_eq_right hp.1, max_eq_left hp.1]
      exact hbase.mono (Icc_subset_Icc le_rfl hp.2) (Subset.rfl)
    obtain ⟨tau, htc, ht0, ht1, h9e, eNz⟩ :=
      oEG N hA ha aUs ha0 dai aYT
    refine ⟨tau, htc, ht0, ht1, h9e, eNz.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [min_eq_right hp.1, max_eq_left hp.1]
    linarith [le_max_left A B]
  · have aYT : MapsTo (r9 1) (Icc (min p b) (max p b)) K := by
      rw [min_eq_left hp.2, max_eq_right hp.2]
      exact hbase.mono (Icc_subset_Icc hp.1 le_rfl) (Subset.rfl)
    obtain ⟨tau, htc, ht0, ht1, h9e, eNz⟩ :=
      oEG N hB hb aXb hb0 dmO aYT
    refine ⟨tau, htc, ht0, ht1.trans nZ.symm, h9e,
      eNz.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [min_eq_left hp.2, max_eq_right hp.2]
    linarith [le_max_right A B]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT
def feQ (N : ajz) (alpha : ℝ) : ℝ :=
  ∫ x in Ioc (0 : ℝ) acA ∩
    {x | alpha < aD1 N.metric N.connection 1 x},
    aot N.metric 1 x
theorem fKZ
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0) :
    Qd (fun x => aD1 N.metric N.connection radius x) := by
  have h := (dQa N aao).div
    (bWE N aao).continuous
    (fun x => (b5B N aao x).ne')
  convert h using 1
  funext x
  exact (mul_div_cancel_right₀ _ (b5B N aao x).ne').symm
theorem uCx (N : ajz) (alpha : ℝ) :
    0 ≤ feQ N alpha := by
  exact integral_nonneg (fun _ => Real.sqrt_nonneg _)
theorem uCy
    (N : ajz) (alpha : ℝ) :
    alpha * feQ N alpha ≤
      aMs N.metric N.connection 1 0 acA := by
  let speed := aot N.metric 1
  let density := fun x => aD1 N.metric N.connection 1 x * speed x
  let Y := Ioc (0 : ℝ) acA ∩
    {x | alpha < aD1 N.metric N.connection 1 x}
  have oM := (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
  have hdensity := dQa N (by norm_num : (1 : ℝ) ≠ 0)
  have h8T : IntegrableOn speed (Ioc (0 : ℝ) acA) :=
    oM.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h8V : IntegrableOn density (Ioc (0 : ℝ) acA) :=
    hdensity.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hY : MeasurableSet Y := measurableSet_Ioc.inter
    (isOpen_lt continuous_const
      (fKZ N (by norm_num : (1 : ℝ) ≠ 0))).measurableSet
  have hpoint : (∫ x in Y, alpha * speed x) ≤ ∫ x in Y, density x := by
    apply setIntegral_mono_on
      ((h8T.mono_set inter_subset_left).const_mul alpha)
      (h8V.mono_set inter_subset_left) hY
    intro x hx
    exact mul_le_mul_of_nonneg_right hx.2.le (Real.sqrt_nonneg _)
  have ajC : (∫ x in Y, density x) ≤
      ∫ x in Ioc (0 : ℝ) acA, density x := by
    apply setIntegral_mono_set h8V
    · exact Filter.Eventually.of_forall (fun x => mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
    · exact Filter.Eventually.of_forall (fun _ hx => hx.1)
  rw [integral_const_mul] at hpoint
  change alpha * feQ N alpha ≤ _ at hpoint
  apply hpoint.trans
  rw [aMs,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ acA from Real.two_pi_pos.le)]
  exact ajC
theorem oDo
    (N : ajz) {delta r alpha : ℝ} (hdelta : 0 < delta) (hr : 0 < r)
    (fO : r < aki N.metric 1 0 acA)
    (aqn : N.bdL delta r) (aal : 100 * delta / r ≤ alpha) :
    feQ N alpha <
      aki N.metric 1 0 acA / 50 := by
  have h8W := oDp N hdelta hr fO aqn
  have jg := mul_le_mul_of_nonneg_right aal
    (uCx N alpha)
  have clG := (jg.trans (uCy N alpha)).trans_lt
    h8W
  have xg : 0 < 100 * delta / r := by positivity
  have heq : (2 * delta / r) * aki N.metric 1 0 acA =
      (100 * delta / r) * (aki N.metric 1 0 acA / 50) := by ring
  rw [heq] at clG
  exact (mul_lt_mul_iff_right₀ xg).mp clG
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
theorem oGO
    {kappa : ℝ} (aaS : kappa ≠ 0)
    {x : d6} (hx : x ≠ 0) :
    Qp ℝ ∞
      (fun y : d6 =>
        (Real.sin (kappa * ‖y‖) / (kappa * ‖y‖)) • y) x := by
  have hn : Qp ℝ ∞ (norm : d6 → ℝ) x :=
    contDiffAt_norm ℝ hx
  exact (((contDiffAt_const.mul hn).sin).div
    (contDiffAt_const.mul hn) (mul_ne_zero aaS (norm_ne_zero_iff.mpr hx))).smul
      contDiffAt_id
theorem uLj
    (N : ajz) (e : d6 → d6)
    {x : d6} (hx : 0 < ‖x‖) {kappa R : ℝ}
    (aaS : 0 < kappa) (hxR : ‖x‖ ≤ R)
    (crt : kappa * R ≤ Real.pi / 2)
    (afr : ∀ v : d6,
      N.metric.c7 e x x v = inner ℝ x v) :
    N.metric.cV (e x)
        (fderiv ℝ e x
          ((Real.sin (kappa * ‖x‖) / (kappa * ‖x‖)) • x)) ≤
      Real.sin (kappa * R) / kappa := by
  have hangle : kappa * ‖x‖ ≤ kappa * R :=
    mul_le_mul_of_nonneg_left hxR aaS.le
  have hpi : kappa * ‖x‖ < Real.pi := by
    linarith [hangle.trans crt, Real.pi_pos]
  rw [uOF N e hx aaS hpi afr]
  apply div_le_div_of_nonneg_right _ aaS.le
  apply Real.sin_le_sin_of_le_of_le_pi_div_two _ crt hangle
  linarith [mul_pos aaS hx, Real.pi_pos]
theorem uLf
    (N : ajz) (K : ℝ) (hK : N.aW9 K)
    {e : d6 → d6} {U : Set d6}
    (hU : IsOpen U) (h0 : (0 : d6) ∈ U)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e U)
    (ow : ∀ v ∈ U,
      N.metric.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ v w : d6,
      N.metric.inner (e 0) (mfderiv (𝓡 2) (𝓡 2) e 0 v)
        (mfderiv (𝓡 2) (𝓡 2) e 0 w) = inner ℝ v w)
    (afr : ∀ v ∈ U, ∀ w : d6,
      N.metric.c7 e v v w = inner ℝ v w)
    {x : d6} (hx : x ≠ 0)
    (hpi : Real.sqrt (max K 1) * ‖x‖ < Real.pi)
    (hsub : ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ U)
    (hmap : ∀ s ∈ Ioo (0 : ℝ) 1, e (s • x) ∈ ap4) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 2) e x) ∧
      ∀ w : d6,
        let kappa := Real.sqrt (max K 1)
        let B := N.metric.c7 e
        let Y : d6 → d6 :=
          fun y => (Real.sin (kappa * ‖y‖) / (kappa * ‖y‖)) • y
        Real.cos (kappa * ‖x‖) * B x w w ≤
          B x (fderiv ℝ Y x w + ajp B x w (Y x)) w := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let theta : d6 := ‖x‖⁻¹ • x
  have lX : ‖theta‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
      inv_mul_cancel₀ hxpos.ne']
  obtain ⟨basis, hbasis⟩ :=
    RiemannianMetric.jnQ (m := 1) theta lX
  have ads (s : ℝ) : s • basis 0 = (s / ‖x‖) • x := by
    rw [hbasis]
    simp only [theta, smul_smul, div_eq_mul_inv]
  have j6 : ‖x‖ • basis 0 = x := by
    rw [ads, div_self hxpos.ne', one_smul]
  have hsub' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) ‖x‖) : s • basis 0 ∈ U := by
    rw [ads]
    apply hsub (s / ‖x‖)
    exact ⟨div_nonneg hs.1 hxpos.le, (div_le_one hxpos).mpr hs.2⟩
  have hmap' (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) ‖x‖) :
      e (s • basis 0) ∈ ap4 := by
    rw [ads]
    apply hmap (s / ‖x‖)
    exact ⟨div_pos hs.1 hxpos, (div_lt_one hxpos).mpr hs.2⟩
  have aaS : 0 < Real.sqrt (max K 1) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (le_max_right K 1))
  have b0O : K ≤ Real.sqrt (max K 1) ^ 2 := by
    rw [Real.sq_sqrt (zero_le_one.trans (le_max_right K 1))]
    exact le_max_left K 1
  have hinj := jxw
    N K (Real.sqrt (max K 1)) hK aaS b0O hU h0 he ow d7
    (basis 0) (basis.norm_eq_one 0) hxpos hpi hsub' hmap'
    ‖x‖ ⟨hxpos.le, le_rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← j6]
    exact hinj
  · intro w
    have hfocus := uIB
      N K hK hU h0 he ow d7 afr basis hxpos hpi hsub' hmap'
      (r := ‖x‖) ⟨hxpos, le_rfl⟩ w
    simpa only [j6] using hfocus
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
private theorem uMM
    (G : RiemannianMetric 2 d6) {eta : ℝ → d6}
    (d7 : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      G.edist (eta s) (eta t) = ENNReal.ofReal |s - t| * G.edist (eta 0) (eta 1))
    {K : Set d6} (abP : MapsTo eta (Icc 0 1) K)
    {p q : d6} (hp : p ∈ eta '' Icc 0 1) (hq : q ∈ eta '' Icc 0 1) :
    ∃ g : ℝ → d6, Qb g (Icc 0 1) ∧
      g 0 = p ∧ g 1 = q ∧ MapsTo g (Icc 0 1) K ∧
      a7Q G g 0 1 ≤ G.edist p q := by
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨t, ht, rfl⟩ := hq
  let f := fun x : ℝ => s + (t - s) * x
  have hf : MapsTo f (Icc 0 1) (Icc 0 1) := by
    intro x hx
    convert (convex_Icc (0 : ℝ) 1).lineMap_mem hs ht hx using 1
    simp only [f, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    ring
  let g := fun x : ℝ => eta (f x)
  have hd (x : ℝ) (hx : x ∈ Icc 0 1) (y : ℝ) (hy : y ∈ Icc 0 1) :
      G.edist (g x) (g y) = ENNReal.ofReal |x - y| * G.edist (eta s) (eta t) := by
    dsimp only [g]
    rw [d7 _ (hf hx) _ (hf hy), d7 s hs t ht,
      show f x - f y = (t - s) * (x - y) by dsimp only [f]; ring,
      abs_mul, ENNReal.ofReal_mul (abs_nonneg _), abs_sub_comm t s]
    ac_rfl
  refine ⟨g, G.hG6 (G.edist_ne_top _ _) hd,
    ?_, ?_, fun x hx => abP (hf hx), ?_⟩
  · simp only [g, f, mul_zero, add_zero]
  · simp only [g, f, mul_one, add_sub_cancel]
  have hv := gvD G
    (C := (G.edist (eta s) (eta t)).toReal) ENNReal.toReal_nonneg (by
      intro x hx y hy
      rw [hd x hx y hy, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (G.edist_ne_top _ _), mul_comm])
  simpa only [ENNReal.ofReal_toReal (G.edist_ne_top _ _)] using hv
theorem uMN
    (G : RiemannianMetric 2 d6) {alpha : ℝ → d6}
    {a b p : ℝ} (hc : Qb alpha (Icc a b))
    (hinj : InjOn alpha (Icc a b)) (ow : G.og alpha (Ioo a b))
    (hp : p ∈ Ioo a b) {K C : Set d6}
    (cW : frontier K ⊆ alpha '' Icc a b ∪ C)
    (kH : MapsTo alpha (Icc a b) K) (hC : Qr C) (hpC : alpha p ∉ C) :
    ∃ O : Set d6, IsOpen O ∧ alpha p ∈ O ∧
      ∀ x ∈ frontier K ∩ O, ∀ y ∈ frontier K ∩ O,
        ∃ g : ℝ → d6, Qb g (Icc 0 1) ∧
          g 0 = x ∧ g 1 = y ∧ MapsTo g (Icc 0 1) K ∧
          a7Q G g 0 1 ≤ G.edist x y := by
  obtain ⟨delta, hdelta, aMf, _, d7⟩ :=
    ow.iaW isOpen_Ioo hp
  let eta := fun u : ℝ => alpha (2 * delta * u + (p - delta))
  let tail := alpha '' (Icc a b \ Ioo (p - delta) (p + delta))
  have htail : IsClosed tail :=
    ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have lgo : alpha p ∉ tail := by
    rintro ⟨s, hs, hsp⟩
    have hsp' : s = p := hinj hs.1 (Ioo_subset_Icc_self hp) hsp
    subst s
    exact hs.2 ⟨by linarith, by linarith⟩
  let O := (tail ∪ C)ᶜ
  have hO : IsOpen O := (htail.union hC.isClosed).isOpen_compl
  have hpO : alpha p ∈ O := by exact fun h => h.elim lgo hpC
  have u7 : MapsTo (fun u : ℝ => 2 * delta * u + (p - delta)) (Icc 0 1)
      (Icc a b) := by
    intro u hu
    apply Ioo_subset_Icc_self
    apply aMf
    constructor <;> nlinarith [hu.1, hu.2]
  have fft (x : d6) (hx : x ∈ frontier K ∩ O) :
      x ∈ eta '' Icc 0 1 := by
    rcases cW hx.1 with ⟨s, hs, rfl⟩ | hxC
    · have cHl : s ∈ Ioo (p - delta) (p + delta) := by
        by_contra cHl
        exact hx.2 (Or.inl ⟨s, ⟨hs, cHl⟩, rfl⟩)
      let u := (s - (p - delta)) / (2 * delta)
      have hu : u ∈ Icc 0 1 := by
        constructor
        · exact div_nonneg (by linarith [cHl.1]) (by positivity)
        · apply (div_le_iff₀ (by positivity : 0 < 2 * delta)).mpr
          linarith [cHl.2]
      refine ⟨u, hu, ?_⟩
      dsimp only [eta, u]
      congr 1
      field_simp [ne_of_gt hdelta]
      ring
    · exact False.elim (hx.2 (Or.inr hxC))
  refine ⟨O, hO, hpO, ?_⟩
  intro x hx y hy
  exact uMM G d7 (fun u hu => kH (u7 hu))
    (fft x hx) (fft y hy)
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
theorem lcx
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qr K) {γ : ℝ → d6} {L : ℝ}
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (γ s) (γ t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      ∀ τ : ℝ → d6, Qb τ (Icc 0 1) →
        τ 0 = γ a → τ 1 = γ b → MapsTo τ (Icc 0 1) K →
        ENNReal.ofReal (b - a) ≤ a7Q G τ 0 1) :
    G.og γ {u | u ∈ Ioo 0 L ∧ γ u ∈ interior K} ∧
      ∀ u ∈ Ioo 0 L, γ u ∈ interior K → Qq 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ u := by
  have hpoint (u : ℝ) (hu : u ∈ Ioo 0 L) (hKu : γ u ∈ interior K) :
      G.og γ {u} ∧ Qq 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ u := by
    obtain ⟨epsilon, hepsilon, _, d7⟩ :=
      oE7 G hK hlip hmin hu hKu
    obtain ⟨ow, hsmooth⟩ := G.erI
      (γ := γ) (a := u - epsilon) (b := u + epsilon) (c := 1) zero_le_one (by
        intro s hs t ht
        simpa only [one_mul] using
          d7 s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht))
    have hu' : u ∈ Ioo (u - epsilon) (u + epsilon) := by constructor <;> linarith
    refine ⟨fun t ht => ?_, hsmooth.contMDiffAt (isOpen_Ioo.mem_nhds hu')⟩
    have ht' : t = u := ht
    subst t
    exact ow u hu'
  exact ⟨fun u hu => (hpoint u hu.1 hu.2).1 u rfl,
    fun u hu hKu => (hpoint u hu hKu).2⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ENNReal NNReal Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uDE
    (G : RiemannianMetric 2 d6) {K : Set d6}
    {gamma : ℝ → d6} {L : ℝ}
    (hc : Qb gamma (Icc 0 L)) (abP : MapsTo gamma (Icc 0 L) K)
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      ∀ tau : ℝ → d6, Qb tau (Icc 0 1) →
        tau 0 = gamma a → tau 1 = gamma b → MapsTo tau (Icc 0 1) K →
        ENNReal.ofReal (b - a) ≤ a7Q G tau 0 1)
    (H : Qz d6 d6)
    (h0 : (0 : d6) ∈ H.source)
    (hH : Qo (𝓡 2) (𝓡 2) ∞ H H.source)
    (hHi : Qo (𝓡 2) (𝓡 2) ∞ H.symm H.target)
    (C : ConvexCone ℝ d6) (hC : IsClosed (C : Set d6))
    (hzero : (0 : d6) ∈ C) (h8I : C.Salient)
    (wD : ∀ᶠ z in 𝓝 (0 : d6), H z ∈ K ↔ z ∈ C)
    {u : ℝ} (hu : u ∈ Ioo 0 L) : gamma u ≠ H 0 := by
  intro hpoint
  have hD : H.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hH.mdifferentiableOn (by simp), hHi.mdifferentiableOn (by simp)⟩
  obtain ⟨A, hA, _⟩ := G.dlk (hD.mfderiv h0).injective
  let Q := C.map A.toLinearEquiv.toLinearMap
  have hQ : IsClosed (Q : Set d6) :=
    A.toHomeomorph.isClosedMap _ hC
  have hQzero : (0 : d6) ∈ Q := ⟨0, hzero, map_zero A⟩
  have uPK : Q.Salient := by
    rintro v ⟨x, hx, rfl⟩ hne ⟨y, hy, hyx⟩
    have hy' : y = -x := A.injective (by rw [map_neg]; exact hyx)
    apply h8I x hx
    · intro hx0
      exact hne (by rw [hx0, map_zero])
    · exact hy' ▸ hy
  obtain ⟨d, hd, hd2, ahd⟩ :=
    uzQ Q hQ hQzero uPK
  have lbq : ∀ᶠ theta : ℝ in 𝓝[>] 1, theta ^ 2 * d < 2 := by
    have hf : ContinuousAt (fun theta : ℝ => theta ^ 2 * d) 1 := by fun_prop
    exact (hf.eventually (gt_mem_nhds (by simpa using hd2))).filter_mono nhdsWithin_le_nhds
  obtain ⟨theta, er0, lX⟩ := (lbq.and self_mem_nhdsWithin).exists
  have fLx : 0 < theta := zero_lt_one.trans lX
  obtain ⟨epsilon, hepsilon, z4⟩ :=
    oFt G hc abP hlip hmin
      H h0 hH hHi C.convex wD A hA hu hpoint lX
  let r := epsilon / 2
  have hr : 0 < r := half_pos hepsilon
  obtain ⟨hxC, hyC, kYl, uPL, jG⟩ := z4 r hr (half_lt_self hepsilon)
  let x := H.symm (gamma (u - r))
  let y := H.symm (gamma (u + r))
  have hxy : ‖A (y - x)‖ ≤ (theta * r) * d := by
    rw [map_sub]
    exact ahd (theta * r) (mul_pos fLx hr) (A x) ⟨x, hxC, rfl⟩
      (A y) ⟨y, hyC, rfl⟩ kYl uPL
  have hstrict : theta * ‖A (y - x)‖ < 2 * r := calc
    theta * ‖A (y - x)‖ ≤ theta * ((theta * r) * d) :=
      mul_le_mul_of_nonneg_left hxy fLx.le
    _ = r * (theta ^ 2 * d) := by ring
    _ < r * 2 := mul_lt_mul_of_pos_left er0 hr
    _ = 2 * r := mul_comm _ _
  exact (not_lt_of_ge jG) hstrict
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ENNReal NNReal Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uNc
    (G : RiemannianMetric 2 d6) {K : Set d6}
    {gamma : ℝ → d6} {L : ℝ}
    (hc : Qb gamma (Icc 0 L)) (abP : MapsTo gamma (Icc 0 L) K)
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      ∀ tau : ℝ → d6, Qb tau (Icc 0 1) →
        tau 0 = gamma a → tau 1 = gamma b → MapsTo tau (Icc 0 1) K →
        ENNReal.ofReal (b - a) ≤ a7Q G tau 0 1)
    (H : Qz d6 d6)
    (h0 : (0 : d6) ∈ H.source)
    (hH : Qo (𝓡 2) (𝓡 2) ∞ H H.source)
    (hHi : Qo (𝓡 2) (𝓡 2) ∞ H.symm H.target)
    (C : ConvexCone ℝ d6) (hC : IsClosed (C : Set d6))
    (hzero : (0 : d6) ∈ C)
    (wD : ∀ᶠ z in 𝓝 (0 : d6), H z ∈ K ↔ z ∈ C)
    {u : ℝ} (hu : u ∈ Ioo 0 L) (hpoint : gamma u = H 0)
    {v : d6}
    (hderiv : HasDerivWithinAt (fun r : ℝ => H.symm (gamma (u + r))) v (Ioi 0) 0) :
    v ∈ C ∧ -v ∈ C := by
  have hD : H.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hH.mdifferentiableOn (by simp), hHi.mdifferentiableOn (by simp)⟩
  obtain ⟨A, hA, _⟩ := G.dlk (hD.mfderiv h0).injective
  let Q := C.map A.toLinearEquiv.toLinearMap
  have hQ : IsClosed (Q : Set d6) :=
    A.toHomeomorph.isClosedMap _ hC
  have hQzero : (0 : d6) ∈ Q := ⟨0, hzero, map_zero A⟩
  have abE : Tendsto (fun r : ℝ => r⁻¹ • H.symm (gamma (u + r)))
      (𝓝[>] 0) (𝓝 v) := by
    apply ((hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.mpr le_rfl)).mp hderiv).congr'
    filter_upwards [] with r
    simp only [slope_def_module, sub_zero, add_zero, hpoint, H.left_inv h0]
  have jyu : Tendsto (fun r : ℝ => r⁻¹ • A (H.symm (gamma (u + r))))
      (𝓝[>] 0) (𝓝 (A v)) := by
    apply ((A.continuous.tendsto v).comp abE).congr'
    filter_upwards [] with r
    exact map_smul A r⁻¹ (H.symm (gamma (u + r)))
  obtain ⟨hvQ, uPJ⟩ := uz2
    Q hQ hQzero (x := fun r => A (H.symm (gamma (u - r)))) jyu (by
      intro theta lX
      obtain ⟨epsilon, hepsilon, hbound⟩ :=
        oFt G hc abP hlip hmin
          H h0 hH hHi C.convex wD A hA hu hpoint lX
      refine ⟨epsilon, hepsilon, ?_⟩
      intro r hr he
      obtain ⟨hx, hy, hxn, hyn, jG⟩ := hbound r hr he
      exact ⟨⟨_, hx, rfl⟩, ⟨_, hy, rfl⟩, hxn, hyn, by simpa only [map_sub] using jG⟩)
  constructor
  · obtain ⟨z, hz, hzv⟩ := hvQ
    exact A.injective hzv ▸ hz
  · obtain ⟨z, hz, hzv⟩ := uPJ
    have hzeq : z = -v := A.injective (by rw [map_neg]; exact hzv)
    exact hzeq ▸ hz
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
theorem lc9
    (L : d6 ≃L[ℝ] (ℝ × ℝ)) {h : ℝ → ℝ} {X : Set ℝ}
    (hX : IsOpen X) (hh : Qn ℝ ∞ h X) :
    ∃ H : Qz (ℝ × ℝ) d6,
      H.source = X ×ˢ univ ∧ H.target = {z | (L z).1 ∈ X} ∧
      (∀ q : ℝ × ℝ, H q = L.symm (q.1, h q.1 + q.2)) ∧
      Qn ℝ ∞ H H.source ∧ Qn ℝ ∞ H.symm H.target := by
  have hh1 : Qn ℝ ∞ (fun x => h x + 1) X := hh.add contDiffOn_const
  have o8 : ∀ x ∈ X, h x < h x + 1 := by intro x _; linarith
  let G := dm8 hX hh hh1 o8
  let H := G.trans L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hsource : H.source = X ×ˢ univ := by
    ext q
    simp [H, G, dm8]
  have htarget : H.target = {z | (L z).1 ∈ X} := by
    ext z
    simp [H, G, dm8]
  have oA (q : ℝ × ℝ) : H q = L.symm (q.1, h q.1 + q.2) := by
    change L.symm (a5k h (fun x => h x + 1) q) = _
    congr 1
    ext <;> simp [a5k]
  refine ⟨H, hsource, htarget, oA, ?_, ?_⟩
  · change ContDiffOn ℝ ∞ (L.symm ∘ a5k h (fun x => h x + 1)) H.source
    rw [hsource]
    exact L.symm.contDiff.comp_contDiffOn (jyj hh hh1)
  · change ContDiffOn ℝ ∞ (erY h (fun x => h x + 1) ∘ L) H.target
    apply (jyk hh hh1 o8).comp L.contDiff.contDiffOn
    intro z hz
    rw [htarget] at hz
    exact ⟨hz, mem_univ _⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem uM0
    {gamma eta : ℝ → d6} (hg : Qf ℝ ∞ gamma) {T p t : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hp : p ∈ Ioo (0 : ℝ) T) (l7 : deriv gamma p ≠ 0)
    (jh : Qp ℝ ∞ eta t) (hpoint : eta t = gamma p)
    (himage : ∀ᶠ s in 𝓝 t, eta s ∈ gamma '' Icc 0 T)
    (h9Z : deriv eta t ≠ 0) :
    ∃ phi : ℝ → ℝ, Qp ℝ ∞ phi t ∧ phi t = p ∧
      deriv phi t ≠ 0 ∧ eta =ᶠ[𝓝 t] gamma ∘ phi := by
  obtain ⟨l, r, G, L, h, hlp, hpr, hsource, hG, hL, hmono,
    _, hGi, _, hh, r7, _, _, _⟩ :=
    feU hg (le_refl p)
      (v := deriv gamma p) (by
        intro x hx
        have hx' : x = p := le_antisymm hx.2 hx.1
        subst x
        exact real_inner_self_pos.mpr l7)
  have feV : StrictMonoOn G G.source := by
    intro x hx y hy hxy
    simpa only [hG] using hmono hx hy hxy
  obtain ⟨W, hW, afn, dmR⟩ := ldb hg.continuous
    j6 hinj L G h (le_refl p) hp.1 hp.2 hlp hpr hsource feV r7
  have hpW : eta t ∈ W := by
    rw [hpoint]
    exact afn ⟨p, ⟨le_rfl, le_rfl⟩, rfl⟩
  let phi : ℝ → ℝ := fun s => G.symm (L (eta s)).1
  have jw : Qp ℝ ∞ phi t :=
    (hGi.contDiffAt (G.open_target.mem_nhds (dmR _ hpW).1)).comp t
      ((L.contDiff.contDiffAt.comp t jh).fst)
  have hpG : p ∈ G.source := by rw [hsource]; exact ⟨hlp, hpr⟩
  have d7c : phi t = p := by
    dsimp only [phi]
    rw [hpoint, r7 p hpG]
    exact G.left_inv hpG
  have heq : eta =ᶠ[𝓝 t] gamma ∘ phi := by
    filter_upwards [jh.continuousAt.preimage_mem_nhds (hW.mem_nhds hpW), himage] with s hs hsi
    have htarget := (dmR _ hs).1
    have uO3 := (dmR _ hs).2.mp hsi
    apply L.injective
    change L (eta s) = L (gamma (G.symm (L (eta s)).1))
    rw [r7 _ (G.map_target htarget), G.right_inv htarget]
    exact Prod.ext rfl uO3
  refine ⟨phi, jw, d7c, ?_, heq⟩
  intro hzero
  have hd := ((hg.differentiable (by simp) (phi t)).hasDerivAt.scomp t
    (jw.differentiableAt (by simp)).hasDerivAt).deriv
  rw [hzero, zero_smul] at hd
  exact h9Z (heq.deriv_eq.trans hd)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Metric
open scoped Topology
namespace PoincareMT
theorem fKX
    {U₁ V₁ U₂ V₂ : Set d6}
    (hU₁ : IsOpen U₁) (hV₁ : IsOpen V₁) (hU₂ : IsOpen U₂) (hV₂ : IsOpen V₂)
    (eNu : IsPreconnected V₁) (eNv : Bornology.IsBounded U₂)
    (d6P : ¬ Bornology.IsBounded V₁)
    (hd₁ : Disjoint U₁ V₁) (hd₂ : Disjoint U₂ V₂)
    (hc₁ : U₁ ∪ V₁ = (frontier U₁)ᶜ)
    (hc₂ : U₂ ∪ V₂ = (frontier U₂)ᶜ)
    (hf₁ : frontier U₁ = frontier V₁)
    (hsub : frontier U₂ ⊆ closure U₁) : U₂ ⊆ U₁ := by
  have uF5 : Disjoint (closure U₁) V₁ := hd₁.closure_left hV₁
  have bV6 : V₁ ⊆ U₂ ∪ V₂ := by
    rw [hc₂]
    exact fun x hx hf => disjoint_left.mp uF5 (hsub hf) hx
  have hVV : V₁ ⊆ V₂ := by
    rcases eNu.subset_or_subset hU₂ hV₂ hd₂ bV6 with h | h
    · exact False.elim (d6P (eNv.subset h))
    · exact h
  have h9D : U₂ ⊆ closure U₁ := by
    intro x hx
    by_contra hn
    have hxf : x ∉ frontier U₁ := fun hf => hn (frontier_subset_closure hf)
    have bci : x ∈ U₁ ∪ V₁ := by rwa [hc₁]
    rcases bci with hx₁ | hx₁
    · exact hn (subset_closure hx₁)
    · exact disjoint_left.mp hd₂ hx (hVV hx₁)
  calc
    U₂ = interior U₂ := hU₂.interior_eq.symm
    _ ⊆ interior (closure U₁) := interior_mono h9D
    _ = U₁ := (caC hU₁ hV₁ hd₁ hf₁).1
theorem oDz
    {U₁ V₁ U₂ V₂ : Set d6}
    (hU₁ : IsOpen U₁) (hV₁ : IsOpen V₁) (hU₂ : IsOpen U₂) (hV₂ : IsOpen V₂)
    (eNu : IsPreconnected V₁) (eNv : Bornology.IsBounded U₂)
    (d6P : ¬ Bornology.IsBounded V₁)
    (hd₁ : Disjoint U₁ V₁) (hd₂ : Disjoint U₂ V₂)
    (hc₁ : U₁ ∪ V₁ = (frontier U₁)ᶜ)
    (hc₂ : U₂ ∪ V₂ = (frontier U₂)ᶜ)
    (hf₁ : frontier U₁ = frontier V₁)
    (c7t : Qr (closure U₁)) (d3e : Qr (closure U₂))
    (a5v : frontier U₁ ⊆ ap4)
    (gvk : frontier U₂ ⊆ ap4)
    (aLO : frontier U₂ ⊆ frontier U₁ ∪ closedBall (0 : d6) 1)
    {p : d6} (hp : ‖p‖ = 1)
    (hp₁ : p ∈ frontier U₁) (hp₂ : p ∉ frontier U₂) :
    closure U₁ ⊆ ap4 ∨ closure U₂ ⊆ ap4 := by
  rcases uF6 hU₁ hV₁ hd₁ hc₁ rfl c7t
      a5v with h | hball
  · exact Or.inl h
  right
  have uF7 : closedBall (0 : d6) 1 ⊆ closure U₁ := by
    rw [← closure_ball (0 : d6) (by norm_num : (1 : ℝ) ≠ 0)]
    exact closure_mono hball
  have cQO : frontier U₂ ⊆ closure U₁ :=
    aLO.trans (union_subset frontier_subset_closure uF7)
  have hUU := fKX hU₁ hV₁ hU₂ hV₂
    eNu eNv d6P hd₁ hd₂ hc₁ hc₂ hf₁ cQO
  have aSL : p ∉ U₁ := by simpa only [hU₁.interior_eq] using hp₁.2
  have h89 : p ∈ V₂ := by
    have hpc : p ∈ U₂ ∪ V₂ := by rwa [hc₂]
    exact hpc.resolve_left (fun h => aSL (hUU h))
  have a5s : p ∈ closure (ball (0 : d6) 1) := by
    rw [closure_ball (0 : d6) (by norm_num : (1 : ℝ) ≠ 0)]
    simp only [mem_closedBall, dist_zero_right, hp, le_refl]
  obtain ⟨x, hxV₂, apn⟩ := mem_closure_iff.mp a5s V₂ hV₂ h89
  have kGS : ball (0 : d6) 1 ⊆ U₂ ∪ V₂ := by
    rw [hc₂]
    intro z hz hf
    have hz' : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
    exact not_lt_of_ge (gvk hf).1 hz'
  have uF8 : ball (0 : d6) 1 ⊆ V₂ := by
    rcases (convex_ball (0 : d6) (1 : ℝ)).isPreconnected.subset_or_subset
        hU₂ hV₂ hd₂ kGS with h | h
    · exact False.elim (disjoint_left.mp hd₂ (h apn) hxV₂)
    · exact h
  apply oES d3e ?_ gvk
  exact fun hzero => disjoint_left.mp (hd₂.closure_left hV₂) hzero
    (uF8 (mem_ball_self zero_lt_one))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Topology ContDiff Matrix
namespace PoincareMT
theorem oHV
    {e : d6 → d6} (he : Qf ℝ ∞ e)
    (hbase : ∀ p, e !₂[p, 0] = r9 1 p)
    {a : ℝ} (as2 : 0 < inner ℝ (r9 1 a)
      (deriv (fun t => e !₂[a, t]) 0))
    {O : Set d6} (hO : IsOpen O) (haO : !₂[a, 0] ∈ O) :
    ∃ epsilon > (0 : ℝ), ∃ W : Set ℝ, IsOpen W ∧ a ∈ W ∧
      ∀ p ∈ W, ∀ t ∈ Icc (-epsilon) epsilon,
        !₂[p, t] ∈ O ∧ ‖e !₂[p, t]‖ < 2 ∧
        (t < 0 → ‖e !₂[p, t]‖ < 1) ∧ (0 < t → 1 < ‖e !₂[p, t]‖) := by
  let u : ℝ × ℝ → d6 := fun z => e !₂[z.1, z.2]
  have hpair : Qf ℝ ∞ (fun z : ℝ × ℝ => (!₂[z.1, z.2] : d6)) := by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  have hu : Qf ℝ ∞ u := he.comp hpair
  let f : ℝ × ℝ → ℝ := fun z => ‖u z‖ ^ 2
  have hf : Qf ℝ ∞ f := (contDiff_norm_sq ℝ).comp hu
  let D : ℝ × ℝ → ℝ := fun z => fderiv ℝ f z (0, 1)
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd (p t : ℝ) : Qh (fun s => f (p, s)) (D (p, t)) t :=
    (hf.differentiable (by simp) (p, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
  have hnormal : ContDiff ℝ ∞ (fun t => u (a, t)) := hu.comp (by fun_prop)
  have hD0 : 0 < D (a, 0) := by
    have heq := (hd a 0).unique ((hnormal.differentiable (by simp) 0).hasDerivAt.norm_sq)
    rw [heq]
    change 0 < 2 * inner ℝ (e !₂[a, 0]) (deriv (fun t => e !₂[a, t]) 0)
    rw [hbase]
    exact mul_pos (by norm_num) as2
  let V : Set (ℝ × ℝ) :=
    {z | !₂[z.1, z.2] ∈ O} ∩ {z | 0 < D z} ∩ {z | ‖u z‖ < 2}
  have hV : IsOpen V :=
    ((hO.preimage hpair.continuous).inter (isOpen_lt continuous_const hD)).inter
      (isOpen_lt hu.continuous.norm continuous_const)
  have haV : (a, 0) ∈ V := by
    refine ⟨⟨haO, hD0⟩, ?_⟩
    change ‖e !₂[a, 0]‖ < 2
    rw [hbase]
    have hn := feK 1 a
    rw [real_inner_self_eq_norm_sq] at hn
    nlinarith [norm_nonneg (r9 1 a)]
  obtain ⟨d, akF, hball⟩ := Metric.isOpen_iff.mp hV (a, 0) haV
  have kF : 0 < d / 2 := by positivity
  have bOP (p : ℝ) (hp : p ∈ ball a (d / 2))
      (t : ℝ) (ht : t ∈ Icc (-(d / 2)) (d / 2)) : (p, t) ∈ V := by
    apply hball
    simp only [mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs]
    exact max_lt ((mem_ball.mp hp).trans (by linarith only [akF]))
      ((abs_le.mpr ht).trans_lt (by linarith only [akF]))
  refine ⟨d / 2, kF, ball a (d / 2), isOpen_ball, mem_ball_self kF, ?_⟩
  intro p hp t ht
  have oH2 := bOP p hp t ht
  have hmono : StrictMonoOn (fun s => f (p, s)) (Icc (-(d / 2)) (d / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    intro s hs
    change 0 < deriv (fun t => f (p, t)) s
    rw [(hd p s).deriv]
    exact (bOP p hp s (interior_subset hs)).1.2
  have hz : (0 : ℝ) ∈ Icc (-(d / 2)) (d / 2) := ⟨by linarith, kF.le⟩
  have hzero : f (p, 0) = 1 := by
    change ‖e !₂[p, 0]‖ ^ 2 = 1
    rw [hbase]
    have hn := feK 1 p
    simpa only [real_inner_self_eq_norm_sq, one_pow] using hn
  refine ⟨oH2.1.1, oH2.2, ?_, ?_⟩
  · intro aOw
    have h := hmono ht hz aOw
    change f (p, t) < f (p, 0) at h
    rw [hzero] at h
    change ‖e !₂[p, t]‖ ^ 2 < 1 at h
    nlinarith [norm_nonneg (e !₂[p, t])]
  · intro htpos
    have h := hmono hz ht htpos
    change f (p, 0) < f (p, t) at h
    rw [hzero] at h
    change 1 < ‖e !₂[p, t]‖ ^ 2 at h
    nlinarith [norm_nonneg (e !₂[p, t])]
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
theorem uOo
    (N : ajz) {phase : ℝ → d6 × d6}
    {J : Set ℝ} (hJ : IsOpen J)
    (zW : ∀ t ∈ J, Qh phase
      (aMY N.metric.jd (phase t)) t) :
    N.metric.og (fun t => (phase t).1) J := by
  have hcoeff : N.metric.c7 (extChartAt (𝓡 2) (0 : d6)).symm =
      N.metric.jd := by
    ext p v w
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
    change N.metric.inner p (mfderiv (𝓡 2) (𝓡 2) id p v)
      (mfderiv (𝓡 2) (𝓡 2) id p w) = N.metric.inner p v w
    rw [mfderiv_id]
    rfl
  have h := N.metric.dx6 (0 : d6) hJ
    (q := fun t => (phase t).1) (w := fun t => (phase t).2) (by
      intro t ht
      refine ⟨by simp, ?_, ?_⟩
      · simpa [aMY] using (zW t ht).hasFDerivAt.fst.hasDerivAt
      · rw [hcoeff]
        simpa [aMY] using (zW t ht).hasFDerivAt.snd.hasDerivAt)
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq] using! h
theorem uOp
    (N : ajz) {gamma velocity : ℝ → d6}
    (kN : Qf ℝ ∞ gamma) (aev : Qf ℝ ∞ velocity) (a : ℝ) :
    ∃ (U : Set ℝ) (delta : ℝ)
      (phase : ℝ × ℝ → d6 × d6),
      IsOpen U ∧ a ∈ U ∧ 0 < delta ∧
      ContDiffOn ℝ ∞ phase (U ×ˢ Ioo (-delta) delta) ∧
      (∀ x ∈ U, phase (x, 0) = (gamma x, velocity x)) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo (-delta) delta,
        Qh (fun s => phase (x, s))
          (aMY N.metric.jd (phase (x, t))) t) ∧
      (∀ x ∈ U, N.metric.og (fun t => (phase (x, t)).1)
        (Ioo (-delta) delta)) ∧
      ∀ x ∈ U, ∀ t ∈ Ioo (-delta) delta,
        N.metric.inner (phase (x, t)).1 (phase (x, t)).2 (phase (x, t)).2 =
          N.metric.inner (gamma x) (velocity x) (velocity x) := by
  have hB : Qn ℝ ∞ N.metric.jd univ :=
    (contDiff_iff_contDiffAt.mpr N.metric.afL).contDiffOn
  obtain ⟨V, delta, dQ, hV, ha, _, hdelta, aaV, oC, an1⟩ :=
    he9 isOpen_univ hB
      (fun x _ => N.metric.akx x)
      (fun x _ v w => N.metric.symm x v w) (mem_univ (gamma a)) (velocity a)
  let initial : ℝ → d6 × d6 := fun x => (gamma x, velocity x)
  let U := initial ⁻¹' V
  let phase : ℝ × ℝ → d6 × d6 :=
    fun z => dQ (initial z.1, z.2)
  have z5 : Qf ℝ ∞ initial := kN.prodMk aev
  have hU : IsOpen U := hV.preimage z5.continuous
  have hsmooth : ContDiffOn ℝ ∞ phase (U ×ˢ Ioo (-delta) delta) := by
    exact aaV.comp
      ((z5.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z hz => ⟨hz.1, hz.2⟩)
  have zW (x : ℝ) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Ioo (-delta) delta) :
      Qh (fun s => phase (x, s))
        (aMY N.metric.jd (phase (x, t))) t :=
    (an1 (initial x) hx t ht).2.1
  refine ⟨U, delta, phase, hU, ha, hdelta, hsmooth, ?_, zW, ?_, ?_⟩
  · intro x hx
    exact oC (initial x) hx
  · intro x hx
    exact uOo N isOpen_Ioo (zW x hx)
  · intro x hx t ht
    exact (an1 (initial x) hx t ht).2.2
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology intervalIntegral ENNReal
namespace PoincareMT
theorem oCV
    {f g : ℝ → ℝ} (hf : Qd f) (hfpos : ∀ x, 0 < f x)
    (hg : Qd g) (eNo : ∀ x, 0 ≤ g x)
    {P A τ : ℝ} (hP : 0 < P) (hA : 0 ≤ A) (hτ : 3 < τ)
    (T : Set (ℝ × ℝ))
    (hT : ∀ p ∈ T, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ P)
    (hfocus : ∀ p ∈ T,
      (∫ x in p.1..p.2, f x) ≤ A * ∫ x in p.1..p.2, g x) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc (0 : ℝ) P ∧
      (∀ p ∈ T, Icc p.1 p.2 ⊆ E) ∧
      (∫ x in E, f x) ≤ (τ * A) * ∫ x in (0 : ℝ)..P, g x := by
  let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, f x
  have hFd (t : ℝ) : Qh F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hFc : Qd F := continuous_iff_continuousAt.mpr (fun t => (hFd t).continuousAt)
  have hFm : StrictMono F := strictMono_of_deriv_pos
    (fun t => by rw [(hFd t).deriv]; exact hfpos t)
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hdiff (a b : ℝ) : F b - F a = ∫ x in a..b, f x := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b)
    change F a + (∫ x in a..b, f x) = F b at h
    linarith
  let ν := ((volume.withDensity (fun x => ENNReal.ofReal (g x))).restrict (Icc 0 P)).map F
  have hν (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ P) :
      ν (Icc (F a) (F b)) = ENNReal.ofReal (∫ x in a..b, g x) := by
    have hpre : F ⁻¹' Icc (F a) (F b) = Icc a b := by
      ext x
      simp only [mem_preimage, mem_Icc, hFm.le_iff_le]
    have hsub : Icc a b ⊆ Icc (0 : ℝ) P := Icc_subset_Icc ha hb
    change Measure.map F _ _ = _
    rw [Measure.map_apply hFc.measurable measurableSet_Icc, hpre,
      Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub,
      withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Icc
        (Eventually.of_forall eNo), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  have uNj : ν univ = ENNReal.ofReal (∫ x in (0 : ℝ)..P, g x) := by
    change Measure.map F _ _ = _
    rw [Measure.map_apply hFc.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Icc
        (Eventually.of_forall eNo), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hP.le]
  let Q := (fun p : ℝ × ℝ => (F p.1, F p.2)) '' T
  have hQ (q : ℝ × ℝ) (hq : q ∈ Q) :
      0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ F P := by
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨ha, hab, hb⟩ := hT p hp
    exact ⟨by simpa only [hF0] using hFm.monotone ha, hFm hab, hFm.monotone hb⟩
  have h8K (q : ℝ × ℝ) (hq : q ∈ Q) :
      ENNReal.ofReal (q.2 - q.1) ≤ ENNReal.ofReal A * ν (Icc q.1 q.2) := by
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨ha, hab, hb⟩ := hT p hp
    rw [hν p.1 p.2 ha hab.le hb, ← ENNReal.ofReal_mul hA, hdiff]
    exact ENNReal.ofReal_le_ofReal (hfocus p hp)
  obtain ⟨B, hB, hcover, hbound⟩ :=
    uNk Q ν hτ hQ h8K
  let E := Icc (0 : ℝ) P ∩ F ⁻¹' B
  have hE : MeasurableSet E := measurableSet_Icc.inter (hFc.measurable hB)
  have bai : E ⊆ Icc (0 : ℝ) P := inter_subset_left
  have himage : F '' E ⊆ B := by rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have uj : volume (F '' E) = ∫⁻ x in E, ENNReal.ofReal (f x) := by
    simpa only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ,
      mul_one, abs_of_pos (hfpos _)] using
      lintegral_image_eq_lintegral_abs_deriv_mul hE
        (fun x _ => (hFd x).hasDerivWithinAt) hFm.injective.injOn (fun _ => 1)
  refine ⟨E, hE, bai, ?_, ?_⟩
  · intro p hp x hx
    obtain ⟨ha, _, hb⟩ := hT p hp
    exact ⟨Icc_subset_Icc ha hb hx,
      hcover _ (mem_image_of_mem _ hp) ⟨hFm.monotone hx.1, hFm.monotone hx.2⟩⟩
  · have hle := (measure_mono himage).trans hbound
    rw [uj, uNj, ← ENNReal.ofReal_mul (by positivity : 0 ≤ τ * A),
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_Icc.mono_set bai)
        (Eventually.of_forall (fun x => (hfpos x).le))] at hle
    apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hle
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hP.le (fun x _ => eNo x))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT
open u9
theorem uBo
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p0 : M) :
    ∃ O : Set M, IsOpen O ∧ p0 ∈ O ∧
      ∀ p ∈ O, ∀ q ∈ O, ∀ gamma eta : ℝ → M,
        g.og gamma (Icc (0 : ℝ) 1) →
        g.og eta (Icc (0 : ℝ) 1) →
        gamma 0 = p → eta 0 = p → gamma 1 = q → eta 1 = q →
        g.cV (gamma 0) (jV gamma 0) = (g.edist p q).toReal →
        g.cV (eta 0) (jV eta 0) = (g.edist p q).toReal →
        EqOn gamma eta (Icc (0 : ℝ) 1) := by
  classical
  let : Ja M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qk (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let E := Qa ℝ (Fin n)
  let c := extChartAt (𝓡 n) p0
  let x0 : E := c p0
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := g.c7 c.symm
  have hc0 : p0 ∈ c.source := mem_extChartAt_source p0
  have hx0 : x0 ∈ c.target := c.map_source hc0
  have bHx : IsOpen c.source := isOpen_extChartAt_source p0
  have htopen : IsOpen c.target := isOpen_extChartAt_target p0
  have hB : Qn ℝ ∞ B c.target := g.apf p0
  obtain ⟨e, he0, kWA, _hsource, _htarget, _he, hei, c63,
      Gamma, ahj, hspec⟩ :=
    od8 htopen hB
      (fun y hy => g.aDh p0 hy)
      (fun y _ v w => g.symm _ _ _) hx0
  obtain ⟨eta, jh, kWB⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he0)
  have agg {y v : E} (hy : y ∈ ball x0 eta) (hv : v ∈ ball 0 eta) :
      (y, v) ∈ e.source := by
    apply kWB
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hy hv
  let curve : (E × E) → ℝ → M := fun z t => c.symm (Gamma (z, t)).1
  have aak (z : E × E) (hz : z ∈ e.source) :
      g.og (curve z) (Ioo (-2 : ℝ) 2) := by
    apply g.dx6 p0 isOpen_Ioo
      (q := fun t => (Gamma (z, t)).1) (w := fun t => (Gamma (z, t)).2)
    intro t ht
    have hd := (hspec z hz).2.2 t ht
    refine ⟨hd.1, ?_, ?_⟩
    · simpa [aMY] using hd.2.hasFDerivAt.fst.hasDerivAt
    · simpa +instances [B, c, aMY] using!
        hd.2.hasFDerivAt.snd.hasDerivAt
  have cq2 (z : E × E) (hz : z ∈ e.source) :
      curve z 0 = c.symm z.1 := by
    dsimp only [curve]
    rw [(hspec z hz).1]
  have joY (z : E × E) (hz : z ∈ e.source) :
      curve z 1 = c.symm (e z).2 := by
    dsimp only [curve]
    rw [(hspec z hz).2.1]
  have hO8 (z : E × E) (hz : z ∈ e.source) :
      Qh (fun t => c (curve z t)) z.2 0 := by
    have hd : Qh (fun t => (Gamma (z, t)).1) z.2 0 := by
      simpa [(hspec z hz).1, aMY] using
        ((hspec z hz).2.2 0 (by norm_num)).2.hasFDerivAt.fst.hasDerivAt
    have heq : (fun t => c (curve z t)) =ᶠ[𝓝 0] fun t => (Gamma (z, t)).1 := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-2) 2 by norm_num)]
        with t ht
      exact c.right_inv ((hspec z hz).2.2 t ht).1
    exact hd.congr_of_eventuallyEq heq
  have kWC : Qq (𝓡 n) (𝓡 n) ∞ c.symm x0 :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p0).contMDiffAt
      (htopen.mem_nhds hx0)
  have bbZ : Function.Injective (mfderiv (𝓡 n) (𝓡 n) c.symm x0) := by
    simpa only [c, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] using
      (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (x := p0) hx0).injective
  obtain ⟨A, hA, _hdet⟩ := g.dlk bbZ
  have iJ := g.kVr kWC A hA
    (ε := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨V, asj, hVopen, hV0⟩ := _root_.mem_nhds_iff.mp iJ
  let C : ℝ := 2 * (‖A.symm.toContinuousLinearMap‖ + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm (y : E) (hy : y ∈ V) (v : E) :
      ‖v‖ ≤ C * g.cV (c.symm y) (mfderiv (𝓡 n) (𝓡 n) c.symm y v) := by
    have hlo := (asj hy v).1
    have hN : 0 ≤ g.cV (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y v) := Real.sqrt_nonneg _
    have kF : ‖A v‖ ≤ 2 * g.cV (c.symm y)
        (mfderiv (𝓡 n) (𝓡 n) c.symm y v) := by linarith
    calc
      ‖v‖ = ‖A.symm (A v)‖ := by rw [A.symm_apply_apply]
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A v‖ :=
        A.symm.toContinuousLinearMap.le_opNorm (A v)
      _ ≤ ‖A.symm.toContinuousLinearMap‖ *
          (2 * g.cV (c.symm y) (mfderiv (𝓡 n) (𝓡 n) c.symm y v)) :=
        mul_le_mul_of_nonneg_left kF (norm_nonneg _)
      _ ≤ C * g.cV (c.symm y) (mfderiv (𝓡 n) (𝓡 n) c.symm y v) := by
        dsimp only [C]
        nlinarith
  have bsL : Qv (fun p : M => c p) p0 :=
    continuousAt_extChartAt (I := 𝓡 n) p0
  have hcc : Qv (fun pq : M × M => (c pq.1, c pq.2)) (p0, p0) :=
    (bsL.comp continuousAt_fst).prodMk (bsL.comp continuousAt_snd)
  have het : (x0, x0) ∈ e.target := kWA ▸ e.map_source he0
  obtain ⟨U1, U2, hU1, kWD, hU2, kWE, hUV⟩ :=
    mem_nhds_prod_iff'.mp (hcc.preimage_mem_nhds (e.open_target.mem_nhds het))
  have cQ : {p : M | p ∈ c.source ∧ c p ∈ ball x0 eta ∧ c p ∈ V} ∈ 𝓝 p0 :=
    inter_mem (bHx.mem_nhds hc0)
      (bsL.preimage_mem_nhds
        (inter_mem (isOpen_ball.mem_nhds (mem_ball_self jh)) (hVopen.mem_nhds hV0)))
  obtain ⟨W, hWsub, amu, hpW⟩ := _root_.mem_nhds_iff.mp cQ
  let delta : ℝ := min 1 (eta / C) / 4
  have hdelta : 0 < delta := div_pos (lt_min zero_lt_one (div_pos jh hC)) (by norm_num)
  have hd1 : 2 * delta < 1 := by
    have hh := min_le_left (1 : ℝ) (eta / C)
    dsimp only [delta]
    linarith
  have bHO : C * (2 * delta) < eta := by
    have hh := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (eta / C)) hC.le
    have hdiv : C * (eta / C) = eta := by field_simp [hC.ne']
    rw [hdiv] at hh
    dsimp only [delta]
    nlinarith
  let O : Set M := (U1 ∩ U2) ∩ (W ∩ g.ball p0 delta)
  have fHv : IsOpen (g.ball p0 delta) := by
    have heq : g.ball p0 delta = Metric.eball p0 (ENNReal.ofReal delta) := by
      ext p
      change (g.edist p0 p < ENNReal.ofReal delta) ↔
        (g.edist p p0 < ENNReal.ofReal delta)
      rw [show g.edist p0 p = g.edist p p0 from Manifold.riemannianEDist_comm]
    rw [heq]
    exact Metric.isOpen_eball
  have bvf : IsOpen O := (hU1.inter hU2).inter (amu.inter fHv)
  have hpO : p0 ∈ O := by
    refine ⟨⟨kWD, kWE⟩, hpW, ?_⟩
    change g.edist p0 p0 < ENNReal.ofReal delta
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hdelta
  have bE5 {p : M} (hp : p ∈ O) : p ∈ c.source := (hWsub hp.2.1).1
  have kWF {p : M} (hp : p ∈ O) : c p ∈ ball x0 eta := (hWsub hp.2.1).2.1
  have hOV {p : M} (hp : p ∈ O) : c p ∈ V := (hWsub hp.2.1).2.2
  have hO9 {p q : M} (hp : p ∈ O) (hq : q ∈ O) :
      (c p, c q) ∈ e.target :=
    hUV (show (p, q) ∈ U1 ×ˢ U2 from ⟨hp.1.1, hq.1.2⟩)
  have gq0 {p q : M} (hp : p ∈ O) (hq : q ∈ O) :
      g.edist p q < ENNReal.ofReal 1 ∧ C * (g.edist p q).toReal < eta := by
    have hdist : g.edist p q < ENNReal.ofReal (2 * delta) := by
      calc
        g.edist p q ≤ g.edist p p0 + g.edist p0 q :=
          Manifold.riemannianEDist_triangle
        _ < ENNReal.ofReal delta + ENNReal.ofReal delta := ENNReal.add_lt_add
          (by
            rw [show g.edist p p0 = g.edist p0 p from Manifold.riemannianEDist_comm]
            exact hp.2.2) hq.2.2
        _ = ENNReal.ofReal (2 * delta) := by
          rw [← ENNReal.ofReal_add hdelta.le hdelta.le]
          congr 1
          ring
    refine ⟨hdist.trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hd1), ?_⟩
    exact (mul_lt_mul_of_pos_left (ENNReal.toReal_lt_of_lt_ofReal hdist) hC).trans bHO
  let Z : M × M → E × E := fun pq => e.symm (c pq.1, c pq.2)
  let H : ℝ × (M × M) → M := fun w => curve (Z w.2) w.1
  have aev {gamma : ℝ → M}
      (kN : g.og gamma (Icc (0 : ℝ) 1))
      {p : M} (hp : p ∈ O) (hstart : gamma 0 = p) :
      ‖deriv (fun t => c (gamma t)) 0‖ ≤
        C * g.cV (gamma 0)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma 0 1) := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hsrc : gamma 0 ∈ c.source := by simpa only [hstart] using bE5 hp
    have hd := (kN.aQV h0 p0 hsrc).1
    have heq : gamma =ᶠ[𝓝 0] fun t => c.symm (c (gamma t)) := by
      filter_upwards [(kN.contMDiffAt h0).continuousAt.preimage_mem_nhds
        (bHx.mem_nhds hsrc)] with t ht
      exact (c.left_inv ht).symm
    have d7 : g.cV (gamma 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma 0 1) =
        g.cV (c.symm (c p))
          (mfderiv (𝓡 n) (𝓡 n) c.symm (c p)
            (deriv (fun t => c (gamma t)) 0)) := by
      rw [← hstart]
      conv_lhs => rw [heq.mfderiv_eq, heq.self_of_nhds]
      have hh := g.gn8 p0 hd (c.map_source hsrc)
      simpa +instances only [c, RiemannianMetric.cV,
        RiemannianMetric.c7, ContinuousLinearMap.bilinearComp_apply] using! hh
    rw [d7]
    exact hnorm _ (hOV hp) _
  have hmatch {p q : M} (hp : p ∈ O) (hq : q ∈ O)
      {gamma : ℝ → M} (kN : g.og gamma (Icc (0 : ℝ) 1))
      (hstart : gamma 0 = p) (ax8 : gamma 1 = q)
      (oM : g.cV (gamma 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma 0 1) = (g.edist p q).toReal) :
      ∀ t ∈ Icc (0 : ℝ) 1, gamma =ᶠ[𝓝 t] fun t => H (t, p, q) := by
    let v : E := deriv (fun t => c (gamma t)) 0
    have hv : v ∈ ball (0 : E) eta := by
      have hh := aev kN hp hstart
      rw [oM] at hh
      simpa only [Metric.mem_ball, dist_zero_right] using hh.trans_lt (gq0 hp hq).2
    have hz : (c p, v) ∈ e.source := agg (kWF hp) hv
    have heq0 : gamma 0 = curve (c p, v) 0 := by
      rw [hstart, cq2 _ hz, c.left_inv (bE5 hp)]
    have epx : deriv (fun t => c (gamma t)) 0 =
        deriv (fun t => c (curve (c p, v) t)) 0 := (hO8 _ hz).deriv.symm
    have hgeq := kN.b4f
        (show g.og (curve (c p, v)) (Icc (0 : ℝ) 1) from
          fun t ht => aak _ hz t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (convex_Icc (0 : ℝ) 1).isPreconnected (t₀ := 0) (by norm_num) p0
        (by simpa only [hstart] using bE5 hp) heq0 epx
    have j6 : curve (c p, v) 1 = q :=
      (hgeq 1 (by norm_num)).self_of_nhds.symm.trans ax8
    have hP3 : (e (c p, v)).2 = c q := by
      have hh := congrArg c j6
      rw [joY _ hz] at hh
      have ht : (e (c p, v)).2 ∈ c.target := by
        rw [← (hspec _ hz).2.1]
        exact ((hspec _ hz).2.2 1 (by norm_num)).1
      rwa [c.right_inv ht] at hh
    have ckZ : e (c p, v) = (c p, c q) :=
      Prod.ext (c63 _ hz) hP3
    have anc : Z (p, q) = (c p, v) := by
      change e.symm (c p, c q) = (c p, v)
      rw [← ckZ, e.left_inv hz]
    intro t ht
    simpa only [H, anc] using hgeq t ht
  refine ⟨O, bvf, hpO, ?_⟩
  intro p hp q hq gamma eta uBp uBq axj aqQ aTx a0o h8N uBr t ht
  exact ((hmatch hp hq uBp axj aTx h8N t ht).self_of_nhds).trans
    ((hmatch hp hq uBq aqQ a0o uBr t ht).self_of_nhds).symm
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem gtY : Convex ℝ pJ := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ (a • x + b • y) 0 ∧ (a • x + b • y) 0 ≤ c9 ∧
    0 ≤ (a • x + b • y) 1 ∧ (a • x + b • y) 1 ≤ 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · constructor
    · calc
        a * x 0 + b * y 0 ≤ a * c9 + b * c9 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha)
            (mul_le_mul_of_nonneg_left hy.2.1 hb)
        _ = c9 := by rw [← add_mul, hab, one_mul]
    · constructor
      · exact add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1)
      · calc
          a * x 1 + b * y 1 ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha)
              (mul_le_mul_of_nonneg_left hy.2.2.2 hb)
          _ = 1 := by rw [← add_mul, hab, one_mul]
theorem h6G
    (g : RiemannianMetric n M) {f : aW → M} {x : aW}
    (hf : Qq (𝓡 2) (𝓡 n) 1 f x) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      g.edist (f y) (f z) ≤ (K : ℝ≥0∞) * ENNReal.ofReal ‖y - z‖ := by
  let : Ja M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qk (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  let e := chartAt (Qa ℝ (Fin n)) (f x)
  have he : e.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_chart _
  have hx : f x ∈ e.source := mem_chart_source _ _
  let oF := M40.bzU e he hx
  have alb : f x ∈ oF.source := by
    simpa only [oF, M40.cOO] using hx
  obtain ⟨R, hR, _hRtarget, hInv, _hForward⟩ :=
    M40.dxO e he hx
      contMDiffOn_chart contMDiffOn_chart_symm 2 (by norm_num)
  have k7d :=
    (M40.dxN e he hx contMDiffOn_chart).contMDiffAt
      (oF.open_source.mem_nhds alb)
  have jU : Qq (𝓡 2) 𝓘(ℝ, Qk (𝓡 n) (f x)) 1
      (oF ∘ f) x := by
    exact (k7d.of_le (m := 1) (by norm_num)).comp x hf
  obtain ⟨K, _hK, U, hU, k7e⟩ :=
    M40.fEk jU
  have hU' : U ∩ f ⁻¹' oF.source ∩
      (oF ∘ f) ⁻¹' Metric.ball (oF (f x)) R ∈ 𝓝 x := by
    apply inter_mem (inter_mem hU
      (hf.continuousAt.preimage_mem_nhds (oF.open_source.mem_nhds alb)))
    exact (jU.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hR))
  let V := U ∩ f ⁻¹' oF.source ∩
      (oF ∘ f) ⁻¹' Metric.ball (oF (f x)) R
  have k7f : LipschitzOnWith K (oF ∘ f) V := k7e.mono (by
    intro y hy
    exact hy.1.1)
  have hmap : MapsTo (oF ∘ f) V (Metric.ball (oF (f x)) R) := by
    intro y hy
    exact hy.2
  have hcomp : LipschitzOnWith (2 * K) (oF.symm ∘ (oF ∘ f)) V :=
    hInv.comp k7f hmap
  refine ⟨2 * K, V, hU', ?_⟩
  intro y hy z hz
  have hy' : f y ∈ oF.source := hy.1.2
  have hz' : f z ∈ oF.source := hz.1.2
  have fJ7 : oF.symm (oF (f y)) = f y := oF.left_inv hy'
  have dPz : oF.symm (oF (f z)) = f z := oF.left_inv hz'
  have hc := hcomp hy hz
  change g.edist (oF.symm (oF (f y))) (oF.symm (oF (f z))) ≤
    ((2 * K : ℝ≥0) : ℝ≥0∞) * edist y z at hc
  simpa only [fJ7, dPz, edist_dist, dist_eq_norm] using hc
theorem h6J
    (g : RiemannianMetric n M) {f : aW → M}
    (afe : Qb f pJ) :
    ∀ x ∈ pJ, ∀ y ∈ pJ,
      g.edist (f x) (f y) ≠ (⊤ : ENNReal) := by
  let : Ja M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qk (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let R := f '' pJ
  have hR : IsPreconnected R :=
    gtY.isPreconnected.image f afe
  let : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp hR
  intro x hx y hy
  exact Poincare.cOd
    (⟨f x, mem_image_of_mem f hx⟩ : R)
    (⟨f y, mem_image_of_mem f hy⟩ : R)
theorem otD
    (g : RiemannianMetric n M) {f : aW → M}
    (afe : Qb f pJ)
    (bKJ : ∀ x ∈ pJ, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x,
      ∀ y ∈ U, ∀ z ∈ U,
        g.edist (f y) (f z) ≤ (K : ℝ≥0∞) * ENNReal.ofReal ‖y - z‖) :
    ∃ K : ℝ≥0, ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal ‖(x : aW) - y‖ := by
  let : Ja M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qk (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  have hloc : LocallyLipschitzOn pJ f := by
    intro x hx
    obtain ⟨K, U, hU, hK⟩ := bKJ x hx
    refine ⟨K, U ∩ pJ,
      inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin, ?_⟩
    intro y hy z hz
    change g.edist (f y) (f z) ≤ (K : ℝ≥0∞) * edist y z
    simpa only [edist_dist, dist_eq_norm] using hK y hy.1 z hz.1
  obtain ⟨K, hK⟩ := q6.fDH
    aR3 hloc
      (h6J g afe)
  refine ⟨K, ?_⟩
  intro x y
  have h := hK x.property y.property
  change g.edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist (x : aW) y at h
  simpa only [edist_dist, dist_eq_norm] using h
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
theorem uBR {N : ℕ} (j : Fin N) :
    IsClosed (baj j) := by
  change IsClosed {p : aW |
    acv N j ≤ p 0 ∧ p 0 ≤ acv N j + agY N ∧
      0 ≤ p 1 ∧ p 1 ≤ 1}
  let h0 : Qd (fun p : aW => p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  let h1 : Qd (fun p : aW => p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter
        (isClosed_le h1 continuous_const)))
theorem lbP {N : ℕ} (hN : 0 < N)
    (j : Fin N) : baj j ⊆ pJ := by
  intro p hp
  change 0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1
  change acv N j ≤ p 0 ∧
    p 0 ≤ acv N j + agY N ∧
      0 ≤ p 1 ∧ p 1 ≤ 1 at hp
  have hell : 0 < agY N := bve hN
  have hleft : 0 ≤ acv N j := by
    dsimp [acv]
    exact mul_nonneg (Nat.cast_nonneg _) hell.le
  have hj : (j.val : ℝ) + 1 ≤ N := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hright : acv N j + agY N ≤ c9 := by
    calc
      acv N j + agY N =
          ((j.val : ℝ) + 1) * agY N := by
            dsimp [acv]
            ring
      _ ≤ (N : ℝ) * agY N :=
        mul_le_mul_of_nonneg_right hj hell.le
      _ = c9 := bLm hN
  exact ⟨hleft.trans hp.1, hp.2.1.trans hright, hp.2.2.1, hp.2.2.2⟩
theorem uBQ {N : ℕ} (hN : 0 < N) (j : Fin N) :
    Qr (baj j) := by
  exact aR3.of_isClosed_subset
    (uBR j)
    (lbP hN j)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem lbN
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (polygon : aO2 g D N)
    (j : Fin N) {x : aW}
    (hx : x ∈ interior (baj j)) :
    ∀ᶠ p in 𝓝 x,
      polygon.map (p 0) =
        (polygon.side j).map (p 0 - acv N j) := by
  have hnhds : ∀ᶠ p in 𝓝 x, p ∈ interior (baj j) :=
    isOpen_interior.mem_nhds hx
  filter_upwards [hnhds] with p hp
  have lbQ : p ∈ baj j := interior_subset hp
  have hs : p 0 - acv N j ∈
      Icc (0 : ℝ) (agY N) := by
    change acv N j ≤ p 0 ∧
      p 0 ≤ acv N j + agY N ∧
        0 ≤ p 1 ∧ p 1 ≤ 1 at lbQ
    constructor
    · exact sub_nonneg.mpr lbQ.1
    · linarith [lbQ.2.1]
  have hc := polygon.d42 j (p 0 - acv N j) hs
  convert hc using 1
  ring_nf
theorem oC2
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (polygon : aO2 g D N)
    {gamma : ℝ → M} {H : ℝ × (M × M) → M}
    (j : Fin N) {x : aW}
    (hx : x ∈ interior (baj j)) :
    (fun p : aW => H (p 1, gamma (p 0), polygon.map (p 0))) =ᶠ[𝓝 x]
      (fun p : aW => H (p 1, gamma (p 0),
        (polygon.side j).map (p 0 - acv N j))) := by
  filter_upwards [lbN
      polygon j hx] with p hp
  rw [hp]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT
open Proofs.M09
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem uw7
    (D : aO g) {c : ℝ → M} {x : ℝ}
    (hc : Qq 𝓘(ℝ, ℝ) (𝓡 n) ∞ c x)
    {Y : (s : ℝ) → Qk (𝓡 n) (c s)}
    {v : ℝ → Qa ℝ (Fin n)} (hv : Qp ℝ ∞ v x)
    (aaL : ∀ᶠ s in 𝓝 x, Y s = aaf (c x) (v s) (c s)) :
    Qv (fun s => g.cV (c s)
      (adf D c Y s)) x := by
  let p := c x
  let e := chartAt (Qa ℝ (Fin n)) p
  let z := e ∘ c
  have hsource : ∀ᶠ s in 𝓝 x, c s ∈ e.source :=
    hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source _ p))
  have hz : Qp ℝ ∞ z x :=
    ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hsource.self_of_nhds)).comp x
      hc).contDiffAt
  obtain ⟨gE, DE, hgE⟩ := aO.fC0 g p
  have hB : gE.jd =ᶠ[𝓝 (z x)] g.c7 e.symm := by
    filter_upwards [hgE] with y hy
    ext a b
    exact hy a b
  let A := fun s => deriv v s + DE.ajw (z s) (deriv z s) (v s)
  have hA : Qv A x :=
    (hv.derivWithin (m := 0) (by simp)).continuousAt.add
      (((DE.bEz.continuous.continuousAt.comp hz.continuousAt).clm_apply
        (hz.derivWithin (m := 0) (by simp)).continuousAt).clm_apply hv.continuousAt)
  have hnorm : Qv (fun s => gE.cV (z s) (A s)) x := by
    exact ((((gE.afL (z x)).continuousAt.comp
      hz.continuousAt).clm_apply hA).clm_apply hA).sqrt
  have hc1 : ∀ᶠ s in 𝓝 x, Qq 𝓘(ℝ, ℝ) (𝓡 n) 1 c s :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp (hc.of_le (by simp))
  have hv1 : ∀ᶠ s in 𝓝 x, Qp ℝ 1 v s :=
    (hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by norm_num)
  apply hnorm.congr_of_eventuallyEq
  filter_upwards [hc1, hv1, hsource, aaL.eventually_nhds,
    hz.continuousAt.eventually hB.eventually_nhds] with s hcs hvs hss hfs hBs
  exact (oBD D p DE (hcs.mdifferentiableAt (by norm_num))
    hss hvs hfs hBs)
theorem uw8
    (D : aO g) {j : Qa ℝ (Fin m) → M}
    {c W : ℝ → Qa ℝ (Fin m)}
    (hj : ∀ x, ∀ᶠ q in 𝓝 (c x), Qq (𝓡 m) (𝓡 n) ∞ j q)
    (hc : Qf ℝ ∞ c) (hW : Qf ℝ ∞ W) :
    Qd (fun x => g.cV (j (c x))
      (adf D (j ∘ c)
        (fun s => mfderiv (𝓡 m) (𝓡 n) j (c s) (W s)) x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let p := j (c x)
  let e := chartAt (Qa ℝ (Fin n)) p
  let f := e ∘ j
  have lC : ∀ᶠ q in 𝓝 (c x), j q ∈ e.source :=
    (hj x).self_of_nhds.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source _ p))
  have he (q : Qa ℝ (Fin m)) (hq : j q ∈ e.source) :
      Qq (𝓡 n) (𝓡 n) ∞ e (j q) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hq)
  have hf : Qp ℝ ∞ f (c x) :=
    contMDiffAt_iff_contDiffAt.mp
      ((he (c x) lC.self_of_nhds).comp (c x) (hj x).self_of_nhds)
  let v := fun s => fderiv ℝ f (c s) (W s)
  have hv : Qp ℝ ∞ v x :=
    (((hf.fderiv_right (m := ∞) (by simp)).comp x hc.contDiffAt).clm_apply hW.contDiffAt)
  have aaL : ∀ᶠ s in 𝓝 x,
      mfderiv (𝓡 m) (𝓡 n) j (c s) (W s) =
        aaf p (v s) (j (c s)) := by
    filter_upwards [hc.continuous.continuousAt.eventually (hj x),
      hc.continuous.continuousAt.eventually lC] with s hs hse
    have hd := mfderiv_comp (c s) ((he (c s) hse).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    have hv' : v s = mfderiv (𝓡 n) (𝓡 n) e (j (c s))
        (mfderiv (𝓡 m) (𝓡 n) j (c s) (W s)) := congrArg (fun L => L (W s)) hd
    rw [hv']
    have hi : (mfderiv (𝓡 n) (𝓡 n) e (j (c s))).IsInvertible :=
      ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hse, rfl⟩
    exact (hi.inverse_apply_self _).symm
  exact uw7 D
    ((hj x).self_of_nhds.comp x hc.contDiffAt.contMDiffAt) hv aaL
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
  {W : Type v} [Qm W] [Qu ℝ W]
noncomputable def gu0 (P : oY.ac5 F circumference)
    (time : ℝ) (rho : W → P.charts.Point) (z : W × W × W) : ℝ :=
  (P.flow.metric time).inner (rho z.1)
    (mfderiv 𝓘(ℝ, W) (𝓡 (n + 1)) rho z.1 z.2.1)
    (P.charts.aWi (rho z.1))
theorem uxe
    (P : oY.ac5 F circumference) (time : ℝ)
    {U : Set W} (hU : IsOpen U) {rho : W → P.charts.Point}
    (jD : Qo 𝓘(ℝ, W) (𝓡 (n + 1)) ∞ rho U) :
    Qb (gu0 P time rho) (U ×ˢ (univ : Set (W × W))) := by
  let S := U ×ˢ (univ : Set (W × W))
  have hbase : Qb (fun z : W × W × W => rho z.1) S :=
    jD.continuousOn.comp continuousOn_fst (fun _ hz => hz.1)
  have ht := jD.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn
  have uxf : Qb (fun z : W × W × W =>
      (⟨rho z.1, mfderivWithin 𝓘(ℝ, W) (𝓡 (n + 1)) rho U z.1 z.2.1⟩ :
        Qj (𝓡 (n + 1)) P.charts.Point)) S :=
    ht.comp (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, W)).symm.continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).continuousOn) (fun _ hz => hz.1)
  have hpush : Qb (fun z : W × W × W =>
      (⟨rho z.1, mfderiv 𝓘(ℝ, W) (𝓡 (n + 1)) rho z.1 z.2.1⟩ :
        Qj (𝓡 (n + 1)) P.charts.Point)) S := by
    apply uxf.congr
    intro z hz
    dsimp only
    erw [mfderivWithin_of_isOpen hU hz.1]
  have agL := (oY.ck1 P).c8V.continuous.comp_continuousOn
    hbase
  have d7 := (P.flow.metric time).contMDiff.continuous.comp_continuousOn hbase
  intro z hz
  have h := (d7 z hz).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial P.charts.Point ℝ) (hpush z hz) (agL z hz)
  rw [FiberBundle.continuousWithinAt_totalSpace] at h
  exact h.2
theorem oBF
    (P : oY.ac5 F circumference) (time : ℝ)
    {e : P.charts.Point → W} (he : Qs (𝓡 (n + 1)) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → P.charts.Point}
    (jD : Qo 𝓘(ℝ, W) (𝓡 (n + 1)) ∞ rho U)
    (hre : ∀ p, rho (e p) = p)
    {gamma : ℝ → P.charts.Point}
    (kN : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 (n + 1)) gamma) (x : ℝ) :
    gu0 P time rho ((e ∘ gamma) x, deriv (e ∘ gamma) x,
      deriv (deriv (e ∘ gamma)) x) =
      (P.flow.metric time).inner (gamma x) (jV gamma x)
        (P.charts.aWi (gamma x)) := by
  have hleft := (u9.boq he hU heU jD hre).2.2
  have hd := mfderiv_comp_apply (f := gamma) (g := e) x
    (he.mdifferentiable (by simp) _) (kN x) 1
  rw [mfderiv_eq_fderiv] at hd
  change deriv (e ∘ gamma) x =
    mfderiv (𝓡 (n + 1)) 𝓘(ℝ, W) e (gamma x) (jV gamma x) at hd
  dsimp only [gu0, Function.comp_apply]
  rw [hd, hleft, hre]
theorem oBG
    (P : oY.ac5 F circumference) (time : ℝ)
    (gamma : ℝ → P.charts.Point) :
    aKM P gamma time ↔
      ∀ x, 0 < (P.flow.metric time).inner (gamma x) (jV gamma x)
        (P.charts.aWi (gamma x)) := by
  constructor
  · intro a0y x
    have h := a0y x
    change 0 < (P.flow.metric time).inner (gamma x)
      ((oc P.flow (fun y _ => gamma y) time x)⁻¹ • jV gamma x)
      (P.charts.aWi (gamma x)) at h
    rw [map_smul, smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_right h (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · intro b9Z x
    have hne : jV (n := n + 1) gamma x ≠ 0 := by
      intro hz
      have h := b9Z x
      rw [hz, map_zero] at h
      exact lt_irrefl 0 h
    have oM : 0 < oc P.flow (fun y _ => gamma y) time x :=
      Real.sqrt_pos.mpr ((P.flow.metric time).pos _ _ hne)
    change 0 < (P.flow.metric time).inner (gamma x)
      ((oc P.flow (fun y _ => gamma y) time x)⁻¹ • jV gamma x)
      (P.charts.aWi (gamma x))
    rw [map_smul, smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr oM) (b9Z x)
theorem uxg
    [FiniteDimensional ℝ W]
    (P : oY.ac5 F circumference) (time : ℝ)
    {e : P.charts.Point → W} (he : Qs (𝓡 (n + 1)) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → P.charts.Point}
    (jD : Qo 𝓘(ℝ, W) (𝓡 (n + 1)) ∞ rho U)
    (hre : ∀ p, rho (e p) = p)
    {gamma : ℝ → P.charts.Point}
    (kN : Qs 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma)
    (hp : Function.Periodic gamma c9) (a0y : aKM P gamma time)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ sigma : ℝ → P.charts.Point, Qs 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ sigma ∧
      Function.Periodic sigma c9 ∧ aKM P sigma time ∧
      ∀ x, ‖(e ∘ sigma) x - (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (e ∘ sigma) x - deriv (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (deriv (e ∘ sigma)) x - deriv (deriv (e ∘ gamma)) x‖ < epsilon := by
  let O := (U ×ˢ (univ : Set (W × W))) ∩ gu0 P time rho ⁻¹' Ioi 0
  have hO : IsOpen O := (uxe P time hU jD).isOpen_inter_preimage
    (hU.prod isOpen_univ) isOpen_Ioi
  have b9Z := (oBG P time gamma).mp a0y
  have nQ (x : ℝ) : ((e ∘ gamma) x, deriv (e ∘ gamma) x,
      deriv (deriv (e ∘ gamma)) x) ∈ O := by
    refine ⟨⟨heU (mem_range_self _), mem_univ _⟩, ?_⟩
    change 0 < gu0 P time rho _
    rw [oBF P time he hU heU jD hre
      (kN.mdifferentiable (by norm_num))]
    exact b9Z x
  obtain ⟨sigma, oO, dP5, uxh, iJ⟩ :=
    uxi he hU heU jD hre
      (show 0 < c9 by unfold c9; positivity) kN hp hO nQ hepsilon
  refine ⟨sigma, oO, dP5, ?_, iJ⟩
  apply (oBG P time sigma).mpr
  intro x
  have h := (uxh x).2
  change 0 < gu0 P time rho _ at h
  rw [oBF P time he hU heU jD hre
    (oO.mdifferentiable (by simp))] at h
  exact h
end PoincareMT.M64.aES
end
section
noncomputable section
open Filter
open scoped Topology ContDiff SchwartzMap ComplexConjugate
namespace Complex
private def eMw (w b : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  w z • ContinuousLinearMap.id ℝ ℂ + b z • (conjCLE : ℂ →L[ℝ] ℂ)
private theorem t6W {w b : ℂ → ℂ}
    (hw : Qf ℝ ∞ w) (hb : Qf ℝ ∞ b) : Qf ℝ ∞ (eMw w b) :=
  (hw.smul contDiff_const).add (hb.smul contDiff_const)
private theorem orq {w b : ℂ → ℂ}
    (hw : Qf ℝ ∞ w) (hb : Qf ℝ ∞ b) (z u v : ℂ) :
    fderiv ℝ (eMw w b) z u v =
      fderiv ℝ w z u * v + fderiv ℝ b z u * conj v := by
  have hd := (((hw.differentiable (by simp) z).hasFDerivAt.smul_const
    (ContinuousLinearMap.id ℝ ℂ)).add
      ((hb.differentiable (by simp) z).hasFDerivAt.smul_const
        (conjCLE : ℂ →L[ℝ] ℂ))).fderiv
  have hd' : fderiv ℝ (eMw w b) z =
      (fderiv ℝ w z).smulRight (ContinuousLinearMap.id ℝ ℂ) +
        (fderiv ℝ b z).smulRight (conjCLE : ℂ →L[ℝ] ℂ) := by
    simpa only [eMw, Pi.add_apply] using! hd
  rw [hd']
  rfl
private theorem t6X {w b : ℂ → ℂ}
    (hw : Qf ℝ ∞ w) (hb : Qf ℝ ∞ b)
    (lV : ∀ z, fderiv ℝ w z 1 + I * fderiv ℝ w z I =
      fderiv ℝ b z 1 - I * fderiv ℝ b z I) :
    ∀ z u v, fderiv ℝ (eMw w b) z u v =
      fderiv ℝ (eMw w b) z v u := by
  intro z u v
  have h12 : fderiv ℝ (eMw w b) z 1 I =
      fderiv ℝ (eMw w b) z I 1 := by
    rw [orq hw hb, orq hw hb]
    simp only [map_one, conj_I, mul_one]
    have hh := congrArg (fun a : ℂ => I * a) (lV z)
    simp only [mul_add, mul_sub, ← mul_assoc, I_mul_I, neg_one_mul] at hh
    linear_combination hh
  have hexpand (a : ℂ) : a = a.re • (1 : ℂ) + a.im • I := by
    simp only [real_smul, mul_one, re_add_im]
  rw [hexpand u, hexpand v]
  simp only [map_add, map_smul, add_apply, smul_apply, h12]
  simp only [real_smul]
  ring
theorem t6C (μ : 𝓢(ℂ, ℂ))
    (hμ : Jb (μ : ℂ → ℂ)) {k : ℝ} (hk : k < 1)
    (hbound : ∀ z, ‖μ z‖ ≤ k) :
    ∃ f w : ℂ → ℂ, Qf ℝ ∞ f ∧ Qf ℝ ∞ w ∧
      Tendsto w (cocompact ℂ) (𝓝 1) ∧ (∀ z, w z ≠ 0) ∧
      (∀ z v, fderiv ℝ f z v = w z * (v + μ z * conj v)) ∧
      ∀ z, Function.Bijective (fderiv ℝ f z) := by
  obtain ⟨w, hw, jtP, c8v, lV⟩ :=
    t6Y μ hμ hk hbound
  let A := eMw w (fun z => μ z * w z)
  have hA : Qf ℝ ∞ A := t6W hw ((μ.smooth ⊤).mul hw)
  have hclosed : ∀ z u v, fderiv ℝ A z u v = fderiv ℝ A z v u :=
    t6X hw ((μ.smooth ⊤).mul hw) lV
  let f := h6k A
  have hf : Qf ℝ ∞ f := t6Z A hA hclosed
  have oA (z v : ℂ) : fderiv ℝ f z v = w z * (v + μ z * conj v) := by
    rw [(orr A hA hclosed z).fderiv]
    change w z * v + (μ z * w z) * conj v = _
    ring
  refine ⟨f, w, hf, hw, jtP, c8v, oA, fun z => ?_⟩
  have hinj : Function.Injective (fderiv ℝ f z) := by
    intro u v huv
    have hz : fderiv ℝ f z (u - v) = 0 := by rw [map_sub, huv, sub_self]
    rw [oA] at hz
    have heq : u - v = -(μ z * conj (u - v)) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left (c8v z))
    have hnorm : ‖u - v‖ = ‖μ z‖ * ‖u - v‖ := by
      calc
        _ = ‖-(μ z * conj (u - v))‖ := congrArg norm heq
        _ = _ := by rw [_root_.norm_neg, norm_mul, norm_conj]
    have hle := mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg (u - v))
    have hzero : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ f z).toLinearMap) hinj⟩
end Complex
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
noncomputable def cZJ (C : ℝ × (M × M) → M)
    (gamma eta : yW (M := M)) (p : aW) : M :=
  C (Real.smoothTransition (p 1), qo eta (p 0), qo gamma (p 0))
theorem tVI (C : ℝ × (M × M) → M)
    (gamma eta : yW (M := M))
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      Qq (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (s, qo eta x, qo gamma x)) :
    Qs (𝓡 2) (𝓡 3) 1 (cZJ C gamma eta) := by
  have jU (i : Fin 2) : Qs (𝓡 2) 𝓘(ℝ, ℝ) 1
      (fun p : aW => p i) :=
    (show ContDiff ℝ 1 (fun p : aW => p i) from
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).contMDiff
  have ht : Qs (𝓡 2) 𝓘(ℝ, ℝ) 1
      (fun p : aW => Real.smoothTransition (p 1)) :=
    (show ContDiff ℝ 1 Real.smoothTransition from
      Real.smoothTransition.contDiff).contMDiff.comp (jU 1)
  have anc := ht.prodMk
    (((bn9 eta).comp (jU 0)).prodMk
      ((bn9 gamma).comp (jU 0)))
  intro p
  exact (hC _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _).comp
    p (anc p)
theorem tVJ (C : ℝ × (M × M) → M)
    (gamma eta : yW (M := M)) (x s : ℝ) :
    cZJ C gamma eta (g8 (x + c9) s) =
      cZJ C gamma eta (g8 x s) := by
  change C (_, qo eta (x + c9),
      qo gamma (x + c9)) = _
  rw [show c9 = acA from rfl,
    bEE eta, bEE gamma]
  rfl
theorem tVK (C : ℝ × (M × M) → M)
    (h0 : ∀ p q, C (0, p, q) = q)
    (gamma eta : yW (M := M)) (x : ℝ) :
    cZJ C gamma eta (g8 x 0) =
      qo gamma x := by
  change C (Real.smoothTransition 0, _, _) = _
  rw [Real.smoothTransition.zero, h0]
  rfl
theorem tVL (C : ℝ × (M × M) → M)
    (gamma eta : yW (M := M))
    (h1 : ∀ x, C (1, qo eta x, qo gamma x) =
      qo eta x) (x : ℝ) :
    cZJ C gamma eta (g8 x 1) =
      qo eta x := by
  change C (Real.smoothTransition 1, _, _) = _
  rw [Real.smoothTransition.one, h1]
  rfl
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {G : bbY F}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem t9D (C : bmm G Gamma zeta)
    (E : dPD G C) (hab : a < b)
    {delta ell : ℝ} (hdelta : 0 < delta) (hell : 0 < ell) :
    ∃ B : ℝ, 1 < B ∧ ∃ T : ℝ, T ∈ Ioo a b ∧
      Real.exp (G.K2 * (b - T)) < 4 / 3 ∧
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ≤ ell * Real.exp (-G.K2 * (b - a)) ∧
        r * B ≤ (C.a93.aeY * C.a93.b9H ^ 2) ^ 2 ∧
        T + (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2 < b ∧
        ∃ n : ℕ, ∃ step : ℝ, 0 < step ∧ a + ((n : ℝ) + 2) * step = T ∧
          4 * step ≤
            (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2 ∧
          ∀ circumference : ℝ, ∀ h : 0 < circumference, circumference < 1 →
            ∀ z : abk,
              (∀ t ∈ Icc T b, aik (G.product circumference h).flow
                ((C.solutions circumference h).curve z) t < ell) ∨
              ((∀ s ∈ Icc a T, ell * Real.exp (-G.K2 * (b - a)) ≤
                aik (G.product circumference h).flow
                  ((C.solutions circumference h).curve z) s) ∧
                ∃ good : Finset ℕ, good ⊆ Finset.range n ∧
                  (∀ j ∈ good, ∃ s : ℝ,
                    s ∈ Ioo (a + (j : ℝ) * step) (a + ((j : ℝ) + 1) * step) ∧
                    s ∈ Ioo a T ∧
                    r ≤ aik (G.product circumference h).flow
                      ((C.solutions circumference h).curve z) s ∧
                    h6z C circumference h z s ≤ B ∧
                    (∀ t ∈ Icc (a + ((j : ℝ) + 2) * step)
                        (a + ((j : ℝ) + 3) * step), ∀ i x,
                      aiN (G.product circumference h).flow
                        ((C.solutions circumference h).curve z) i t x ≤
                          C.a93.constant i / step ^ (i + 1)) ∧
                    Icc (a + (j : ℝ) * step + 3 * step / 2)
                      (a + (j : ℝ) * step + 7 * step / 2) ⊆ Ioo a b ∧
                    (∀ t ∈ Icc (a + (j : ℝ) * step + 3 * step / 2)
                        (a + (j : ℝ) * step + 7 * step / 2), ∀ i x,
                      aiN (G.product circumference h).flow
                        ((C.solutions circumference h).curve z) i t x ≤
                          C.a93.constant i / (step / 2) ^ (i + 1))) ∧
                  (∑ i ∈ Finset.range (n + 3),
                    if i ∈ good.image (fun j => j + 2) then 0
                    else M65.cfL a b step n (i + 1) -
                      M65.cfL a b step n i) < delta) := by
  have hd : 0 < C.a93.aeY * C.a93.b9H ^ 2 :=
    mul_pos C.a93.kWk
      (pow_pos C.a93.odJ _)
  obtain ⟨B, hB1, T, hT, hgrowth, r, hr, hr1, osL, jg, ko,
    n, step, hstep, j6, oT, aed⟩ :=
    M65.t7B
      (C := (cr1 (F.metric a) Gamma + 1) * Real.exp (G.K2 * (b - a)))
      hab hdelta hell hd G.nonnegative.2.2
  refine ⟨B, hB1, T, hT, hgrowth, r, hr, hr1, osL, jg, ko,
    n, step, hstep, j6, oT, ?_⟩
  intro circumference h hlt z
  rcases t98 C E circumference h z
      ⟨hT.1.le, hT.2.le⟩ with tO | hfloor
  · exact Or.inl tO
  · apply Or.inr
    refine ⟨hfloor, ?_⟩
    have hB : 0 < B := by linarith
    have fJW : a + (n : ℝ) * step ≤ b := by linarith [hT.2]
    obtain ⟨good, adX, href, hbad⟩ := M65.t7E n
      hab.le hstep fJW (or9 C circumference h z)
      (osa C E circumference h z)
      (osb C E circumference h hlt z) hB
    refine ⟨good, adX, ?_, ?_⟩
    · intro j hj
      obtain ⟨s, hs, zQ⟩ := href j hj
      have hjn : j < n := Finset.mem_range.mp (adX hj)
      have hcast : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hjn
      have hmul := mul_le_mul_of_nonneg_right hcast hstep.le
      have ae0O := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hstep.le
      have hsT : s ∈ Ioo a T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsab : s ∈ Ioo a b := ⟨hsT.1, hsT.2.trans hT.2⟩
      have uj := osL.trans (hfloor s ⟨hsT.1.le, hsT.2.le⟩)
      have osM : s ∈ Ioo (a + (j : ℝ) * step) (a + (j : ℝ) * step + step) :=
        ⟨hs.1, by linarith [hs.2]⟩
      have osN : s +
          (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2 < b :=
        by linarith [hsT.2]
      refine ⟨s, hs, hsT, uj, zQ, ?_, ?_, ?_⟩
      · intro t ht i x
        apply t9X C circumference h hlt z hsab
          osM hstep hr hr1 oT osN uj zQ jg t _ i x
        constructor <;> linarith [ht.1, ht.2]
      · intro t ht
        constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
      · exact t9Y C circumference h hlt z hsab
          osM hstep hr hr1 oT osN uj zQ jg
    · rw [M65.t7I a b step n good adX, j6]
      linarith
end PoincareMT
end
section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
namespace PoincareMT
variable {M : Type*} [Qc M] [Qe lQ M]
  [Qg (𝓡 3) ∞ M]
private theorem osJ (p : M) (q : Qj (𝓡 3) M)
    (hq : q.1 ∈ (chartAt lQ p).source) :
    (chartAt (ModelProd lQ lQ)
      (⟨p, 0⟩ : Qj (𝓡 3) M)) q =
      ((chartAt lQ p) q.1,
        mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p) q.1 q.2) := by
  have h := tangentMap_chart (I := 𝓡 3)
    (p := (⟨p, 0⟩ : Qj (𝓡 3) M)) (q := q) hq
  exact (congrArg (TotalSpace.toProd lQ lQ) h).symm
theorem t99 {ι : Type*} {l : Filter ι}
    (q : ι → Qj (𝓡 3) M) (q0 : Qj (𝓡 3) M) (p : M)
    (h0 : q0.1 ∈ (chartAt lQ p).source)
    (hq : ∀ᶠ i in l, (q i).1 ∈ (chartAt lQ p).source)
    (hvalue : Tendsto (fun i => (chartAt lQ p) (q i).1) l
      (𝓝 ((chartAt lQ p) q0.1)))
    (bvj : Tendsto (fun i =>
      mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p) (q i).1 (q i).2) l
      (𝓝 (mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p) q0.1 q0.2))) :
    Tendsto q l (𝓝 q0) := by
  let C := chartAt (ModelProd lQ lQ)
    (⟨p, 0⟩ : Qj (𝓡 3) M)
  have hsource : q0 ∈ C.source := (TangentBundle.mem_chart_source_iff q0 ⟨p, 0⟩).mpr h0
  have lC : Tendsto (fun i => C (q i)) l (𝓝 (C q0)) := by
    rw [show C q0 = _ from osJ p q0 h0]
    exact (hvalue.prodMk_nhds bvj).congr'
      (hq.mono (fun i hi => (osJ p (q i) hi).symm))
  have yQ := (C.continuousAt_symm (C.map_source hsource)).tendsto.comp lC
  rw [C.left_inv hsource] at yQ
  exact yQ.congr' (hq.mono (fun i hi =>
    C.left_inv ((TangentBundle.mem_chart_source_iff (q i) ⟨p, 0⟩).mpr hi)))
private theorem osK (c : ℝ → M)
    (hc : Qs 𝓘(ℝ, ℝ) (𝓡 3) 1 c) (p : M) (x : ℝ)
    (hx : c x ∈ (chartAt lQ p).source) :
    mfderiv (𝓡 3) (𝓡 3) (chartAt lQ p) (c x) (jV c x) =
      deriv (fun y => (chartAt lQ p) (c y)) x := by
  have h := mfderiv_comp_apply (f := c) (g := chartAt lQ p) x
    (mdifferentiableAt_atlas (chart_mem_atlas lQ p) hx)
    (hc.contMDiffAt.mdifferentiableAt one_ne_zero) (1 : ℝ)
  simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv, Function.comp_def,
    jV] using! h.symm
theorem t91 {ι : Type*} {l : Filter ι}
    (c : ι → ℝ → M) (c0 : ℝ → M)
    (hc : ∀ i, Qs 𝓘(ℝ, ℝ) (𝓡 3) 1 (c i))
    (hc0 : Qs 𝓘(ℝ, ℝ) (𝓡 3) 1 c0)
    (x0 : ℝ) (p : M) (h0 : c0 x0 ∈ (chartAt lQ p).source)
    (hbase : Tendsto (fun q : ι × ℝ => c q.1 q.2) (l ×ˢ 𝓝 x0) (𝓝 (c0 x0)))
    (hderiv : Tendsto (fun q : ι × ℝ =>
      deriv (fun y => (chartAt lQ p) (c q.1 y)) q.2) (l ×ˢ 𝓝 x0)
      (𝓝 (deriv (fun y => (chartAt lQ p) (c0 y)) x0))) :
    Tendsto (fun q : ι × ℝ =>
      (⟨c q.1 q.2, jV (c q.1) q.2⟩ : Qj (𝓡 3) M))
      (l ×ˢ 𝓝 x0) (𝓝 (⟨c0 x0, jV c0 x0⟩ : Qj (𝓡 3) M)) := by
  have hsrc := hbase.eventually ((chartAt lQ p).open_source.mem_nhds h0)
  apply t99 _ _ p h0 hsrc
  · exact ((chartAt lQ p).continuousAt h0).tendsto.comp hbase
  · rw [osK c0 hc0 p x0 h0]
    exact hderiv.congr' (hsrc.mono (fun q hq =>
      (osK (c q.1) (hc q.1) p q.2 hq).symm))
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {a b : ℝ} (F : bY 3 M (Icc a b))
theorem osA (compact : Qr (univ : Set M)) :
    ∃ U : ℝ, 0 < U ∧ ∃ D : ℝ, 0 < D ∧
      (∀ t ∈ Icc a b, |aNI F t| ≤ U) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        |aNI F t - aNI F s| ≤ D * |t - s|) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        |∫ r in s..t, aNI F r| ≤ U * |t - s|) := by
  have aiL := jsw F compact
  have hderiv := ((k3l F compact).div_const 2).mul aiL
  obtain ⟨U0, hU0⟩ := isCompact_Icc.exists_bound_of_continuousOn aiL
  obtain ⟨D0, hD0⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv
  let U := |U0| + 1
  let D := |D0| + 1
  have hU : 0 < U := by dsimp [U]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hUb (t : ℝ) (ht : t ∈ Icc a b) : |aNI F t| ≤ U :=
    (hU0 t ht).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by norm_num)))
  have hDb (t : ℝ) (ht : t ∈ Icc a b) :
      ‖(aSJ F t / 2) * aNI F t‖ ≤ D :=
    (hD0 t ht).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by norm_num)))
  refine ⟨U, hU, D, hD, hUb, ?_, ?_⟩
  · intro s hs t ht
    simpa only [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr => onE F compact hr) hDb hs ht
  · intro s hs t ht
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := aNI F)
        (a := s) (b := t) (C := U) (fun r hr => by
          simpa only [Real.norm_eq_abs] using
            hUb r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem ubE (c : ℝ → ℝ → M)
    (hreg : bom F c (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (i : ℕ) (x : ℝ) :
    Ql 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n))
      (fun y => (⟨c y t, abb F c i t y⟩ : Qj (𝓡 n) M)) x := by
  have nQ := hreg.cG0 i
  rw [interior_Icc] at nQ
  have hj := (nQ.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (x, t) ∈ univ ×ˢ Ioo a b from ⟨mem_univ x, ht⟩))).mdifferentiableAt (by simp)
  have sO : Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y : ℝ => (y, t)) x :=
    (show DifferentiableAt ℝ (fun y : ℝ => (y, t)) x by fun_prop).mdifferentiableAt
  exact hj.comp x sO
theorem uaf (c : ℝ → ℝ → M)
    (hc : aeE F c) (hreg : bom F c (Icc a b))
    {phi : ℝ → ℝ} (jw : Differentiable ℝ phi)
    (hpos : ∀ x, 0 < deriv phi x) {t : ℝ} (ht : t ∈ Ioo a b) (i : ℕ) (x : ℝ) :
    aiN F (fun y r => c (phi y) r) i t x =
      aiN F c i t (phi x) := by
  unfold aiN
  rw [ubD c hc jw hpos (Ioo_subset_Icc_self ht)
    (fun j y => ubE c hreg ht j y)]
theorem uaM (c : ℝ → ℝ → M)
    (hc : aeE F c) {phi : ℝ → ℝ}
    (jw : Differentiable ℝ phi) (hpos : ∀ x, 0 < deriv phi x)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    jV (n := n) (fun r => c (phi x) r) t =
      adK F (fun y r => c (phi y) r) t x := by
  rw [k6c c hc jw hpos (Ioo_subset_Icc_self ht)]
  exact hc.equation t ht (phi x)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {h : RiemannianMetric 2 aW}
theorem tQM
    (D : aO g) (Ds : aO h)
    {f : aW → M} {U : Set aW} (hU : IsOpen U)
    (hf : Qo (𝓡 2) (𝓡 n) ∞ f U) {x : aW} (hx : x ∈ U)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b : aW,
      h.inner y a b = g.inner (f y)
        (mfderiv (𝓡 2) (𝓡 n) f y a) (mfderiv (𝓡 2) (𝓡 n) f y b))
    (u v w z : aW) :
    Ds.jW x u v w z =
      D.jW (f x)
        (mfderiv (𝓡 2) (𝓡 n) f x u) (mfderiv (𝓡 2) (𝓡 n) f x v)
        (mfderiv (𝓡 2) (𝓡 n) f x w) (mfderiv (𝓡 2) (𝓡 n) f x z) +
      g.inner (f x) (d5W D Ds f x u w)
        (d5W D Ds f x v z) -
      g.inner (f x) (d5W D Ds f x u z)
        (d5W D Ds f x v w) := by
  have hf' : ∀ᶠ y in 𝓝 x, Qq (𝓡 2) (𝓡 n) ∞ f y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hf y hy).contMDiffAt (hU.mem_nhds hy)
  obtain ⟨gE, DE, hE, dMg⟩ :=
    ak2.tQN D Ds hf' d7
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id] at hE dMg
  have hB (a b : aW) := k2o D Ds DE (f x)
    hU hf hx (mem_chart_source (Qa ℝ (Fin n)) (f x)) hE a b
  simpa only [Function.comp_apply, ← hB] using dMg u v w z
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem fIS (g : RiemannianMetric n M)
    (f : aW → M) (V W : (z : aW) → Qk (𝓡 n) (f z))
    {S : Set aW}
    (hV : Qb (fun z => (⟨f z, V z⟩ : Qj (𝓡 n) M)) S)
    (hW : Qb (fun z => (⟨f z, W z⟩ : Qj (𝓡 n) M)) S) :
    Qb (fun z => g.inner (f z) (V z) (W z)) S := by
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qt (Qa ℝ (Fin n))
      (Qk (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact hV.inner_bundle hW
noncomputable def h4Z (g : RiemannianMetric n M)
    (f : aW → M) (V : (z : aW) → Qk (𝓡 n) (f z))
    (E : (z : aW) → Fin 2 → Qk (𝓡 n) (f z))
    (z : aW) : aW :=
  WithLp.toLp 2 (fun i => g.inner (f z) (V z) (E z i))
theorem tVB (g : RiemannianMetric n M)
    (f : aW → M) (V : (z : aW) → Qk (𝓡 n) (f z))
    (E : (z : aW) → Fin 2 → Qk (𝓡 n) (f z))
    {S : Set aW}
    (hV : Qb (fun z => (⟨f z, V z⟩ : Qj (𝓡 n) M)) S)
    (hE : ∀ i, Qb (fun z => (⟨f z, E z i⟩ : Qj (𝓡 n) M)) S) :
    Qb (h4Z g f V E) S := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun i => fIS g f V (fun z => E z i)
      hV (hE i))
theorem tVC (g : RiemannianMetric n M)
    (f : aW → M) (V : (z : aW) → Qk (𝓡 n) (f z))
    (E : (z : aW) → Fin 2 → Qk (𝓡 n) (f z))
    (z w : aW) :
    inner ℝ (h4Z g f V E z) w =
      g.inner (f z) (V z) (∑ i : Fin 2, w i • E z i) := by
  simp [PiLp.inner_apply, h4Z]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter
open scoped Topology
namespace PoincareMT
theorem ep8 :
    ∀ᵐ z ∂volume.restrict n7, z ∈ Metric.ball (0 : aW) 1 := by
  apply (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
  filter_upwards [compl_mem_ae_iff.2 (Measure.addHaar_sphere volume (0 : aW) 1)]
    with z hz
  intro hclosed
  change z ∈ n7 at hclosed
  rw [n7, mem_closedBall_zero_iff] at hclosed
  rw [mem_ball_zero_iff]
  exact lt_of_le_of_ne hclosed (by simpa only [mem_compl_iff, Metric.mem_sphere,
    dist_zero_right] using hz)
theorem tUc
    (f v : ℝ × aW → ℝ) {t δ : ℝ} (hδ : 0 < δ)
    (hf : Qb f (Metric.closedBall t δ ×ˢ n7))
    (hv : Qb v (Metric.closedBall t δ ×ˢ n7))
    (hderiv : ∀ z ∈ Metric.ball (0 : aW) 1, ∀ s ∈ Metric.closedBall t δ,
      Qh (fun r => f (r, z)) (v (s, z)) s) :
    IntegrableOn (fun z => v (t, z)) n7 volume ∧
      Qh (fun s => ∫ z in n7, f (s, z))
        (∫ z in n7, v (t, z)) t := by
  have hcompact : Qr n7 := isCompact_closedBall (0 : aW) 1
  have hT : Metric.closedBall t δ ∈ 𝓝 t := Metric.closedBall_mem_nhds t hδ
  have htT : t ∈ Metric.closedBall t δ := Metric.mem_closedBall_self hδ.le
  have sO (s : ℝ) (hs : s ∈ Metric.closedBall t δ) :
      Qb (fun z => f (s, z)) n7 :=
    hf.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hs, hz⟩)
  have gr8 : Qb (fun z => v (t, z)) n7 :=
    hv.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨htT, hz⟩)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t δ).prod hcompact).exists_bound_of_continuousOn hv
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict n7)
    (F := fun s z => f (s, z)) (F' := fun s z => v (s, z))
    (bound := fun _ => C) hT
  · filter_upwards [hT] with s hs
    exact (sO s hs).aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
  · exact (sO t htT).integrableOn_compact hcompact
  · exact gr8.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
  · filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    intro s hs
    exact hC (s, z) ⟨hs, hz⟩
  · exact integrableOn_const hcompact.measure_ne_top
  · filter_upwards [ep8] with z hz
    exact hderiv z hz
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle BigOperators Topology intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b))
theorem tRh
    (u : ℝ → aW → M) {t : ℝ} {z : aW} (ht : t ∈ Ioo a b)
    (hu : Qq ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) 2 (Function.uncurry u) (t, z))
    (c : ℝ)
    (abP : xZ (F.metric t) (u t) z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    Qh (fun s => agl (F.metric s) (u s) z)
      (-c9x (F.connection t) (u t) z +
        fdC F u t z) t := by
  rw [k2F (F.connection t) (u t) z c abP,
    k2E F u t z c abP]
  exact tRi F u ht hu
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT.ak2
theorem tSt
    (X : aW → aW) (d : aW → ℝ) (S : Set aW)
    (hS : S.Countable) (x : aW) {R : ℝ} (hR : 0 < R)
    (hX : Qb X (closedBall x R))
    (hXi : ∀ z ∈ ball x R \ S, Qp ℝ 1 X z)
    (hd : IntegrableOn d (closedBall x R))
    (hdiv : ∀ z ∈ ball x R \ S,
      (∑ i : Fin 2, inner ℝ ((fderiv ℝ X z) (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) = d z) :
    (∫ z in closedBall x R, d z) =
      R * ∫ θ in (-Real.pi)..Real.pi,
        inner ℝ (X (x + R • Proofs.lT.lO θ))
          (Proofs.lT.lO θ) := by
  let A : aW → aW := fun z => x + R • z
  let Y : aW → aW := X ∘ A
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hA : Qf ℝ 1 A := contDiff_const.add (contDiff_id.const_smul R)
  have dmc : Function.Injective A := fun z w h =>
    (smul_right_injective _ hR.ne') (add_left_cancel h)
  have hAc (z : aW) (hz : z ∈ n7) : A z ∈ closedBall x R := by
    rw [mem_closedBall, dist_eq_norm]
    simp only [A, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hh : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    nlinarith
  have hAi (z : aW) (hz : z ∈ ball (0 : aW) 1) : A z ∈ ball x R := by
    rw [mem_ball, dist_eq_norm]
    simp only [A, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hh : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith
  have hYC : Qb Y n7 :=
    hX.comp hA.continuous.continuousOn hAc
  have hYI (z : aW) (hz : z ∈ ball (0 : aW) 1 \ A ⁻¹' S) :
      Qp ℝ 1 Y z := (hXi _ ⟨hAi z hz.1, hz.2⟩).comp z hA.contDiffAt
  let d0 := (closedBall x R).indicator d
  have hd0 : Integrable d0 := hd.integrable_indicator measurableSet_closedBall
  have hdt : Integrable (fun z : aW => d0 (x + z)) :=
    (measurePreserving_add_left volume x).integrable_comp_of_integrable (g := d0) hd0
  have hdA : IntegrableOn (fun z => d (A z)) n7 := by
    apply (hdt.comp_smul hR.ne').integrableOn.congr_fun _ measurableSet_closedBall
    intro z hz
    exact indicator_of_mem (hAc z hz) d
  have hDY (z : aW) (hz : z ∈ ball (0 : aW) 1 \ A ⁻¹' S) :
      (∑ i : Fin 2, inner ℝ (fderiv ℝ Y z (b i)) (b i)) = R * d (A z) := by
    have h := ((hXi _ ⟨hAi z hz.1, hz.2⟩).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_const x z).add ((hasFDerivAt_id z).const_smul R))
    change HasFDerivAt Y _ z at h
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      zero_add, map_smul, real_inner_smul_left, ← Finset.mul_sum]
    rw [hdiv _ ⟨hAi z hz.1, hz.2⟩]
  have hunit := tRo Y
    (fun z => R * d (A z)) (A ⁻¹' S) (hS.preimage dmc) hYC hYI
    (hdA.const_mul R) hDY
  rw [integral_const_mul, aqW.ol6 d x hR] at hunit
  calc
    _ = R * (R * ((R ^ 2)⁻¹ * ∫ z in closedBall x R, d z)) := by
      field_simp
    _ = _ := by rw [hunit]; rfl
end PoincareMT.ak2
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap InnerProductSpace
namespace PoincareMT.avb
open aqW
private theorem op9 {u f : aW → ℝ}
    (hu : LocallyIntegrable u volume) {U : Set aW} (hU : IsOpen U)
    (hf : Qb f U) (heq : u =ᵐ[volume.restrict U] f)
    {p : aW} {R : ℝ} (hR : 0 < R) (hsub : closedBall p (2 * R) ⊆ U) :
    Qx (fun r x => a7L u r x) f (𝓝[>] 0) (ball p R) := by
  have hfc : UniformContinuousOn f (closedBall p (2 * R)) :=
    (isCompact_closedBall p (2 * R)).uniformContinuousOn_of_continuous (hf.mono hsub)
  have heq' : ∀ᵐ z ∂volume, z ∈ U → u z = f z := (ae_restrict_iff' hU.measurableSet).mp heq
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, lZ⟩ := Metric.uniformContinuousOn_iff.mp hfc (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hR hδ)] with r hr x hx
  have hrR : r < R := hr.2.trans_le (min_le_left _ _)
  have hrδ : r < δ := hr.2.trans_le (min_le_right _ _)
  let k := fun z : aW => a2Q r (x - z)
  have hk : Integrable k := by
    exact (h5v hr.1).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ)
        (continuous_const : Qd (fun _ : aW => (1 : ℝ))).locallyIntegrable
        (eqf r).continuous x |>.congr
          (ae_of_all _ fun z => one_mul _)
  have al5 : (∫ z, k z) = 1 := by
    change (∫ z, a2Q r (x - z)) = 1
    rw [integral_sub_left_eq_self, k3v hr.1]
  have hui := tXO hu hr.1 x
  have hi : Integrable (fun z => k z * (u z - f x)) := by
    apply (hui.sub (hk.mul_const (f x))).congr
    filter_upwards [] with z
    change u z * k z - k z * f x = _
    ring
  have hid : a7L u r x - f x = ∫ z, k z * (u z - f x) := by
    calc
      _ = (∫ z, u z * k z) - ∫ z, k z * f x := by rw [integral_mul_const, al5, one_mul]; rfl
      _ = ∫ z, u z * k z - k z * f x := (integral_sub hui (hk.mul_const _)).symm
      _ = _ := integral_congr_ae (ae_of_all _ fun z => by ring)
  have hbound : ∀ᵐ z ∂volume, ‖k z * (u z - f x)‖ ≤ k z * (ε / 2) := by
    filter_upwards [heq'] with z hz
    by_cases hkz : k z = 0
    · simp only [hkz, zero_mul, norm_zero, le_refl]
    have hdist : dist x z ≤ r := by
      exact mem_closedBall_zero_iff.mp (gs3 hr.1 hkz)
    have hx' : x ∈ closedBall p (2 * R) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)
    have hz' : z ∈ closedBall p (2 * R) := by
      apply mem_closedBall.mpr
      have hxp := mem_ball.mp hx
      calc
        dist z p ≤ dist z x + dist x p := dist_triangle _ _ _
        _ ≤ 2 * R := by rw [dist_comm z x]; linarith
    rw [hz (hsub hz'), norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (jsG r (x - z))]
    apply mul_le_mul_of_nonneg_left _ (jsG r (x - z))
    exact (lZ z hz' x hx' (by simpa only [dist_comm] using hdist.trans_lt hrδ)).le
  have hnorm : ‖a7L u r x - f x‖ ≤ ε / 2 := by
    rw [hid]
    calc
      _ ≤ ∫ z, ‖k z * (u z - f x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, k z * (ε / 2) := integral_mono_ae hi.norm (hk.mul_const _) hbound
      _ = ε / 2 := by rw [integral_mul_const, al5, one_mul]
  rw [dist_comm, dist_eq_norm]
  exact hnorm.trans_lt (half_lt_self hε)
private noncomputable def gtr (v : Fin 2 → ℝ) : aW →L[ℝ] ℝ :=
  v 0 • EuclideanSpace.proj 0 + v 1 • EuclideanSpace.proj 1
private theorem t3C
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    {r : ℝ} (hr : 0 < r) (x : aW) :
    fderiv ℝ (a7L u r) x = gtr (fun i => a7L (d i) r x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have heq := onF u d hw hr x i
  have hi : (∫ z, a2Q r (x - z) * d i z) = a7L (d i) r x :=
    integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [heq, hi]
  fin_cases i <;> simp [gtr, EuclideanSpace.basisFun_apply]
theorem t2m
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    {U : Set aW} (hU : IsOpen U) (f : aW → ℝ) (g : Fin 2 → aW → ℝ)
    (hf : Qb f U) (hg : ∀ i, Qb (g i) U)
    (huf : (u : aW → ℝ) =ᵐ[volume.restrict U] f)
    (hdg : ∀ i, (d i : aW → ℝ) =ᵐ[volume.restrict U] g i) :
    Qn ℝ 1 f U ∧ ∀ x ∈ U, ∀ i : Fin 2,
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i) = g i x := by
  let D := fun x => gtr (fun i => g i x)
  have hD : Qb D U := (hg 0).smul continuousOn_const |>.add
    ((hg 1).smul continuousOn_const)
  have hdiff : ∀ p ∈ U, Jc f (D p) p := by
    intro p hp
    obtain ⟨s, hs, hps⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
    let R := s / 4
    have hR : 0 < R := by dsimp only [R]; positivity
    have hsub : closedBall p (2 * R) ⊆ U :=
      (closedBall_subset_ball (by dsimp only [R]; linarith)).trans hps
    have hu := (Lp.memLp u).locallyIntegrable (by norm_num)
    have hval := op9 hu hU hf huf hR hsub
    have jU (i : Fin 2) := op9
      ((Lp.memLp (d i)).locallyIntegrable (by norm_num)) hU (hg i) (hdg i) hR hsub
    let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
    have hr0 : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall hr⟩
    have t3D : ∀ x ∈ ball p R, Tendsto (fun n => a7L u (r n) x) atTop (𝓝 (f x)) :=
      fun x hx => (hval.tendsto_at hx).comp hr0
    have oR : Qx (fun n x =>
        fderiv ℝ (a7L u (r n)) x) D atTop (ball p R) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      let B : ℝ := 1 + ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0‖ +
        ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1‖
      have hB : 0 < B := by dsimp only [B]; positivity
      have he : 0 < ε / (2 * B) := div_pos hε (by positivity)
      have h0 := hr0.eventually (Metric.tendstoUniformlyOn_iff.mp (jU 0) _ he)
      have h1 := hr0.eventually (Metric.tendstoUniformlyOn_iff.mp (jU 1) _ he)
      filter_upwards [h0, h1] with n hn0 hn1 x hx
      rw [dist_comm, dist_eq_norm, t3C u d hw (hr n) x]
      have heq : gtr (fun i => a7L (d i) (r n) x) - D x =
          (a7L (d 0) (r n) x - g 0 x) • EuclideanSpace.proj 0 +
          (a7L (d 1) (r n) x - g 1 x) • EuclideanSpace.proj 1 := by
        dsimp only [gtr, D]
        module
      rw [heq]
      have hb0 : |a7L (d 0) (r n) x - g 0 x| ≤ ε / (2 * B) := by
        simpa only [Real.dist_eq, abs_sub_comm] using (hn0 x hx).le
      have hb1 : |a7L (d 1) (r n) x - g 1 x| ≤ ε / (2 * B) := by
        simpa only [Real.dist_eq, abs_sub_comm] using (hn1 x hx).le
      apply (norm_add_le _ _).trans_lt
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hbound := add_le_add
        (mul_le_mul_of_nonneg_right hb0
          (norm_nonneg (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)))
        (mul_le_mul_of_nonneg_right hb1
          (norm_nonneg (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)))
      have xg : ε / (2 * B) *
          (‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0‖ +
            ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1‖) < ε := by
        dsimp only [B] at hB ⊢
        rw [div_mul_eq_mul_div]
        apply (div_lt_iff₀ (by positivity)).mpr
        nlinarith [norm_nonneg (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0),
          norm_nonneg (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)]
      exact hbound.trans_lt (by simpa only [mul_add] using xg)
    apply hasFDerivAt_of_tendstoUniformlyOn isOpen_ball oR
      (fun n x _ => ?_) t3D (mem_ball_self hR)
    exact ((on0 hu (hr n) x).comp x
      ((contDiffAt_const (c := r n)).prodMk contDiffAt_id)).differentiableAt
      (by simp) |>.hasFDerivAt
  constructor
  · rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hD.congr (fun x hx => (hdiff x hx).fderiv)
  · intro x hx i
    rw [(hdiff x hx).fderiv]
    fin_cases i <;> simp [D, gtr, EuclideanSpace.basisFun_apply]
end PoincareMT.avb
end
section
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
theorem onJ : ∃ B : ℝ, 0 < B ∧ ∀ z, dmf z ≤ B := by
  have hc : Qd dmf :=
    b99.fJg (by norm_num : (0 : ℝ) < 1)
  obtain ⟨z0, hz0⟩ := hc.exists_forall_ge_of_hasCompactSupport
    (b99.fJh
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨1 + |dmf z0|, by positivity, fun z => ?_⟩
  exact (hz0 z).trans (by linarith [le_abs_self (dmf z0)])
theorem onG {B : ℝ} (hB : ∀ z, dmf z ≤ B)
    {r : ℝ} (hr : 0 < r) (x : aW) {f : aW → ℝ}
    (hf : MemLp f 2 (volume.restrict (closedBall x r))) :
    a7L f r x ^ 2 ≤ B * r⁻¹ ^ 2 * ∫ z in closedBall x r, f z ^ 2 := by
  let : IsFiniteMeasure (volume.restrict (closedBall x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x r).measure_lt_top⟩
  let w : aW → ℝ := fun z => a2Q r (x - z)
  have hc : Continuous w := (eqf r).continuous.comp (by fun_prop)
  have hz (z : aW) (h : z ∉ closedBall x r) : w z = 0 := by
    by_contra hne
    apply h
    rw [mem_closedBall_iff_norm']
    exact mem_closedBall_zero_iff.mp (gs3 hr hne)
  have hw : IntegrableOn w (closedBall x r) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall x r)
  have hf1 : IntegrableOn f (closedBall x r) := hf.integrable (by norm_num)
  have hf2 : IntegrableOn (fun z => f z ^ 2) (closedBall x r) := hf.integrable_sq
  have hfw : IntegrableOn (fun z => f z * w z) (closedBall x r) :=
    hf1.mul_continuousOn hc.continuousOn (isCompact_closedBall x r)
  have onR : IntegrableOn (fun z => f z ^ 2 * w z) (closedBall x r) :=
    hf2.mul_continuousOn hc.continuousOn (isCompact_closedBall x r)
  have al5 : (∫ z in closedBall x r, w z) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    change (∫ z, a2Q r (x - z)) = 1
    rw [integral_sub_left_eq_self, k3v hr]
  have hav : a7L f r x = ∫ z in closedBall x r, f z * w z := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z h => by rw [hz z h, mul_zero])
  have hcs := gsR
    (mu := volume.restrict (closedBall x r))
    (ae_of_all _ (fun z => jsG r (x - z))) hw hfw onR
  rw [al5, one_mul] at hcs
  have hbound : (∫ z in closedBall x r, f z ^ 2 * w z) ≤
      B * r⁻¹ ^ 2 * ∫ z in closedBall x r, f z ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae onR (hf.integrable_sq.const_mul _)
    filter_upwards with z
    have hwz : w z ≤ B * r⁻¹ ^ 2 := by
      change r⁻¹ ^ 2 * dmf (r⁻¹ • (x - z)) ≤ _
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (hB (r⁻¹ • (x - z))) (sq_nonneg r⁻¹)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hwz (sq_nonneg (f z))
  rw [hav]
  exact hcs.trans hbound
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
universe u
namespace PoincareMT.aLT
private theorem onP {E : Type*} [Qm E]
    [Qu ℝ E] {K : Set aW} (hK : Qr K)
    {f : aW → E} (hf : Qb f K) : MemLp f 2 (volume.restrict K) := by
  have hm : AEStronglyMeasurable f (volume.restrict K) :=
    hf.aestronglyMeasurable hK.measurableSet
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    ((hf.norm.pow 2).integrableOn_compact hK)
theorem jsD {U : Set aW} (hU : IsOpen U)
    {f : aW → ℝ} (hf : Qn ℝ 1 f U)
    (test : 𝓢(aW, ℝ)) (hc : Jb test) (hs : tsupport test ⊆ U)
    (v : aW) :
    IntegrableOn (fun z => fderiv ℝ f z v * test z) U ∧
      IntegrableOn (fun z => f z * fderiv ℝ test z v) U ∧
      (∫ z in U, fderiv ℝ f z v * test z) =
        -(∫ z in U, f z * fderiv ℝ test z v) := by
  have hD : Qb (fun z => fderiv ℝ f z v) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have dzR : Qd (fun z => fderiv ℝ test z v) :=
    ((test.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have tWO : tsupport (fun z => fderiv ℝ test z v) ⊆ tsupport test :=
    tsupport_fderiv_apply_subset ℝ v
  have hI1 : Integrable (fun z => fderiv ℝ f z v * test z) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right _ _).trans (subset_tsupport test))).mp
    exact ((hD.mono hs).mul test.continuous.continuousOn).integrableOn_compact hc
  have hI2 : Integrable (fun z => f z * fderiv ℝ test z v) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right _ _).trans ((subset_tsupport _).trans tWO))).mp
    exact ((hf.continuousOn.mono hs).mul dzR.continuousOn).integrableOn_compact hc
  have hI0 : Integrable (fun z => f z * test z) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right _ _).trans (subset_tsupport test))).mp
    exact ((hf.continuousOn.mono hs).mul test.continuous.continuousOn).integrableOn_compact hc
  have hw := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI1 hI2 hI0
    (fun z hz => ((hf z (hs hz)).contDiffAt (hU.mem_nhds (hs hz))).differentiableAt one_ne_zero)
    (fun z _ => test.differentiableAt (x := z))
  refine ⟨hI1.integrableOn, hI2.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hs hm)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [fderiv_of_notMem_tsupport ℝ (fun hm => hz (hs hm)), zero_apply, mul_zero])]
  linarith only [hw]
def tWP {M : Type u} {N : ℕ} (e : M → Qa ℝ (Fin N))
    {U : Set aW} (hU : IsOpen U) (q : aW → M)
    (hq : Qn ℝ 1 (e ∘ q) U) : atO e U where
  value := q
  derivative i z := fderiv ℝ (e ∘ q) z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  bmw K hK hKU := onP hK (hq.continuousOn.mono hKU)
  a0B i K hK hKU := onP hK
    (((hq.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hKU)
  aUg test hc hs i j := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ i
    let f := fun z => e (q z) j
    have hf : Qn ℝ 1 f U :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hq
    have hd (z : aW) (hz : z ∈ U) :
        fderiv ℝ f z b = (fderiv ℝ (e ∘ q) z b) j := by
      have hh := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z
        (((hq z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
      exact congrArg (fun L => L b) hh.fderiv
    have hw := (jsD hU hf test hc hs b).2.2
    calc
      _ = ∫ z in U, fderiv ℝ f z b * test z := by
        apply setIntegral_congr_fun hU.measurableSet
        intro z hz
        change test z * (fderiv ℝ (e ∘ q) z b) j = fderiv ℝ f z b * test z
        rw [hd z hz, mul_comm]
      _ = -(∫ z in U, f z * fderiv ℝ test z b) := hw
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact ae_of_all _ fun z => mul_comm _ _
theorem jsE {M : Type u} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (hU : IsOpen U) (F : atO e U) (q : aW → M)
    (hq : Qn ℝ 1 (e ∘ q) U)
    (hvalue : (fun z => e (q z)) =ᵐ[volume.restrict U] fun z => e (F.value z))
    (i : Fin 2) :
    (fun z => fderiv ℝ (e ∘ q) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      =ᵐ[volume.restrict U] F.derivative i :=
  jsF hU (tWP e hU q hq) F hvalue i
end PoincareMT.aLT
end
end
section
noncomputable section
open Set Metric MeasureTheory
open scoped Topology ContDiff SchwartzMap
namespace PoincareMT.aLT
def bSw {N : ℕ} (X : aW → Qa ℝ (Fin N))
    (V : Qa ℝ (Fin N) → Qa ℝ (Fin N))
    (φ : 𝓢(aW, ℝ)) (t : ℝ) (z : aW) : Qa ℝ (Fin N) :=
  X z + t • (φ z • V (X z))
def aTj {N : ℕ} (X : aW → Qa ℝ (Fin N))
    (A : Fin 2 → aW → Qa ℝ (Fin N))
    (V : Qa ℝ (Fin N) → Qa ℝ (Fin N))
    (φ : 𝓢(aW, ℝ)) (t : ℝ) (i : Fin 2) (z : aW) :
    Qa ℝ (Fin N) :=
  A i z + t • (φ z • fderiv ℝ V (X z) (A i z) +
    fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) • V (X z))
def onK {N : ℕ} {S : Set aW}
    (X : atO (fun y : Qa ℝ (Fin N) => y) S)
    (hS : IsOpen S) (x : aW) {R : ℝ} (hR : 0 ≤ R)
    (hRS : closedBall x R ⊆ S)
    (V : Qa ℝ (Fin N) → Qa ℝ (Fin N))
    (hV : Qf ℝ 1 V) (C : NNReal) (hC : ∀ y, ‖fderiv ℝ V y‖ ≤ (C : ℝ))
    (φ : 𝓢(aW, ℝ)) (hc : Jb φ) (hs : tsupport φ ⊆ ball x R)
    (t : ℝ) : atO (fun y : Qa ℝ (Fin N) => y) (ball x R) :=
  tXS (restrict_map X (ball_subset_closedBall.trans hRS))
    (gs0 X hS x hR hRS V hV C hC) φ hc hs t
theorem k3m {N : ℕ} {S : Set aW}
    (X : aW → Qa ℝ (Fin N))
    (V : Qa ℝ (Fin N) → Qa ℝ (Fin N))
    (hV : Qd V) (φ : 𝓢(aW, ℝ)) (hc : Jb φ)
    (a : Qa ℝ (Fin N)) {ε : ℝ} (hε : 0 < ε)
    (hX : MapsTo X S (ball a (ε / 2))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      MapsTo (bSw X V φ t) S (ball a ε) := by
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuous φ.continuous
  obtain ⟨L, hL⟩ := (isCompact_closedBall a (ε / 2)).exists_bound_of_continuousOn hV.continuousOn
  let B := max K 0 * max L 0
  have hB : 0 ≤ B := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  obtain ⟨δ, hδ, hδB⟩ := exists_pos_mul_lt (half_pos hε) B
  refine ⟨δ, hδ, ?_⟩
  intro t ht z hz
  have hXz := hX hz
  have hφ : ‖φ z‖ ≤ max K 0 := (hK z).trans (le_max_left _ _)
  have hVz : ‖V (X z)‖ ≤ max L 0 :=
    (hL (X z) (ball_subset_closedBall hXz)).trans (le_max_left _ _)
  have cYs : ‖t • (φ z • V (X z))‖ ≤ B * |t| := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |t| * (max K 0 * max L 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hφ hVz (norm_nonneg _) (le_max_right _ _))
          (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hpε : ‖t • (φ z • V (X z))‖ < ε / 2 :=
    cYs.trans_lt ((mul_le_mul_of_nonneg_left ht.le hB).trans_lt hδB)
  have hd : dist (bSw X V φ t z) (X z) = ‖t • (φ z • V (X z))‖ := by
    simp only [dist_eq_norm, bSw, add_sub_cancel_left]
  have htri := dist_triangle (bSw X V φ t z) (X z) a
  rw [hd] at htri
  change dist (bSw X V φ t z) a < ε
  have hxε : dist (X z) a < ε / 2 := hXz
  linarith
end PoincareMT.aLT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Topology SchwartzMap ContDiff InnerProductSpace
namespace PoincareMT
noncomputable def aER : Measure aW :=
  (volume.restrict (Icc (-Real.pi) Real.pi)).map Proofs.lT.lO
noncomputable def a5q :
    Lp ℝ 2 aER →ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi)) :=
  bg2.h5I Proofs.lT.lO
    Proofs.lT.aDi.continuous.measurable.aemeasurable
theorem d6a (b : Lp ℝ 2 aER) :
    a5q b =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => b (Proofs.lT.lO t) :=
  bg2.opb _ _ b
theorem k4k (b : C(q9, ℝ)) :
    ∃ B : Lp ℝ 2 aER,
      a5q B =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
        fun t => b ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩ := by
  have hs : IsClosed {z : aW | ‖z‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' hs.isClosedEmbedding_subtypeVal b
  have hA := Proofs.lT.aDi.continuous
  have aCX : MemLp (fun t => F (Proofs.lT.lO t)) 2
      (volume.restrict (Icc (-Real.pi) Real.pi)) := by
    exact (memLp_two_iff_integrable_sq (F.continuous.comp hA).aestronglyMeasurable).mpr
      (((F.continuous.comp hA).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  have opc : MemLp F 2 aER :=
    (memLp_map_measure_iff F.continuous.aestronglyMeasurable hA.measurable.aemeasurable).mpr
      aCX
  refine ⟨opc.toLp F, ?_⟩
  apply (d6a _).trans
  have hae := ae_of_ae_map hA.measurable.aemeasurable opc.coeFn_toLp
  filter_upwards [hae] with t ht
  rw [ht]
  exact congrFun hF ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩
private theorem opd :
    ∀ᵐ z ∂aER, ‖z‖ = 1 := by
  apply (ae_map_iff
    Proofs.lT.aDi.continuous.measurable.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact ae_of_all _ Proofs.lT.amC
private theorem t0L (b : Lp ℝ 2 aER)
    (test : 𝓢(aW, ℝ)) (i : Fin 2) :
    (∫ t in Icc (-Real.pi) Real.pi,
      a5q b t * b5r test i t) =
        ∫ z, b z * (test z * z i) ∂aER := by
  have hm : AEStronglyMeasurable (fun z : aW => b z * (test z * z i))
      aER :=
    (Lp.memLp b).1.mul
      ((test.continuous.mul (EuclideanSpace.proj i).continuous).aestronglyMeasurable)
  calc
    _ = ∫ t in Icc (-Real.pi) Real.pi, b (Proofs.lT.lO t) *
        (test (Proofs.lT.lO t) * Proofs.lT.lO t i) := by
      apply integral_congr_ae
      filter_upwards [d6a b] with t ht
      simp only [ht, b5r]
    _ = _ := (integral_map
      Proofs.lT.aDi.continuous.measurable.aemeasurable hm).symm
theorem t0M
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b c : Lp ℝ 2 aER}
    (hb : bvq u d (a5q b))
    (hc : bvq u d (a5q c)) : b = c := by
  let : IsFiniteMeasure aER := by
    unfold aER
    infer_instance
  have hi : Integrable (fun z => b z - c z) aER :=
    (MemLp.integrable (by norm_num) (Lp.memLp b)).sub
      (MemLp.integrable (by norm_num) (Lp.memLp c))
  have hzero : ∀ᵐ z ∂aER, b z - c z = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
    intro g hg hgs
    let φ := hgs.toSchwartzMap hg
    let ψ (i : Fin 2) := SchwartzMap.smulLeftCLM ℝ (EuclideanSpace.proj i) φ
    have hψ (i : Fin 2) (z : aW) : ψ i z = z i * g z := by
      simp only [ψ, SchwartzMap.smulLeftCLM_apply_apply
        (EuclideanSpace.proj i).hasTemperateGrowth, smul_eq_mul]
      rfl
    have af3 (i : Fin 2) : MemLp (fun z : aW => ψ i z * z i) 2
        aER := by
      apply MemLp.of_bound
        (((ψ i).continuous.mul (EuclideanSpace.proj i).continuous).aestronglyMeasurable)
        (SchwartzMap.seminorm ℝ 0 0 (ψ i))
      filter_upwards [opd] with z hz
      change ‖ψ i z * z i‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ ‖ψ i z‖ * 1 := mul_le_mul_of_nonneg_left
          ((PiLp.norm_apply_le z i).trans_eq hz) (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact (ψ i).norm_le_seminorm ℝ z
    have hpair (i : Fin 2) :
        (∫ z, (b z - c z) * (ψ i z * z i) ∂aER) = 0 := by
      have h1 := k4l hb (ψ i) i
      have h2 := k4l hc (ψ i) i
      rw [t0L] at h1 h2
      have hib := (Lp.memLp b).integrable_mul (af3 i)
      have hic := (Lp.memLp c).integrable_mul (af3 i)
      change Integrable (fun z => b z * (ψ i z * z i)) aER at hib
      change Integrable (fun z => c z * (ψ i z * z i)) aER at hic
      simp_rw [sub_mul]
      rw [integral_sub hib hic, sub_eq_zero]
      exact h1.symm.trans h2
    have t0N (i : Fin 2) : Integrable
        (fun z => (b z - c z) * (ψ i z * z i)) aER := by
      exact ((Lp.memLp b).sub (Lp.memLp c)).integrable_mul (af3 i)
    have hsum := congrArg (fun k : Fin 2 → ℝ => ∑ i, k i) (funext hpair)
    simp only [Finset.sum_const_zero] at hsum
    rw [← integral_finsetSum _ fun i _ => t0N i] at hsum
    apply Eq.trans _ hsum
    apply integral_congr_ae
    filter_upwards [opd] with z hz
    have hs : ∑ i : Fin 2, (z i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hz, one_pow]
    simp only [hψ, Fin.sum_univ_two, smul_eq_mul] at hs ⊢
    linear_combination -(g z * (b z - c z)) * hs
  apply Lp.ext
  exact hzero.mono fun _ hz => sub_eq_zero.mp hz
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Topology SchwartzMap LineDeriv InnerProductSpace ContDiff ENNReal
namespace PoincareMT
private theorem k4o
    (u : Lp ℝ 2 (volume.restrict n7))
    (v : Lp ℝ 2 (volume : Measure aW)) (f : aW → ℝ)
    (hv : v =ᵐ[volume] n7.indicator f) {C : ℝ}
    (hbound : ∀ᵐ z ∂volume.restrict n7, ‖f z‖ ≤ C * ‖u z‖) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hZ : MemLp (n7.indicator (u : aW → ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict
      (show MeasurableSet n7 from measurableSet_closedBall)).mpr (Lp.memLp u)
  let Z := hZ.toLp (n7.indicator (u : aW → ℝ))
  have hnorm : ‖Z‖ = ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict
      (show MeasurableSet n7 from measurableSet_closedBall), Lp.norm_def]
  rw [← hnorm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hv, hZ.coeFn_toLp, (ae_restrict_iff'
    (show MeasurableSet n7 from measurableSet_closedBall)).mp hbound] with z hz hZz hb
  rw [hz, hZz]
  by_cases hs : z ∈ n7
  · simpa only [indicator_of_mem hs] using hb hs
  · simp only [indicator_of_notMem hs, norm_zero, mul_zero, le_refl]
private theorem t1k
    (u : Lp ℝ 2 (volume.restrict n7))
    (d : Fin 2 → Lp ℝ 2 (volume.restrict n7))
    (θ : 𝓢(aW, ℝ)) (U : Lp ℝ 2 (volume : Measure aW))
    (D : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (hU : U =ᵐ[volume] n7.indicator (fun z => θ z * u z))
    (hD : ∀ i, D i =ᵐ[volume] n7.indicator (fun z => θ z * d i z +
      fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * u z))
    (hθ : ∀ z, |θ z| ≤ 1) {B : ℝ}
    (hθD : ∀ i z, |fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ B) :
    ‖U‖ ≤ ‖u‖ ∧ ∀ i, ‖D i‖ ≤ ‖d i‖ + B * ‖u‖ := by
  have jfG (z : aW) : ‖θ z‖ ≤ 1 := hθ z
  have fEx := k4o u U _ hU (C := 1)
    (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (jfG z) (norm_nonneg _))
  refine ⟨by simpa only [one_mul] using fEx, ?_⟩
  intro i
  let e := EuclideanSpace.basisFun (Fin 2) ℝ i
  have hf : MemLp (fun z => θ z * d i z) 2 (volume.restrict n7) :=
    (Lp.memLp (d i)).mul' ((θ.memLp ∞ volume).restrict n7)
  have hg : MemLp (fun z => fderiv ℝ θ z e * u z) 2 (volume.restrict n7) :=
    (Lp.memLp u).mul' (((∂_{e} θ).memLp ∞ volume).restrict n7)
  have hF := (memLp_indicator_iff_restrict
    (show MeasurableSet n7 from measurableSet_closedBall)).mpr hf
  have hG := (memLp_indicator_iff_restrict
    (show MeasurableSet n7 from measurableSet_closedBall)).mpr hg
  let F := hF.toLp (n7.indicator (fun z => θ z * d i z))
  let G := hG.toLp (n7.indicator (fun z => fderiv ℝ θ z e * u z))
  have hsplit : D i = F + G := by
    apply Lp.ext
    filter_upwards [hD i, hF.coeFn_toLp, hG.coeFn_toLp, Lp.coeFn_add F G]
      with z hd hf hg hs
    rw [hd, hs, Pi.add_apply, hf, hg]
    by_cases hz : z ∈ n7
    · simp only [indicator_of_mem hz, e]
    · simp only [indicator_of_notMem hz, add_zero]
  have bEy := k4o (d i) F _ hF.coeFn_toLp (C := 1)
    (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (jfG z) (norm_nonneg _))
  have buS := k4o u G _ hG.coeFn_toLp (C := B)
    (ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hθD i z) (norm_nonneg _))
  rw [hsplit]
  simpa only [one_mul] using (norm_add_le F G).trans (add_le_add bEy buS)
theorem t1l {I : Type*}
    (u : I → Lp ℝ 2 (volume.restrict n7))
    (d : I → Fin 2 → Lp ℝ 2 (volume.restrict n7))
    (b : I → Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (htrace : ∀ n, bvq (u n) (d n) (b n))
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hvalue : ∀ n, ∀ᵐ z ∂volume.restrict n7, ‖u n z‖ ≤ C)
    (hderiv : ∀ n i, ‖d n i‖ ≤ D) : TotallyBounded (range u) := by
  classical
  let mu : Measure aW := volume.restrict n7
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall (0 : aW) 1).measure_lt_top.ne
  have hconst : MemLp (fun _ : aW => C) 2 mu := memLp_const C
  let R : ℝ := ‖hconst.toLp (fun _ => C)‖
  have hR : 0 ≤ R := norm_nonneg _
  have huR (n : I) : ‖u n‖ ≤ R := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hvalue n, hconst.coeFn_toLp] with z hz hc
    simpa only [hc, Real.norm_eq_abs, abs_of_nonneg hC] using hz
  apply Metric.t1m
  intro eps oQ
  obtain ⟨theta, t1n, cQ⟩ :=
    ContDiffBump.t1o (E := aW) volume
      (eps := eps ^ 2 / (C ^ 2 + 1)) (by positivity)
  let θ : 𝓢(aW, ℝ) := theta.hasCompactSupport.toSchwartzMap theta.contDiff
  have hsupport : tsupport θ ⊆ ball (0 : aW) 1 := by
    change tsupport theta ⊆ _
    rw [theta.tsupport_eq]
    exact closedBall_subset_ball t1n
  have hθ (z : aW) : |θ z| ≤ 1 := by
    change |theta z| ≤ 1
    rw [abs_of_nonneg theta.nonneg]
    exact theta.le_one
  obtain ⟨B0, hB0⟩ := (theta.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((theta.contDiff : Qf ℝ 1 theta).continuous_fderiv one_ne_zero)
  let B := max B0 0
  have hB : 0 ≤ B := le_max_right _ _
  have hθD (i : Fin 2) (z : aW) :
      |fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ B := by
    change ‖fderiv ℝ theta z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ B
    apply ((fderiv ℝ theta z).le_opNorm _).trans
    rw [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one]
    exact (hB0 z).trans (le_max_left _ _)
  choose U G hU hG hpair using fun n => ooZ (htrace n) θ hsupport
  have aq1 (n : I) := t1k (u n) (d n) θ (U n) (G n)
    (hU n) (hG n) hθ hθD
  have t1p : TotallyBounded (range U) := by
    apply h5O.t1q
      theta.hasCompactSupport (R := R) (D := D + B * R) (by positivity)
    · rintro _ ⟨n, rfl⟩
      exact (aq1 n).1.trans (huR n)
    · rintro _ ⟨n, rfl⟩
      refine ⟨G n, ?_, ?_, ?_⟩
      · intro i
        exact ((aq1 n).2 i).trans
          (add_le_add (hderiv n i) (mul_le_mul_of_nonneg_left (huR n) hB))
      · filter_upwards [hU n] with z hz hnot
        rw [hz]
        by_cases aj9 : z ∈ n7
        · rw [indicator_of_mem aj9]
          change theta z * u n z = 0
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
        · rw [indicator_of_notMem aj9]
      · intro i test
        have hh := hpair n i test
        rw [bFo.bLz (U n)] at hh
        simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv,
          EuclideanSpace.basisFun_apply] using hh
  let restrict := LpToLpRestrictCLM aW ℝ ℝ volume 2 n7
  let v (n : I) := restrict (U n)
  have htb : TotallyBounded (range v) := by
    simpa only [← range_comp, Function.comp_def, v] using
      t1p.image restrict.uniformContinuous
  refine ⟨v, htb, ?_⟩
  intro n
  have hv : v n =ᵐ[mu] fun z => θ z * u n z := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ n7 (U n),
      ae_restrict_of_ae (hU n), ae_restrict_mem measurableSet_closedBall] with z hz hu aj9
    rw [hz, hu, indicator_of_mem aj9]
  have k4q : AEStronglyMeasurable θ mu := θ.continuous.aestronglyMeasurable
  have k4r : ∀ᵐ z ∂mu, |θ z| ≤ 1 := ae_of_all _ hθ
  have k4s : v n = ((Lp.memLp (u n)).jta k4q k4r).toLp
      (fun z => θ z • u n z) := by
    apply Lp.ext
    exact hv.trans ((Lp.memLp (u n)).jta k4q k4r).coeFn_toLp.symm
  have zL := Lp.t1r (u n) k4q k4r hC (hvalue n)
  rw [← k4s] at zL
  have hnonneg : 0 ≤ ∫ z in n7, (1 - θ z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have aEn := (lt_div_iff₀ (show 0 < C ^ 2 + 1 by positivity)).mp cQ
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) oQ.le).mp
  change ‖u n - v n‖ ^ 2 ≤ C ^ 2 * ∫ z in n7, (1 - θ z) ^ 2 at zL
  change (∫ z in n7, (1 - θ z) ^ 2) * (C ^ 2 + 1) < eps ^ 2 at aEn
  nlinarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Topology SchwartzMap ENNReal
namespace PoincareMT
private theorem opv {r : ℝ} (hr : 1 / 2 ≤ r) :
    (volume.restrict n7).map (fun z : aW => r • z) ≤
      (4 : ℝ≥0∞) • (volume : Measure aW) := by
  have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
  apply (Measure.map_mono Measure.restrict_le_self (measurable_const_smul r)).trans
  rw [Measure.map_addHaar_smul volume hrpos.ne']
  have hcoef : ENNReal.ofReal |(r ^ 2)⁻¹| ≤ 4 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
    have hsq : (1 : ℝ) / 4 ≤ r ^ 2 := by nlinarith
    have hi : (r ^ 2)⁻¹ ≤ (4 : ℝ) := by
      rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hrpos)]
      nlinarith
    exact (ENNReal.ofReal_le_ofReal hi).trans_eq (by norm_num)
  apply Measure.le_iff.mpr
  intro s _
  simpa only [Measure.smul_apply, smul_eq_mul,
    finrank_euclideanSpace, Fintype.card_fin] using
      mul_le_mul_of_nonneg_right hcoef (show 0 ≤ volume s from bot_le)
noncomputable def c9K (r : ℝ) (hr : 1 / 2 ≤ r) :
    Lp ℝ 2 (volume : Measure aW) →L[ℝ]
      Lp ℝ 2 (volume.restrict n7) :=
  bg2.b98 (fun z : aW => r • z)
    (measurable_const_smul r).aemeasurable (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
    (opv hr)
theorem h5G (r : ℝ) (hr : 1 / 2 ≤ r)
    (w : Lp ℝ 2 (volume : Measure aW)) :
    c9K r hr w =ᵐ[volume.restrict n7]
      fun z => w (r • z) :=
  bg2.c9E _ _ _ _ w
theorem opw (r : ℝ) (hr : 1 / 2 ≤ r)
    (w : Lp ℝ 2 (volume : Measure aW)) :
    ‖c9K r hr w‖ ≤ 2 * ‖w‖ := by
  have hh := bg2.k4x
    (fun z : aW => r • z) (measurable_const_smul r).aemeasurable
    (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) (opv hr) w
  norm_num [← Real.sqrt_eq_rpow] at hh ⊢
  exact hh
set_option maxHeartbeats 1600000 in
private theorem t1T
    (r : ℕ → ℝ) (hr : ∀ n, 1 / 2 ≤ r n) (bOW : Tendsto r atTop (𝓝 1))
    (f : 𝓢(aW, ℝ)) :
    Tendsto (fun n => c9K (r n) (hr n) (f.toLp 2 volume)) atTop
      (𝓝 (c9K 1 (by norm_num) (f.toLp 2 volume))) := by
  let mu : Measure aW := volume.restrict n7
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall (0 : aW) 1).measure_lt_top.ne
  let U (n : ℕ) := c9K (r n) (hr n) (f.toLp 2 volume)
  let U0 := c9K 1 (by norm_num) (f.toLp 2 volume)
  have hU (n : ℕ) : U n =ᵐ[mu] fun z => f (r n • z) := by
    apply (h5G (r n) (hr n) (f.toLp 2 volume)).trans
    exact ae_restrict_of_ae ((Measure.quasiMeasurePreserving_smul volume
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (hr n)))).ae (f.coeFn_toLp 2 volume))
  have hU0 : U0 =ᵐ[mu] f := by
    have hh := h5G 1 (by norm_num) (f.toLp 2 volume)
    simp only [one_smul] at hh
    exact hh.trans (ae_restrict_of_ae (f.coeFn_toLp 2 volume))
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have hC : 0 ≤ C := apply_nonneg _ _
  have hbound (n : ℕ) (z : aW) :
      ‖(f (r n • z) - f z) ^ 2‖ ≤ (2 * C) ^ 2 := by
    rw [norm_pow]
    have h := (norm_sub_le (f (r n • z)) (f z)).trans
      (add_le_add (f.norm_le_seminorm ℝ _) (f.norm_le_seminorm ℝ _))
    nlinarith [norm_nonneg (f (r n • z) - f z)]
  have hlim : ∀ᵐ z ∂mu, Tendsto (fun n => (f (r n • z) - f z) ^ 2) atTop (𝓝 0) := by
    filter_upwards [] with z
    have hc := (f.continuous.continuousAt.tendsto).comp
      (bOW.smul_const z)
    simpa only [one_smul, sub_self, zero_pow (by decide : 2 ≠ 0), Function.comp_def] using
      (hc.sub_const                               (f z)).pow 2
  have hI := tendsto_integral_of_dominated_convergence (fun _ : aW => (2 * C) ^ 2)
    (fun n => ((f.continuous.comp (continuous_const_smul (r n))).sub f.continuous).pow
      2 |>.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (hbound n)) hlim
  simp only [Pi.pow_apply, Pi.sub_apply, integral_zero] at hI
  have heq (n : ℕ) : ‖U n - U0‖ ^ 2 = ∫ z, (f (r n • z) - f z) ^ 2 ∂mu := by
    rw [bg2.k4u]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U n) U0, hU n, hU0] with z hz hn h0
    simp only [hz, Pi.sub_apply, hn, h0]
  have hn : Tendsto (fun n => ‖U n - U0‖) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hI
    simpa only [integral_zero, ← heq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,
      Function.comp_def] using hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn
theorem oo0
    (r : ℕ → ℝ) (hr : ∀ n, 1 / 2 ≤ r n) (bOW : Tendsto r atTop (𝓝 1))
    (w : Lp ℝ 2 (volume : Measure aW)) :
    Tendsto (fun n => c9K (r n) (hr n) w) atTop
      (𝓝 (c9K 1 (by norm_num) w)) := by
  apply Metric.tendsto_atTop.mpr
  intro eps oQ
  obtain ⟨f, hf⟩ := (SchwartzMap.denseRange_toLpCLM (E := aW) (F := ℝ)
    (μ := volume) (p := 2) (by norm_num)).exists_dist_lt w (by positivity : 0 < eps / 8)
  have b5s := t1T r hr bOW f
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp b5s (eps / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  let T := c9K (r n) (hr n)
  let T0 := c9K 1 (by norm_num)
  have hdist (A : Lp ℝ 2 (volume : Measure aW) →L[ℝ]
      Lp ℝ 2 (volume.restrict n7))
      (hA : ∀ v, ‖A v‖ ≤ 2 * ‖v‖) : dist (A w) (A (f.toLp 2 volume)) < eps / 4 := by
    rw [dist_eq_norm, ← map_sub]
    apply (hA _).trans_lt
    change dist w (f.toLp 2 volume) < eps / 8 at hf
    rw [dist_eq_norm] at hf
    linarith
  have hleft := hdist T (opw _ _)
  have hright := hdist T0 (opw _ _)
  have hmid := hN n hn
  have htri := dist_triangle4 (T w) (T (f.toLp 2 volume))
    (T0 (f.toLp 2 volume)) (T0 w)
  rw [dist_comm (T0 (f.toLp 2 volume)) (T0 w)] at htri
  exact htri.trans_lt (by linarith)
end PoincareMT
end
section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff intervalIntegral
namespace PoincareMT
private theorem t1P
    {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {d : ℕ → Lp ℝ 2 (volume.restrict (Icc a b))}
    {d0 : Lp ℝ 2 (volume.restrict (Icc a b))}
    (hd : Tendsto d atTop (𝓝 d0)) :
    Tendsto (fun n => ∫ x in s..t, d n x) atTop (𝓝 (∫ x in s..t, d0 x)) := by
  have aj4 {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      Tendsto (fun n => ∫ x in s..t, d n x) atTop
        (𝓝 (∫ x in s..t, d0 x)) := by
    let mu := volume.restrict (Icc a b)
    have hfin : mu (Ioc s t) ≠ ⊤ := measure_ne_top _ _
    have hpair (v : Lp ℝ 2 mu) :
        ⟪indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ), v⟫_ℝ =
          ∫ x in s..t, v x := by
      rw [L2.inner_indicatorConstLp_one, intervalIntegral.integral_of_le hst,
        Measure.restrict_restrict_of_subset (show Ioc s t ⊆ Icc a b from
          fun x hx => ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩)]
    have hh : Tendsto (fun n =>
        ⟪indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ), d n⟫_ℝ) atTop
      (𝓝 ⟪indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ), d0⟫_ℝ) :=
      tendsto_const_nhds.inner hd
    simpa only [hpair] using hh
  rcases le_total s t with hst | hts
  · exact aj4 hs ht hst
  · simpa only [← intervalIntegral.integral_symm] using (aj4 ht hs hts).neg
theorem ooR
    {a b : ℝ} (hab : a < b) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Qf ℝ 1 (f n))
    (u d : ℕ → Lp ℝ 2 (volume.restrict (Icc a b)))
    (u0 d0 : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hu : ∀ n, u n =ᵐ[volume.restrict (Icc a b)] f n)
    (hd : ∀ n, d n =ᵐ[volume.restrict (Icc a b)] deriv (f n))
    (hu0 : Tendsto u atTop (𝓝 u0)) (hd0 : Tendsto d atTop (𝓝 d0)) :
    ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v a b ∧
      (v =ᵐ[volume.restrict (Icc a b)] u0) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        v t - v s = ∫ x in s..t, d0 x) ∧
      ∀ t ∈ Icc a b, Tendsto (fun n => f n t) atTop (𝓝 (v t)) := by
  obtain ⟨v, hv, hvu, hvd⟩ :=
    oo7 hab f hf u d u0 d0 hu hd hu0 hd0
  refine ⟨v, hv, hvu, hvd, ?_⟩
  intro t ht
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨σ, hσ, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hu0.comp hns)).exists_seq_tendsto_ae
  have adD : ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun n => f (ns (σ n)) x) atTop (𝓝 (v x)) := by
    filter_upwards [hpoint, ae_all_iff.mpr hu, hvu] with x hx hux hvx
    rw [hvx]
    exact hx.congr (fun n => hux (ns (σ n)))
  have hvol : volume (Icc a b) ≠ 0 := by
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨c, hc, hfc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol adD
  have htail := hns.comp hσ.tendsto_atTop
  have fJc := (t1P hc ht hd0).comp htail
  have avp (n : ℕ) :
      f (ns (σ n)) c + (∫ x in c..t, d (ns (σ n)) x) = f (ns (σ n)) t := by
    have heq : (∫ x in c..t, d (ns (σ n)) x) =
        ∫ x in c..t, deriv (f (ns (σ n))) x := by
      apply intervalIntegral.integral_congr_ae_restrict
      exact ae_restrict_of_ae_restrict_of_subset
        ((uIoc_subset_uIcc).trans (uIcc_subset_Icc hc ht)) (hd (ns (σ n)))
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt]
    · ring
    · intro x _
      exact ((hf (ns (σ n))).differentiable one_ne_zero x).hasDerivAt
    · exact ((hf (ns (σ n))).continuous_deriv (by norm_num)).intervalIntegrable c t
  have hsum : v c + (∫ x in c..t, d0 x) = v t := by
    linarith [hvd c hc t ht]
  have hlim := hfc.add fJc
  rw [hsum] at hlim
  exact ⟨σ, hlim.congr avp⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT.aLT
private theorem opn {N K : ℕ}
    {h : Qa ℝ (Fin N) → Qa ℝ (Fin K)}
    {a : Qa ℝ (Fin N)} (hh : Qp ℝ 1 h a) :
    ∃ (g : Qa ℝ (Fin N) → Qa ℝ (Fin K)) (C : NNReal),
      Qf ℝ 1 g ∧ (∀ y, ‖fderiv ℝ g y‖ ≤ (C : ℝ)) ∧ g =ᶠ[𝓝 a] h := by
  obtain ⟨r, hr, hrc⟩ := Metric.mem_nhds_iff.mp (hh.eventually (by simp))
  let χ : ContDiffBump a :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let g (y : Qa ℝ (Fin N)) := χ y • h y
  have hg : Qf ℝ 1 g := by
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
  have hgc : Jb g := χ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  refine ⟨g, ⟨max C 0, le_max_right _ _⟩, hg, fun y => (hC y).trans (le_max_left _ _), ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  change χ y • h y = h y
  simp only [hy, Pi.one_apply, one_smul]
private theorem t1I {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    {N : ℕ} (e : M → Qa ℝ (Fin N))
    (he : Qs (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p)) (p : M) :
    ∃ (H : Qa ℝ (Fin N) → Qa ℝ (Fin 3))
      (B : Qa ℝ (Fin 3) → Qa ℝ (Fin N)) (CH CB : NNReal),
      Qf ℝ 1 H ∧ Qf ℝ 1 B ∧
      (∀ y, ‖fderiv ℝ H y‖ ≤ (CH : ℝ)) ∧
      (∀ y, ‖fderiv ℝ B y‖ ≤ (CB : ℝ)) ∧
      ∀ᶠ q in 𝓝 p,
        q ∈ (extChartAt (𝓡 3) p).source ∧
        H (e q) = extChartAt (𝓡 3) p q ∧
        B (extChartAt (𝓡 3) p q) = e q ∧
        fderiv ℝ B (extChartAt (𝓡 3) p q) =
          fderiv ℝ (e ∘ (extChartAt (𝓡 3) p).symm) (extChartAt (𝓡 3) p q) := by
  let c := extChartAt (𝓡 3) p
  obtain ⟨L, P, hP0, hP, czK⟩ := jsK e he hinj p
  have hcP : Qp ℝ ∞ (fun y => c (P y)) 0 := by
    have hc : Qq (𝓡 3) (𝓡 3) ∞ c (P 0) :=
      hP0.symm ▸ (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞))
    exact contMDiffAt_iff_contDiffAt.mp (hc.comp 0 hP)
  have hlin : Qp ℝ ∞ (fun y => L (y - e p)) (e p) :=
    L.contDiff.contDiffAt.comp (e p) (contDiffAt_id.sub contDiffAt_const)
  have hh : Qp ℝ 1 (fun y => c (P (L (y - e p)))) (e p) := by
    have k34 : Qp ℝ ∞ (fun y => c (P y)) (L (e p - e p)) := by
      simpa only [sub_self, map_zero] using hcP
    have kL : Qp ℝ ∞ (fun y => c (P (L (y - e p)))) (e p) :=
      ContDiffAt.comp (f := fun y => L (y - e p)) (g := fun y => c (P y)) (e p) k34 hlin
    exact kL.of_le (by simp)
  obtain ⟨H, CH, hH, hHb, aYL⟩ := opn hh
  have k3C : Qq (𝓡 3) (𝓡 3) ∞ c.symm (c p) :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) p (mem_extChartAt_target p)).contMDiffAt
      (extChartAt_target_mem_nhds' (mem_extChartAt_target p))
  have hb : Qp ℝ 1 (e ∘ c.symm) (c p) :=
    (contMDiffAt_iff_contDiffAt.mp (he.contMDiffAt.comp (c p) k3C)).of_le (by simp)
  obtain ⟨B, CB, hB, hBb, aUp⟩ := opn hb
  refine ⟨H, B, CH, CB, hH, hB, hHb, hBb, ?_⟩
  have hce : Qv c p := (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞)).continuousAt
  filter_upwards [he.continuous.continuousAt.eventually aYL, czK,
    hce.eventually aUp.eventually_nhds,
    (isOpen_extChartAt_source (I := 𝓡 3) p).mem_nhds (mem_extChartAt_source p)]
    with q hHq hPq hBq hqs
  change B =ᶠ[𝓝 (c q)] e ∘ c.symm at hBq
  refine ⟨hqs, ?_, ?_, hBq.fderiv_eq⟩
  · rw [hHq, hPq]
  · rw [hBq.eq_of_nhds]
    exact congrArg e (c.left_inv hqs)
set_option maxHeartbeats 1600000 in
theorem tXF {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
    {N : ℕ} (e : M → Qa ℝ (Fin N))
    (he : Qs (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    {S : Set aW} (hS : IsOpen S) (F : atO e S)
    (q : aW → M) (hc : Qb q S)
    (hq : q =ᵐ[volume.restrict S] F.value) {x : aW} (hx : x ∈ S) :
    ∃ R : ℝ, 0 < R ∧ closedBall x R ⊆ S ∧
      ∃ G : atO (fun y : Qa ℝ (Fin 3) => y) (ball x R),
        (∀ z, G.value z = extChartAt (𝓡 3) (q x) (q z)) ∧
        (∀ z ∈ ball x R, q z ∈ (extChartAt (𝓡 3) (q x)).source) ∧
        ∀ i, F.derivative i =ᵐ[volume.restrict (ball x R)] fun z =>
          fderiv ℝ (e ∘ (extChartAt (𝓡 3) (q x)).symm)
            (extChartAt (𝓡 3) (q x) (q z)) (G.derivative i z) := by
  let c := extChartAt (𝓡 3) (q x)
  obtain ⟨H, B, CH, CB, hH, hB, hHb, hBb, hcap⟩ := t1I e he hinj (q x)
  have hqc : Qv q x := hc.continuousAt (hS.mem_nhds hx)
  obtain ⟨η, hη, eql⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hS.mem_nhds hx) (hqc.eventually hcap))
  let R := η / 4
  have hR : 0 < R := by dsimp only [R]; positivity
  have h2η : 2 * R < η := by dsimp only [R]; linarith
  have h2S : closedBall x (2 * R) ⊆ S :=
    fun z hz => (eql ((closedBall_subset_ball h2η) hz)).1
  have gtl (z : aW) (hz : z ∈ closedBall x (2 * R)) :
      q z ∈ c.source ∧ H (e (q z)) = c (q z) ∧ B (c (q z)) = e (q z) ∧
        fderiv ℝ B (c (q z)) = fderiv ℝ (e ∘ c.symm) (c (q z)) :=
    (eql ((closedBall_subset_ball h2η) hz)).2
  have hR2 : closedBall x R ⊆ ball x (2 * R) :=
    closedBall_subset_ball (by linarith)
  have jtc : ball x R ⊆ ball x (2 * R) := ball_subset_closedBall.trans hR2
  have hRS : closedBall x R ⊆ S := hR2.trans (ball_subset_closedBall.trans h2S)
  have hqe : (fun z => e (q z)) =ᵐ[volume.restrict S] fun z => e (F.value z) :=
    hq.mono (fun _ hz => congrArg e hz)
  let Fq := jsY F q hqe
  let G0 := gs0 Fq hS x (by linarith : 0 ≤ 2 * R) h2S H hH CH hHb
  have hG0 : (fun z => c (q z)) =ᵐ[volume.restrict (ball x (2 * R))] G0.value := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact (gtl z (ball_subset_closedBall hz)).2.1.symm
  let G := jsY G0 (fun z => c (q z)) hG0
  let back := gs0 G isOpen_ball x hR.le hR2 B hB CB hBb
  let d6b := restrict_map F (ball_subset_closedBall.trans hRS)
  have wL : (fun z => e (d6b.value z)) =ᵐ[volume.restrict (ball x R)] back.value := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hRS) hqe,
      ae_restrict_mem measurableSet_ball] with z hz hzs
    change e (F.value z) = B (c (q z))
    rw [(gtl z (ball_subset_closedBall (jtc hzs))).2.2.1, hz]
  refine ⟨R, hR, hRS, restrict_map G jtc, fun _ => rfl, ?_, ?_⟩
  · intro z hz
    exact (gtl z (ball_subset_closedBall (jtc hz))).1
  · intro i
    have hd := jsF isOpen_ball d6b back wL i
    filter_upwards [hd, ae_restrict_mem measurableSet_ball] with z hz hzs
    change F.derivative i z = fderiv ℝ (e ∘ c.symm) (c (q z)) (G.derivative i z)
    change F.derivative i z = fderiv ℝ B (c (q z)) (G.derivative i z) at hz
    rw [hz, (gtl z (ball_subset_closedBall (jtc hzs))).2.2.2]
end PoincareMT.aLT
end
end
section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace PoincareMT
theorem eL9
    {X Y : Type*} [Qy X] [Qy Y]
    {mu : Measure X} {nu : Measure Y} [SFinite mu] [SFinite nu]
    {u : ℕ → Lp ℝ 2 (mu.prod nu)} {u0 : Lp ℝ 2 (mu.prod nu)}
    (hconv : Tendsto u atTop (𝓝 u0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂mu,
      ∃ (hx : ∀ n, MemLp (fun y => u (σ n) (x, y)) 2 nu)
        (hx0 : MemLp (fun y => u0 (x, y)) 2 nu),
        Tendsto (fun n => (hx n).toLp (fun y => u (σ n) (x, y))) atTop
          (𝓝 (hx0.toLp (fun y => u0 (x, y)))) := by
  let err (n : ℕ) (x : X) := ∫ y, (u n (x, y) - u0 (x, y)) ^ 2 ∂nu
  have hsq (n : ℕ) : Integrable
      (fun p : X × Y => (u n p - u0 p) ^ 2) (mu.prod nu) :=
    ((Lp.memLp (u n)).sub (Lp.memLp u0)).integrable_sq
  have zL (n : ℕ) : Integrable (err n) mu := (hsq n).integral_prod_left
  have hnonneg (n : ℕ) (x : X) : 0 ≤ err n x :=
    integral_nonneg (fun _ => sq_nonneg _)
  let e (n : ℕ) : Lp ℝ 1 mu := (zL n).toL1 (err n)
  have hnorm (n : ℕ) : ‖e n‖ = ‖u n - u0‖ ^ 2 := by
    rw [L1.norm_eq_integral_norm]
    have heq : (∫ x, ‖e n x‖ ∂mu) = ∫ x, err n x ∂mu := by
      apply integral_congr_ae
      filter_upwards [(zL n).coeFn_toL1] with x hx
      rw [hx, Real.norm_eq_abs, abs_of_nonneg (hnonneg n x)]
    rw [heq, ← integral_prod _ (hsq n), Lp.dzQ]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u n) u0] with p hp
    simp only [hp, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have t0w : Tendsto e atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero, hnorm, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      ((hconv.sub                                                   (tendsto_const_nhds (x := u0))).norm.pow 2)
  obtain ⟨σ, hσ, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp t0w).exists_seq_tendsto_ae
  have t0x : ∀ᵐ x ∂mu, Tendsto (fun n => err (σ n) x) atTop (𝓝 0) := by
    filter_upwards [hpoint, ae_all_iff.mpr (fun n => (zL n).coeFn_toL1),
      Lp.coeFn_zero ℝ 1 mu] with x hx he hz
    rw [hz] at hx
    exact hx.congr (fun n => he (σ n))
  have hmem (v : Lp ℝ 2 (mu.prod nu)) :
      ∀ᵐ x ∂mu, MemLp (fun y => v (x, y)) 2 nu := by
    filter_upwards [(Lp.memLp v).integrable_sq.prod_right_ae] with x hx
    have hm : StronglyMeasurable (fun y => v (x, y)) :=
      (Lp.stronglyMeasurable v).comp_measurable measurable_prodMk_left
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hx
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [t0x, ae_all_iff.mpr (fun n => hmem (u n)), hmem u0]
    with x hx hu hu0
  refine ⟨fun n => hu (σ n), hu0, ?_⟩
  have dz0 (n : ℕ) :
      ‖(hu (σ n)).toLp (fun y => u (σ n) (x, y)) -
        hu0.toLp (fun y => u0 (x, y))‖ ^ 2 = err (σ n) x := by
    rw [Lp.dzQ]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hu (σ n)).toLp (fun y => u (σ n) (x, y)))
      (hu0.toLp (fun y => u0 (x, y))), (hu (σ n)).coeFn_toLp, hu0.coeFn_toLp]
      with y hsub hyn hy0
    simp only [hsub, Pi.sub_apply, hyn, hy0, Real.norm_eq_abs, sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have t0y := hx.congr (fun n => (dz0 n).symm)
  have yT := Real.continuous_sqrt.continuousAt.tendsto.comp t0y
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using yT
theorem tXL
    {X : Type*} [Qy X] {mu : Measure X} [SFinite mu]
    {a b : ℝ} (hab : a < b) (f : ℕ → X → ℝ → ℝ)
    (hf : ∀ n x, Qf ℝ 1 (f n x))
    (u d : ℕ → Lp ℝ 2 (mu.prod (volume.restrict (Icc a b))))
    (u0 d0 : Lp ℝ 2 (mu.prod (volume.restrict (Icc a b))))
    (hu : ∀ n, u n =ᵐ[mu.prod (volume.restrict (Icc a b))]
      fun p => f n p.1 p.2)
    (hd : ∀ n, d n =ᵐ[mu.prod (volume.restrict (Icc a b))]
      fun p => deriv (f n p.1) p.2)
    (hu0 : Tendsto u atTop (𝓝 u0)) (hd0 : Tendsto d atTop (𝓝 d0)) :
    ∀ᵐ x ∂mu, ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v a b ∧
      v =ᵐ[volume.restrict (Icc a b)] (fun y => u0 (x, y)) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        v t - v s = ∫ y in s..t, d0 (x, y) := by
  obtain ⟨σ, hσ, hU⟩ := eL9 hu0
  obtain ⟨τ, hτ, hD⟩ :=
    eL9 (hd0.comp hσ.tendsto_atTop)
  have hUf : ∀ᵐ x ∂mu, ∀ n, ∀ᵐ y ∂volume.restrict (Icc a b),
      u n (x, y) = f n x y :=
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_prod (hu n))
  have hDf : ∀ᵐ x ∂mu, ∀ n, ∀ᵐ y ∂volume.restrict (Icc a b),
      d n (x, y) = deriv (f n x) y :=
    ae_all_iff.mpr (fun n => Measure.ae_ae_of_ae_prod (hd n))
  filter_upwards [hU, hD, hUf, hDf] with x hUx hDx t0z t0A
  obtain ⟨hUn, hU0, dzT⟩ := hUx
  obtain ⟨hDn, hD0, dzV⟩ := hDx
  let U (n : ℕ) := (hUn (τ n)).toLp (fun y => u (σ (τ n)) (x, y))
  let D (n : ℕ) := (hDn n).toLp (fun y => d (σ (τ n)) (x, y))
  let U0 := hU0.toLp (fun y => u0 (x, y))
  let D0 := hD0.toLp (fun y => d0 (x, y))
  have t0B (n : ℕ) : U n =ᵐ[volume.restrict (Icc a b)] f (σ (τ n)) x :=
    (hUn (τ n)).coeFn_toLp.trans (t0z (σ (τ n)))
  have hXg (n : ℕ) : D n =ᵐ[volume.restrict (Icc a b)] deriv (f (σ (τ n)) x) :=
    (hDn n).coeFn_toLp.trans (t0A (σ (τ n)))
  obtain ⟨v, fJp, eMa, hvint⟩ := oo7 hab
    (fun n => f (σ (τ n)) x) (fun n => hf (σ (τ n)) x) U D U0 D0
    t0B hXg (dzT.comp hτ.tendsto_atTop) dzV
  refine ⟨v, fJp, eMa.trans hU0.coeFn_toLp, ?_⟩
  intro s hs t ht
  rw [hvint s hs t ht]
  apply intervalIntegral.integral_congr_ae_restrict
  exact ae_restrict_of_ae_restrict_of_subset
    ((uIoc_subset_uIcc).trans (uIcc_subset_Icc hs ht)) hD0.coeFn_toLp
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
private theorem tWh (x y : ℝ) :
    Qh (fun r => g8 r y) (EuclideanSpace.basisFun (Fin 2) ℝ 0) x := by
  have h : Qh (fun r : ℝ => ![r, y]) ![1, 0] x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id x
    · exact hasDerivAt_const x y
  have hh := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt x h
  have heq : EuclideanSpace.basisFun (Fin 2) ℝ 0 = g8 1 0 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply, g8, EuclideanSpace.single]
  rw [heq]
  exact hh
private theorem tWi (x y : ℝ) :
    Qh (g8 x) (EuclideanSpace.basisFun (Fin 2) ℝ 1) y := by
  have h : Qh (fun r : ℝ => ![x, r]) ![0, 1] y := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_const y x
    · exact hasDerivAt_id y
  have hh := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt y h
  have heq : EuclideanSpace.basisFun (Fin 2) ℝ 1 = g8 0 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply, g8, EuclideanSpace.single]
  rw [heq]
  exact hh
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
theorem tVT {c : ℝ → ℝ → M} (hc : aeE F c)
    {s t : ℝ} (has : a < s) (hst : s ≤ t) (htb : t < b) (x y : ℝ) :
    mfderiv (𝓡 2) (𝓡 n) (d52 c s t) (g8 x y)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      jV (fun r => c r (s + (t - s) * Real.smoothTransition y)) x := by
  have hd := tWh x y
  have hdv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun r => g8 r y) x 1 =
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hd.deriv
  have hchain := mfderiv_comp_apply (f := fun r => g8 r y)
    (g := d52 c s t) x
    ((k3j hc has hst htb).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt (1 : ℝ)
  erw [hdv] at hchain
  exact hchain.symm
theorem tVU {c : ℝ → ℝ → M} (hc : aeE F c)
    {s t : ℝ} (has : a < s) (hst : s ≤ t) (htb : t < b) (x y : ℝ) :
    mfderiv (𝓡 2) (𝓡 n) (d52 c s t) (g8 x y)
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      ((t - s) * deriv Real.smoothTransition y) •
        adK F c (s + (t - s) * Real.smoothTransition y) x := by
  let tau : ℝ → ℝ := fun r => s + (t - s) * Real.smoothTransition r
  have kB : tau y ∈ Set.Ioo a b :=
    ⟨has.trans_le (eqa hst y).1, (eqa hst y).2.trans_lt htb⟩
  have hmem : (x, tau y) ∈ (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) :=
    ⟨Set.mem_univ _, kB⟩
  have hY4 : Ql 𝓘(ℝ, ℝ) (𝓡 n) (c x) (tau y) :=
    (((hc.aoa (x, tau y) hmem).contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)).mdifferentiableAt (by simp)).comp _
        ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have htd := Real.onC s t y
  have htv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) tau y 1 =
      (t - s) * deriv Real.smoothTransition y := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! htd.deriv
  have hd := tWi x y
  have hdv : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (g8 x) y 1 =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! hd.deriv
  have adH := mfderiv_comp_apply (f := g8 x) (g := d52 c s t) y
    ((k3j hc has hst htb).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt (1 : ℝ)
  erw [hdv] at adH
  have htime := mfderiv_comp_apply (f := tau) (g := c x) y hY4
    htd.differentiableAt.mdifferentiableAt (1 : ℝ)
  erw [htv] at htime
  have jg : (t - s) * deriv Real.smoothTransition y =
      ((t - s) * deriv Real.smoothTransition y) • (1 : ℝ) := by simp
  erw [jg, map_smul] at htime
  exact adH.symm.trans (htime.trans (congrArg _ (hc.equation (tau y) kB x)))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT.aKP
variable {N : ℕ} {M : Type*} [Qc M] [Qe lQ M]
  [IsManifold (𝓡 3) ∞ M] {a b circumference delta : ℝ} {J : Set ℝ}
  {F : bY 3 M (Icc a b)}
def fJU (Gamma : (Fin N → ℝ) → ℝ → yW (M := M))
    (p : Fin N → ℝ) (q : ℝ) (z : aW) : M :=
  qo (Gamma (Real.smoothTransition (z 1) • p) q) (z 0)
theorem t9i
    (Gamma : (Fin N → ℝ) → ℝ → yW (M := M))
    (ahj : Qo 𝓘(ℝ, (Fin N → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
      (fun z => qo (Gamma z.1 z.2.2) z.2.1) (ball 0 delta ×ˢ (univ ×ˢ J)))
    {p : Fin N → ℝ} (hp : p ∈ ball 0 delta) {q : ℝ} (hq : q ∈ J) :
    Qs (𝓡 2) (𝓡 3) ∞ (fJU Gamma p q) := by
  have hmap : Qf ℝ ∞ (fun z : aW =>
      (Real.smoothTransition (z 1) • p, (z 0, q))) := by fun_prop
  apply ahj.comp_contMDiff hmap.contMDiff
  intro z
  refine ⟨?_, mem_univ _, hq⟩
  have hnorm : ‖Real.smoothTransition (z 1) • p‖ ≤ ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  simpa only [mem_ball, dist_zero_right] using
    hnorm.trans_lt (by simpa only [mem_ball, dist_zero_right] using hp)
theorem t9a (P : oY.ac5 F circumference)
    (q : ℝ) (disks : d51 P q)
    (Gamma : (Fin N → ℝ) → ℝ → yW (M := M))
    (ahj : Qo 𝓘(ℝ, (Fin N → ℝ) × (ℝ × ℝ)) (𝓡 3) ∞
      (fun z => qo (Gamma z.1 z.2.2) z.2.1) (ball 0 delta ×ˢ (univ ×ˢ J)))
    {p : Fin N → ℝ} (hp : p ∈ ball 0 delta) (hq : q ∈ J)
    (gamma : yW (M := M))
    (hbase : ∀ x, qo (Gamma 0 q) x = qo gamma x)
    (D0 : aok (F.metric q) gamma)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ Dp : aok (F.metric q) (Gamma p q),
      Dp.area ≤ D0.area + cfH (F.metric q) (fJU Gamma p q) +
        epsilon := by
  have hf := (t9i Gamma ahj hp hq).of_le
    (show (1 : ℕ∞) ≤ ∞ by simp)
  have aDY (x y : ℝ) :
      fJU Gamma p q (g8 (x + c9) y) =
        fJU Gamma p q (g8 x y) := by
    exact Proofs.lT.bEE (Gamma (Real.smoothTransition y • p) q) x
  have hzero (x : ℝ) : fJU Gamma p q (g8 x 0) =
      qo gamma x := by
    change qo (Gamma (Real.smoothTransition 0 • p) q) x = _
    simpa only [Real.smoothTransition.zero, zero_smul] using hbase x
  have hone (x : ℝ) : fJU Gamma p q (g8 x 1) =
      qo (Gamma p q) x := by
    change qo (Gamma (Real.smoothTransition 1 • p) q) x = _
    rw [Real.smoothTransition.one, one_smul]
  let A := onk P q (fJU Gamma p q)
    hf aDY hzero hone
  exact (disks _ _ A gamma (Gamma p q) (fun _ => rfl) (fun _ => rfl)).forward
    epsilon hepsilon D0
end PoincareMT.aKP
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
namespace PoincareMT.aKP
variable {M : Type*} [Qc M] [Qe lQ M]
  [Qg (𝓡 3) ∞ M] {a b : ℝ}
private theorem osv (F : bY 3 M (Icc a b))
    (compact : Qr (univ : Set M)) {q : ℝ} (hq : q ∈ Icc a b) :
    HasDerivWithinAt (fun q => ∫ r in a..q, aNI F r)
      (aNI F q) (Icc a b) q := by
  have hw := jsw F compact
  have ha : a ∈ Icc a b := ⟨le_rfl, hq.1.trans hq.2⟩
  have : Fact (q ∈ Icc a b) := ⟨hq⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hw.mono (uIcc_subset_Icc ha hq)).intervalIntegrable)
    (hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc q) (hw q hq)
private theorem t9o (F : bY 3 M (Icc a b))
    (compact : Qr (univ : Set M)) (A : ℝ → ℝ) (eta : ℝ)
    {q : ℝ} (hq : q ∈ Ioo a b)
    (j4 : ∀ delta : ℝ, 0 < delta → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (A (q + h) - A q) / h ≤
        -2 * Real.pi - aSJ F q * A q / 2 + eta + delta) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ((bFm F A (q + h) - eta * ∫ r in a..(q + h), aNI F r) -
        (bFm F A q - eta * ∫ r in a..q, aNI F r)) / h ≤
          epsilon := by
  intro epsilon hepsilon
  let w := aNI F
  let I := fun v => ∫ r in a..v, w r
  have ar3 : 0 < w q := h5h F q
  have hdw := (onE F compact (Ioo_subset_Icc_self hq)).hasDerivAt
    (Icc_mem_nhds hq.1 hq.2)
  have hdI := (osv F compact
    (Ioo_subset_Icc_self hq)).hasDerivAt (Icc_mem_nhds hq.1 hq.2)
  have hshift : Tendsto (fun h : ℝ => q + h) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    have hc : ContinuousAt (fun h : ℝ => q + h) 0 := by fun_prop
    simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun h => w (q + h)) (𝓝[>] (0 : ℝ)) (𝓝 (w q)) :=
    hdw.continuousAt.tendsto.comp hshift
  have k53 : Tendsto (fun h => (w (q + h) - w q) / h) (𝓝[>] (0 : ℝ))
      (𝓝 ((aSJ F q / 2) * w q)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hdw.tendsto_slope_zero_right
  have t9p : Tendsto (fun h => (I (q + h) - I q) / h) (𝓝[>] (0 : ℝ))
      (𝓝 (w q)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hdI.tendsto_slope_zero_right
  let delta := epsilon / (2 * w q)
  have hdelta : 0 < delta := div_pos hepsilon (mul_pos (by norm_num) ar3)
  let d := -2 * Real.pi - aSJ F q * A q / 2 + eta + delta
  let G := fun h => w (q + h) * d + (w (q + h) - w q) / h * A q +
    (2 * Real.pi - eta) * ((I (q + h) - I q) / h)
  have hG : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (epsilon / 2)) := by
    have hlim : Tendsto G (𝓝[>] (0 : ℝ))
        (𝓝 (w q * d + ((aSJ F q / 2) * w q) * A q +
          (2 * Real.pi - eta) * w q)) :=
      ((hw.mul_const d).add (k53.mul_const (A q))).add
        (t9p.const_mul (2 * Real.pi - eta))
    have heq : w q * d + ((aSJ F q / 2) * w q) * A q +
        (2 * Real.pi - eta) * w q = epsilon / 2 := by
      dsimp only [d, delta]
      field_simp [ar3.ne']
      ring
    simpa only [heq] using hlim
  filter_upwards [j4 delta hdelta,
    hG.eventually (Iio_mem_nhds (show epsilon / 2 < epsilon by linarith))] with h hh hGh
  have hmul : w (q + h) * ((A (q + h) - A q) / h) ≤ w (q + h) * d :=
    mul_le_mul_of_nonneg_left hh (h5h F (q + h)).le
  calc
    _ = w (q + h) * ((A (q + h) - A q) / h) +
        (w (q + h) - w q) / h * A q +
          (2 * Real.pi - eta) * ((I (q + h) - I q) / h) := by
      dsimp only [bFm, I, w]
      ring
    _ ≤ G h := by dsimp only [G]; linarith
    _ ≤ epsilon := hGh.le
theorem t7W (F : bY 3 M (Icc a b))
    (compact : Qr (univ : Set M)) (A : ℝ → ℝ) (eta : ℝ) (E : Finset ℝ)
    {s t : ℝ} (hst : s ≤ t) (hsub : Icc s t ⊆ Ioo a b)
    (hA : Qb A (Icc s t))
    (j4 : ∀ q ∈ Ioo s t, q ∉ E → ∀ delta : ℝ, 0 < delta →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), (A (q + h) - A q) / h ≤
        -2 * Real.pi - aSJ F q * A q / 2 + eta + delta) :
    bFm F A t - eta * (∫ r in a..t, aNI F r) ≤
      bFm F A s - eta * (∫ r in a..s, aNI F r) := by
  let Z := fun q => bFm F A q - eta * ∫ r in a..q, aNI F r
  have hI : Qb (fun q => ∫ r in a..q, aNI F r) (Icc a b) :=
    fun q hq => (osv F compact hq).continuousWithinAt
  have hw := (jsw F compact).mono
    (hsub.trans Ioo_subset_Icc_self)
  have hIp := hI.mono (hsub.trans Ioo_subset_Icc_self)
  have hZ : Qb Z (Icc s t) :=
    ((hw.mul hA).add (continuousOn_const.mul hIp)).sub (continuousOn_const.mul hIp)
  exact t9d Z E hst hZ (fun q hq hnot =>
    t9o F compact A eta (hsub (Ioo_subset_Icc_self hq)) (j4 q hq hnot))
theorem t7X (F : bY 3 M (Icc a b))
    (A : ℝ → ℝ) (s t : ℝ) :
    bFm F A t - bFm F A s =
      aNI F t * (A t - cQh F s (A s) t) := by
  let P := fun q => ∫ r in a..q, aSJ F r / 2
  have hexp : aNI F t * Real.exp (P s - P t) = aNI F s := by
    dsimp only [aNI, P]
    rw [← Real.exp_add]
    congr 1
    ring
  have ht := h5i F A 0 t
  have hs := h5i F A 0 s
  have hp := k3k F s (A s) 0 t
  calc
    _ = aNI F t * (A t - aVD F 0 t) -
        aNI F s * (A s - aVD F 0 s) := by linarith
    _ = aNI F t * (A t - aVD F 0 t) -
        aNI F t * (Real.exp (P s - P t) *
          (A s - aVD F 0 s)) := by rw [← mul_assoc, hexp]
    _ = _ := by rw [← hp]; ring
end PoincareMT.aKP
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology intervalIntegral
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
  {E : Type*} [Qm E] [Qu ℝ E] [Qw E]
theorem hV9 :
    Qd (fun p : ℝ × C(Qi L, E) => aJI p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro t
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul, dist_eq_norm]
    exact (hZ6 (f - g)).1 t
  · intro f
    exact (hZ6 f).2.2
theorem tML
    {a b ν : ℝ} (_hab : a ≤ b) (hν : 0 < ν)
    (h h₁ h₂ aFr : ℝ → C(Qi L, E))
    (_hh : Qb h (Icc a b)) (hh₁ : Qb h₁ (Icc a b))
    (_hh₂ : Qb h₂ (Icc a b)) (dOF : Qb aFr (Icc a b))
    (hx : ∀ s ∈ Icc a b, ∀ x : ℝ,
      Qh (fun y : ℝ => h s (y : Qi L)) (h₁ s (x : Qi L)) x)
    (hxx : ∀ s ∈ Icc a b, ∀ x : ℝ,
      Qh (fun y : ℝ => h₁ s (y : Qi L)) (h₂ s (x : Qi L)) x)
    (htime : ∀ s ∈ Ioo a b, ∀ x : ℝ,
      Qh (fun r => h r (x : Qi L)) (aFr s (x : Qi L)) s)
    {t r : ℝ} (ht : t ∈ Icc a b) (hr : r ∈ Ioo a t) (x : ℝ) :
    Qh (fun s => aJI (ν * (t - s)) (h s) (x : Qi L))
      (aJI (ν * (t - r)) (aFr r - ν • h₂ r) (x : Qi L)) r := by
  let X := C(Qi L, E)
  let S : Set (ℝ × ℝ) := Ioo a b ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have tMM (s : ℝ) (hs : s ∈ Ioo a b) : Qh h (aFr s) s := by
    apply gra isOpen_Ioo h aFr hs
      (dOF.continuousAt (Icc_mem_nhds hs.1 hs.2))
    intro u hu z
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact htime u hu z
  have aox (s : ℝ) (hs : s ∈ Ioo a b) (z : ℝ) :
      Jc (fun p : ℝ × ℝ => aAv p.2 (h p.1))
        ((ContinuousLinearMap.toSpanSingleton ℝ (aAv z (aFr s))).coprod
          (ContinuousLinearMap.toSpanSingleton ℝ (-(aAv z (h₁ s)))))
        (s, z) := by
    have hmem : ∀ᶠ p in 𝓝 (s, z), p ∈ S := hS.mem_nhds ⟨hs, mem_univ _⟩
    have hd₁ : ∀ᶠ p in 𝓝 (s, z),
        Jc (fun u => aAv p.2 (h u))
          (ContinuousLinearMap.toSpanSingleton ℝ (aAv p.2 (aFr p.1)))
          p.1 := by
      filter_upwards [hmem] with p hp
      let T : X →L[ℝ] X := (aAv p.2).toContinuousLinearEquiv.toContinuousLinearMap
      exact (T.hasFDerivAt.comp_hasDerivAt p.1 (tMM p.1 hp.1)).hasFDerivAt
    have hd₂ : ∀ᶠ p in 𝓝 (s, z),
        Jc (fun u => aAv u (h p.1))
          (ContinuousLinearMap.toSpanSingleton ℝ (-(aAv p.2 (h₁ p.1))))
          p.2 := by
      filter_upwards [hmem] with p hp
      exact (ojm (h p.1) (h₁ p.1)
        (hx p.1 (Ioo_subset_Icc_self hp.1)) p.2).hasFDerivAt
    have hc₁ : Qv
        (fun p : ℝ × ℝ => aAv p.2 (aFr p.1)) (s, z) :=
      epR.continuousAt.comp
        (continuousAt_snd.prodMk
          ((dOF.continuousAt (Icc_mem_nhds hs.1 hs.2)).comp continuousAt_fst))
    have hc₂ : Qv
        (fun p : ℝ × ℝ => -(aAv p.2 (h₁ p.1))) (s, z) :=
      (epR.continuousAt.comp
        (continuousAt_snd.prodMk
          ((hh₁.continuousAt (Icc_mem_nhds hs.1 hs.2)).comp continuousAt_fst))).neg
    exact (hasStrictFDerivAt_uncurry_coprod
      (f := fun u v => aAv v (h u))
      (f₁ := fun u v => ContinuousLinearMap.toSpanSingleton ℝ (aAv v (aFr u)))
      (f₂ := fun u v => ContinuousLinearMap.toSpanSingleton ℝ (-(aAv v (h₁ u))))
      hd₁ hd₂
      ((ContinuousLinearMap.toSpanSingletonLIE ℝ X).continuous.continuousAt.comp hc₁)
      ((ContinuousLinearMap.toSpanSingletonLIE ℝ X).continuous.continuousAt.comp hc₂)).hasFDerivAt
  let K : ℝ → ℝ := aKa 1
  let Q (s z : ℝ) : X := K z • aAv (2 * Real.sqrt (ν * (t - s)) * z) (h s)
  let Q' (s z : ℝ) : X := K z •
    (aAv (2 * Real.sqrt (ν * (t - s)) * z) (aFr s) +
      (ν * z / Real.sqrt (ν * (t - s))) •
        aAv (2 * Real.sqrt (ν * (t - s)) * z) (h₁ s))
  let η := ν * (t - r) / 2
  let N : Set ℝ := Ioo a ((r + t) / 2)
  have hη : 0 < η := div_pos (mul_pos hν (sub_pos.mpr hr.2)) (by norm_num)
  have hN : N ∈ 𝓝 r := Ioo_mem_nhds hr.1 (by linarith [hr.2])
  have hNs (s : ℝ) (hs : s ∈ N) : s ∈ Ioo a b :=
    ⟨hs.1, by dsimp [N] at hs; linarith [hs.2, hr.2, ht.2]⟩
  have dzc (s : ℝ) (hs : s ∈ N) : η ≤ ν * (t - s) := by
    dsimp [η, N] at *
    nlinarith [hs.2]
  have hdQ (z s : ℝ) (hs : s ∈ N) : Qh (fun u => Q u z) (Q' s z) s := by
    have hτ : 0 < ν * (t - s) := hη.trans_le (dzc s hs)
    have hσ : Qh (fun u : ℝ => 2 * Real.sqrt (ν * (t - u)) * z)
        (-(ν * z / Real.sqrt (ν * (t - s)))) s := by
      have hd₀ := ((((hasDerivAt_id s).const_sub t).const_mul ν).sqrt hτ.ne').const_mul 2
      have hd := hd₀.mul_const z
      apply hd.congr_deriv
      simp only [id_eq]
      field_simp
    have hd := (aox s (hNs s hs) (2 * Real.sqrt (ν * (t - s)) * z)).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk hσ)
    have hd' : Qh
        (fun u => aAv (2 * Real.sqrt (ν * (t - u)) * z) (h u))
        (aAv (2 * Real.sqrt (ν * (t - s)) * z) (aFr s) +
          (ν * z / Real.sqrt (ν * (t - s))) •
            aAv (2 * Real.sqrt (ν * (t - s)) * z) (h₁ s)) s := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul, neg_smul, smul_neg, neg_neg] using! hd
    exact hd'.fun_const_smul (K z)
  obtain ⟨Ct, hCt⟩ := (isCompact_Icc : Qr (Icc a b)).exists_bound_of_continuousOn dOF
  obtain ⟨Cx, hCx⟩ := (isCompact_Icc : Qr (Icc a b)).exists_bound_of_continuousOn hh₁
  have cld : r ∈ Icc a b := ⟨hr.1.le, hr.2.le.trans ht.2⟩
  have ojn : 0 ≤ Ct := (norm_nonneg (aFr r)).trans (hCt r cld)
  have hCx0 : 0 ≤ Cx := (norm_nonneg (h₁ r)).trans (hCx r cld)
  have hK : Integrable K :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hzK : Integrable (fun z : ℝ => z * K z) := by
    convert! (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      ((Real.sqrt (Real.pi / 1))⁻¹) using 1
    funext z
    dsimp only [K, aKa]
    ring
  have tMN : Integrable (fun z : ℝ => |z| * K z) := by
    convert! hzK.norm using 1
    funext z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (eLF (by norm_num) z)]
  have fIy : Integrable (fun z : ℝ => K z * (Ct + (ν / Real.sqrt η) * |z| * Cx)) := by
    convert! (hK.mul_const Ct).add (tMN.mul_const ((ν / Real.sqrt η) * Cx)) using 1
    funext z
    simp only [Pi.add_apply]
    ring
  have hbound (z s : ℝ) (hs : s ∈ N) :
      ‖Q' s z‖ ≤ K z * (Ct + (ν / Real.sqrt η) * |z| * Cx) := by
    have hτ : 0 < ν * (t - s) := hη.trans_le (dzc s hs)
    have yT : 0 < Real.sqrt (ν * (t - s)) := Real.sqrt_pos.mpr hτ
    have hc : |ν * z / Real.sqrt (ν * (t - s))| ≤ (ν / Real.sqrt η) * |z| := by
      rw [abs_div, abs_mul, abs_of_pos hν, abs_of_pos yT]
      calc
        _ ≤ (ν * |z|) / Real.sqrt η :=
          div_le_div_of_nonneg_left (mul_nonneg hν.le (abs_nonneg z))
            (Real.sqrt_pos.mpr hη) (Real.sqrt_le_sqrt (dzc s hs))
        _ = _ := by ring
    dsimp only [Q']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (eLF (by norm_num) z)]
    apply mul_le_mul_of_nonneg_left _ (eLF (by norm_num) z).le
    calc
      _ ≤ ‖aAv (2 * Real.sqrt (ν * (t - s)) * z) (aFr s)‖ +
          ‖(ν * z / Real.sqrt (ν * (t - s))) •
            aAv (2 * Real.sqrt (ν * (t - s)) * z) (h₁ s)‖ := norm_add_le _ _
      _ = ‖aFr s‖ + |ν * z / Real.sqrt (ν * (t - s))| * ‖h₁ s‖ := by
        rw [norm_smul, Real.norm_eq_abs, (aAv _).norm_map,
          (aAv _).norm_map]
      _ ≤ Ct + ((ν / Real.sqrt η) * |z|) * Cx :=
        add_le_add (hCt s (Ioo_subset_Icc_self (hNs s hs)))
          (mul_le_mul hc (hCx s (Ioo_subset_Icc_self (hNs s hs))) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hKc : Qd K :=
    continuous_iff_continuousAt.mpr fun _ => jqr.continuousAt
  have adx (f : X) (s : ℝ) : Qd
      (fun z : ℝ => aAv (2 * Real.sqrt (ν * (t - s)) * z) f) :=
    epR.comp
      ((continuous_const.mul continuous_id).prodMk continuous_const)
  have gsf : Qd (Q' r) := hKc.smul
    ((adx (aFr r) r).add
      (((continuous_const.mul continuous_id).div_const _).smul (adx (h₁ r) r)))
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Q) (F' := Q') (x₀ := r) (s := N)
    (bound := fun z : ℝ => K z * (Ct + (ν / Real.sqrt η) * |z| * Cx)) hN
    (Eventually.of_forall fun s =>
      (d5A (ν * (t - s)) (h s)).aestronglyMeasurable)
    (d5A (ν * (t - r)) (h r)) gsf.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall fun z s hs => hbound z s hs) fIy
    (Eventually.of_forall fun z s hs => hdQ z s hs)
  let τ := ν * (t - r)
  let A := 2 * Real.sqrt τ
  have hτ : 0 < τ := mul_pos hν (sub_pos.mpr hr.2)
  have hA : 0 < A := by dsimp [A]; positivity
  let J₁ : X := ∫ z : ℝ, ((-2 * z) * K z) • aAv (A * z) (h₁ r)
  have fO : aJI τ (h₂ r) = A⁻¹ • J₁ := by
    ext y
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    change aJI τ (h₂ r) (y : AddCircle L) =
      A⁻¹ • (ContinuousMap.evalCLM ℝ (y : Qi L)) J₁
    dsimp only [J₁]
    rw [← (ContinuousMap.evalCLM ℝ (y : AddCircle L)).integral_comp_comm
      (kZR τ (h₁ r))]
    exact (oia hτ (h₁ r) (h₂ r) (hxx r cld)).1 y
  have hsplit (z : ℝ) : Q' r z = K z • aAv (A * z) (aFr r) +
      (-ν / A) • (((-2 * z) * K z) • aAv (A * z) (h₁ r)) := by
    dsimp only [Q', A, τ]
    rw [smul_add, smul_smul, smul_smul]
    congr 1
    congr 1
    field_simp
  have hvalue : (∫ z : ℝ, Q' r z) = aJI τ (aFr r - ν • h₂ r) := by
    have hi₀ : Integrable (fun z : ℝ => K z • aAv (A * z) (aFr r)) :=
      d5A τ (aFr r)
    have hi₁ : Integrable (fun z : ℝ =>
        (-ν / A) • (((-2 * z) * K z) • aAv (A * z) (h₁ r))) :=
      (kZR τ (h₁ r)).smul (-ν / A)
    simp_rw [hsplit]
    rw [integral_add hi₀ hi₁, integral_smul]
    change aJI τ (aFr r) + (-ν / A) • J₁ = _
    rw [map_sub, map_smul, fO, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 1
    congr 1
    ring
  have hd : Qh (fun s => aJI (ν * (t - s)) (h s))
      (aJI τ (aFr r - ν • h₂ r)) r := hint.2.congr_deriv hvalue
  exact (ContinuousMap.evalCLM ℝ (x : Qi L)).hasFDerivAt.comp_hasDerivAt r hd
theorem tMO
    {a b ν : ℝ} (hab : a ≤ b) (hν : 0 < ν)
    (h h₁ h₂ aFr : ℝ → C(Qi L, E))
    (hh : Qb h (Icc a b)) (hh₁ : Qb h₁ (Icc a b))
    (hh₂ : Qb h₂ (Icc a b)) (dOF : Qb aFr (Icc a b))
    (hx : ∀ s ∈ Icc a b, ∀ x : ℝ,
      Qh (fun y : ℝ => h s (y : Qi L)) (h₁ s (x : Qi L)) x)
    (hxx : ∀ s ∈ Icc a b, ∀ x : ℝ,
      Qh (fun y : ℝ => h₁ s (y : Qi L)) (h₂ s (x : Qi L)) x)
    (htime : ∀ s ∈ Ioo a b, ∀ x : ℝ,
      Qh (fun r => h r (x : Qi L)) (aFr s (x : Qi L)) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    h t = aJI (ν * (t - a)) (h a) +
      ∫ r in a..t, aJI (ν * (t - r)) (aFr r - ν • h₂ r) := by
  let R (r : ℝ) := aJI (ν * (t - r)) (aFr r - ν • h₂ r)
  have dzc : Qd (fun r : ℝ => ν * (t - r)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have abf : Qb (fun r => aJI (ν * (t - r)) (h r)) (Icc a t) := by
    have hp : Qb (fun r : ℝ => (ν * (t - r), h r)) (Icc a t) :=
      dzc.continuousOn.prodMk (hh.mono (Icc_subset_Icc_right ht.2))
    have hcomp := (hV9 (L := L) (E := E)).comp_continuousOn
      (s := Icc a t) hp
    exact hcomp
  have hR : Qb R (Icc a t) := by
    have hp : Qb
        (fun r : ℝ => (ν * (t - r), aFr r - ν • h₂ r)) (Icc a t) :=
      dzc.continuousOn.prodMk
        ((dOF.sub (hh₂.const_smul ν)).mono (Icc_subset_Icc_right ht.2))
    have hcomp := (hV9 (L := L) (E := E)).comp_continuousOn
      (s := Icc a t) hp
    exact hcomp
  have hRi : IntervalIntegrable R volume a t := hR.intervalIntegrable_of_Icc ht.1
  ext x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  let ev : C(Qi L, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (x : Qi L)
  have hpoint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (ev.continuous.comp_continuousOn abf)
    (fun r hr => tML hab hν h h₁ h₂ aFr
      hh hh₁ hh₂ dOF hx hxx htime ht hr x)
    ((ev.continuous.comp_continuousOn hR).intervalIntegrable_of_Icc ht.1)
  have hi : (∫ r in a..t, R r) (x : Qi L) =
      h t (x : Qi L) - aJI (ν * (t - a)) (h a) (x : Qi L) := by
    change ev (∫ r in a..t, R r) = _
    rw [← ev.intervalIntegral_comp_comm hRi]
    change (∫ r in a..t, ev (R r)) =
      ev (aJI (ν * (t - t)) (h t)) -
        ev (aJI (ν * (t - a)) (h a)) at hpoint
    simpa only [sub_self, mul_zero, (hZ6 (h t)).2.1] using! hpoint
  change h t (x : AddCircle L) =
    aJI (ν * (t - a)) (h a) (x : Qi L) +
      (∫ r in a..t, R r) (x : Qi L)
  rw [hi]
  abel
end PoincareMT.u9
end
section
open MeasureTheory
open scoped NNReal
namespace PoincareMT.u9
theorem k0r
    {L : ℝ} [Fact (0 < L)]
    {E : Type*} [Qm E] [Qu ℝ E] [Qw E]
    (f : C(Qi L, E)) {k : ℝ≥0}
    (hf : LipschitzWith k (fun x : ℝ => f (x : Qi L)))
    {t : ℝ} (_ht : 0 ≤ t) :
    ‖aJI t f - f‖ ≤
      (k : ℝ) * (∫ z : ℝ, ‖(-2 * z) * aKa 1 z‖) * Real.sqrt t := by
  have adx (s : ℝ) : ‖aAv s f - f‖ ≤ (k : ℝ) * |s| := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change ‖f ((x : AddCircle L) - (s : AddCircle L)) - f (x : AddCircle L)‖ ≤ _
    simpa only [dist_eq_norm, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg,
      QuotientAddGroup.mk_sub] using hf.dist_le_mul (x - s) x
  have hK : Integrable (aKa 1) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hK1 : Integrable (fun z : ℝ => (-2 * z) * aKa 1 z) := by
    convert! (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (-2 * (Real.sqrt (Real.pi / 1))⁻¹) using 1
    funext z
    dsimp only [aKa]
    ring
  have hconstant : (∫ z : ℝ, aKa 1 z • f) = f := by
    rw [integral_smul_const, jqp (by norm_num), one_smul]
  have heq : aJI t f - f =
      ∫ z : ℝ, aKa 1 z •
        (aAv (2 * Real.sqrt t * z) f - f) := by
    change (∫ z : ℝ, aKa 1 z •
      aAv (2 * Real.sqrt t * z) f) - f = _
    calc
      _ = (∫ z : ℝ, aKa 1 z •
          aAv (2 * Real.sqrt t * z) f) -
          ∫ z : ℝ, aKa 1 z • f := by rw [hconstant]
      _ = _ := by
        rw [← integral_sub (d5A t f) (hK.smul_const f)]
        congr 1
        funext z
        exact (smul_sub _ _ _).symm
  rw [heq]
  calc
    _ ≤ ∫ z : ℝ, ((k : ℝ) * Real.sqrt t) *
        ‖(-2 * z) * aKa 1 z‖ := by
      apply norm_integral_le_of_norm_le (hK1.norm.const_mul _)
      filter_upwards [] with z
      have hpos := eLF (by norm_num : (0 : ℝ) < 1) z
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      calc
        _ ≤ aKa 1 z * ((k : ℝ) * |2 * Real.sqrt t * z|) :=
          mul_le_mul_of_nonneg_left (adx _) hpos.le
        _ = _ := by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
          simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t), abs_neg]
          norm_num
          ring
    _ = _ := by rw [integral_const_mul]; ring
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {N : ℕ}
theorem hO4 (polygon : aO2 g D N)
    (hN : 0 < N) (j : Fin N) {s : ℝ} (hs : s ∈ Icc 0 (agY N)) :
    aZx polygon (acv N j + s) =
      (polygon.side j).map (aM1 N (acv N j + s) - acv N j) := by
  have hy : aM1 N (acv N j + s) - acv N j ∈
      Icc 0 (agY N) := by
    simpa only [Int.cast_natCast, acv] using hO5 hN (j.val : ℤ) hs
  have ha := polygon.d42 j _ hy
  change polygon.map (aM1 N (acv N j + s)) = _
  simpa only [← add_sub_assoc, add_sub_cancel_left] using ha
theorem od7 (polygon : aO2 g D N)
    (hN : 0 < N) (j : Fin N) {s : ℝ} (hs : s ∈ Icc 0 (agY N)) :
    let x := acv N j + s
    let y := aM1 N x - acv N j
    bsK (aZx polygon) x =
      (⟨(polygon.side j).map y,
        aPH N x • jV (n := n) (polygon.side j).map y⟩ :
          TangentBundle (𝓡 n) M) := by
  let x := acv N j + s
  let psi : ℝ → ℝ := fun z => aM1 N z - acv N j
  have hy : psi x ∈ Icc 0 (agY N) := by
    simpa only [psi, x, acv, Int.cast_natCast] using
      hO5 hN (j.val : ℤ) hs
  have kH : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (polygon.side j).map (psi x) :=
    ((polygon.side j).smooth.contMDiffAt
      ((polygon.side j).aHN.mem_nhds
        ((polygon.side j).adn hy))).mdifferentiableAt (by simp)
  have aad : HasDerivAt psi (aPH N x) x :=
    (fcv N x).sub_const _
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) ((polygon.side j).map ∘ psi) x :=
    kH.comp x aad.differentiableAt.mdifferentiableAt
  have hflat : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (aZx polygon) x :=
    (gqY polygon hN).mdifferentiableAt (by simp)
  let S := Icc (acv N j) (acv N j + agY N)
  have hx : x ∈ S := by
    change acv N j ≤ acv N j + s ∧
      acv N j + s ≤ acv N j + agY N
    constructor <;> linarith [hs.1, hs.2]
  have hEq : EqOn (aZx polygon) ((polygon.side j).map ∘ psi) S := by
    intro z hz
    have hzs : z - acv N j ∈ Icc 0 (agY N) := by
      have hz' : acv N j ≤ z ∧ z ≤ acv N j + agY N := hz
      constructor <;> linarith [hz'.1, hz'.2]
    have ha := hO4 polygon hN j hzs
    simpa only [← add_sub_assoc, add_sub_cancel_left, Function.comp_apply, psi] using ha
  have hunique : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) S x :=
    ((uniqueDiffOn_Icc (show acv N j < acv N j + agY N by
      linarith [bve hN])) x hx).uniqueMDiffWithinAt
  have hderiv := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) hEq hx
  rw [mfderivWithin_eq_mfderiv hunique hflat, mfderivWithin_eq_mfderiv hunique hcomp] at hderiv
  have aev : jV (n := n) (aZx polygon) x =
      aPH N x • jV (n := n) (polygon.side j).map (psi x) := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (aZx polygon) x 1 = _
    rw [hderiv]
    exact u9.b47 kH aad
  apply TotalSpace.ext (hO4 polygon hN j hs)
  exact heq_of_eq aev
theorem kWy (polygon : aO2 g D N)
    (hN : 0 < N) (j : Fin N) {s : ℝ} (hs : s ∈ Icc 0 (agY N)) :
    let x := acv N j + s
    g.cV (aZx polygon x)
      (jV (n := n) (aZx polygon) x) =
      (polygon.side j).speed * aPH N x := by
  let x := acv N j + s
  let y := aM1 N x - acv N j
  have hj := od7 polygon hN j hs
  have hpoint := congrArg (fun z : TangentBundle (𝓡 n) M => z.proj) hj
  have aev := congrArg (fun z : TangentBundle (𝓡 n) M => z.2) hj
  change g.cV (aZx polygon x)
    (jV (n := n) (aZx polygon) x) = _
  change jV (n := n) (aZx polygon) x =
    aPH N x • jV (n := n) (polygon.side j).map y at aev
  change aZx polygon x = (polygon.side j).map y at hpoint
  have hy : y ∈ Icc 0 (agY N) := by
    simpa only [y, x, acv, Int.cast_natCast] using
      hO5 hN (j.val : ℤ) hs
  rw [aev, hpoint, g.ckU, abs_of_nonneg (kWq hN x),
    (polygon.side j).epr y hy, mul_comm]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
namespace PoincareMT.u9
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {N : ℕ}
noncomputable def kWP (hN : 0 < N) (vertices : Polygon M N)
    (side : ∀ j : Fin N, cfk g D (agY N)
      (vertices j) (vertices (finRotate N j))) : aO2 g D N := by
  let h := kWQ hN (bve hN)
    (fun j => (side j).map)
    (fun j => (side j).smooth.continuousOn.mono (side j).adn)
    (fun j => (side j).finish.trans (side (finRotate N j)).start.symm)
  exact {
    vertices := vertices
    side := side
    map := h.choose
    continuous := h.choose_spec.1
    periodic := by
      simpa only [bLm hN, c9] using h.choose_spec.2.1
    d42 := h.choose_spec.2.2 }
theorem tCF [T2Space M]
    (g : RiemannianMetric n M) (D : aO g) (hN : 0 < N)
    (vertices : Polygon M N) (R : Fin N → ℝ) (hR : ∀ j, 0 < R j)
    (hcompact : ∀ j, Qr (closure (g.ball (vertices j) (R j))))
    (hnext : ∀ j, vertices (finRotate N j) ∈ g.ball (vertices j) (R j)) :
    ∃ polygon : aO2 g D N, polygon.vertices = vertices := by
  let side (j : Fin N) := Classical.choice (tBY g D
    (bve hN) (vertices j) (vertices (finRotate N j))
    (hR j) (hcompact j) (hnext j))
  exact ⟨kWP hN vertices side, rfl⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.u9
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tCH (F : bY n M (Set.Icc a b)) (t : ℝ)
    {gamma : ℝ → M} {X Y : (s : ℝ) → Qk (𝓡 n) (gamma s)}
    {f : ℝ → ℝ} {f' x A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hf : Qh f f' x)
    (hX : Ql 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun s => (⟨gamma s, X s⟩ : Qj (𝓡 n) M)) x)
    (hY : Ql 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun s => (⟨gamma s, Y s⟩ : Qj (𝓡 n) M)) x)
    (hDX : adf (F.connection t) gamma X x = 0)
    (hDY : adf (F.connection t) gamma Y x = 0)
    (abx : ∀ᶠ s in 𝓝 x, jV (n := n) gamma s = f s • X s + B • Y s)
    (hXX : ∀ᶠ s in 𝓝 x, (F.metric t).inner (gamma s) (X s) (X s) = A ^ 2)
    (hYY : ∀ᶠ s in 𝓝 x, (F.metric t).inner (gamma s) (Y s) (Y s) = 1)
    (hXY : ∀ᶠ s in 𝓝 x, (F.metric t).inner (gamma s) (X s) (Y s) = 0) :
    ah2 F (fun s _ => gamma s) t x * oc F (fun s _ => gamma s) t x =
      A * B * |f'| / (A ^ 2 * f x ^ 2 + B ^ 2) := by
  let v : ℝ → ℝ := fun s => Real.sqrt (A ^ 2 * f s ^ 2 + B ^ 2)
  let u : ℝ → ℝ := fun s => f s / v s
  let w : ℝ → ℝ := fun s => B / v s
  let c1 := B ^ 2 * f' / v x ^ 3
  let c2 := -(A ^ 2 * B * f x * f') / v x ^ 3
  let W := c1 • X x + c2 • Y x
  have hD (s : ℝ) : 0 < A ^ 2 * f s ^ 2 + B ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg A) (sq_nonneg (f s)))
      (sq_pos_of_pos hB)
  have hv (s : ℝ) : 0 < v s := Real.sqrt_pos.mpr (hD s)
  have aZy : v x ≠ 0 := (hv x).ne'
  have dyC : v x ^ 2 = A ^ 2 * f x ^ 2 + B ^ 2 := Real.sq_sqrt (hD x).le
  have hu : Qh u c1 x := hf.tCI (A := A) hB.ne'
  have hw : Qh w c2 x := hf.tCJ (A := A) hB.ne'
  have oM : oc F (fun s _ => gamma s) t =ᶠ[𝓝 x] v := by
    filter_upwards [abx, hXX, hYY, hXY] with s hs hxx hyy hxy
    have hyx : (F.metric t).inner (gamma s) (Y s) (X s) = 0 :=
      ((F.metric t).symm (gamma s) (Y s) (X s)).trans hxy
    change (F.metric t).cV (gamma s) (jV gamma s) = v s
    rw [hs]
    unfold RiemannianMetric.cV
    congr 1
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hxx, hyy, hxy, hyx]
    ring
  have hS : afv F (fun s _ => gamma s) t =ᶠ[𝓝 x]
      (fun s => u s • X s + w s • Y s) := by
    filter_upwards [oM, abx] with s hs hh
    change (oc F (fun s _ => gamma s) t s)⁻¹ • jV gamma s = _
    rw [hs, hh, smul_add, smul_smul, smul_smul]
    simp only [u, w, div_eq_mul_inv, mul_comm]
  have aiL (c : ℝ → ℝ) (hc : DifferentiableAt ℝ c x)
      (Z : (s : ℝ) → Qk (𝓡 n) (gamma s))
      (hZ : Ql 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun s => (⟨gamma s, Z s⟩ : Qj (𝓡 n) M)) x) :
      Ql 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun s => (⟨gamma s, c s • Z s⟩ : Qj (𝓡 n) M)) x := by
    rw [mdifferentiableAt_totalSpace] at hZ ⊢
    refine ⟨hZ.1, ?_⟩
    let e := trivializationAt (Qa ℝ (Fin n)) (Qk (𝓡 n)) (gamma x)
    have iJ : ∀ᶠ s in 𝓝 x, gamma s ∈ e.baseSet :=
      hZ.1.continuousAt (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))
    apply (hc.mdifferentiableAt.smul hZ.2).congr_of_eventuallyEq
    filter_upwards [iJ] with s hs
    change (e ⟨gamma s, c s • Z s⟩).2 = c s • (e ⟨gamma s, Z s⟩).2
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hs,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hs, map_smul]
  have tCK : adf (F.connection t) gamma
      (afv F (fun s _ => gamma s) t) x = W := by
    rw [oY.bsN (F.connection t) hS,
      oY.jo5 (F.connection t) (aiL u hu.differentiableAt X hX)
        (aiL w hw.differentiableAt Y hY),
      oY.dy2 (F.connection t) hu hX, oY.dy2 (F.connection t) hw hY,
      hDX, hDY, smul_zero, smul_zero, add_zero, add_zero]
  have hyx : (F.metric t).inner (gamma x) (Y x) (X x) = 0 :=
    ((F.metric t).symm (gamma x) (Y x) (X x)).trans hXY.self_of_nhds
  have hinner : (F.metric t).inner (gamma x) W W =
      (A * B * |f'| / (A ^ 2 * f x ^ 2 + B ^ 2)) ^ 2 := by
    calc
      _ = c1 ^ 2 * A ^ 2 + c2 ^ 2 := by
        dsimp only [W]
        simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
          hXX.self_of_nhds, hYY.self_of_nhds, hXY.self_of_nhds, hyx]
        ring
      _ = A ^ 2 * B ^ 2 * f' ^ 2 * (A ^ 2 * f x ^ 2 + B ^ 2) / v x ^ 6 := by
        dsimp only [c1, c2]
        field_simp
        ring
      _ = A ^ 2 * B ^ 2 * f' ^ 2 / v x ^ 4 := by
        rw [← dyC]
        field_simp
      _ = _ := by
        rw [← dyC, div_pow, mul_pow, mul_pow, sq_abs]
        ring
  have hq : 0 ≤ A * B * |f'| / (A ^ 2 * f x ^ 2 + B ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hA hB.le) (abs_nonneg f')) (hD x).le
  have hnorm : (F.metric t).cV (gamma x) W =
      A * B * |f'| / (A ^ 2 * f x ^ 2 + B ^ 2) := by
    rw [RiemannianMetric.cV, hinner, Real.sqrt_sq hq]
  have kq : ah2 F (fun s _ => gamma s) t x =
      (v x)⁻¹ * (F.metric t).cV (gamma x) W := by
    change (F.metric t).cV (gamma x)
      ((oc F (fun s _ => gamma s) t x)⁻¹ •
        adf (F.connection t) gamma
          (afv F (fun s _ => gamma s) t) x) = _
    rw [oM.eq_of_nhds, tCK, (F.metric t).ckU,
      abs_of_nonneg (inv_nonneg.mpr (hv x).le)]
  rw [kq, oM.eq_of_nhds, hnorm]
  field_simp
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff intervalIntegral BigOperators
namespace PoincareMT
theorem fcy {X : Type*} {gamma : ℝ → X}
    (aDY : Function.Periodic gamma c9) {N : ℕ} (hN : 0 < N) (j : Fin N) :
    gamma (acv N (finRotate N j)) =
      gamma (acv N j + agY N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  by_cases hj : j = Fin.last k
  · subst j
    rw [finRotate_last]
    have j6 : acv (k + 1) (Fin.last k) + agY (k + 1) =
        c9 := by
      simpa only [acv, Fin.val_last, Nat.cast_succ, add_mul, one_mul, c9]
        using bLm (Nat.succ_pos k)
    rw [j6]
    simpa [acv] using (aDY 0).symm
  · congr 1
    simp only [acv, coe_finRotate_of_ne_last hj, Nat.cast_add, Nat.cast_one]
    ring
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem cfk.gqV {g : RiemannianMetric n M}
    {D : aO g} {ell : ℝ} {p q : M}
    (side : cfk g D ell p q) (hell : 0 ≤ ell) :
    g.edist p q = ENNReal.ofReal (ell * side.speed) := by
  have uj := g.cPA side.epr
  rw [sub_zero] at uj
  calc
    _ = g.pathELength side.map 0 ell := side.minimizing.symm
    _ = ENNReal.ofReal (side.speed * ell) :=
      uj.trans (ENNReal.ofReal_mul' hell).symm
    _ = _ := congrArg ENNReal.ofReal (mul_comm _ _)
theorem tCy {a b : ℝ} (F : bY n M (Icc a b)) :
    odN F := by
  intro t _ N hN polygon gamma aDY hsmooth aeu
  let ell := agY N
  let g := F.metric t
  let v := M04.aPt g gamma
  have hell : 0 < ell := bve hN
  have hv : Qd v := M04.bR2 g hsmooth
  have hcell (j : Fin N) : ell * (polygon.side j).speed ≤
      ∫ x in acv N j..(acv N j + ell), v x := by
    have hab : acv N j ≤ acv N j + ell := le_add_of_nonneg_right hell.le
    have hnonneg : 0 ≤ ∫ x in acv N j..(acv N j + ell), v x :=
      intervalIntegral.integral_nonneg hab (fun x _ => M04.cGn g gamma x)
    apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
    have hdist := g.crT hsmooth.contMDiffOn
      (show acv N j + ell ∈ Icc (acv N j) (acv N j + ell)
        from ⟨hab, le_rfl⟩)
    have kH := (polygon.side j).gqV hell.le
    conv at kH =>
      lhs
      rw [aeu j, aeu (finRotate N j),
        fcy aDY hN j]
    rw [M04.cey g hsmooth hab] at hdist
    exact kH.symm.le.trans hdist
  have hsum : (∑ j : Fin N, ∫ x in acv N j..(acv N j + ell), v x) =
      ∫ x in (0 : ℝ)..c9, v x := by
    have bH9 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * ell) (n := N) (μ := MeasureTheory.volume)
      (fun _ _ => hv.intervalIntegrable _ _)
    rw [← Fin.sum_univ_eq_sum_range] at bH9
    simpa only [ell, acv, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Nat.cast_zero, zero_mul, bLm hN, c9] using bH9
  change (∑ j : Fin N, ell * (polygon.side j).speed) ≤ ∫ x in (0 : ℝ)..c9, v x
  exact (Finset.sum_le_sum (fun j _ => hcell j)).trans_eq hsum
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) (d : ℝ → ℝ → M)
  {phi : ℝ → ℝ} {t : ℝ}
theorem okR
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t))
    (jw : Qf ℝ 1 phi) (hpos : ∀ x, 0 < deriv phi x)
    (A : ℝ → ℝ) (hA : Qd (fun x => A x * oc F d t x))
    (alpha beta : ℝ) :
    (∫ x in alpha..beta, A (phi x) * oc F (fun y s => d (phi y) s) t x) =
      ∫ y in phi alpha..phi beta, A y * oc F d t y := by
  calc
    _ = ∫ x in alpha..beta,
        (A (phi x) * oc F d t (phi x)) * deriv phi x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [cr5 F d (hd (phi x))
        (jw.differentiable (by norm_num) x).hasDerivAt (hpos x).le]
      ring
    _ = _ := intervalIntegral.integral_comp_mul_deriv
      (fun x _ => (jw.differentiable (by norm_num) x).hasDerivAt)
      jw.continuous_deriv_one.continuousOn hA
theorem k1T
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t))
    (jw : Qf ℝ 1 phi) (hpos : ∀ x, 0 < deriv phi x)
    (hshift : ∀ x, phi (x + c9) = phi x + c9)
    (A : ℝ → ℝ) (hA : Qd (fun x => A x * oc F d t x))
    (hper : Function.Periodic (fun x => A x * oc F d t x) c9) :
    (∫ x in (0 : ℝ)..c9,
      A (phi x) * oc F (fun y s => d (phi y) s) t x) =
      ∫ y in (0 : ℝ)..c9, A y * oc F d t y := by
  calc
    _ = ∫ x in (0 : ℝ)..c9,
        deriv phi x • (A (phi x) * oc F d t (phi x)) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [cr5 F d (hd (phi x))
        (jw.differentiable (by norm_num) x).hasDerivAt (hpos x).le]
      simp only [smul_eq_mul]
      ring
    _ = _ := by
      simpa only [zero_add] using hper.ojl hA jw hshift 0
theorem tOY
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t))
    (hv : Qd (oc F d t))
    (jw : Qf ℝ 1 phi) (hpos : ∀ x, 0 < deriv phi x) (alpha beta : ℝ) :
    akH F (fun y s => d (phi y) s) t alpha beta =
      akH F d t (phi alpha) (phi beta) := by
  simpa only [akH, one_mul] using
    okR F d hd jw hpos (fun _ => 1) (by simpa using hv) alpha beta
theorem tPO (hd : aeE F d)
    (jw : Qf ℝ 1 phi) (hpos : ∀ x, 0 < deriv phi x)
    (hshift : ∀ x, phi (x + c9) = phi x + c9)
    (ht : t ∈ Icc a b) :
    aik F (fun y s => d (phi y) s) t = aik F d t := by
  have hv : Qd (oc F d t) :=
    (oY.bdE F d hd).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  simpa only [aik, one_mul] using k1T F d
    ((hd.wA_regular t ht).mdifferentiable (by norm_num)) jw hpos hshift
    (fun _ => 1) (by simpa using hv) (by simpa using oY.czl F d hd ht)
theorem okz (hd : aeE F d)
    (jw : Qf ℝ 1 phi) (hpos : ∀ x, 0 < deriv phi x)
    (ht : t ∈ Icc a b) (alpha beta : ℝ) :
    aNF F (fun y s => d (phi y) s) t alpha beta =
      aNF F d t (phi alpha) (phi beta) := by
  have hdiff := (hd.wA_regular t ht).mdifferentiable
    (by norm_num)
  have hk : ah2 F (fun y s => d (phi y) s) t =
      fun x => ah2 F d t (phi x) := funext fun x =>
    kZm F d hdiff (jw.differentiable (by norm_num)) hpos
      ((oY.dO3 F d hd ht (phi x)).mdifferentiableAt (by simp))
  have hcont : Qd (fun x => ah2 F d t x * oc F d t x) :=
    ((oY.dl5 F d hd).mul (oY.bdE F d hd)).comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, ht⟩)
  unfold aNF
  rw [hk]
  exact okR F d hdiff jw hpos _ hcont alpha beta
theorem tPP (hd : aeE F d)
    (jw : Qf ℝ 1 phi) (hpos : ∀ x, 0 < deriv phi x)
    (hshift : ∀ x, phi (x + c9) = phi x + c9)
    (ht : t ∈ Icc a b) :
    aDk F (fun y s => d (phi y) s) t = aDk F d t := by
  change aNF F (fun y s => d (phi y) s) t 0 c9 = _
  rw [okz F d hd jw hpos ht 0 c9]
  have hper : Function.Periodic
      (fun x => ah2 F d t x * oc F d t x) c9 := by
    intro x
    dsimp only
    unfold ah2
    rw [k0E F d hd ht x, oY.czl F d hd ht x]
  have hzero := hshift 0
  rw [zero_add] at hzero
  unfold aNF aDk
  rw [hzero]
  simpa only [zero_add] using hper.intervalIntegral_add_eq (phi 0) 0
theorem tPJ (hd : aeE F d)
    (jw : Qf ℝ 1 phi) (hpos : ∀ x, 0 < deriv phi x)
    (hshift : ∀ x, phi (x + c9) = phi x + c9)
    (ht : t ∈ Icc a b) :
    (∫ x in (0 : ℝ)..c9,
      abB F (fun y s => d (phi y) s) t x *
        oc F (fun y s => d (phi y) s) t x) =
      ∫ x in (0 : ℝ)..c9, abB F d t x * oc F d t x := by
  have hdiff := (hd.wA_regular t ht).mdifferentiable
    (by norm_num)
  have hk : abB F (fun y s => d (phi y) s) t =
      fun x => abB F d t (phi x) := funext fun x =>
    fcZ F d hdiff (jw.differentiable (by norm_num)) hpos
      ((oY.dO3 F d hd ht (phi x)).mdifferentiableAt (by simp))
  have hcont : Qd (fun x => abB F d t x * oc F d t x) :=
    ((oY.c8X F d hd).mul
      (oY.bdE F d hd)).comp_continuous
      (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, ht⟩)
  have hper : Function.Periodic
      (fun x => abB F d t x * oc F d t x) c9 := by
    intro x
    dsimp only
    rw [k0E F d hd ht x, oY.czl F d hd ht x]
  rw [hk]
  exact k1T F d hdiff jw hpos hshift _ hcont hper
theorem tPS (hd : aeE F d) (ht : t ∈ Icc a b) :
    Function.Periodic (ajm F d t) c9 := by
  have aev := grO
    ((hd.wA_regular t ht).mdifferentiable (by norm_num)) (hd.periodic t ht)
  intro x
  have abx : jV (fun y => d y t) (x + c9) =
      jV (fun y => d y t) x := aev x
  unfold ajm afv
  rw [oY.czl F d hd ht x, abx, hd.periodic t ht x]
theorem tPQ (hd : aeE F d)
    (jw : Qf ℝ 1 phi) (hpos : ∀ x, 0 < deriv phi x)
    (hshift : ∀ x, phi (x + c9) = phi x + c9)
    (ht : t ∈ Ioo a b) :
    (∫ x in (0 : ℝ)..c9,
      (abB F (fun y s => d (phi y) s) t x +
        ajm F (fun y s => d (phi y) s) t x) *
          oc F (fun y s => d (phi y) s) t x) =
      ∫ x in (0 : ℝ)..c9,
        (abB F d t x + ajm F d t x) * oc F d t x := by
  have hdiff := (hd.wA_regular t (Ioo_subset_Icc_self ht)).mdifferentiable
    (by norm_num)
  have hk : abB F (fun y s => d (phi y) s) t =
      fun x => abB F d t (phi x) := funext fun x =>
    fcZ F d hdiff (jw.differentiable (by norm_num)) hpos
      (jpJ F d hd ht (phi x))
  have m5 : ajm F (fun y s => d (phi y) s) t =
      fun x => ajm F d t (phi x) := funext fun x =>
    k0G F d (hdiff (phi x)) (jw.differentiable (by norm_num) x) (hpos x)
  have hcont : Qd (fun x =>
      (abB F d t x + ajm F d t x) * oc F d t x) := by
    have hcoeff := (oY.czi F d hd).continuousOn
    have hv := (oY.bqj F d hd).continuousOn
    simpa +instances only [Function.comp_def, Pi.mul_apply, id_eq, add_comm] using!
      (hcoeff.mul hv).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hper : Function.Periodic (fun x =>
      (abB F d t x + ajm F d t x) * oc F d t x)
      c9 := by
    intro x
    dsimp only
    rw [oY.fcY F d hd ht x,
      tPS F d hd (Ioo_subset_Icc_self ht) x,
      oY.czl F d hd (Ioo_subset_Icc_self ht) x]
  rw [hk, m5]
  exact k1T F d hdiff jw hpos hshift _ hcont hper
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem k1g (hc : aeE F c) (x0 : ℝ) :
    Qb (fun z : ℝ × ℝ => akH F c z.2 x0 z.1)
      (univ ×ˢ Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (z : univ ×ˢ Icc a b) y => oc F c z.val.2 y)
    ((bdE F c hc).comp_continuous
      (continuous_snd.prodMk
        ((continuous_snd.comp continuous_subtype_val).comp continuous_fst))
      (fun z => ⟨mem_univ _, z.1.property.2⟩))
    (continuous_fst.comp continuous_subtype_val)
theorem ojZ (hc : aeE F c)
    (alpha beta x0 r : ℝ) {ε : ℝ} (hε : 0 < ε)
    (psi : ℝ → ℝ) (aad : ContDiff ℝ 2 psi) :
    let Z : ℝ × ℝ → ℝ := fun z => psi (akH F c z.2 x0 z.1 / r) *
      ati F c ε z.2 z.1 * oc F c z.2 z.1
    let Zt : ℝ × ℝ → ℝ := fun z => deriv (fun tau => Z (z.1, tau)) z.2
    let I : ℝ → ℝ := fun t => ∫ x in alpha..beta, Z (x, t)
    ContinuousOn I (Icc a b) ∧
      ContinuousOn Zt (univ ×ˢ Ioo a b) ∧
      (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun tau => Z (x, tau)) (Zt (x, t)) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt I (∫ x in alpha..beta, Zt (x, t)) t) := by
  dsimp only
  let sigma : ℝ × ℝ → ℝ := fun z => akH F c z.2 x0 z.1
  let phi : ℝ × ℝ → ℝ := fun z => psi (sigma z / r)
  let H : ℝ × ℝ → ℝ := fun z =>
    ati F c ε z.2 z.1 * oc F c z.2 z.1
  let Z : ℝ × ℝ → ℝ := fun z => phi z *
    ati F c ε z.2 z.1 * oc F c z.2 z.1
  let Zt : ℝ × ℝ → ℝ := fun z => deriv (fun tau => Z (z.1, tau)) z.2
  let I : ℝ → ℝ := fun t => ∫ x in alpha..beta, Z (x, t)
  change ContinuousOn I (Icc a b) ∧ ContinuousOn Zt (univ ×ˢ Ioo a b) ∧
    (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun tau => Z (x, tau)) (Zt (x, t)) t) ∧
    (∀ t ∈ Ioo a b, HasDerivAt I (∫ x in alpha..beta, Zt (x, t)) t)
  have oO : ContinuousOn sigma (univ ×ˢ Icc a b) :=
    k1g F c hc x0
  have jw : ContinuousOn phi (univ ×ˢ Icc a b) :=
    aad.continuous.comp_continuousOn (oO.div_const r)
  have hZ : ContinuousOn Z (univ ×ˢ Icc a b) :=
    (jw.mul (jrl F c hc ε)).mul (bdE F c hc)
  have hI : ContinuousOn I (Icc a b) := hZ.epT alpha beta
  have hsub : univ ×ˢ Ioo a b ⊆ (univ ×ˢ Icc a b : Set (ℝ × ℝ)) :=
    prod_mono Subset.rfl Ioo_subset_Icc_self
  let V : ℝ × ℝ → ℝ := fun z => oc F c z.2 z.1
  let Vt := M08.a2O univ (Ioo a b) V
  have hV : ContDiffOn ℝ ∞ V (univ ×ˢ Ioo a b) := bqj F c hc
  have hVt : ContDiffOn ℝ ∞ Vt (univ ×ˢ Ioo a b) :=
    M08.b0C uniqueDiffOn_univ isOpen_Ioo V hV
  have fdt (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun tau => V (x, tau)) (Vt (x, t)) t :=
    M08.czC isOpen_Ioo V hV (mem_univ x) ht
  have tOi (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      Vt (x, t) = -(abB F c t x + ajm F c t x) *
        oc F c t x := by
    calc
      _ = -(ajm F c t x + abB F c t x) *
          oc F c t x := (fdt t ht x).unique (czh F c hc ht x)
      _ = _ := by ring
  let k1w : ℝ × ℝ → ℝ := fun z => ∫ y in x0..z.1, Vt (y, z.2)
  have tOj : ContinuousOn k1w (univ ×ˢ Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (z : univ ×ˢ Ioo a b) y => Vt (y, z.val.2))
      (hVt.continuousOn.comp_continuous
        (continuous_snd.prodMk
          ((continuous_snd.comp continuous_subtype_val).comp continuous_fst))
        (fun z => ⟨mem_univ _, z.1.property.2⟩))
      (continuous_fst.comp continuous_subtype_val)
  have tOk (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun tau => sigma (x, tau)) (k1w (x, t)) t := by
    apply (okj F c hc x0 x ht).congr_deriv
    change -(∫ y in x0..x,
      (abB F c t y + ajm F c t y) * oc F c t y) =
        ∫ y in x0..x, Vt (y, t)
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y _hy
    simpa only [neg_mul] using (tOi t ht y).symm
  let jrm : ℝ × ℝ → ℝ := fun z => (deriv psi (sigma z / r) / r) * k1w z
  have eLV : ContinuousOn jrm (univ ×ˢ Ioo a b) :=
    (((aad.continuous_deriv (by norm_num)).comp_continuousOn
      ((oO.mono hsub).div_const r)).div_const r).mul tOj
  have tOl (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun tau => phi (x, tau)) (jrm (x, t)) t := by
    apply (((aad.differentiable (by norm_num)) (sigma (x, t) / r)).hasDerivAt.comp t
      ((tOk t ht x).div_const r)).congr_deriv
    dsimp only [jrm]
    ring
  have hH : ContDiffOn ℝ ∞ H (univ ×ˢ Ioo a b) :=
    (dPa F c hε (cG9 F c hc)).mul hV
  let Ht := M08.a2O univ (Ioo a b) H
  have hHt : ContDiffOn ℝ ∞ Ht (univ ×ˢ Ioo a b) :=
    M08.b0C uniqueDiffOn_univ isOpen_Ioo H hH
  have cZl (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun tau => H (x, tau)) (Ht (x, t)) t :=
    M08.czC isOpen_Ioo H hH (mem_univ x) ht
  let Z' : ℝ × ℝ → ℝ := fun z => jrm z * H z + phi z * Ht z
  have hZ' : ContinuousOn Z' (univ ×ˢ Ioo a b) :=
    (eLV.mul hH.continuousOn).add ((jw.mono hsub).mul hHt.continuousOn)
  have gsw (t : ℝ) (ht : t ∈ Ioo a b) (x : ℝ) :
      HasDerivAt (fun tau => Z (x, tau)) (Z' (x, t)) t := by
    simpa only [Z, Z', H, mul_assoc] using (tOl t ht x).fun_mul (cZl t ht x)
  have hZt : ContinuousOn Zt (univ ×ˢ Ioo a b) :=
    hZ'.congr fun z hz => (gsw z.2 hz.2 z.1).deriv
  refine ⟨hI, hZt, fun t ht x => (gsw t ht x).differentiableAt.hasDerivAt, ?_⟩
  intro t ht
  have sO (s : ℝ) (hs : s ∈ Ioo a b) : Continuous (fun x => Z (x, s)) :=
    hZ.comp_continuous (continuous_id.prodMk continuous_const)
      (fun _ => ⟨mem_univ _, Ioo_subset_Icc_self hs⟩)
  have tOm (s : ℝ) (hs : s ∈ Ioo a b) : Continuous (fun x => Zt (x, s)) :=
    hZt.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, hs⟩)
  obtain ⟨l, u, _htu, iJ, lU⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (isOpen_Ioo.mem_nhds ht)
  obtain ⟨K, hK⟩ :=
    (isCompact_uIcc.prod (isCompact_Icc : IsCompact (Icc l u))).exists_bound_of_continuousOn
      (hZt.mono (prod_mono (subset_univ (uIcc alpha beta)) lU))
  change HasDerivAt (fun s => ∫ x in alpha..beta, Z (x, s))
    (∫ x in alpha..beta, Zt (x, t)) t
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => Z (x, s)) (F' := fun s x => Zt (x, s))
    (bound := fun _ => K) iJ ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((sO s hs).intervalIntegrable _ _).aestronglyMeasurable_restrict_uIoc
  · exact (sO t ht).intervalIntegrable _ _
  · exact ((tOm t ht).intervalIntegrable _ _).aestronglyMeasurable_restrict_uIoc
  · exact Eventually.of_forall fun x hx s hs => hK (x, s) ⟨uIoc_subset_uIcc hx, hs⟩
  · exact Eventually.of_forall fun x _hx s hs =>
      (gsw s (lU hs) x).differentiableAt.hasDerivAt
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem cPY
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c)
    (Y Z : (z : ℝ × ℝ) → Qk (𝓡 n) (c z.1 z.2))
    (hY : Qo 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Y z⟩ : Qj (𝓡 n) M))
      (univ ×ˢ Ioo a b))
    (hZ : Qo 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Z z⟩ : Qj (𝓡 n) M))
      (univ ×ˢ Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    ab4 F c t
      (fun y => (F.metric t).inner (c y t) (Y (y, t)) (Z (y, t))) x =
      (F.metric t).inner (c x t)
        (arh F c t (fun y => Y (y, t)) x) (Z (x, t)) +
      (F.metric t).inner (c x t) (Y (x, t))
        (arh F c t (fun y => Z (y, t)) x) := by
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hs : Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y : ℝ => (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have aak : Ql 𝓘(ℝ, ℝ) (𝓡 n) (fun y => c y t) x :=
    ((hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)).comp x hs
  have hYs : Ql 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨c y t, Y (y, t)⟩ : Qj (𝓡 n) M)) x :=
    ((hY.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)).comp x hs
  have hZs : Ql 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨c y t, Z (y, t)⟩ : Qj (𝓡 n) M)) x :=
    ((hZ.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)).comp x hs
  have hpair := bSs (F.connection t) aak hYs hZs
  rw [ab4, hpair.deriv]
  simp only [arh, map_smul, smul_apply, smul_eq_mul, mul_add]
theorem k0S [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (i : ℕ) :
    Qn ℝ ∞ (fun z : ℝ × ℝ => aiN F c i z.2 z.1)
      (univ ×ˢ Ioo a b) := by
  have nQ := u9.bsO F c hc i
  exact clf F c hc.aoa
    (fun z => abb F c i z.2 z.1)
    (fun z => abb F c i z.2 z.1) nQ nQ
theorem k0N [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    am2 F c t (aiN F c i t) x =
      2 * (F.metric t).inner (c x t)
        (abb F c (i + 2) t x) (abb F c i t x) +
      2 * aiN F c (i + 1) t x := by
  let Y : (z : ℝ × ℝ) → Qk (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c i z.2 z.1
  let Z : (z : ℝ × ℝ) → Qk (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c (i + 1) z.2 z.1
  have hY := u9.bsO F c hc i
  have hZ := u9.bsO F c hc (i + 1)
  let P : ℝ → ℝ := fun y => (F.metric t).inner (c y t) (Z (y, t)) (Y (y, t))
  have aPM (y : ℝ) :
      ab4 F c t (aiN F c i t) y = 2 * P y := by
    have h := cPY F c hc Y Y hY hY ht y
    change ab4 F c t (aiN F c i t) y =
      (F.metric t).inner (c y t) (Z (y, t)) (Y (y, t)) +
        (F.metric t).inner (c y t) (Y (y, t)) (Z (y, t)) at h
    rw [(F.metric t).symm (c y t) (Y (y, t)) (Z (y, t))] at h
    dsimp only [P]
    linarith
  have hP : Qf ℝ ∞ P :=
    (clf F c hc.aoa Z Y hZ hY).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have ckE : deriv (fun y => 2 * P y) x = 2 * deriv P x :=
    (((hP.differentiable (by simp)) x).hasDerivAt.const_mul 2).deriv
  have jg : ab4 F c t (fun y => 2 * P y) x =
      2 * ab4 F c t P x := by
    dsimp only [ab4]
    rw [ckE]
    ring
  have hpair := cPY F c hc Z Y hZ hY ht x
  change ab4 F c t P x =
    (F.metric t).inner (c x t)
      (abb F c (i + 2) t x) (abb F c i t x) +
      aiN F c (i + 1) t x at hpair
  change ab4 F c t
    (fun y => ab4 F c t (aiN F c i t) y) x = _
  rw [show (fun y => ab4 F c t (aiN F c i t) y) =
      (fun y => 2 * P y) from funext aPM, jg, hpair]
  ring
theorem tNy
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    (F.metric t).inner (c x t) (abb F c 1 t x)
      (afv F c t x) = -abB F c t x := by
  have hpair := cPY F c hc
    (fun z => adK F c z.2 z.1)
    (fun z => afv F c z.2 z.1)
    (dlO F c hc) (czy F c hc) ht x
  have hzero : (fun y => (F.metric t).inner (c y t)
      (adK F c t y) (afv F c t y)) =
      (fun _ : ℝ => 0) := by
    funext y
    exact gsm F c hc (Ioo_subset_Icc_self ht) y
  rw [hzero, ab4, deriv_const, mul_zero] at hpair
  change 0 = (F.metric t).inner (c x t) (abb F c 1 t x)
    (afv F c t x) + abB F c t x at hpair
  linarith
theorem h3i [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (i : ℕ) {t : ℝ} (ht : t ∈ Ioo a b) :
    Function.Periodic (aiN F c i t) c9 := by
  have k0T (d : ℝ → ℝ → M) (j : ℕ) :
      (fun y => abb F d j t y) =
        (fun y => abb F (fun z _ => d z t) j t y) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext y
      change arh F d t (fun z => abb F d j t z) y =
        arh F (fun z _ => d z t) t
          (fun z => abb F (fun w _ => d w t) j t z) y
      rw [ih]
      rfl
  have hsq (d : ℝ → ℝ → M) (y : ℝ) :
      aiN F d i t y =
        aiN F (fun z _ => d z t) i t y := by
    dsimp only [aiN]
    rw [congrFun (k0T d i) y]
  have hpos (y : ℝ) : 0 < deriv (fun z : ℝ => z + c9) y := by
    have hd : Qh (fun z : ℝ => z + c9) 1 y :=
      (hasDerivAt_id y).add_const c9
    rw [hd.deriv]
    norm_num
  intro x
  have aeF := u9.ojJ F c hc
    (differentiable_id.add_const c9) hpos ht i x
  have sO : (fun y _ : ℝ => c (y + c9) t) =
      (fun y _ : ℝ => c y t) := by
    funext y s
    exact hc.periodic t (Ioo_subset_Icc_self ht) y
  calc
    aiN F c i t (x + c9) =
        aiN F (fun y s => c (y + c9) s) i t x :=
      aeF.symm
    _ = aiN F (fun y _ => c (y + c9) t) i t x := hsq _ x
    _ = aiN F (fun y _ => c y t) i t x := by rw [sO]
    _ = aiN F c i t x := (hsq c x).symm
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem tOt (hc : aeE F c)
    {K0 K1 K2 : ℝ} (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    Qh
        (fun tau => ati F c ε tau x * oc F c tau x)
        ((d5M F c t x / (2 * ati F c ε t x) -
          ati F c ε t x *
            (abB F c t x + ajm F c t x)) *
          oc F c t x) t ∧
      deriv (fun tau => ati F c ε tau x * oc F c tau x) t ≤
        (am2 F c t (ati F c ε t) x +
          (aAS K0 K1 K2 + K2) * ati F c ε t x +
          aAS K0 K1 K2) * oc F c t x := by
  have hR := k1y F c hε
    (epZ F c hc ht x)
  have hD : Qh
      (fun tau => ati F c ε tau x * oc F c tau x)
      ((d5M F c t x / (2 * ati F c ε t x) -
        ati F c ε t x *
          (abB F c t x + ajm F c t x)) *
        oc F c t x) t := by
    apply (hR.mul (czh F c hc ht x)).congr_deriv
    ring
  refine ⟨hD, ?_⟩
  have hb := k1z F c hc h0 h1 h2 af6 hε ht x
  rw [hR.deriv] at hb
  have hclosed := Set.Ioo_subset_Icc_self ht
  have hunit := (bxQ F c hc hclosed x).le
  have m5 : -K2 ≤ ajm F c t x :=
    (abs_le.mp (af6.e4 t hclosed (c x t)
      (afv F c t x) (afv F c t x) hunit hunit)).1
  have k1A := mul_le_mul_of_nonneg_left m5 (d5I F c hε t x).le
  have c7S : ah2 F c t x ^ 3 ≤
      ati F c ε t x * abB F c t x := by
    calc
      _ = ah2 F c t x * ah2 F c t x ^ 2 := by ring
      _ ≤ ati F c ε t x * ah2 F c t x ^ 2 :=
        mul_le_mul_of_nonneg_right (fIA F c ε t x) (sq_nonneg _)
      _ = _ := by rw [bLo F c t x]
  have hscalar :
      d5M F c t x / (2 * ati F c ε t x) -
        ati F c ε t x *
          (abB F c t x + ajm F c t x) ≤
      am2 F c t (ati F c ε t) x +
        (aAS K0 K1 K2 + K2) * ati F c ε t x +
        aAS K0 K1 K2 := by
    nlinarith only [hb, c7S, k1A]
  rw [hD.deriv]
  exact mul_le_mul_of_nonneg_right hscalar (aPJ F c t x)
theorem tN2 (hc : aeE F c)
    {K0 K1 K2 : ℝ} (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {alpha beta x0 x : ℝ} (hab : alpha ≤ beta)
    (hx0 : x0 ∈ Set.Icc alpha beta) (hx : x ∈ Set.Icc alpha beta)
    {t r B P1 ε : ℝ} (ht : t ∈ Set.Ioo a b) (hε : 0 < ε) (hr : 0 < r)
    (hB : 0 ≤ B) (hcap : ∀ y ∈ Set.Icc alpha beta, ah2 F c t y ≤ B)
    (psi : ℝ → ℝ) (hP1 : 0 ≤ P1) (aad : Qf ℝ 2 psi)
    (tOu : 0 ≤ psi (akH F c t x0 x / r))
    (k1x : |deriv psi (akH F c t x0 x / r)| ≤ P1) :
    DifferentiableAt ℝ
        (fun tau => psi (akH F c tau x0 x / r) *
          ati F c ε tau x * oc F c tau x) t ∧
      deriv (fun tau => psi (akH F c tau x0 x / r) *
          ati F c ε tau x * oc F c tau x) t ≤
        ((P1 / r) * (K2 * akH F c t alpha beta +
            B * aNF F c t alpha beta) *
            ati F c ε t x +
          psi (akH F c t x0 x / r) *
            am2 F c t (ati F c ε t) x +
          (aAS K0 K1 K2 + K2) * psi (akH F c t x0 x / r) *
            ati F c ε t x +
          aAS K0 K1 K2 * psi (akH F c t x0 x / r)) *
          oc F c t x := by
  let phi := fun tau => psi (akH F c tau x0 x / r)
  let density := fun tau => ati F c ε tau x * oc F c tau x
  let C := (P1 / r) * (K2 * akH F c t alpha beta +
    B * aNF F c t alpha beta)
  have j8 := tOn F c hc af6 h2 hab hx0 hx
    ht hr hB hcap psi hP1 ((aad.differentiable (by norm_num)) _) k1x
  have hd := tOt F c hc h0 h1 h2 af6 hε ht x
  have jw : Qh phi (deriv phi t) t := j8.1.differentiableAt.hasDerivAt
  have hdensity : Qh density (deriv density t) t := hd.1.differentiableAt.hasDerivAt
  have hprod : Qh
      (fun tau => psi (akH F c tau x0 x / r) *
        ati F c ε tau x * oc F c tau x)
      (deriv phi t * density t + phi t * deriv density t) t := by
    simpa only [phi, density, mul_assoc] using jw.fun_mul hdensity
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.deriv]
  have tOv : deriv phi t ≤ C := (le_abs_self _).trans j8.2
  have tOw : 0 ≤ density t :=
    mul_nonneg (d5I F c hε t x).le (aPJ F c t x)
  calc
    _ ≤ C * density t + phi t *
        ((am2 F c t (ati F c ε t) x +
          (aAS K0 K1 K2 + K2) * ati F c ε t x +
          aAS K0 K1 K2) * oc F c t x) :=
      add_le_add (mul_le_mul_of_nonneg_right tOv tOw)
        (mul_le_mul_of_nonneg_left hd.2 tOu)
    _ = _ := by dsimp only [C, phi, density]; ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tEX
    (F : bY n M (Icc a b)) {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J)
    (hH : Qo 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × ℝ => (⟨c z.1 z.2, adK F c z.2 z.1⟩ :
        Qj (𝓡 n) M)) (univ ×ˢ interior J))
    {t : ℝ} (ht : t ∈ interior J) (x : ℝ) :
    Qh (fun s => oc F c s x)
      (-(ajm F c t x + abB F c t x) *
        oc F c t x) t := by
  have htJ : t ∈ J := interior_subset ht
  have htF : t ∈ Ioo a b := by
    simpa only [interior_Icc] using interior_mono hc.aIH ht
  have hopen : IsOpen (univ ×ˢ interior J : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_interior
  have hmem : (x, t) ∈ (univ ×ˢ interior J : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have htime : Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun s : ℝ => (x, s)) t :=
    ((differentiableAt_const x).prodMk differentiableAt_id).mdifferentiableAt
  have oD (y : ℝ) : Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun z : ℝ => (z, t)) y :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  have tEY := ((hc.bE3.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
    (by norm_num)).comp t htime
  have ofT (y : ℝ) :=
    (hc.wA_regular t htJ y).mdifferentiableAt (by norm_num)
  have hS (y : ℝ) :=
    (b9M F c (hc.wA_regular t htJ)
      (hc.immersed t htJ) y).mdifferentiableAt (by norm_num)
  have jpE := ((hH.contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
    (by norm_num)).comp x (oD x)
  have hT : Qo 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × ℝ => (⟨c z.1 z.2, jV (fun s => c z.1 s) z.2⟩ :
        Qj (𝓡 n) M)) (univ ×ˢ interior J) := by
    apply hH.congr
    intro z hz
    exact congrArg (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (c z.1 z.2))
      (hc.equation z.2 hz.2 z.1)
  let D := F.connection t
  obtain ⟨epH, eLo⟩ :=
    tEZ D c hopen hc.bE3 hT hmem
  let X := fun y => jV (n := n) (fun z => c z t) y
  let S := afv F c t
  let H := adK F c t
  let v := oc F c t x
  have oM (y : ℝ) : 0 < oc F c t y :=
    Real.sqrt_pos.mpr ((F.metric t).pos _ _ (hc.immersed t htJ y))
  have hv : v ≠ 0 := (oM x).ne'
  have hunit (y : ℝ) : (F.metric t).inner (c y t) (S y) (S y) = 1 := by
    have hne := (oM y).ne'
    simp only [S, afv, map_smul, smul_apply, smul_eq_mul]
    rw [← oY.cr6 F c t y]
    field_simp
  have horth (y : ℝ) : (F.metric t).inner (c y t) (H y) (S y) = 0 := by
    have hpair := oY.bSs D (ofT y) (hS y) (hS y)
    have hconst : (fun z => (F.metric t).inner (c z t) (S z) (S z)) =
        fun _ : ℝ => (1 : ℝ) := funext hunit
    rw [hconst] at hpair
    have heq := hpair.unique (hasDerivAt_const y (1 : ℝ))
    have hz : (F.metric t).inner (c y t)
        (adf D (fun z => c z t) S y) (S y) = 0 := by
      rw [(F.metric t).symm (c y t) (S y)] at heq
      linarith
    dsimp only [D, S] at hz
    simp only [H, S, adK, arh, map_smul, smul_apply,
      smul_eq_mul, hz, mul_zero]
  have hX : X x = v • S x := by
    symm
    change v • (v⁻¹ • X x) = X x
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hDS : adf D (fun y => c y t) S x = v • H x := by
    symm
    change v • (v⁻¹ • adf D (fun y => c y t) S x) = _
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  have hpair : Qh (fun y => (F.metric t).inner (c y t) (S y) (H y))
      ((F.metric t).inner (c x t)
        (adf D (fun y => c y t) S x) (H x) +
      (F.metric t).inner (c x t) (S x)
        (adf D (fun y => c y t) H x)) x :=
    oY.bSs D (ofT x) (hS x) jpE
  have hzero : (fun y => (F.metric t).inner (c y t) (S y) (H y)) =
      fun _ : ℝ => 0 := by
    funext y
    rw [(F.metric t).symm (c y t) (S y) (H y)]
    exact horth y
  rw [hzero] at hpair
  have hvalue := hpair.unique (hasDerivAt_const x (0 : ℝ))
  rw [hDS] at hvalue
  simp only [map_smul, smul_apply, smul_eq_mul] at hvalue
  have d2G : (F.metric t).inner (c x t) (S x)
      (adf D (fun y => c y t) H x) =
        -v * abB F c t x := by
    change v * abB F c t x + _ = 0 at hvalue
    linarith
  have mD : (F.metric t).inner (c x t) (X x)
      (adf D (fun y => c y t) H x) =
        -v ^ 2 * abB F c t x := by
    rw [hX]
    simp only [map_smul, smul_apply, smul_eq_mul, d2G]
    ring
  have bn2 := (F.metric t).symm (c x t)
    (adf D (fun y => c y t) H x) (X x)
  rw [mD] at bn2
  obtain ⟨A, hA⟩ := (M04.isSmoothCovariantTensor_ricciEvaluation D).1 (c x t)
  have jg := A.map_smul_univ (fun _ : Fin 2 => v) (fun _ : Fin 2 => S x)
  rw [← hA, ← hA] at jg
  have m5 : D.e4 (c x t) (X x) (X x) = v ^ 2 * ajm F c t x := by
    rw [hX]
    simpa only [aO.v9, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ajm, D, S] using jg
  have heq : (fun y => jV (fun s => c y s) t) = H :=
    funext (hc.equation t ht)
  rw [heq] at eLo
  have an1 := oY.fcP F (γ := fun s => c x s)
    (Y := fun s => jV (fun y => c y s) x)
    (Z := fun s => jV (fun y => c y s) x) htF tEY epH epH
  have hsq : Qh (fun s => (oc F c s x) ^ 2)
      (-2 * (ajm F c t x + abB F c t x) * v ^ 2) t := by
    apply (an1.congr_of_eventuallyEq
      (Eventually.of_forall (fun s => oY.cr6 F c s x))).congr_deriv
    rw [eLo]
    change -2 * D.e4 (c x t) (X x) (X x) +
      (F.metric t).inner (c x t)
        (adf D (fun y => c y t) H x) (X x) +
      (F.metric t).inner (c x t) (X x)
        (adf D (fun y => c y t) H x) = _
    rw [mD, bn2, m5]
    ring
  have h := hsq.sqrt (pow_ne_zero 2 hv)
  have yT : (fun s => oc F c s x) =ᶠ[𝓝 t]
      (fun s => Real.sqrt (oc F c s x ^ 2)) :=
    Eventually.of_forall fun s => (Real.sqrt_sq (oY.aPJ F c s x)).symm
  apply (h.congr_of_eventuallyEq yT).congr_deriv
  rw [Real.sqrt_sq (oY.aPJ F c t x)]
  change -2 * _ * v ^ 2 / (2 * v) = -_ * v
  field_simp
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
namespace PoincareMT.u9
open amv cfq
theorem ogq
    {iota E : Type*} [Countable iota]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace (State iota)] [BorelSpace (State iota)]
    (lambda : iota → NNReal) (w : State iota) {T0 r0 : ℝ} (hT0 : 0 < T0) (hr0 : 0 < r0)
    (M : E →L[ℝ] State iota →L[ℝ] State iota)
    (G : ℝ → State iota → E) (Q : ℝ → State iota → State iota)
    (bZ8 : Continuous (Function.uncurry G)) (dOW : Continuous (Function.uncurry Q))
    (KG KQ : NNReal)
    (hG : ∀ t ∈ Icc 0 T0, ∀ u v, ‖u‖ ≤ ‖w‖ + r0 → ‖v‖ ≤ ‖w‖ + r0 →
      ‖G t u - G t v‖ ≤ KG * ‖u - v‖)
    (hQ : ∀ t ∈ Icc 0 T0, ∀ u v, ‖u‖ ≤ ‖w‖ + r0 → ‖v‖ ≤ ‖w‖ + r0 →
      ‖Q t u - Q t v‖ ≤ KQ * ‖u - v‖)
    (hzero : G 0 w = 0) :
    let eps : ℝ := 1 / (4 * (‖M‖ + 1))
    let V := fun t : ℝ => aKK lambda t.toNNReal w
    let J := aea lambda
    let C := bsU lambda r0
    ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧ ∃ N : csa lambda w T,
      (N.bV9 : ℝ) = ‖M‖ * eps ∧
      (N.aI9 : ℝ) = 2 * ‖M‖ * KG ∧
      (N.aOp : ℝ) =
        2 * (KQ + ‖M‖ * (KG * (‖w‖ + r0) + eps + KG * r0)) ∧
      (N.bV9 : ℝ) < 1 / 2 ∧
      ∀ᵐ t ∂aeL T, ∀ x,
        N.toFun t x = M (G t (V t + J (C x))) (aII lambda w t + x) +
          Q t (V t + J (C x)) - M (G t (V t + J (C x))) (J (V t + J (C x))) ∧
        (‖J x‖ ≤ r0 →
          N.toFun t x = M (G t (V t + J x)) (aII lambda w t + x) +
            Q t (V t + J x) - M (G t (V t + J x)) (J (V t + J x))) := by
  let eps : ℝ := 1 / (4 * (‖M‖ + 1))
  have oQ : 0 < eps := by dsimp [eps]; positivity
  have tIR : ‖M‖ * eps < 1 / 2 := by
    dsimp only [eps]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith [norm_nonneg M]
  let V := fun t : ℝ => aKK lambda t.toNNReal w
  let J := aea lambda
  let a := fun t z => G t (V t + z)
  let b := fun t z => Q t (V t + z) - M (a t z) (J (V t + z))
  have hV : Continuous V := (grM lambda w).comp continuous_real_toNNReal
  have hV0 : V 0 = w := by simp [V]
  have dNs (t : ℝ) : ‖V t‖ ≤ ‖w‖ := jp4 lambda t.toNNReal w
  have hac : Continuous (Function.uncurry a) :=
    bZ8.comp (continuous_fst.prodMk ((hV.comp continuous_fst).add continuous_snd))
  have hbc : Continuous (Function.uncurry b) :=
    (dOW.comp (continuous_fst.prodMk ((hV.comp continuous_fst).add continuous_snd))).sub
      (M.continuous₂.comp (hac.prodMk
        (J.continuous.comp ((hV.comp continuous_fst).add continuous_snd))))
  have ha0 : Continuous (fun t => G t (V t)) := bZ8.comp (continuous_id.prodMk hV)
  obtain ⟨delta, hdelta, iJ⟩ := Metric.continuousAt_iff.mp ha0.continuousAt eps oQ
  let T := min T0 (delta / 2)
  have hT : 0 < T := lt_min hT0 (by positivity)
  have b9P : T ≤ T0 := min_le_left _ _
  have fIn : T < delta := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hbase (t : ℝ) (ht : t ∈ Icc 0 T) : ‖G t (V t)‖ ≤ eps := by
    have hdist : dist t 0 < delta := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt fIn
    have h := iJ hdist
    simpa only [hV0, hzero, dist_zero_right] using h.le
  let Kb : ℝ := KQ + ‖M‖ * (KG * (‖w‖ + r0) + eps + KG * r0)
  have hKb : 0 ≤ Kb := by dsimp [Kb]; positivity
  have hlocal : ∀ᵐ t ∂aeL T,
      ‖a t 0‖ ≤ (⟨eps, oQ.le⟩ : NNReal) ∧
      (∀ z z', ‖z‖ ≤ r0 → ‖z'‖ ≤ r0 → ‖a t z - a t z'‖ ≤ KG * ‖z - z'‖) ∧
      (∀ z z', ‖z‖ ≤ r0 → ‖z'‖ ≤ r0 → ‖b t z - b t z'‖ ≤
        (⟨Kb, hKb⟩ : NNReal) * ‖z - z'‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : t ∈ Icc 0 T0 := ⟨ht.1.le, ht.2.trans b9P⟩
    have aq1 := hbase t ⟨ht.1.le, ht.2⟩
    have hboth (z z' : State iota) (hz : ‖z‖ ≤ r0) (hz' : ‖z'‖ ≤ r0) :=
      tIS J (grN lambda)
        M (G t) (Q t) (V t) (norm_nonneg w) hr0 oQ.le KG.coe_nonneg KQ.coe_nonneg
        (dNs t) aq1 (hG t ht0) (hQ t ht0) z z' hz hz'
    refine ⟨by simpa only [a, add_zero] using aq1,
      fun z z' hz hz' => (hboth z z' hz hz').1,
      fun z z' hz hz' => (hboth z z' hz hz').2⟩
  have ohS : Continuous (fun t => b t 0) := hbc.comp (continuous_id.prodMk continuous_const)
  have hb0 : MemLp (fun t => b t 0) 2 (aeL T) :=
    (memLp_two_iff_integrable_sq_norm ohS.aestronglyMeasurable).mpr
      ((ohS.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  obtain ⟨N, bFc, hNA, hNB, hN⟩ := tIN lambda w hT.le hr0
    M a b hac hbc ⟨eps, oQ.le⟩ KG ⟨Kb, hKb⟩ hlocal hb0
  refine ⟨T, hT, b9P, N, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bFc]
    rfl
  · simp only [hNA, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm]
  · rw [hNB]
    rfl
  · rw [bFc]
    exact tIR
  · filter_upwards [hN] with t ht
    intro x
    simpa only [a, b, add_sub_assoc] using ht x
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem epL
    (F : bY n M (Icc a b)) {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J) {psi : ℝ → ℝ}
    (aad : Qf ℝ 2 psi) (hpos : ∀ x, 0 < deriv psi x)
    (hshift : ∀ x, psi (x + c9) = psi x + c9) :
    akG F (fun x t => c (psi x) t) J := by
  let d := fun x t => c (psi x) t
  let B : ℝ × ℝ → ℝ × ℝ := fun z => (psi z.1, z.2)
  have hB : Qf ℝ 1 B :=
    ((aad.of_le (by norm_num)).comp contDiff_fst).prodMk contDiff_snd
  have hmap (K : Set ℝ) : MapsTo B (univ ×ˢ K) (univ ×ˢ K) :=
    fun _ hz => ⟨mem_univ _, hz.2⟩
  have hbase : Qb (fun z : ℝ × ℝ => d z.1 z.2) (univ ×ˢ J) :=
    hc.continuous.comp (s := univ ×ˢ J) (f := B)
      hB.continuous.continuousOn (hmap J)
  have abx (t : ℝ) (ht : t ∈ J) (x : ℝ) :
      jV (n := n) (fun y => d y t) x =
        deriv psi x • jV (n := n) (fun y => c y t) (psi x) :=
    b47
      ((hc.wA_regular t ht).mdifferentiable (by norm_num) (psi x))
      ((aad.differentiable (by norm_num) x).hasDerivAt)
  have kq (t : ℝ) (ht : t ∈ J) (x : ℝ) :
      adK F d t x = adK F c t (psi x) :=
    dOy F c
      ((hc.wA_regular t ht).mdifferentiable (by norm_num))
      (aad.differentiable (by norm_num)) hpos
      ((b9M F c (hc.wA_regular t ht)
        (hc.immersed t ht) (psi x)).mdifferentiableAt (by norm_num))
  have hX : Qb (fun z : ℝ × ℝ =>
      (⟨d z.1 z.2, jV (n := n) (fun y => c y z.2) (psi z.1)⟩ :
        Qj (𝓡 n) M)) (univ ×ˢ J) :=
    hc.bbX.comp (s := univ ×ˢ J) (f := B)
      hB.continuous.continuousOn (hmap J)
  have hscalar : Qd (fun z : ℝ × ℝ => deriv psi z.1) :=
    (aad.deriv' (n := 1)).continuous.comp continuous_fst
  have abK : Qb (fun z : ℝ × ℝ =>
      (⟨d z.1 z.2, deriv psi z.1 •
        jV (n := n) (fun y => c y z.2) (psi z.1)⟩ :
          Qj (𝓡 n) M)) (univ ×ˢ J) := by
    intro z0 hz0
    let E := Qa ℝ (Fin n)
    let e := trivializationAt E (Qk (𝓡 n)) (d z0.1 z0.2)
    apply (FiberBundle.continuousWithinAt_totalSpace E _).mpr
    refine ⟨hbase z0 hz0, ?_⟩
    have hw : ContinuousWithinAt (fun z : ℝ × ℝ =>
        (e ⟨d z.1 z.2,
          jV (n := n) (fun y => c y z.2) (psi z.1)⟩).2)
        (univ ×ˢ J) z0 :=
      ((FiberBundle.continuousWithinAt_totalSpace E _).mp (hX z0 hz0)).2
    have jU := hscalar.continuousAt.continuousWithinAt.smul hw
    apply jU.congr_of_eventuallyEq_of_mem _ hz0
    have iJ : ∀ᶠ z in 𝓝[univ ×ˢ J] z0, d z.1 z.2 ∈ e.baseSet :=
      (hbase z0 hz0) (e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (d z0.1 z0.2)))
    filter_upwards [iJ] with z hz
    change (e ⟨d z.1 z.2, deriv psi z.1 •
        jV (n := n) (fun y => c y z.2) (psi z.1)⟩).2 =
      deriv psi z.1 • (e ⟨d z.1 z.2,
        jV (n := n) (fun y => c y z.2) (psi z.1)⟩).2
    simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hz] using
      (e.continuousLinearMapAt ℝ (d z.1 z.2)).map_smul
        (deriv psi z.1) (jV (n := n) (fun y => c y z.2) (psi z.1))
  have hH : Qb (fun z : ℝ × ℝ =>
      (⟨d z.1 z.2, adK F c z.2 (psi z.1)⟩ :
        Qj (𝓡 n) M)) (univ ×ˢ J) :=
    hc.bdC.comp (s := univ ×ˢ J) (f := B)
      hB.continuous.continuousOn (hmap J)
  refine
    { aIH := hc.aIH
      periodic := fun t ht x => ?_
      wA_regular := fun t ht => (hc.wA_regular t ht).comp aad.contMDiff
      bE3 := hc.bE3.comp (s := univ ×ˢ interior J) (f := B)
        hB.contMDiff.contMDiffOn (hmap (interior J))
      immersed := fun t ht x => ?_
      continuous := hbase
      bbX := abK.congr (fun z hz => ?_)
      bdC := hH.congr (fun z hz => ?_)
      equation := fun t ht x => ?_ }
  · change c (psi (x + c9)) t = c (psi x) t
    rw [hshift x]
    exact hc.periodic t ht (psi x)
  · rw [abx t ht x]
    exact smul_ne_zero (hpos x).ne' (hc.immersed t ht (psi x))
  · change (⟨d z.1 z.2, jV (n := n) (fun y => d y z.2) z.1⟩ :
        Qj (𝓡 n) M) = _
    rw [abx z.2 hz.2 z.1]
  · change (⟨d z.1 z.2, adK F d z.2 z.1⟩ :
        Qj (𝓡 n) M) = _
    rw [kq z.2 hz.2 z.1]
  · rw [kq t (interior_subset ht) x]
    exact hc.equation t ht (psi x)
theorem ohi
    (F : bY n M (Icc a b)) {c : ℝ → ℝ → M} {J : Set ℝ}
    (hc : akG F c J) {psi : ℝ → ℝ}
    (aad : ContDiff ℝ 2 psi) (hpos : ∀ x, 0 < deriv psi x)
    (hH : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, adK F c z.2 z.1⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ interior J)) :
    let d := fun x t => c (psi x) t
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × ℝ =>
        (⟨d z.1 z.2, adK F d z.2 z.1⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ interior J) := by
  let B : ℝ × ℝ → ℝ × ℝ := fun z => (psi z.1, z.2)
  have hB : ContDiff ℝ 1 B :=
    ((aad.of_le (by norm_num)).comp contDiff_fst).prodMk contDiff_snd
  have hcomp := hH.comp (s := univ ×ˢ interior J) (f := B)
    hB.contMDiff.contMDiffOn (fun _ hz => ⟨mem_univ _, hz.2⟩)
  apply hcomp.congr
  intro z hz
  have ht : z.2 ∈ J := interior_subset hz.2
  have kq := dOy F c
    ((hc.wA_regular z.2 ht).mdifferentiable (by norm_num))
    (aad.differentiable (by norm_num)) hpos
    ((b9M F c (hc.wA_regular z.2 ht)
      (hc.immersed z.2 ht) (psi z.1)).mdifferentiableAt (by norm_num))
  change (⟨c (psi z.1) z.2,
      adK F (fun x t => c (psi x) t) z.2 z.1⟩ : TangentBundle (𝓡 n) M) =
    (⟨c (psi z.1) z.2, adK F c z.2 (psi z.1)⟩ : TangentBundle (𝓡 n) M)
  rw [kq]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem grb (F : bY n M (Icc a b))
    (gamma : ℝ → M) (t : ℝ) (p8 : Function.Periodic gamma c9)
    (kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) :
    let v := oc F (fun x _ => gamma x) t
    let ell := ∫ x in (0 : ℝ)..c9, v x
    0 < ell ∧ ∃ phi : ℝ ≃ₜ ℝ,
      (∀ x, phi x = (c9 / ell) * ∫ y in (0 : ℝ)..x, v y) ∧
      ContDiff ℝ 2 (phi : ℝ → ℝ) ∧ ContDiff ℝ 2 (phi.symm : ℝ → ℝ) ∧
      phi 0 = 0 ∧ (∀ x, 0 < deriv phi x) ∧ (∀ y, 0 < deriv phi.symm y) ∧
      (∀ x, phi (x + c9) = phi x + c9) ∧
      (∀ y, phi.symm (y + c9) = phi.symm y + c9) ∧
      Function.Periodic (fun y => gamma (phi.symm y)) c9 ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => gamma (phi.symm y)) ∧
      (∀ y, jV (n := n) (fun z => gamma (phi.symm z)) y ≠ 0) ∧
      (∀ y, oc F (fun z _ => gamma (phi.symm z)) t y = ell / c9) ∧
      ∀ y, (oc F (fun z _ => gamma (phi.symm z)) t y ^ 2)⁻¹ =
        (c9 / ell) ^ 2 := by
  let v := oc F (fun x _ => gamma x) t
  let ell := ∫ x in (0 : ℝ)..c9, v x
  have hp : 0 < c9 := Real.two_pi_pos
  have hv : ContDiff ℝ 1 v := fHM F (fun x _ => gamma x) kN ajq
  have hreg : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) gamma := kN.mdifferentiable (by norm_num)
  have alA (x : ℝ) : 0 < v x := Real.sqrt_pos.mpr ((F.metric t).pos _ _ (ajq x))
  have tH5 : Function.Periodic v c9 := by
    have hX := grO hreg p8
    intro x
    have abx : jV gamma (x + c9) = jV gamma x := hX x
    have hbase : gamma (x + c9) = gamma x := p8 x
    change (F.metric t).cV (gamma (x + c9))
        (jV gamma (x + c9)) =
      (F.metric t).cV (gamma x) (jV gamma x)
    erw [abx, hbase]
  obtain ⟨hell, phi, oA, jw, hinv, hzero, hshift, dy8, hd, bzI⟩ :=
    kZd hp hv tH5 alA
  have oM (y : ℝ) :
      oc F (fun z _ => gamma (phi.symm z)) t y = ell / c9 := by
    have jg : 0 < ell / (c9 * v (phi.symm y)) :=
      div_pos hell (mul_pos hp (alA _))
    calc
      _ = (ell / (c9 * v (phi.symm y))) * v (phi.symm y) :=
        cr5 F (fun x _ => gamma x) (hreg _) (bzI y).1 jg.le
      _ = ell / c9 := by field_simp [(alA (phi.symm y)).ne']
  refine ⟨hell, phi, oA, jw, hinv, hzero, fun x => (hd x).2,
    fun y => (bzI y).2, hshift, dy8, ?_, ?_, ?_, oM, ?_⟩
  · intro y
    dsimp only
    rw [dy8, p8]
  · exact kN.comp hinv.contMDiff
  · intro y
    rw [b47 (hreg _) (bzI y).1]
    exact smul_ne_zero (div_pos hell (mul_pos hp (alA _))).ne' (ajq _)
  · intro y
    rw [oM]
    change ((ell / c9) ^ 2)⁻¹ = (c9 / ell) ^ 2
    rw [← inv_pow, inv_div]
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
namespace PoincareMT.u9
open amv cfq
variable {iota : Type*} [Countable iota] (lambda : iota → NNReal)
  (w : State iota) {T : ℝ}
noncomputable def avR (hT : 0 ≤ T) (F : aiB iota T) :
    bLr iota T where
  toFun t := aKK lambda (t : ℝ).toNNReal w + bSt hT lambda F t
  continuous_toFun :=
    ((grM lambda w).comp
      (continuous_real_toNNReal.comp continuous_subtype_val)).add
      (bSt hT lambda F).continuous
theorem dOA (hT : 0 ≤ T) (F : aiB iota T) :
    avR lambda w hT F ⟨0, le_rfl, hT⟩ = w ∧
      (∀ t : Icc (0 : ℝ) T,
        aea lambda (avR lambda w hT F t) =
          aKK lambda (t : ℝ).toNNReal (aea lambda w) +
            aD0 lambda F t) ∧
      (∀ t : Icc (0 : ℝ) T,
        ‖avR lambda w hT F t - aKK lambda (t : ℝ).toNNReal w‖ ≤
          (Real.sqrt T + 1) * ‖F‖) ∧
      ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
        aea lambda
          (aII lambda w t + awD hT lambda F t) =
            avR lambda w hT F ⟨t, ht⟩ := by
  have hzero : bSt hT lambda F ⟨0, le_rfl, hT⟩ = 0 := by
    apply lp.ext
    funext i
    rw [jp5]
    simp only [kZf, lp.coeFn_zero, Pi.zero_apply, mul_zero]
  have hcomm (t : NNReal) :
      aea lambda (aKK lambda t w) =
        aKK lambda t (aea lambda w) := by
    apply lp.ext
    funext i
    simp only [aea, eIy, fIj]
    ring
  have htrace (t : Icc (0 : ℝ) T) :
      aea lambda (bSt hT lambda F t) =
        aD0 lambda F t := by
    apply lp.ext
    funext i
    change 1 / Real.sqrt (1 + (lambda i : ℝ)) * bSt hT lambda F t i = _
    rw [jp5, one_div, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0 < 1 + (lambda i : ℝ))).ne', one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change aKK lambda (0 : ℝ).toNNReal w + bSt hT lambda F ⟨0, le_rfl, hT⟩ = w
    simp only [hzero, Real.toNNReal_zero, hD7, ContinuousLinearMap.id_apply, add_zero]
  · intro t
    change aea lambda
      (aKK lambda (t : ℝ).toNNReal w + bSt hT lambda F t) = _
    rw [map_add, hcomm, htrace]
  · intro t
    change ‖aKK lambda (t : ℝ).toNNReal w + bSt hT lambda F t -
      aKK lambda (t : ℝ).toNNReal w‖ ≤ _
    rw [add_sub_cancel_left]
    exact ((bSt hT lambda F).norm_coe_le_norm t).trans
      (jp6 hT lambda F)
  · filter_upwards [grP hT lambda F,
      ae_restrict_mem measurableSet_Ioc] with t ht hmem
    intro htmem
    change aea lambda
      (aII lambda w t + awD hT lambda F t) =
        aKK lambda t.toNNReal w + bSt hT lambda F ⟨t, htmem⟩
    rw [map_add, (kZc lambda w hmem.1).1, ht htmem]
end PoincareMT.u9
end
section
open Set PoincareMT.amv
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
local notation "S" => State ((ℤ × Fin 2) × ι)
local notation "H" => lp (fun _ : ℤ => ℂ) 2
theorem ohJ
    (M : H →L[ℝ] S →L[ℝ] S)
    (hM : ∀ c u i, aAw (L := L) 0 0 (by omega)
        (aDm.symm (aC4 ℝ (M c u) i)) =
      aAw (L := L) 0 0 (by omega) c *
        aAw (L := L) 0 0 (by omega)
          (aDm.symm (aC4 ℝ u i)))
    (s : ℝ) (c : H) (u : S) :
    arK (L := L) s (M c u) =
      M (bIi (L := L) s c)
        (arK (L := L) s u) := by
  apply (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).injective
  funext i
  apply aDm.symm.injective
  apply c9e (L := L)
  rw [(epJ s (M c u)).1 i,
    (fcU s _).1,
    fIc, hM, hM,
    fIc,
    (epJ s u).1 i,
    (fcU s _).1,
    fIc]
  rfl
theorem ohK
    (G : ℝ × S → H) (Q : ℝ × S → S)
    (g : ℝ → ((Fin 2 × ι) → ℝ) → ℝ)
    (q : ℝ → ((Fin 2 × ι) → ℝ) → ι → ℝ)
    {O : Set (ℝ × S)}
    (aWj : ∀ t u, 0 ≤ t → (t, u) ∈ O → ∀ x : Qi L,
      aAw (L := L) 0 0 (by omega) (G (t, u)) x =
        (g t (fun j => akB (L := L) 1 j.1 (by omega) u x j.2) : ℂ) ∧
      ∀ i, aAw (L := L) 0 0 (by omega)
          (aDm.symm (aC4 ℝ (Q (t, u)) i)) x =
        (q t (fun j => akB (L := L) 1 j.1 (by omega) u x j.2) i : ℂ))
    (s : ℝ) {t : ℝ} {u : S} (ht : 0 ≤ t) (hu : (t, u) ∈ O)
    (hsu : (t, arK (L := L) s u) ∈ O) :
    G (t, arK (L := L) s u) =
        bIi (L := L) s (G (t, u)) ∧
      Q (t, arK (L := L) s u) =
        arK (L := L) s (Q (t, u)) := by
  have nQ (x : Qi L) :
      (fun j : Fin 2 × ι => akB (L := L) 1 j.1 (by omega)
        (arK (L := L) s u) x j.2) =
      fun j : Fin 2 × ι => akB (L := L) 1 j.1 (by omega)
        u (x - (s : Qi L)) j.2 := by
    funext j
    rw [ofr]
    rfl
  constructor
  · apply c9e (L := L)
    rw [fIc]
    apply ContinuousMap.ext
    intro x
    change aAw (L := L) 0 0 (by omega)
      (G (t, arK (L := L) s u)) x =
        aAw (L := L) 0 0 (by omega)
          (G (t, u)) (x - (s : Qi L))
    rw [(aWj t _ ht hsu x).1, (aWj t u ht hu _).1, nQ]
  · apply (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).injective
    funext i
    apply aDm.symm.injective
    apply c9e (L := L)
    rw [(epJ s (Q (t, u))).1 i,
      (fcU s _).1,
      fIc]
    apply ContinuousMap.ext
    intro x
    change aAw (L := L) 0 0 (by omega)
      (aDm.symm (aC4 ℝ
        (Q (t, arK (L := L) s u)) i)) x =
      aAw (L := L) 0 0 (by omega)
        (aDm.symm (aC4 ℝ (Q (t, u)) i))
          (x - (s : Qi L))
    rw [(aWj t _ ht hsu x).2 i, (aWj t u ht hu _).2 i, nQ]
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.u9.csa
open amv
variable {iota : Type*} [Countable iota]
  [Qy (State iota)]
  {lambda : iota → NNReal} {w : State iota} {T0 T : ℝ}
  (N : csa lambda w T0)
def restrict (hT : T ≤ T0) : csa lambda w T where
  toFun := N.toFun
  measurable := N.measurable
  czq := N.czq.mono_measure
    (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hT) le_rfl)
  bV9 := N.bV9
  aI9 := N.aI9
  aOp := N.aOp
  mixed := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hT) le_rfl) N.mixed
end PoincareMT.u9.csa
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {V : Type v} [Qm V] [Qu ℝ V]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem cG1 {a b : ℝ} (F : bY n M (Icc a b))
    {U : Set V} (hU : IsOpen U) {ρ : V → M}
    (hρ : Qo 𝓘(ℝ, V) (𝓡 n) ∞ ρ U)
    {f : M → ℝ} (hf : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qn ℝ ∞
      (fun z : (ℝ × V) × V => (F.metric z.1.1).inner (ρ z.1.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)) ((Icc a b ×ˢ U) ×ˢ univ) ∧
    Qn ℝ ∞
      (fun z : (ℝ × V) × V => (F.connection z.1.1).k8 f (ρ z.1.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)) ((Icc a b ×ˢ U) ×ˢ univ) := by
  let S : Set ((ℝ × V) × V) := (Icc a b ×ˢ U) ×ˢ univ
  suffices hlocal : ∀ z ∈ S,
      ContDiffWithinAt ℝ ∞
        (fun w : (ℝ × V) × V => (F.metric w.1.1).inner (ρ w.1.2)
          (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ w.1.2 w.2)
          (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ w.1.2 w.2)) S z ∧
      ContDiffWithinAt ℝ ∞
        (fun w : (ℝ × V) × V => (F.connection w.1.1).k8 f (ρ w.1.2)
          (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ w.1.2 w.2)
          (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ w.1.2 w.2)) S z from
    ⟨fun z hz => (hlocal z hz).1, fun z hz => (hlocal z hz).2⟩
  intro z hz
  let p := ρ z.1.2
  let c := chartAt E p
  let O := U ∩ ρ ⁻¹' c.source
  have hO : IsOpen O := hρ.continuousOn.isOpen_inter_preimage hU c.open_source
  have hzO : z.1.2 ∈ O := ⟨hz.1.2, mem_chart_source E p⟩
  let ψ : V → E := c ∘ ρ
  have hψ : Qn ℝ ∞ ψ O :=
    ((contMDiffOn_chart (I := 𝓡 n) (x := p)).comp
      (hρ.mono inter_subset_left) (fun _ hx => hx.2)).contDiffOn
  have hDψ := hψ.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hderiv (x : V) (hx : x ∈ O) :
      fderiv ℝ ψ x = (mfderiv (𝓡 n) (𝓡 n) c (ρ x)).comp
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hx.2)
      ((hρ.contMDiffAt (hU.mem_nhds hx.1)).mdifferentiableAt (by simp))
  have hvec (x : V) (hx : x ∈ O) (v : V) :
      aaf p (fderiv ℝ ψ x v) (ρ x) = mfderiv 𝓘(ℝ, V) (𝓡 n) ρ x v := by
    rw [hderiv x hx]
    exact bms p (ρ x) _ hx.2
  let T : Set ((ℝ × V) × V) := (Icc a b ×ˢ O) ×ˢ univ
  let C : Set ((ℝ × E) × E) := (Icc a b ×ˢ c.target) ×ˢ univ
  let P : (ℝ × V) × V → (ℝ × E) × E :=
    fun w => ((w.1.1, ψ w.1.2), fderiv ℝ ψ w.1.2 w.2)
  have hx : Qn ℝ ∞ (fun w : (ℝ × V) × V => w.1.2) T :=
    contDiff_fst.snd.contDiffOn
  have hP : Qn ℝ ∞ P T :=
    (contDiffOn_fst.fst.prodMk (hψ.comp hx (fun _ hw => hw.1.2))).prodMk
      ((hDψ.comp hx (fun _ hw => hw.1.2)).clm_apply contDiffOn_snd)
  have hPC : MapsTo P T C := fun w hw =>
    ⟨⟨hw.1.1, c.map_source hw.1.2.2⟩, mem_univ _⟩
  have d7 : Qn ℝ ∞
      (fun w : (ℝ × E) × E => (F.metric w.1.1).c7 c.symm w.1.2 w.2 w.2)
      C :=
    (((kXD F p).comp contDiffOn_fst
      (fun _ hw => hw.1)).clm_apply contDiffOn_snd).clm_apply contDiffOn_snd
  have hm := d7.comp hP hPC
  have hh := (tHz F hf p).comp hP hPC
  have hm' : Qn ℝ ∞
      (fun w : (ℝ × V) × V => (F.metric w.1.1).inner (ρ w.1.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ w.1.2 w.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ w.1.2 w.2)) T := by
    apply hm.congr
    intro w hw
    change (F.metric w.1.1).inner (ρ w.1.2) _ _ =
      (F.metric w.1.1).inner (c.symm (ψ w.1.2))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (ψ w.1.2) (fderiv ℝ ψ w.1.2 w.2))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (ψ w.1.2) (fderiv ℝ ψ w.1.2 w.2))
    erw [← aUn p _ _ (c.map_source hw.1.2.2)]
    erw [show c.symm (ψ w.1.2) = ρ w.1.2 from c.left_inv hw.1.2.2,
      hvec w.1.2 hw.1.2 w.2]
  have hh' : Qn ℝ ∞
      (fun w : (ℝ × V) × V => (F.connection w.1.1).k8 f (ρ w.1.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ w.1.2 w.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ w.1.2 w.2)) T := by
    apply hh.congr
    intro w hw
    change (F.connection w.1.1).k8 f (ρ w.1.2) _ _ =
      (F.connection w.1.1).k8 f (c.symm (ψ w.1.2))
        (aaf p (fderiv ℝ ψ w.1.2 w.2) (c.symm (ψ w.1.2)))
        (aaf p (fderiv ℝ ψ w.1.2 w.2) (c.symm (ψ w.1.2)))
    rw [show c.symm (ψ w.1.2) = ρ w.1.2 from c.left_inv hw.1.2.2,
      hvec w.1.2 hw.1.2 w.2]
  have hTS : T ∈ 𝓝[S] z := by
    have hpre : {w : (ℝ × V) × V | w.1.2 ∈ O} ∈ 𝓝 z :=
      (continuous_fst.snd.continuousAt).preimage_mem_nhds (hO.mem_nhds hzO)
    filter_upwards [self_mem_nhdsWithin (s := S) (a := z),
      mem_nhdsWithin_of_mem_nhds hpre] with w hw hwo
    exact ⟨⟨hw.1.1, hwo⟩, mem_univ _⟩
  exact ⟨(hm' z ⟨⟨hz.1.1, hzO⟩, mem_univ _⟩).mono_of_mem_nhdsWithin hTS,
    (hh' z ⟨⟨hz.1.1, hzO⟩, mem_univ _⟩).mono_of_mem_nhdsWithin hTS⟩
end PoincareMT.u9
end
section
open PoincareMT.amv
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)] {P ι : Type*} [Qc P] [Fintype ι]
theorem ogU
    (f : P → ((Fin 2 × ι) → ℝ) → ℝ)
    (f1 : P → ((Fin 2 × ι) → ℝ) → ((Fin 2 × ι) → ℝ) →L[ℝ] ℝ)
    (hfcont : Qd (fun z : P × ((Fin 2 × ι) → ℝ) => f z.1 z.2))
    (hYg : Qd (fun z : P × ((Fin 2 × ι) → ℝ) => f1 z.1 z.2))
    (hf : ∀ p z, Jc (f p) (f1 p z) z)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ p z, ‖f1 p z‖ ≤ A)
    (zO : ∀ p z w, ‖f1 p z - f1 p w‖ ≤ B * ‖z - w‖) :
    ∃ G : P → State ((ℤ × Fin 2) × ι) → lp (fun _ : ℤ => ℂ) 2,
      Qd (fun z : P × State ((ℤ × Fin 2) × ι) => G z.1 z.2) ∧
      (∀ p u x, aAw (L := L) 0 0 (by omega) (G p u) x =
        (f p (fun j : Fin 2 × ι => akB (L := L) 1 j.1 (by omega) u x j.2) : ℂ)) ∧
      ∀ p u v, ‖G p u - G p v‖ ≤ 4 * (1 + (Fintype.card (Fin 2 × ι) : ℝ)) *
        (A + B * ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
          csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖ * ‖v‖) *
          ‖u - v‖ := by
  let J := Fin 2 × ι
  let R : (J → ℂ) →L[ℝ] (J → ℝ) :=
    ContinuousLinearMap.pi (fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j))
  have hR (z : J → ℂ) : ‖R z‖ ≤ ‖z‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
    intro j
    exact (Complex.abs_re_le_norm (z j)).trans (norm_le_pi_norm z j)
  let Φ (p : P) (z : J → ℂ) : ℂ := f p (R z)
  let Φ1 (p : P) (z : J → ℂ) : (J → ℂ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((f1 p (R z)).comp R)
  have dOO : Qd (fun z : P × (J → ℂ) => Φ z.1 z.2) :=
    Complex.ofRealCLM.continuous.comp
      (hfcont.comp (continuous_fst.prodMk (R.continuous.comp continuous_snd)))
  have grD : Qd (fun z : P × (J → ℂ) => Φ1 z.1 z.2) :=
    continuous_const.clm_comp
      ((hYg.comp (continuous_fst.prodMk (R.continuous.comp continuous_snd))).clm_comp
        continuous_const)
  have hΦ (p : P) (z : J → ℂ) : Jc (Φ p) (Φ1 p z) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((hf p (R z)).comp z R.hasFDerivAt)
  have kVq (p : P) (z : J → ℂ) : ‖Φ1 p z‖ ≤ A := by
    apply ContinuousLinearMap.opNorm_le_bound _ hA
    intro v
    change ‖(f1 p (R z) (R v) : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact ((f1 p (R z)).le_opNorm (R v)).trans
      (mul_le_mul (hbound p (R z)) (hR v) (norm_nonneg _) hA)
  have tGL (p : P) (z w : J → ℂ) : ‖Φ1 p z - Φ1 p w‖ ≤ B * ‖z - w‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖(f1 p (R z) (R v) : ℂ) - (f1 p (R w) (R v) : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real]
    change ‖(f1 p (R z) - f1 p (R w)) (R v)‖ ≤ _
    calc
      _ ≤ ‖f1 p (R z) - f1 p (R w)‖ * ‖R v‖ :=
        (f1 p (R z) - f1 p (R w)).le_opNorm _
      _ ≤ (B * ‖R (z - w)‖) * ‖R v‖ := by rw [map_sub]; gcongr; exact zO p (R z) (R w)
      _ ≤ (B * ‖z - w‖) * ‖v‖ := by
        gcongr
        · exact hR (z - w)
        · exact hR v
  obtain ⟨G, bZ8, dzj, kYF⟩ :=
    tGM (L := L) Φ Φ1 dOO grD hΦ hA hB kVq tGL
  let X := hYj (L := L) (ι := ι)
  let d := ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
    csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖
  refine ⟨fun p u => G p (X u),
    bZ8.comp (continuous_fst.prodMk (X.continuous.comp continuous_snd)), ?_, ?_⟩
  · intro p u x
    rw [dzj]
    change (f p (R (cP2 (L := L) J (X u) x)) : ℂ) = _
    apply congrArg (fun z : J → ℝ => (f p z : ℂ))
    funext j
    exact (jpW (L := L) u).2.2 j x
  · intro p u v
    have hXδ : ‖X u - X v‖ ≤ ‖u - v‖ := by
      rw [← map_sub]
      exact (jpW (L := L) (u - v)).1
    have hXv : ‖X v‖ ≤ ‖v‖ := (jpW (L := L) v).1
    have hDX : ‖cP2 (L := L) J (X u - X v)‖ ≤ d * ‖u - v‖ :=
      (kYG _).trans
        (mul_le_mul_of_nonneg_left hXδ (norm_nonneg _))
    calc
      _ ≤ 4 * (1 + (Fintype.card J : ℝ)) *
          (A * ‖X u - X v‖ + B * ‖cP2 (L := L) J (X u - X v)‖ * ‖X v‖) :=
        kYF p (X u) (X v)
      _ ≤ 4 * (1 + (Fintype.card J : ℝ)) *
          (A * ‖u - v‖ + B * (d * ‖u - v‖) * ‖v‖) := by gcongr
      _ = _ := by ring
theorem tGO
    (f : P → ((Fin 2 × ι) → ℝ) → (ι → ℝ))
    (f1 : P → ((Fin 2 × ι) → ℝ) → ((Fin 2 × ι) → ℝ) →L[ℝ] (ι → ℝ))
    (hfcont : Qd (fun z : P × ((Fin 2 × ι) → ℝ) => f z.1 z.2))
    (hYg : Qd (fun z : P × ((Fin 2 × ι) → ℝ) => f1 z.1 z.2))
    (hf : ∀ p z, Jc (f p) (f1 p z) z)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ p z, ‖f1 p z‖ ≤ A)
    (zO : ∀ p z w, ‖f1 p z - f1 p w‖ ≤ B * ‖z - w‖) :
    ∃ G : P → State ((ℤ × Fin 2) × ι) → State ((ℤ × Fin 2) × ι),
      Qd (fun z : P × State ((ℤ × Fin 2) × ι) => G z.1 z.2) ∧
      (∀ p u x i, aAw (L := L) 0 0 (by omega)
          (aDm.symm (aC4 ℝ (G p u) i)) x =
        (f p (fun j : Fin 2 × ι => akB (L := L) 1 j.1 (by omega) u x j.2) i : ℂ)) ∧
      ∀ p u v, ‖G p u - G p v‖ ≤
        (1 + (Fintype.card ι : ℝ)) * (4 * (1 + (Fintype.card (Fin 2 × ι) : ℝ))) *
        (A + B * ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
          csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖ * ‖v‖) *
          ‖u - v‖ := by
  classical
  let c : ℝ := 4 * (1 + (Fintype.card (Fin 2 × ι) : ℝ))
  let d := ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
    csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖
  have xO (i : ι) :
      ∃ G : P → State ((ℤ × Fin 2) × ι) → lp (fun _ : ℤ => ℂ) 2,
        Qd (fun z : P × State ((ℤ × Fin 2) × ι) => G z.1 z.2) ∧
        (∀ p u x, aAw (L := L) 0 0 (by omega) (G p u) x =
          (f p (fun j : Fin 2 × ι => akB (L := L) 1 j.1 (by omega) u x j.2) i : ℂ)) ∧
        ∀ p u v, ‖G p u - G p v‖ ≤ c * (A + B * d * ‖v‖) * ‖u - v‖ := by
    let E : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    apply ogU (L := L) (fun p z => E (f p z))
      (fun p z => E.comp (f1 p z))
      (E.continuous.comp hfcont) (continuous_const.clm_comp hYg)
      (fun p z => E.hasFDerivAt.comp z (hf p z)) hA hB
    · intro p z
      apply ContinuousLinearMap.opNorm_le_bound _ hA
      intro v
      exact (norm_le_pi_norm (f1 p z v) i).trans
        (((f1 p z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hbound p z) (norm_nonneg v)))
    · intro p z w
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      change ‖((f1 p z - f1 p w) v) i‖ ≤ _
      exact (norm_le_pi_norm ((f1 p z - f1 p w) v) i).trans
        (((f1 p z - f1 p w).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (zO p z w) (norm_nonneg v)))
  choose G bZ8 dzj kYF using xO
  let S := aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ
  let R := aDm (ι := ℤ)
  refine ⟨fun p u => S.symm (fun i => R (G i p u)), ?_, ?_, ?_⟩
  · exact S.symm.continuous.comp (continuous_pi (fun i => R.continuous.comp (bZ8 i)))
  · intro p u x i
    change aAw (L := L) 0 0 (by omega)
      (R.symm (S (S.symm (fun i => R (G i p u))) i)) x = _
    rw [S.apply_symm_apply, R.symm_apply_apply]
    exact dzj i p u x
  · intro p u v
    rw [← map_sub]
    have hpi : ‖(fun i => R (G i p u)) - (fun i => R (G i p v))‖ ≤
        c * (A + B * d * ‖v‖) * ‖u - v‖ := by
      apply (pi_norm_le_iff_of_nonneg (by dsimp [c, d]; positivity)).mpr
      intro i
      simpa only [Pi.sub_apply, ← map_sub, R.norm_map] using kYF i p u v
    calc
      _ ≤ (1 + (Fintype.card ι : ℝ)) *
          ‖(fun i => R (G i p u)) - (fun i => R (G i p v))‖ :=
        ogV ℝ _
      _ ≤ (1 + (Fintype.card ι : ℝ)) * (c * (A + B * d * ‖v‖) * ‖u - v‖) := by gcongr
      _ = _ := by ring
end PoincareMT.u9
end
section
open AddCircle PoincareMT.amv
open scoped ContDiff
namespace PoincareMT.u9
theorem tF0 {L : ℝ} [Fact (0 < L)]
    (f : C(Qi L, ℝ)) (hf : Qf ℝ ∞ (fun x : ℝ => f (x : Qi L))) :
    ∃ w : ℝ → State (ℤ × Fin 2), Qf ℝ ∞ w ∧ ∀ a : ℝ,
      (∀ n : ℤ, aDm.symm (w a) n =
        ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
          fourierCoeff (Complex.ofRealCLM.compLeftContinuous ℝ (Qi L)
            (aAv a f)) n) ∧
      b9N (L := L) 1 0 (by omega) (w a) = aAv a f ∧
      b9N (L := L) 0 0 (by omega)
        (aea (aTn L) (w a)) = aAv a f := by
  obtain ⟨f1, f2, h1, h2, _⟩ := tF1 f
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have heq1 : (fun x : ℝ => f1 (x : Qi L)) =
      deriv (fun x : ℝ => f (x : Qi L)) := funext (fun x => (h1 x).deriv.symm)
  have heq2 : (fun x : ℝ => f2 (x : Qi L)) =
      deriv (deriv (fun x : ℝ => f (x : Qi L))) := by
    rw [← heq1]
    exact funext (fun x => (h2 x).deriv.symm)
  have hf2 : Qf ℝ ∞ (fun x : ℝ => f2 (x : Qi L)) := by
    rw [heq2]
    exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2
  let w : ℝ → State (ℤ × Fin 2) := fun a =>
    dzg (aAv a f, aAv a f2)
  have hw := (dzg (L := L)).contDiff.comp
    ((ogl f hf).prodMk (ogl f2 hf2))
  refine ⟨w, hw, ?_⟩
  intro a
  apply kYq (aAv a f) (aAv a f1)
    (aAv a f2)
  · intro x
    change HasDerivAt (fun y : ℝ => f ((y : AddCircle L) - (a : AddCircle L)))
      (f1 ((x : Qi L) - (a : Qi L))) x
    simpa only [Function.comp_def, id_eq, one_smul, AddCircle.coe_sub] using
      (h1 (x - a)).scomp x ((hasDerivAt_id x).sub_const a)
  · intro x
    change HasDerivAt (fun y : ℝ => f1 ((y : AddCircle L) - (a : AddCircle L)))
      (f2 ((x : Qi L) - (a : Qi L))) x
    simpa only [Function.comp_def, id_eq, one_smul, AddCircle.coe_sub] using
      (h2 (x - a)).scomp x ((hasDerivAt_id x).sub_const a)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tF7
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    {S T : ℝ} (haS : a < S) (hST : S < T) (hTb : T ≤ b)
    (hc : bxP F c (Icc a T)) :
    bom F c (Icc a S) := by
  have haT : a < T := haS.trans hST
  have hsub : Icc a T ⊆ Icc a b := fun _ ht => ⟨ht.1, ht.2.trans hTb⟩
  let F' := bkh F a T hsub haT
  have hc' : aeE F' c := bLl hc a T Subset.rfl haT
  have nQ (i : ℕ) : abb F' c i = abb F c i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      funext t x
      simp only [abb, ih]
      rfl
  have hj (i : ℕ) : Qo 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ =>
        (⟨c z.1 z.2, abb F c i z.2 z.1⟩ : Qj (𝓡 n) M))
      (univ ×ˢ Ioo a T) := by
    simpa only [nQ] using bsO F' c hc' i
  refine ⟨?_, ?_⟩
  · intro i
    rw [interior_Icc]
    exact ((hj i).of_le (by simp)).mono
      (fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans hST⟩)
  · intro s R has _hsR lU i
    apply (hj i).continuousOn.mono
    intro z hz
    exact ⟨hz.1, has.trans_le hz.2.1, (lU hz.2).2.trans_lt hST⟩
end PoincareMT.u9
end
section
open AddCircle PoincareMT.amv
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
theorem kZp (k : ℕ)
    (f : ℝ × ((Fin 2 × ι) → ℝ) → ℝ) (hf : Qf ℝ (k + 1) f) :
    ∃ G : ℝ × State ((ℤ × Fin 2) × ι) → lp (fun _ : ℤ => ℂ) 2,
      Qf ℝ k G ∧ ∀ t u x,
        aAw (L := L) 0 0 (by omega) (G (t, u)) x =
          (f (t, fun j : Fin 2 × ι =>
            akB (L := L) 1 j.1 (by omega) u x j.2) : ℂ) := by
  classical
  let J := Fin 2 × ι
  let H := lp (fun _ : ℤ => ℂ) 2
  let S := State ((ℤ × Fin 2) × ι)
  let R : (Option J → ℂ) →L[ℝ] ℝ × (J → ℝ) :=
    (Complex.reCLM.comp (ContinuousLinearMap.proj none)).prod
      (ContinuousLinearMap.pi (fun j => Complex.reCLM.comp (ContinuousLinearMap.proj (some j))))
  let Φ : (Option J → ℂ) → ℂ := fun z => f (R z)
  have hΦ : Qf ℝ (k + 1) Φ := Complex.ofRealCLM.contDiff.comp (hf.comp R.contDiff)
  let X := hYj (L := L) (ι := ι)
  let C : ℝ →L[ℝ] H :=
    ((lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 0).restrictScalars ℝ).comp
      Complex.ofRealCLM
  let Z : ℝ × S →L[ℝ] (Option J → H) := ContinuousLinearMap.pi (fun j =>
    match j with
    | none => C.comp (ContinuousLinearMap.fst ℝ ℝ S)
    | some i => (ContinuousLinearMap.proj i).comp (X.comp (ContinuousLinearMap.snd ℝ ℝ S)))
  obtain ⟨G, hG, aWj⟩ := tJ4 (L := L) k Φ hΦ
  refine ⟨G ∘ Z, hG.comp Z.contDiff, ?_⟩
  intro t u x
  rw [Function.comp_apply, aWj]
  change (f (R (cP2 (L := L) (Option J) (Z (t, u)) x)) : ℂ) = _
  apply congrArg (fun z => (f z : ℂ))
  apply Prod.ext
  · change (aAw (L := L) 0 0 (by omega) (lp.single 2 0 (t : ℂ)) x).re = t
    rw [(oit (L := L) 0 (t : ℂ)).1]
    simp
  · funext j
    exact (jpW (L := L) u).2.2 j x
theorem ohA (k : ℕ)
    (f : ℝ × ((Fin 2 × ι) → ℝ) → (ι → ℝ)) (hf : Qf ℝ (k + 1) f) :
    ∃ G : ℝ × State ((ℤ × Fin 2) × ι) → State ((ℤ × Fin 2) × ι),
      Qf ℝ k G ∧ ∀ t u x i,
        aAw (L := L) 0 0 (by omega)
          (aDm.symm (aC4 ℝ (G (t, u)) i)) x =
          (f (t, fun j : Fin 2 × ι =>
            akB (L := L) 1 j.1 (by omega) u x j.2) i : ℂ) := by
  classical
  have xO (i : ι) := kZp (L := L) k
    (fun z => f z i) ((contDiff_apply ℝ ℝ i).comp hf)
  choose G hG aWj using xO
  let S := aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ
  let R := aDm (ι := ℤ)
  refine ⟨fun z => S.symm (fun i => R (G i z)), ?_, ?_⟩
  · exact S.symm.contDiff.comp (contDiff_pi.mpr (fun i => R.contDiff.comp (hG i)))
  · intro t u x i
    change aAw (L := L) 0 0 (by omega)
      (R.symm (S (S.symm (fun i => R (G i (t, u)))) i)) x = _
    rw [S.apply_symm_apply, R.symm_apply_apply]
    exact aWj i t u x
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem tKW
    {c : ℝ → ℝ → M} {psi : ℝ → ℝ → ℝ} {J : Set ℝ}
    (hc : akG F c J)
    (hcomp : akG F (fun x t => c (psi x t) t) J)
    {t x w : ℝ} (ht : t ∈ interior J)
    (aad : Differentiable ℝ (fun y => psi y t))
    (hpos : ∀ y, 0 < deriv (fun z => psi z t) y)
    (htime : Qh (psi x) w t) : w = 0 := by
  have htJ : t ∈ J := interior_subset ht
  have hq : Ql ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 n)
      (fun z : ℝ × ℝ => c z.1 z.2) (psi x t, t) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((hc.bE3 (psi x t, t) ⟨mem_univ _, ht⟩).contMDiffAt
      ((isOpen_univ.prod isOpen_interior).mem_nhds ⟨mem_univ _, ht⟩)).mdifferentiableAt
        (by simp)
  have hS := b9M F c (hc.wA_regular t htJ) (hc.immersed t htJ)
  have acn : adK F (fun y s => c (psi y s) s) t x =
      adK F c t (psi x t) :=
    dOy F c
      ((hc.wA_regular t htJ).mdifferentiable (by norm_num)) aad hpos
      ((hS (psi x t)).mdifferentiableAt (by simp))
  have hchain := oeZ c hq htime
  rw [hcomp.equation t ht x, hc.equation t ht (psi x t), acn] at hchain
  have hzero : w • jV (n := n) (fun y => c y t) (psi x t) = 0 :=
    add_eq_right.mp hchain.symm
  exact (smul_eq_zero.mp hzero).resolve_right (hc.immersed t htJ (psi x t))
theorem tKK
    {c : ℝ → ℝ → M} {psi : ℝ → ℝ → ℝ} {s T : ℝ}
    (hc : akG F c (Icc s T))
    (hcomp : akG F (fun x t => c (psi x t) t) (Icc s T))
    (hcont : ∀ x, Qb (psi x) (Icc s T))
    (htime : ∀ x t, t ∈ Ioo s T → DifferentiableAt ℝ (psi x) t)
    (oD : ∀ t ∈ Ioo s T, Differentiable ℝ (fun x => psi x t))
    (hpos : ∀ t ∈ Ioo s T, ∀ x, 0 < deriv (fun y => psi y t) x)
    (oC : ∀ x, psi x s = x) :
    ∀ t ∈ Icc s T, ∀ x, psi x t = x := by
  intro t ht x
  have hderiv (r : ℝ) (hr : r ∈ interior (Icc s T)) :
      HasDerivWithinAt (psi x) 0 (interior (Icc s T)) r := by
    have hr' : r ∈ Ioo s T := by simpa only [interior_Icc] using hr
    have hd := (htime x r hr').hasDerivAt
    have hzero := tKW hc hcomp hr
      (oD r hr') (hpos r hr') hd
    rw [hzero] at hd
    exact hd.hasDerivWithinAt
  have hm : MonotoneOn (psi x) (Icc s T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s T) (hcont x) hderiv
      (fun _ _ => le_rfl)
  have ha : AntitoneOn (psi x) (Icc s T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s T) (hcont x) hderiv
      (fun _ _ => le_rfl)
  have hs : s ∈ Icc s T := ⟨le_rfl, ht.1.trans ht.2⟩
  exact (le_antisymm (ha hs ht ht.1) (hm hs ht ht.1)).trans (oC x)
end PoincareMT.u9
end
section
open AddCircle PoincareMT.amv
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
theorem oe9 (H : State ((ℤ × Fin 2) × ι)) :
    akB (L := L) 2 2 (by omega) H =
      -akB (L := L) 0 0 (by omega)
        (H - aIe (fun p : (ℤ × Fin 2) × ι => aTn L p.1) 2 H) := by
  have hm (n : ℤ) : aXX L 2 2 n =
      -(aXX L 0 0 n - aXX L 2 0 n) := by
    let omega : ℝ := 2 * Real.pi * (n : ℝ) / L
    let rho : ℝ := Real.sqrt (1 + omega ^ 2)
    have jD : rho ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < 1 + omega ^ 2)).ne'
    have hc : (rho : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr jD
    have hs : (rho : ℂ) ^ 2 = 1 + (omega : ℂ) ^ 2 := by
      exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ 1 + omega ^ 2))
    change (Complex.I * (omega : ℂ)) ^ 2 / (rho : ℂ) ^ 3 =
      -(1 / (rho : ℂ) ^ 1 - 1 / (rho : ℂ) ^ 3)
    rw [mul_pow, Complex.I_sq, pow_one]
    field_simp
    linear_combination hs
  have hscalar (u : lp (fun _ : ℤ => ℂ) 2) :
      aAw (L := L) 2 2 (by omega) u =
        -(aAw (L := L) 0 0 (by omega) u -
          aAw (L := L) 2 0 (by omega) u) := by
    have h22 := dlU (L := L)
      ⟨aXX L 2 2, (dzk (by omega)).2⟩ u
    have h00 := dlU (L := L)
      ⟨aXX L 0 0, (dzk (by omega)).2⟩ u
    have h20 := dlU (L := L)
      ⟨aXX L 2 0, (dzk (by omega)).2⟩ u
    apply h22.unique
    apply (h00.sub h20).neg.congr_fun
    intro n
    change (aXX L 2 2 n * u n) • fourier n =
      -((aXX L 0 0 n * u n) • fourier n -
        (aXX L 2 0 n * u n) • fourier n)
    rw [hm]
    simp only [neg_mul, sub_mul, neg_smul, sub_smul]
  rw [map_sub, oe8]
  ext x i
  change (aAw (L := L) 2 2 (by omega)
      (aDm.symm (aC4 ℝ H i)) x).re =
    -((aAw (L := L) 0 0 (by omega)
      (aDm.symm (aC4 ℝ H i)) x).re -
      (aAw (L := L) 2 0 (by omega)
        (aDm.symm (aC4 ℝ H i)) x).re)
  have h := congrArg (fun f : C(Qi L, ℂ) => (f x).re)
    (hscalar (aDm.symm (aC4 ℝ H i)))
  simpa only [ContinuousMap.neg_apply, ContinuousMap.sub_apply, Complex.neg_re, Complex.sub_re]
    using h
end PoincareMT.u9
end
section
open AddCircle MeasureTheory PoincareMT.amv
open scoped BigOperators Topology ContDiff
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
local notation "V" => State ((ℤ × Fin 2) × ι)
local notation "W" => EuclideanSpace ℝ ι
noncomputable def grl :
    V →L[ℝ] Lp W 2 (@haarAddCircle L _) := by
  classical
  let C (i : ι) : V →L[ℝ] lp (fun _ : ℤ => ℂ) 2 :=
    aDm.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj i).comp (aC4 ℝ).toContinuousLinearMap)
  let B (i : ι) : ℝ →L[ℝ] W :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)
  let D := (grR (L := L)).comp
    (czt (L := L) 1 (by omega))
  exact ∑ i, ((B i |>.comp Complex.reCLM).compLpL 2 haarAddCircle).comp
    ((D.restrictScalars ℝ).comp (C i))
theorem ofq (u : V)
    (hu : DifferentiableAt ℝ
      (fun s : ℝ => arK (L := L) s u) 0) :
    let q0 := fun x : AddCircle L =>
      WithLp.toLp 2 (akB (L := L) 1 0 (by omega) u x)
    let q1 := fun x : AddCircle L =>
      WithLp.toLp 2 (akB (L := L) 1 1 (by omega) u x)
    ∃ q2 : C(AddCircle L, W),
      ContDiff ℝ 2 (fun x : ℝ => q0 (x : AddCircle L)) ∧
      (∀ x : ℝ, HasDerivAt (fun y : ℝ => q1 (y : AddCircle L))
        (q2 (x : AddCircle L)) x) ∧
      (∀ x : ℝ, iteratedDeriv 2 (fun y : ℝ => q0 (y : AddCircle L)) x =
        q2 (x : AddCircle L)) ∧
      grl (L := L) u =
        ContinuousMap.toLp 2 haarAddCircle ℝ q2 := by
  classical
  let C (i : ι) : V →L[ℝ] lp (fun _ : ℤ => ℂ) 2 :=
    aDm.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj i).comp (aC4 ℝ).toContinuousLinearMap)
  let B (i : ι) : ℝ →L[ℝ] W :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i 1)
  let A (i : ι) : ℂ →L[ℝ] W := (B i).comp Complex.reCLM
  let D := (grR (L := L)).comp
    (czt (L := L) 1 (by omega))
  let f (i : ι) := aAw (L := L) 1 1 (by omega) (C i u)
  let G (i : ι) (s : ℝ) := aAw (L := L) 1 1 (by omega)
    (C i (arK (L := L) s u))
  have hY8 (i : ι) : DifferentiableAt ℝ (G i) 0 :=
    ((aAw (L := L) 1 1 (by omega)).restrictScalars ℝ).differentiableAt.comp 0
      ((C i).differentiableAt.comp 0 hu)
  have amZ (i : ι) (s : ℝ) (x : AddCircle L) : G i s x = f i (x - (s : AddCircle L)) := by
    have hs : C i (arK (L := L) s u) =
        bIi (L := L) s (C i u) := by
      change aDm.symm
        (aC4 ℝ (arK (L := L) s u) i) = _
      rw [(epJ s u).1 i,
        (fcU s _).1]
      rfl
    change aAw (L := L) 1 1 (by omega)
      (C i (arK (L := L) s u)) x = _
    rw [hs, fIc]
    rfl
  let g (i : ι) : C(AddCircle L, ℂ) := -deriv (G i) 0
  have hg (i : ι) (x : ℝ) : HasDerivAt
      (fun y : ℝ => f i (y : AddCircle L)) (g i (x : AddCircle L)) x := by
    have hd := (ContinuousMap.evalCLM ℝ (x : AddCircle L)).hasFDerivAt.comp_hasDerivAt 0
      (hY8 i).hasDerivAt
    have hd' : HasDerivAt (fun s : ℝ => G i s (x : AddCircle L))
        (deriv (G i) 0 (x : AddCircle L)) (x - x) := by
      simpa only [sub_self, Function.comp_def] using! hd
    have hc := hd'.scomp x ((hasDerivAt_const x x).sub (hasDerivAt_id x))
    change HasDerivAt (fun y : ℝ => G i (x - y) (x : AddCircle L))
      ((0 - 1 : ℝ) • deriv (G i) 0 (x : AddCircle L)) x at hc
    have heq : (fun y : ℝ => G i (x - y) (x : AddCircle L)) =
        (fun y : ℝ => f i (y : AddCircle L)) := by
      funext y
      rw [amZ, AddCircle.coe_sub, sub_sub_cancel]
    rw [heq] at hc
    simpa only [zero_sub, neg_one_smul, g, ContinuousMap.neg_apply] using hc
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  let q0 : C(AddCircle L, W) := E.symm.toContinuousLinearMap.compLeftContinuous ℝ _
    (akB (L := L) 1 0 (by omega) u)
  let q1 : C(AddCircle L, W) := E.symm.toContinuousLinearMap.compLeftContinuous ℝ _
    (akB (L := L) 1 1 (by omega) u)
  let h (i : ι) : C(AddCircle L, W) := (A i).compLeftContinuous ℝ _ (g i)
  let q2 : C(AddCircle L, W) := ∑ i, h i
  have hsum (z : AddCircle L) : (∑ i, A i (f i z)) = q1 z := by
    apply PiLp.ext
    intro i
    change WithLp.ofLp (∑ j, (f j z).re • EuclideanSpace.single j (1 : ℝ)) i = (f i z).re
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    simp
  have hq1 (x : ℝ) : HasDerivAt (fun y : ℝ => q1 (y : AddCircle L))
      (q2 (x : AddCircle L)) x := by
    have hd := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (A i).hasFDerivAt.comp_hasDerivAt x (hg i x))
    simp only [q2, ContinuousMap.sum_apply]
    change HasDerivAt (fun y : ℝ => q1 (y : AddCircle L))
      (∑ i, A i (g i (x : AddCircle L))) x
    simpa only [Function.comp_def, hsum] using hd
  have hq0 (x : ℝ) : HasDerivAt (fun y : ℝ => q0 (y : AddCircle L))
      (q1 (x : AddCircle L)) x :=
    E.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (eLg (L := L) (by omega : 0 < 1) u x)
  have e9J : deriv (fun y : ℝ => q0 (y : AddCircle L)) =
      fun y : ℝ => q1 (y : AddCircle L) := funext fun x => (hq0 x).deriv
  have kZl : deriv (fun y : ℝ => q1 (y : AddCircle L)) =
      fun y : ℝ => q2 (y : AddCircle L) := funext fun x => (hq1 x).deriv
  have tIj : ContDiff ℝ 1 (fun y : ℝ => q1 (y : AddCircle L)) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (hq1 x).differentiableAt, ?_⟩
    rw [kZl]
    exact q2.continuous.comp (AddCircle.continuous_mk' L)
  have tIk : ContDiff ℝ 2 (fun y : ℝ => q0 (y : AddCircle L)) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hq0 x).differentiableAt, by simp, ?_⟩
    rw [e9J]
    exact tIj
  change ∃ q2 : C(AddCircle L, W),
    ContDiff ℝ 2 (fun x : ℝ => q0 (x : AddCircle L)) ∧
    (∀ x : ℝ, HasDerivAt (fun y : ℝ => q1 (y : AddCircle L)) (q2 (x : AddCircle L)) x) ∧
    (∀ x : ℝ, iteratedDeriv 2 (fun y : ℝ => q0 (y : AddCircle L)) x =
      q2 (x : AddCircle L)) ∧
    grl (L := L) u = ContinuousMap.toLp 2 haarAddCircle ℝ q2
  refine ⟨q2, tIk, hq1, ?_, ?_⟩
  · intro x
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, e9J] using (hq1 x).deriv
  · have jU (i : ι) : (A i).compLpL 2 haarAddCircle (D (C i u)) =
        ContinuousMap.toLp 2 haarAddCircle ℝ (h i) := by
      change (A i).compLpL 2 haarAddCircle
        (grR (czt (L := L) 1 (by omega) (C i u))) = _
      rw [tIl (C i u) (g i) (hg i)]
      apply Lp.ext
      filter_upwards [(A i).coeFn_compLpL (ContinuousMap.toLp 2 haarAddCircle ℂ (g i)),
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℂ) (g i),
        ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) (h i)] with x hA hgx hhx
      rw [hA, hgx, hhx]
      rfl
    change (∑ i, ((A i).compLpL 2 haarAddCircle).comp
      ((D.restrictScalars ℝ).comp (C i))) u = ContinuousMap.toLp 2 haarAddCircle ℝ (∑ i, h i)
    rw [map_sum]
    simp only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', jU]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem yTh : k12.{u} := by
  intro n M _ _ _ g D
  exact aO.bRZ D
theorem yTi (jo : k12.{u}) :
    dOo.{u} := by
  have construction : k12.{u} → dOo.{u} := by
    intro _ n M _ _ _ _ _ a b F hcompact
    exact oY.yTj F hcompact
  exact construction jo
theorem tBW : dOo.{u} :=
  yTi yTh
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF.asG
variable {M : ℕ → Type u} [∀ k, Qc (M k)]
  [∀ k, Qe (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qg (𝓡 3) ∞ (M k)]
  {g : ∀ k, RiemannianMetric 3 (M k)} {p : ∀ k, M k}
theorem u8O
    (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ j : ℕ, ∀ᶠ k in atTop,
      ∀ x y : G.f9.carrier, x ∈ G.exhaustion k → y ∈ G.exhaustion k →
        ∀ (gamma : ℝ → M (G.subsequence k)) (a b : ℝ), a ≤ b →
          ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc a b) →
          gamma a = G.embedding k x → gamma b = G.embedding k y →
          MapsTo gamma (Icc a b) (G.embedding k '' G.exhaustion j) →
          G.adP.edist x y ≤
            2 * (g (G.subsequence k)).pathELength gamma a b := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro j
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun i => subset_closure.trans (G.bkG i))
  filter_upwards [G.jBo
    (closure (G.exhaustion j)) (G.aWt j) 3 (by norm_num),
    eventually_ge_atTop j] with k acM hjk
  intro x y hx hy gamma a b hab kN h0 h1 w7
  let e := G.fgD k
  have hsource : G.exhaustion j ⊆ e.source := hmono hjk
  let U : TopologicalSpace.Opens (M (G.subsequence k)) :=
    ⟨e '' G.exhaustion j,
      e.toOpenPartialHomeomorph.isOpen_image_of_subset_source (G.ae9 j) hsource⟩
  have hU : (U : Set (M (G.subsequence k))) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.toPartialEquiv.map_source (hsource hz)
  have hbound : ∀ z ∈ (U : Set (M (G.subsequence k))),
      ∀ v : TangentSpace (𝓡 3) (e.symm z),
        G.adP.inner (e.symm z) v v ≤ (2 : ℝ) ^ 2 *
          (g (G.subsequence k)).inner (e (e.symm z))
            (mfderiv (𝓡 3) (𝓡 3) e (e.symm z) v)
            (mfderiv (𝓡 3) (𝓡 3) e (e.symm z) v) := by
    rintro _ ⟨z, hz, rfl⟩
    have heq : e.symm.toPartialEquiv (e.toPartialEquiv z) = z :=
      e.toPartialEquiv.left_inv (hsource hz)
    rw [heq]
    intro v
    have hl := (acM z (subset_closure hz) v).1
    change G.adP.inner z v v ≤ (2 : ℝ) ^ 2 *
      (g (G.subsequence k)).inner (G.embedding k z)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) z v)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) z v)
    norm_num at hl ⊢
    linarith only [hl]
  obtain ⟨eta, jh, heq, uj⟩ :=
    gxJ (g (G.subsequence k)) U hab kN w7
  have hleft : e.symm (eta a : M (G.subsequence k)) = x := by
    rw [show (eta a : M (G.subsequence k)) = e x from
      (heq (left_mem_Icc.mpr hab)).trans h0]
    exact e.toPartialEquiv.left_inv hx
  have hright : e.symm (eta b : M (G.subsequence k)) = y := by
    rw [show (eta b : M (G.subsequence k)) = e y from
      (heq (right_mem_Icc.mpr hab)).trans h1]
    exact e.toPartialEquiv.left_inv hy
  have yQ := llw G.adP
    (g (G.subsequence k)) e U hU (by norm_num : (0 : ℝ) < 2) hbound (eta a) (eta b)
  rw [hleft, hright, ENNReal.ofReal_ofNat] at yQ
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : U → Type _) :=
    ⟨(ag0 (g (G.subsequence k)) U).toRiemannianMetric⟩
  have hdist : (ag0 (g (G.subsequence k)) U).edist (eta a) (eta b) ≤
      (ag0 (g (G.subsequence k)) U).pathELength eta a b :=
    Manifold.riemannianEDist_le_pathELength jh rfl rfl hab
  exact yQ.trans (mul_le_mul_right (hdist.trans_eq uj) 2)
end PoincareMT.nF.asG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.nF.asG
variable {M : ℕ → Type u} [∀ k, Qc (M k)] [∀ k, T2Space (M k)]
  [∀ k, Qe (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qg (𝓡 3) ∞ (M k)]
  {g : ∀ k, RiemannianMetric 3 (M k)} {p : ∀ k, M k}
theorem oPF
    (G : asG g p) :
    letI := G.f9.topologicalSpace
    ∀ j : ℕ, ∃ delta : ℝ, 0 < delta ∧ ∀ᶠ k in atTop,
      G.embedding k '' closure (G.exhaustion j) ⊆
        aYY (g (G.subsequence k)) (p (G.subsequence k)) delta := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let := G.f9.t2Space
  let := G.f9.t3Space
  let : Bundle.RiemannianBundle
      (TangentSpace (𝓡 3) : G.f9.carrier → Type _) :=
    ⟨G.adP.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : G.f9.carrier → Type _) :=
    ⟨⟨G.adP.inner, G.adP.toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  let : EMetricSpace G.f9.carrier :=
    EMetricSpace.ofRiemannianMetric (𝓡 3) G.f9.carrier
  intro j
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun i => subset_closure.trans (G.bkG i))
  obtain ⟨r, hr, hthick⟩ := (G.aWt j).exists_thickening_subset_open
    (G.ae9 (j + 1)) (G.bkG j)
  let delta := r / 4
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  refine ⟨delta, hdelta, ?_⟩
  filter_upwards [G.jBo
    (closure (G.exhaustion (j + 2))) (G.aWt (j + 2)) 1
      (by norm_num), eventually_ge_atTop (j + 3)] with k hk hjk
  let e := G.fgD k
  let V : TopologicalSpace.Opens G.f9.carrier :=
    ⟨G.exhaustion (j + 2), G.ae9 (j + 2)⟩
  have hVs : closure (V : Set G.f9.carrier) ⊆ e.source :=
    (G.bkG (j + 2)).trans (hmono hjk)
  have cQ : closure (G.exhaustion j) ⊆ (V : Set G.f9.carrier) :=
    (G.bkG j).trans (hmono (by omega))
  have hreg : G.embedding k '' closure (G.exhaustion j) ⊆
      baB (g (G.subsequence k)) delta := by
    rintro _ ⟨x, hx, rfl⟩
    refine u9h G.adP (g (G.subsequence k))
      e V (G.aWt (j + 2)) hVs
      (G.aWt (j + 1)) (G.bkG (j + 1))
      ?_ (cQ hx) hdelta ?_
    · intro z hz v
      have hb := (hk z (subset_closure hz) v).1
      have hn : 0 ≤ G.adP.inner z v v := by
        by_cases hv : v = 0
        · subst v
          simp +instances only [map_zero, le_refl]
        · exact (G.adP.pos z v hv).le
      change G.adP.inner z v v ≤ 4 * (g (G.subsequence k)).inner
        (G.embedding k z) (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) z v)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) z v)
      norm_num at hb
      linarith
    · intro z hz
      apply subset_closure
      apply hthick
      apply (Metric.mem_thickening_iff_exists_edist_lt _ _).mpr
      refine ⟨x, hx, ?_⟩
      change edist x z < ENNReal.ofReal (2 * delta) at hz
      rw [edist_comm]
      exact hz.trans_le (ENNReal.ofReal_le_ofReal (by dsimp [delta]; linarith))
  have hcont : ContinuousOn (G.embedding k) (closure (G.exhaustion j)) :=
    e.contMDiffOn.continuousOn.mono (cQ.trans (subset_closure.trans hVs))
  have hconnected := (G.bhm j).isPreconnected.closure.image
    (G.embedding k) hcont
  have hbase : p (G.subsequence k) ∈ G.embedding k '' closure (G.exhaustion j) :=
    ⟨G.base, subset_closure (G.a1H j), G.ay7 k⟩
  exact hconnected.subset_connectedComponentIn hbase hreg
end PoincareMT.nF.asG
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
universe u
namespace PoincareMT.nF
theorem u8A
    {n : ℕ} {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, Qe (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qg (𝓡 n) ∞ (M k)]
    [Nonempty (ball (0 : Qa ℝ (Fin n)) 1)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    {δ R ρ : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → bS0 (g k) (p k)
      (δ j) (R j) (ρ j) (N j))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j)
    (hstep : ∀ j, 4 * δ (j + 1) ≤ 2 * δ j)
    (aV7 : ∀ ε : ℝ, 0 < ε → ∃ j, 4 * δ j ≤ ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {D : ∀ _i _j : ℕ, C(ball (0 : Qa ℝ (Fin n)) 1 ×
      ball (0 : Qa ℝ (Fin n)) 1, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (x : ball (0 : Qa ℝ (Fin n)) 1 ×
        ball (0 : Qa ℝ (Fin n)) 1) =>
        dist (bcn cover (φ k) i x.1)
          (bcn cover (φ k) j x.2)) (D i j) atTop)
    (L : ℕ → ℝ≥0)
    (he : ∀ k i, LipschitzWith (L i) (bcn cover (φ k) i))
    (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤
      dist (bcn cover (φ k) i x) (bcn cover (φ k) i y))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hbound : ∀ i j, ax4
      (Subtype.val '' adN.overlap (fun i j => D i j) i j)
      (fun k => adN.azr (fun _ : ℕ => ball 0 1)
        (fun _ => isOpen_ball) (i := i) (j := j)
          (fun x => Function.invFun (bcn cover (φ k) j)
            (bcn cover (φ k) i x))))
    (B : ℕ → Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (aHj : ∀ i, Qn ℝ ∞ (B i) (ball 0 1))
    (bfJ : ∀ i m K, Qr K → K ⊆ ball (0 : Qa ℝ (Fin n)) 1 →
      Qx (fun k => iteratedFDeriv ℝ m
        ((g (φ k)).c7
          (adN.aeT (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (bcn cover (φ k) i))))
        (iteratedFDeriv ℝ m (B i)) atTop K)
    (mo : ∀ i x, x ∈ ball (0 : Qa ℝ (Fin n)) 1 →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, ∀ v, a * ‖v‖ ^ 2 ≤
        (g (φ k)).c7
          (adN.aeT (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (bcn cover (φ k) i)) x v v) :
    Nonempty (asG g p) := by
  let U : ℕ → Set (Qa ℝ (Fin n)) := fun _ => ball 0 1
  let hU : ∀ i, IsOpen (U i) := fun _ => isOpen_ball
  let : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qg (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, Ja (Piece U i) := fun i => (hU i).locallyCompactSpace
  have hopen := fun k i => jBh cover hρ hρR (φ k) i
  have hsmooth := fun k i => llI cover hρ hρR (φ k) i
  have hp := fun i j x y =>
    (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  let O := adN.a7W hp L he c hc jG hopen (fun k => hconn (φ k))
  have hO := adN.cIh U hU hp L he c hc jG
    hopen (fun k => hconn (φ k)) hsmooth hbound
  have hclosed := adN.eO9 hp L he c hc jG
    hopen (fun k => hconn (φ k))
  let := atE U hU O
  let := aQU U hU O hO
  obtain ⟨hconnected, E, hE, hEc, hEp, hEK, ctF, a1g, σ, hσ,
      F, hF, akM, a0E, w7⟩ :=
    u8u cover hρ hρR hstep hφ hD L he c hc
      jG hconn hbound
  let : ConnectedSpace (Quotient O.setoid) := hconnected
  have a4k : Monotone E := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (ctF j)
  have bfK (i : ℕ) : TendstoLocallyUniformlyOn
      (fun k => (g (φ k)).c7
        (adN.aeT U hU (bcn cover (φ k) i)))
      (B i) atTop (U i) :=
    aF4.ckD (hU i) (bfJ i 0)
  obtain ⟨ayB, hcoeff, lV⟩ :=
    adN.jBk U hU hp L he c hc
      jG hopen (fun k => hconn (φ k)) hsmooth (fun k => g (φ k)) B bfK
      aHj mo hbound
  let C := O.cl1 U hU hO hclosed
  let gQ := bof U hU O hO ayB lV
  have c0W := adN.llM
    U hU O hO hE a4k a1g F (fun k => (hF k).2.1)
    L (fun k => he (σ k)) c hc (fun k => jG (σ k))
    (fun k => hopen (σ k)) (fun k => hconn (φ (σ k))) (fun k => hsmooth (σ k))
    akM a0E (fun k => g (φ (σ k))) B aHj
    (fun i m K hK hKU V hV => hσ.tendsto_atTop.eventually (bfJ i m K hK hKU V hV))
  refine ⟨{
    f9 := C
    adP := gQ
    base := O.include 0 ⟨0, by simp⟩
    subsequence := φ ∘ σ
    ahP := hφ.comp hσ
    exhaustion := E
    ae9 := hE
    bhm := hEc
    a1H := hEp
    aWt := hEK
    bkG := ctF
    aR6 := a1g
    embedding := F
    bCJ := fun k => (hF k).1
    aRj := fun k => (hF k).2.1
    ay7 := fun k => (hF k).2.2
    cRq := ?_
    gxK := ?_ }⟩
  · intro q m K hK aHh
    obtain ⟨i, _, htarget, yQ⟩ := adN.jBl U hU O q
    have hKU : K ⊆ U i := by simpa only [htarget] using aHh
    rw [yQ]
    have abE : EqOn
        (gQ.c7 (adN.aeT U hU (O.include i)))
        (B i) (U i) :=
      adN.llN
        U hU O hO ayB lV B hcoeff i
    apply (c0W i m K hK hKU).congr_right
    intro x hx
    exact ((baA (hU i) abE m) (hKU hx)).symm
  · intro ε hε
    obtain ⟨j, hj⟩ := aV7 ε hε
    refine ⟨j, (w7 j).mono fun k hk => ⟨hk.1, ?_⟩⟩
    exact (gxL (g (φ (σ k))) (p (φ (σ k))) hj).trans hk.2
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace PoincareMT.nF.asG
variable {M : ℕ → Type u} [∀ k, Qc (M k)]
  [∀ k, Qy (M k)] [∀ k, BorelSpace (M k)]
  [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
  [∀ k, SecondCountableTopology (M k)]
  [∀ k, Qe (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qg (𝓡 3) ∞ (M k)]
  {g : ∀ k, RiemannianMetric 3 (M k)} {p : ∀ k, M k}
theorem u8P
    (G : asG g p) (V : ℝ≥0∞)
    (hV : ∀ k, (g k).e6 univ ≤ V) :
    letI := G.f9.topologicalSpace
    letI := G.f9.measurableSpace
    letI := G.f9.borelSpace
    letI := G.f9.t3Space
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    G.adP.e6 univ ≤ 8 * V := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.measurableSpace
  let := G.f9.borelSpace
  let := G.f9.t3Space
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun j => subset_closure.trans (G.bkG j))
  rw [← G.aR6, hmono.measure_iUnion]
  apply iSup_le
  intro j
  obtain ⟨k, acM, hjk⟩ := ((G.jBo
    (closure (G.exhaustion j)) (G.aWt j) 3 (by norm_num)).and
      (eventually_ge_atTop j)).exists
  let e := G.fgD k
  have hsource : G.exhaustion j ⊆ e.source := hmono hjk
  let U : TopologicalSpace.Opens (M (G.subsequence k)) :=
    ⟨e '' G.exhaustion j,
      e.toOpenPartialHomeomorph.isOpen_image_of_subset_source (G.ae9 j) hsource⟩
  have hU : (U : Set (M (G.subsequence k))) ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.toPartialEquiv.map_source (hsource hx)
  have hbound : ∀ y ∈ (U : Set (M (G.subsequence k))),
      ∀ v : TangentSpace (𝓡 3) (e.symm y),
        G.adP.inner (e.symm y) v v ≤ (2 : ℝ) ^ 2 *
          (g (G.subsequence k)).inner (e (e.symm y))
            (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) v)
            (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) v) := by
    rintro _ ⟨x, hx, rfl⟩
    have hleft : e.symm (e x) = x := e.toPartialEquiv.left_inv (hsource hx)
    rw [hleft]
    intro v
    have hl := (acM x (subset_closure hx) v).1
    change G.adP.inner x v v ≤ (2 : ℝ) ^ 2 *
      (g (G.subsequence k)).inner (G.embedding k x)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x v)
        (mfderiv (𝓡 3) (𝓡 3) (G.embedding k) x v)
    norm_num at hl ⊢
    linarith only [hl]
  let f : U → G.f9.carrier := fun y => e.symm (y : M (G.subsequence k))
  have hdist : ∀ y z, G.adP.edist (f y) (f z) ≤
      ((2 : ℝ≥0) : ℝ≥0∞) * (ag0 (g (G.subsequence k)) U).edist y z := by
    intro y z
    simpa only [ENNReal.ofReal_ofNat, ENNReal.coe_ofNat] using
      llw G.adP (g (G.subsequence k))
        e U hU (by norm_num : (0 : ℝ) < 2) hbound y z
  have himage : f '' univ = G.exhaustion j := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      obtain ⟨z, hz, hzy⟩ := y.property
      change e.symm (y : M (G.subsequence k)) ∈ G.exhaustion j
      have hleft : e.symm (e z) = z := e.toPartialEquiv.left_inv (hsource hz)
      rw [← hzy, hleft]
      exact hz
    · intro hx
      refine ⟨⟨e x, ⟨x, hx, rfl⟩⟩, mem_univ _, ?_⟩
      exact e.toPartialEquiv.left_inv (hsource hx)
  have hv := u8Q
    (ag0 (g (G.subsequence k)) U) G.adP f 2 hdist univ
  rw [himage, llT] at hv
  norm_num at hv
  exact hv.trans (mul_le_mul_right ((measure_mono (subset_univ _)).trans
    (hV (G.subsequence k))) 8)
end PoincareMT.nF.asG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.Proofs.nF.bFS
open PoincareMT.nF.iG bvM
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem jCB (N : d9 g)
    (q : aZ) (s : ℝ) (x : Qa ℝ (Fin 3)) :
    g.c7 (aqY N q s) x =
      N.scale ^ 2 • bmL N q s x := by
  have hcancel : N.scale ^ 2 * N.scale⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ N.iO.ne', one_pow]
  ext v w
  change g.c7 (aqY N q s) x v w =
    N.scale ^ 2 * (N.scale⁻¹ ^ 2 *
      g.c7 (aqY N q s) x v w)
  rw [← mul_assoc, hcancel, one_mul]
theorem vfb
    (N : d9 g) {ι : Type*}
    (q : ι → aZ) (s : ι → ℝ) (p : ι → M)
    (hs : ∀ i, s i ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hp : ∀ i, N.cO (q i, s i) ∈ (extChartAt (𝓡 3) (p i)).source)
    (n : ℕ) (hn : n + 1 ≤ ⌊N.epsilon⁻¹⌋₊)
    (hBj : akd (n + 1)
      (fun i => g.c7 (extChartAt (𝓡 3) (p i)).symm)
      (fun i => (extChartAt (𝓡 3) (p i)) (N.cO (q i, s i))))
    {b : ℝ} (hb : 0 < b)
    (hBe : ∀ i v, b * ‖v‖ ^ 2 ≤
      g.c7 (extChartAt (𝓡 3) (p i)).symm
        ((extChartAt (𝓡 3) (p i)) (N.cO (q i, s i))) v v) :
    akd (n + 1)
      (fun i => fderiv ℝ ((extChartAt (𝓡 3) (p i)) ∘ aqY N (q i) (s i)))
      (fun _ => 0) := by
  let : AddMonoid (aaI.aaT 3) :=
    (inferInstance : Qm (aaI.aaT 3)).toAddMonoid
  let e := (Diffeomorph.refl (𝓡 3) M ∞).toPartialDiffeomorph
  have hj := gym (fun _ : ι => N)
    N.epsilon_pos (by linarith [N.aiJ]) (fun _ => rfl) (n + 1) hn q s hs
  have hc (i : ι) : Qp ℝ ∞ (bmL N (q i) (s i)) 0 :=
    (eti N (q i) (s i)).contDiffAt
      ((bTf N (q i) (s i)).mem_nhds
        (cgq N (q i) (hs i)))
  let L : aaI.aaT 3 →L[ℝ] aaI.aaT 3 :=
    N.scale ^ 2 • ContinuousLinearMap.id ℝ (aaI.aaT 3)
  have hAj : akd (n + 1)
      (fun i => g.c7 (aqY N (q i) (s i))) (fun _ => 0) := by
    apply (hj.clm hc L).congr_germ
    intro i
    filter_upwards [] with x
    exact (jCB N (q i) (s i) x).symm
  have ha : 0 < N.scale ^ 2 * (1 - N.epsilon) :=
    mul_pos (sq_pos_of_pos N.iO) (by linarith [N.aiJ])
  have hAe (i : ι) (v : Qa ℝ (Fin 3)) :
      (N.scale ^ 2 * (1 - N.epsilon)) * ‖v‖ ^ 2 ≤
        g.c7 (aqY N (q i) (s i)) 0 v v := by
    rw [jCB]
    simpa only [smul_apply, smul_eq_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left
        (jCC N (q i) (hs i) v).1 (sq_nonneg N.scale)
  have hB' : akd (n + 1)
      (fun i => g.c7 (e ∘ (extChartAt (𝓡 3) (p i)).symm))
      (fun i => bTe e N (q i) (s i) (p i) 0) := by
    change akd (n + 1)
      (fun i => g.c7 (extChartAt (𝓡 3) (p i)).symm)
      (fun i => (extChartAt (𝓡 3) (p i)) (aqY N (q i) (s i) 0))
    simpa only [dRy] using hBj
  have h := jCD
    (fun _ : ι => g) (fun _ => e) (fun _ => N) (fun _ _ _ => mem_univ _)
    q s p hs hp n hAj hB' ha hb hAe (fun i v => by
      change b * ‖v‖ ^ 2 ≤ g.c7 (extChartAt (𝓡 3) (p i)).symm
        ((extChartAt (𝓡 3) (p i)) (aqY N (q i) (s i) 0)) v v
      rw [dRy]
      exact hBe i v)
  exact h
end PoincareMT.Proofs.nF.bFS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal BigOperators
universe u
namespace PoincareMT.nF
open iG PoincareMT.Proofs.nF.aUz
private abbrev E := Qa ℝ (Fin 3)
private theorem vhu (v : E) :
    ‖v‖ ^ 2 = ‖(avt v).1‖ ^ 2 +
      (avt v).2 ^ 2 := by
  simp [fhh, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]
  ring
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem oTc (N : d9 g)
    (q : aZ) (s : ℝ) {x : E}
    (hx : x ∈ bTg N q s) (v : E) :
    g.cV (aqY N q s x)
      (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) x v) ≤
        (4 * N.scale) * ‖v‖ := by
  let u := (awU s x).1
  let z := bfN q (awU s x)
  let w : n6 :=
    (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm u
      (avt v).1, (avt v).2)
  have xg : bkL u ≤ 1 := by
    unfold bkL
    apply (div_le_iff₀ (by positivity : 0 < (‖u‖ ^ 2 + 4) ^ 2)).mpr
    nlinarith only [sq_nonneg ‖u‖, sq_nonneg (‖u‖ ^ 2)]
  have zF : a1I z w w =
      2 * bkL u * ‖(avt v).1‖ ^ 2 +
        (avt v).2 ^ 2 := by
    dsimp only [a1I, ada, z, w,
      bfN]
    rw [jCG, real_inner_self_eq_norm_sq]
    ring
  have hnonneg : 0 ≤ a1I z w w := by
    rw [zF]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (oSq u).le)
        (sq_nonneg _)) (sq_nonneg _)
  have baf : a1I z w w ≤ 2 * ‖v‖ ^ 2 := by
    rw [zF]
    have hh := mul_le_mul_of_nonneg_right xg
      (sq_nonneg ‖(avt v).1‖)
    have hn := vhu v
    nlinarith only [hh, hn, sq_nonneg (avt v).2]
  have yT : Real.sqrt (a1I z w w) ≤ 2 * ‖v‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hnonneg]
    nlinarith only [baf, sq_nonneg ‖v‖]
  have oM := (N.fOE z hx.2 w).2
  rw [d8k N q s hx]
  change g.cV (N.cO z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w) ≤
      (4 * N.scale) * ‖v‖
  calc
    _ ≤ (2 * N.scale) * Real.sqrt (a1I z w w) := oM
    _ ≤ (2 * N.scale) * (2 * ‖v‖) :=
      mul_le_mul_of_nonneg_left yT
        (mul_nonneg (by norm_num) N.iO.le)
    _ = (4 * N.scale) * ‖v‖ := by ring
theorem vhv (N : d9 g)
    (q : aZ) (s : ℝ) {x : E}
    (hx : x ∈ bTg N q s) :
    g.zR (aqY N q s) x ≤ 384 * N.scale ^ 3 := by
  have hi := (fhc N q s hx).bijective.1
  have h := g.kUr hi
    (oTc N q s hx)
  calc
    _ ≤ (Nat.factorial 3 : ℝ) * (4 * N.scale) ^ 3 := h
    _ = 384 * N.scale ^ 3 := by norm_num [mul_pow]; ring
theorem vhh
    [Qy M] [BorelSpace M] [T3Space M]
    (N : d9 g) (q : aZ) (s : ℝ)
    {U : Set E} (hU : MeasurableSet U)
    (oTd : U ⊆ bTg N q s) :
    g.e6 (aqY N q s '' U) ≤
      ENNReal.ofReal (384 * N.scale ^ 3) * volume U := by
  have hUe : U ⊆ (dnO N q s).source := by
    rw [gyq]
    exact oTd
  have heq := g.cYg
    (dnO N q s) (jCP N q s)
    (loz N q s) hU hUe
  change g.e6 (aqY N q s '' U) =
    ∫⁻ x in U, ENNReal.ofReal (g.zR (aqY N q s) x) at heq
  rw [heq, ← setLIntegral_const]
  exact setLIntegral_mono' hU (fun x hx => ENNReal.ofReal_le_ofReal
    (vhv N q s (oTd hx)))
end PoincareMT.nF
end
section
open Set
open scoped Topology
universe u
namespace PoincareMT.nF
variable {X : Type u} [Qc X]
noncomputable def amS
    (φ : X ≃ₜ (aZ × Ioo (0 : ℝ) 1)) (x : X) : ℝ :=
  ((φ x).2 : ℝ) - 1 / 2
theorem cRG
    (φ : X ≃ₜ (aZ × Ioo (0 : ℝ) 1)) :
    Qd (amS φ) :=
  (continuous_subtype_val.comp (continuous_snd.comp φ.continuous)).sub continuous_const
theorem lqi
    (φ : X ≃ₜ (aZ × Ioo (0 : ℝ) 1)) :
    IsOpenMap (amS φ) :=
  (isOpenMap_sub_right (1 / 2 : ℝ)).comp
    (isOpen_Ioo.isOpenMap_subtype_val.comp (isOpenMap_snd.comp φ.isOpenMap))
private theorem lsU : IsPreconnected (univ : Set aZ) := by
  have hs : IsConnected (Metric.sphere (0 : Qa ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) _ (by norm_num)
  let : ConnectedSpace aZ := Subtype.connectedSpace hs
  exact isPreconnected_univ
private theorem vt1 :
    IsPreconnected {s : Ioo (0 : ℝ) 1 | (s : ℝ) < 1 / 2} := by
  have hrange : Ioo (0 : ℝ) (1 / 2) ⊆ range (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) := by
    intro s hs
    exact ⟨⟨s, hs.1, hs.2.trans (by norm_num)⟩, rfl⟩
  have hh := (isPreconnected_Ioo : IsPreconnected (Ioo (0 : ℝ) (1 / 2))).preimage_of_isOpenMap
    Subtype.val_injective isOpen_Ioo.isOpenMap_subtype_val hrange
  convert hh using 1
  ext s
  exact ⟨fun hs => ⟨s.property.1, hs⟩, fun hs => hs.2⟩
private theorem vt2 :
    IsPreconnected {s : Ioo (0 : ℝ) 1 | (1 / 2 : ℝ) < s} := by
  have hrange : Ioo (1 / 2 : ℝ) 1 ⊆ range (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) := by
    intro s hs
    exact ⟨⟨s, (by norm_num : (0 : ℝ) < 1 / 2).trans hs.1, hs.2⟩, rfl⟩
  have hh := (isPreconnected_Ioo : IsPreconnected (Ioo (1 / 2 : ℝ) 1)).preimage_of_isOpenMap
    Subtype.val_injective isOpen_Ioo.isOpenMap_subtype_val hrange
  convert hh using 1
  ext s
  exact ⟨fun hs => ⟨hs, s.property.2⟩, fun hs => hs.1⟩
theorem lpd
    (φ : X ≃ₜ (aZ × Ioo (0 : ℝ) 1)) :
    IsPreconnected {x | amS φ x < 0} := by
  have hh := (lsU.prod vt1).preimage_of_isOpenMap
    φ.injective φ.isOpenMap (fun x _ => φ.surjective x)
  convert hh using 1
  ext x
  simp [amS]
theorem lpf
    (φ : X ≃ₜ (aZ × Ioo (0 : ℝ) 1)) :
    IsPreconnected {x | 0 < amS φ x} := by
  have hh := (lsU.prod vt2).preimage_of_isOpenMap
    φ.injective φ.isOpenMap (fun x _ => φ.surjective x)
  convert hh using 1
  ext x
  simp [amS]
theorem lsN
    (φ : X ≃ₜ (aZ × Ioo (0 : ℝ) 1)) :
    IsPreconnected {x | amS φ x = 0} := by
  let c : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hh :=
    (lsU.prod (isPreconnected_singleton (x := c))).preimage_of_isOpenMap
      φ.injective φ.isOpenMap (fun x _ => φ.surjective x)
  convert hh using 1
  ext x
  simp [amS, c, Subtype.ext_iff, sub_eq_zero]
theorem lpc
    (φ : X ≃ₜ (aZ × Ioo (0 : ℝ) 1)) :
    closure {x | amS φ x < 0} =
      {x | amS φ x ≤ 0} := by
  have hh := (lqi φ).preimage_closure_eq_closure_preimage
    (cRG φ) (Iio (0 : ℝ))
  rw [closure_Iio] at hh
  exact hh.symm
theorem lpe
    (φ : X ≃ₜ (aZ × Ioo (0 : ℝ) 1)) :
    closure {x | 0 < amS φ x} =
      {x | 0 ≤ amS φ x} := by
  have hh := (lqi φ).preimage_closure_eq_closure_preimage
    (cRG φ) (Ioi (0 : ℝ))
  rw [closure_Ioi] at hh
  exact hh.symm
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology intervalIntegral
universe u
namespace PoincareMT
theorem u5a
    (n : ℕ)
    (jo : kD.{u})
    (j5 : ∀ d : ℕ, aaM.{u} d)
    (acC : ∀ d : ℕ, avd.{u} d)
    (bPo : ∀ d : ℕ, cAx.{u} d)
    (cH9 : b1b.{u} 3) :
    oN6.{u} n := by
  refine {
    generalized := {
      uniform := Generalized.asS.oN7 jo n (j5 n) (acC n) (bPo n)
      u40 := ?_
    }
    compact := ⟨Generalized.asS.u5b jo (j5 3) (acC 3) (bPo 3) cH9⟩
  }
  intro X _ time I G Omega auO l0 V r0 U
  exact Generalized.asS.u41 G Omega auO l0 V r0 U
end PoincareMT
end
