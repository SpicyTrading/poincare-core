/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PoincareCore.Part283
import PoincareCore.Part284
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => AddCircle
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => Continuous
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => ContDiff
local notation:max "Qh" => HasDerivAt
local notation:max "Qi" => IsManifold
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => TangentSpace
local notation:max "Ql" => MDifferentiableAt
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => NormedAddCommGroup
local notation:max "Qo" => ContinuousOn
local notation:max "Qp" => TangentBundle
local notation:max "Qq" => DifferentiableAt
local notation:max "Qr" => ContDiffAt
local notation:max "Qs" => HasDerivWithinAt
local notation:max "Qt" => ContMDiffAt
local notation:max "Qu" => IsCompact
local notation:max "Qv" => NormedSpace
local notation:max "Qw" => HasCompactSupport
local notation:max "Qx" => LipschitzWith
local notation:max "Qy" => CompleteSpace
local notation:max "Qz" => MeasurableSpace
local notation:max "Ja" => HasFDerivAt
local notation:max "Jb" => IsContinuousRiemannianBundle
local notation:max "Jd" => OpenPartialHomeomorph
local notation:max "Je" => Differentiable
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
theorem utr
    {f : aW → ℝ} (hf : ContDiff ℝ 1 f) {delta : ℝ}
    (hd : 0 < delta) (hd1 : delta ≤ 1) :
    (∫ x in Icc (0 : ℝ) c9, f (g8 x 0) ^ 2) ≤
      (2 / delta) * (∫ p in interior pJ, f p ^ 2) +
      2 * delta * (∫ p in interior pJ,
        (fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2) := by
  let E : ℝ := ∫ p in interior pJ,
    (fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2
  let T : ℝ := ∫ x in Icc (0 : ℝ) c9, f (g8 x 0) ^ 2
  let J : ℝ → ℝ := fun s => ∫ x in Icc (0 : ℝ) c9,
    f (g8 x s) ^ 2
  let U : ℝ := ∫ p in interior pJ, f p ^ 2
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hprod : Qd (fun q : ℝ × ℝ => f (g8 q.1 q.2) ^ 2) := by
    apply Continuous.pow
    apply hf.continuous.comp
    unfold g8
    fun_prop
  have hInt (b : ℝ) : Integrable (fun q : ℝ × ℝ => f (g8 q.1 q.2) ^ 2)
      ((volume.restrict (Icc (0 : ℝ) c9)).prod
        (volume.restrict (Icc (0 : ℝ) b))) := by
    rw [Measure.prod_restrict]
    exact hprod.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hJ (b : ℝ) : IntegrableOn J (Icc (0 : ℝ) b) volume :=
    (hInt b).integral_prod_right
  have sO (s : ℝ) (hs : s ∈ Icc (0 : ℝ) delta) : T ≤ 2 * J s + 2 * delta * E := by
    have hc (t : ℝ) : Qd (fun x => f (g8 x t)) := by
      apply hf.continuous.comp
      unfold g8
      fun_prop
    have hdiff : IntegrableOn
        (fun x => (f (g8 x s) - f (g8 x 0)) ^ 2)
        (Icc (0 : ℝ) c9) volume := ((hc s).sub (hc 0)).pow 2 |>.integrableOn_Icc
    have hc2 (t : ℝ) : IntegrableOn (fun x => f (g8 x t) ^ 2)
        (Icc (0 : ℝ) c9) volume := by
      have hct : Qd (fun x => f (g8 x t) ^ 2) := (hc t).pow 2
      exact hct.integrableOn_Icc
    have hbase : T ≤ 2 * J s + 2 * ∫ x in Icc (0 : ℝ) c9,
        (f (g8 x s) - f (g8 x 0)) ^ 2 := by
      calc
        T ≤ ∫ x in Icc (0 : ℝ) c9,
            (2 * f (g8 x s) ^ 2 +
              2 * (f (g8 x s) - f (g8 x 0)) ^ 2) := by
          apply integral_mono (hc2 0) (((hc2 s).const_mul 2).add (hdiff.const_mul 2))
          intro x
          change f (g8 x 0) ^ 2 ≤ 2 * f (g8 x s) ^ 2 +
            2 * (f (g8 x s) - f (g8 x 0)) ^ 2
          nlinarith [sq_nonneg (2 * f (g8 x s) - f (g8 x 0))]
        _ = _ := by
          rw [integral_add ((hc2 s).const_mul 2)
            (hdiff.const_mul 2), integral_const_mul, integral_const_mul]
    have ad6 := usp hf ⟨hs.1, hs.2.trans hd1⟩
    have jg : s * E ≤ delta * E := mul_le_mul_of_nonneg_right hs.2 hE
    change _ ≤ s * E at ad6
    linarith
  have hJU : (∫ s in Icc (0 : ℝ) delta, J s) ≤ U := by
    calc
      _ = ∫ x in Icc (0 : ℝ) c9,
          ∫ s in Icc (0 : ℝ) delta, f (g8 x s) ^ 2 :=
        (integral_integral_swap (hInt delta)).symm
      _ ≤ ∫ x in Icc (0 : ℝ) c9,
          ∫ s in Icc (0 : ℝ) 1, f (g8 x s) ^ 2 := by
        apply integral_mono (hInt delta).integral_prod_left (hInt 1).integral_prod_left
        intro x
        have hc : Qd (fun s => f (g8 x s) ^ 2) := by
          apply Continuous.pow
          apply hf.continuous.comp
          unfold g8
          fun_prop
        exact setIntegral_mono_set hc.integrableOn_Icc
          (Eventually.of_forall fun s => sq_nonneg _) (Eventually.of_forall fun s hs =>
            ⟨hs.1, hs.2.trans hd1⟩)
      _ = U := (gt7 (fun p => f p ^ 2)
        (hf.continuous.pow 2)).symm
  have havg : delta * T ≤ 2 * (∫ s in Icc (0 : ℝ) delta, J s) +
      2 * delta ^ 2 * E := by
    have hfinite : volume (Icc (0 : ℝ) delta) ≠ ⊤ := isCompact_Icc.measure_ne_top
    have hc : IntegrableOn (fun _ : ℝ => 2 * delta * E) (Icc (0 : ℝ) delta) volume :=
      integrableOn_const hfinite
    have hi := setIntegral_mono_on (integrableOn_const hfinite :
        IntegrableOn (fun _ : ℝ => T) (Icc (0 : ℝ) delta) volume)
      (((hJ delta).const_mul 2).add hc) measurableSet_Icc sO
    simp only [Pi.add_apply, integral_add ((hJ delta).const_mul 2) hc,
      integral_const_mul, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hd.le, sub_zero] at hi
    nlinarith
  change T ≤ (2 / delta) * U + 2 * delta * E
  have hbound : T * delta ≤ 2 * U + 2 * delta ^ 2 * E := by nlinarith
  calc
    T = (T * delta) / delta := by field_simp
    _ ≤ (2 * U + 2 * delta ^ 2 * E) / delta := div_le_div_of_nonneg_right hbound hd.le
    _ = _ := by field_simp
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
theorem c9W (s x : ℝ) :
    Qh (fun y => g8 y s) (EuclideanSpace.single (0 : Fin 2) 1) x := by
  have heq : (fun y => g8 y s) = fun y =>
      g8 0 s + y • EuclideanSpace.single (0 : Fin 2) 1 := by
    funext y
    ext i
    fin_cases i <;> simp [g8]
  rw [heq]
  simpa only [one_smul, id_eq] using
    ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) 1)).const_add
      (g8 0 s)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
variable {E : Type*} [Qn E] [Qv ℝ E] [Qy E]
theorem uex
    (w d : ℝ → E) (hd : Qd d) (hw : ∀ t, Qh w (d t) t)
    {T x y : ℝ} (hx : x ∈ Icc (0 : ℝ) T)
    (hy : y ∈ Icc (0 : ℝ) T) :
    ‖w x - w y‖ ^ 2 ≤ 4 * T * ∫ t in Icc (0 : ℝ) T, ‖d t‖ ^ 2 := by
  let Q := ∫ t in Icc (0 : ℝ) T, ‖d t‖ ^ 2
  have hQ : 0 ≤ Q := integral_nonneg fun t => sq_nonneg ‖d t‖
  have axB (z : ℝ) (hz : z ∈ Icc (0 : ℝ) T) : ‖w z - w 0‖ ^ 2 ≤ T * Q := by
    have avp : w z - w 0 = ∫ t in (0 : ℝ)..z, d t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hw t)
        (hd.intervalIntegrable 0 z)).symm
    have hnorm : ‖∫ t in (0 : ℝ)..z, d t‖ ≤ ∫ t in (0 : ℝ)..z, ‖d t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hz.1
    have bz3 : 0 ≤ ∫ t in (0 : ℝ)..z, ‖d t‖ :=
      intervalIntegral.integral_nonneg hz.1 fun _ _ => norm_nonneg _
    have hCS := amv.fJ8 hz.1
      (hd.norm.intervalIntegrable 0 z) ((hd.norm.pow 2).intervalIntegrable 0 z)
    have cQ : (∫ t in (0 : ℝ)..z, ‖d t‖ ^ 2) ≤ Q := by
      rw [intervalIntegral.integral_of_le hz.1]
      exact setIntegral_mono_set (hd.norm.pow 2).integrableOn_Icc
        (Eventually.of_forall fun t => sq_nonneg ‖d t‖)
        (Eventually.of_forall fun t ht => ⟨ht.1.le, ht.2.trans hz.2⟩)
    rw [avp]
    exact ((sq_le_sq₀ (norm_nonneg _) bz3).mpr hnorm).trans
      (hCS.trans ((mul_le_mul_of_nonneg_left cQ hz.1).trans
        (mul_le_mul_of_nonneg_right hz.2 hQ)))
  have adp : ‖w x - w y‖ ≤ ‖w x - w 0‖ + ‖w y - w 0‖ := by
    have hh := norm_sub_le (w x - w 0) (w y - w 0)
    simpa only [sub_sub_sub_cancel_right] using hh
  have hs := (sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr adp
  have hx0 := axB x hx
  have hy0 := axB y hy
  nlinarith [sq_nonneg (‖w x - w 0‖ - ‖w y - w 0‖)]
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Pointwise
namespace PoincareMT
open Proofs.lT
theorem un0 (a : aW) {r : ℝ} (hr : 0 < r) :
    (fun z : aW => a + r • z) '' n7 = Metric.closedBall a r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hw)
  · intro hz
    refine ⟨r⁻¹ • (z - a), ?_, ?_⟩
    · rw [n7, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have hh := mul_le_mul_of_nonneg_left
        (show ‖z - a‖ ≤ r from by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz)
        (inv_nonneg.mpr hr.le)
      simpa only [inv_mul_cancel₀ hr.ne'] using hh
    · change a + r • (r⁻¹ • (z - a)) = z
      rw [smul_inv_smul₀ hr.ne']
      abel
variable {E : Type*} [Qn E] [Qv ℝ E] [Qy E]
omit [Qy E] in
theorem ovS (F : aW → E) (a : aW)
    {r : ℝ} (hr : 0 < r) (S : Set aW) :
    (∫ z in S, r ^ 2 • F (a + r • z)) =
      ∫ z in (fun w => a + r • w) '' S, F z := by
  rw [integral_smul,
    Measure.setIntegral_comp_smul_of_pos volume (fun w => F (a + w)) S hr]
  have hdim : Module.finrank ℝ aW = 2 := by simp [aW]
  rw [hdim, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
  have ht := (measurePreserving_add_left (volume : Measure aW) a).setIntegral_image_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding F (r • S)
  have hset : (fun x : aW => a + x) '' (r • S) =
      (fun w => a + r • w) '' S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, hv, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨r • w, ⟨w, hw, rfl⟩, rfl⟩
  rw [← ht, hset]
theorem un1 {f : aW → E} (hf : Qg ℝ 1 f)
    (a : aW) {r : ℝ} (hr : 0 < r) (i : Fin 2) :
    (∫ z in Metric.closedBall a r, fderiv ℝ f z (EuclideanSpace.single i 1)) =
      r • ∫ t in Icc (-Real.pi) Real.pi,
        lO t i • f (a + r • lO t) := by
  let A := fun z : aW => a + r • z
  let D := fun z => fderiv ℝ f z (EuclideanSpace.single i 1)
  have hA : Qg ℝ 1 A := by
    simpa +instances only [A, id_eq] using!
      contDiff_const.add ((contDiff_id : Qg ℝ 1 (fun z : aW => z)).const_smul r)
  have hAD (z : aW) : Ja A (r • ContinuousLinearMap.id ℝ aW) z := by
    simpa +instances only [zero_add, id_eq] using!
      (hasFDerivAt_const a z).add ((hasFDerivAt_id z).const_smul r)
  have hD (z : aW) : fderiv ℝ (f ∘ A) z (EuclideanSpace.single i 1) = r • D (A z) := by
    rw [fderiv_comp z (hf.differentiable (by simp) (A z))
      (hA.differentiable (by simp) z), (hAD z).fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, D]
  have abK := ovS D a hr n7
  rw [un0 a hr] at abK
  calc
    _ = ∫ z in n7, r ^ 2 • D (A z) := abK.symm
    _ = r • ∫ z in n7, fderiv ℝ (f ∘ A) z (EuclideanSpace.single i 1) := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hD, smul_smul, pow_two]
    _ = _ := by rw [un2 (hf.comp hA) i]; rfl
theorem oyh {f : aW → E} {phi : aW → ℝ}
    (hf : Qg ℝ 1 f) (jw : Qg ℝ 1 phi)
    (a : aW) {r : ℝ} (hr : 0 < r) (i : Fin 2) :
    (∫ z in Metric.closedBall a r, phi z • fderiv ℝ f z (EuclideanSpace.single i 1)) +
      (∫ z in Metric.closedBall a r, fderiv ℝ phi z (EuclideanSpace.single i 1) • f z) =
        r • ∫ t in Icc (-Real.pi) Real.pi,
          lO t i • (phi (a + r • lO t) • f (a + r • lO t)) := by
  let v : aW := EuclideanSpace.single i 1
  have hleft : IntegrableOn (fun z => phi z • fderiv ℝ f z v) (Metric.closedBall a r) volume :=
    (jw.continuous.smul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))
      |>.continuousOn.integrableOn_compact (isCompact_closedBall a r)
  have hright : IntegrableOn (fun z => fderiv ℝ phi z v • f z) (Metric.closedBall a r) volume :=
    (((jw.continuous_fderiv (by simp)).clm_apply continuous_const).smul hf.continuous)
      |>.continuousOn.integrableOn_compact (isCompact_closedBall a r)
  have hprod (z : aW) :
      fderiv ℝ (fun p => phi p • f p) z v =
        phi z • fderiv ℝ f z v + fderiv ℝ phi z v • f z := by
    rw [fderiv_fun_smul (jw.differentiable (by simp) z) (hf.differentiable (by simp) z),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [← integral_add hleft hright]
  calc
    _ = ∫ z in Metric.closedBall a r, fderiv ℝ (fun p => phi p • f p) z v :=
      integral_congr_ae (Eventually.of_forall (fun z => (hprod z).symm))
    _ = _ := un1 (jw.smul hf) a hr i
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT
variable {d n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem uij
    (g : RiemannianMetric n M) {K : Set (Qa ℝ (Fin d))}
    (hK : Qu K) (f : Qa ℝ (Fin d) → M)
    (hf : ∀ x ∈ K, Qt (𝓡 d) (𝓡 n) 1 f x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ v : Qa ℝ (Fin d),
      g.cV (f x) (mfderiv (𝓡 d) (𝓡 n) f x v) ≤ B * ‖v‖ := by
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Jb (Qa ℝ (Fin n))
      (Qk (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let J := (tangentBundleModelSpaceHomeomorph (𝓡 d)).symm
  let Q := K ×ˢ Metric.closedBall (0 : Qa ℝ (Fin d)) 1
  have hQ : Qu Q := hK.prod (isCompact_closedBall _ _)
  have hc : Qo
      (fun p : Qa ℝ (Fin d) × Qa ℝ (Fin d) =>
        g.cV (f p.1) (mfderiv (𝓡 d) (𝓡 n) f p.1 p.2)) Q := by
    intro p hp
    exact (Proofs.lT.eH1.continuousAt.comp
      ((Proofs.lT.c7z (hf _ hp.1)).comp
        J.continuous.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hc
  let C := max B 0
  have hunit (x : Qa ℝ (Fin d)) (hx : x ∈ K)
      (v : Qa ℝ (Fin d)) (hv : ‖v‖ ≤ 1) :
      g.cV (f x) (mfderiv (𝓡 d) (𝓡 n) f x v) ≤ C :=
    (le_abs_self _).trans ((hB (x, v) ⟨hx, by rwa [mem_closedBall_zero_iff]⟩).trans
      (le_max_left _ _))
  refine ⟨C, le_max_right _ _, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, RiemannianMetric.cV, map_zero, Real.sqrt_zero,
      norm_zero, mul_zero, le_refl]
  have alA : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have dPT : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ alA.ne']
  have hb := hunit x hx (‖v‖⁻¹ • v) dPT
  change ‖mfderiv (𝓡 d) (𝓡 n) f x (‖v‖⁻¹ • v)‖ ≤ C at hb
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] at hb
  have hm := mul_le_mul_of_nonneg_left hb alA.le
  rw [← mul_assoc, mul_inv_cancel₀ alA.ne', one_mul] at hm
  change ‖mfderiv (𝓡 d) (𝓡 n) f x v‖ ≤ C * ‖v‖
  simpa only [mul_comm] using hm
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem uok {m : ℕ} {O : Set Plane}
    {u : Plane → Qa ℝ (Fin m)}
    {V : Fin 2 → Plane → Qa ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict O))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (hw : ∀ i b, aaK i (fun y => V i y b) (fun y => u y b) O)
    (hgrowth : ∀ a ∈ O, ∃ rho : ℝ, 0 < rho ∧ closedBall a (2 * rho) ⊆ O ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∃ beta : ℝ, 0 < beta ∧
        ∀ i : Fin 2, ∀ b ∈ closedBall a rho, ∀ r ∈ Ioc (0 : ℝ) rho,
          (∫ y in ball b r, ‖V i y‖ ^ 2) ≤ K * r ^ beta) :
    ∃ U : Plane → Qa ℝ (Fin m),
      Qo U O ∧ U =ᵐ[volume.restrict O] u := by
  apply uog
  intro a ha
  obtain ⟨rho, jD, hsub, K, hK, beta, aam, zQ⟩ := hgrowth a ha
  have gs6 : ball a (rho * 2) ⊆ O := by
    rw [mul_comm rho 2]
    exact ball_subset_closedBall.trans hsub
  obtain ⟨U, hU, bKY⟩ := uoj jD
    (hu.mono_measure (Measure.restrict_mono gs6 le_rfl))
    (fun i => (hV i).mono_measure (Measure.restrict_mono gs6 le_rfl))
    (fun i b => (hw i b).restrict isOpen_ball gs6) hK aam zQ
  refine ⟨ball a (rho / 2), isOpen_ball, mem_ball_self (half_pos jD), ?_,
    U, hU.mono ball_subset_closedBall, bKY⟩
  exact (ball_subset_ball (by linarith : rho / 2 ≤ rho * 2)).trans gs6
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
variable {F : Type*} [Qn F] [Qv ℝ F] [Qy F]
theorem ouM (f : aW → F)
    (hf : Qd f) :
    (∫ p in interior pJ, f p) =
      ∫ x in Icc (0 : ℝ) c9, ∫ s in Icc (0 : ℝ) 1, f (g8 x s) := by
  have hfi : IntegrableOn f (interior pJ) volume :=
    hf.continuousOn.integrableOn_compact aR3
      |>.mono_set interior_subset
  have hc : Qd (fun q : ℝ × ℝ => f (g8 q.1 q.2)) := by
    apply hf.comp
    unfold g8
    fun_prop
  have hInt : Integrable (fun q : ℝ × ℝ => f (g8 q.1 q.2))
      ((volume.restrict (Icc (0 : ℝ) c9)).prod
        (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hs (x : ℝ) : IntegrableOn (fun s => f (g8 x s)) (Icc (0 : ℝ) 1) volume := by
    have hh : Qd (fun s => f (g8 x s)) := by
      apply hf.comp
      unfold g8
      fun_prop
    exact hh.integrableOn_Icc
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  rw [← L.integral_comp_comm hfi, ← L.integral_comp_comm hInt.integral_prod_left]
  simp_rw [← L.integral_comp_comm (hs _)]
  exact gt7 (fun p => L (f p)) (L.continuous.comp hf)
theorem ue0
    {f : aW → F} (hf : Qg ℝ 1 f) :
    (∫ p in interior pJ,
      fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) =
      ∫ x in Icc (0 : ℝ) c9, f (g8 x 1) - f (g8 x 0) := by
  let D : aW → F := fun p => fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [ouM D hD]
  apply integral_congr_ae
  filter_upwards [] with x
  have hd : Qd (fun s => D (g8 x s)) := by
    apply hD.comp
    unfold g8
    fun_prop
  have hder (s : ℝ) : Qh (fun t => f (g8 x t))
      (D (g8 x s)) s :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (cZT x s)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
    (hd.intervalIntegrable 0 1)
theorem ue1
    {f : aW → F} {phi : aW → ℝ}
    (hf : Qg ℝ 1 f) (jw : Qg ℝ 1 phi) :
    (∫ p in interior pJ,
      phi p • fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) +
      (∫ p in interior pJ,
        fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) • f p) =
      ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) • f (g8 x 1) -
          phi (g8 x 0) • f (g8 x 0) := by
  let v : aW := EuclideanSpace.single (1 : Fin 2) 1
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
    _ = _ := ue0 (jw.smul hf)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem uf0
    (P : oY.ac5 F circumference) (time : ℝ)
    {gamma : ℝ → P.charts.Point}
    (kN : Qm 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 1 gamma)
    {Y : (s : ℝ) → Qk (𝓡 n) (gamma s).1}
    (hY : Qm 𝓘(ℝ, ℝ) (𝓡 n).tangent 1
      (fun s => (⟨(gamma s).1, Y s⟩ : Qp (𝓡 n) M))) (x : ℝ) :
    P.charts.split (gamma x) (adf (P.flow.connection time)
      gamma (fun s => (P.charts.split (gamma s)).symm (Y s, 0)) x) =
        (adf (F.connection time)
          (fun s => (gamma s).1) Y x, 0) := by
  let := P.charts.chartedSpace
  let p := (gamma x).1
  let e := chartAt (Qa ℝ (Fin n)) p
  let U := (fun s => (gamma s).1) ⁻¹' e.source
  have hfst : Qm (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have hbase : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun s => (gamma s).1) :=
    (hfst.of_le (by simp)).comp kN
  have hU : IsOpen U := e.open_source.preimage hbase.continuous
  have hx : x ∈ U := mem_chart_source _ p
  let v : ℝ → Qa ℝ (Fin n) :=
    fun s => mfderiv (𝓡 n) (𝓡 n) e (gamma s).1 (Y s)
  have he : Qf (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have ht := he.contMDiffOn_tangentMapWithin (m := 1)
    (by norm_num; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    e.open_source.uniqueMDiffOn
  have jU := ht.comp (hY.contMDiffOn (s := U)) (fun s (hs : s ∈ U) => hs)
  have hv : Qj ℝ 1 v U := by
    have h := (contMDiff_snd_tangentBundle_modelSpace
      (Qa ℝ (Fin n)) (𝓡 n)).comp_contMDiffOn jU
    have h' := h.contDiffOn
    change ContDiffOn ℝ 1
      (fun s => mfderivWithin (𝓡 n) (𝓡 n) e e.source (gamma s).1 (Y s)) U at h'
    apply h'.congr
    intro s hs
    dsimp only [v]
    rw [mfderivWithin_of_isOpen e.open_source hs]
  have hrep (s : ℝ) (hs : s ∈ U) : aaf p (v s) (gamma s).1 = Y s := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) e (gamma s).1).IsInvertible :=
      ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hs, rfl⟩
    exact hi.inverse_apply_self (Y s)
  have jo4 (s : ℝ) (hs : s ∈ U) :
      P.charts.aHO p (v s) 0 (gamma s) =
        (P.charts.split (gamma s)).symm (Y s, 0) := by
    change (P.charts.split (gamma s)).symm (aaf p (v s) (gamma s).1,
      (0 : ℝ) • P.circle.frame (gamma s).2) = _
    rw [hrep s hs, zero_smul]
  have oA := ugz (F.metric time)
    (F.connection time) P.charts (P.flow.metric time) (P.flow.connection time)
    (P.ahN time) p (kN.mdifferentiableAt (by simp)) hx hU hx v hv 0
  have kWO := oY.bsN (P.flow.connection time) (γ := gamma) (x := x)
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) jo4)
  have fHy := oY.bsN (F.connection time)
    (γ := fun s => (gamma s).1) (x := x)
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hrep)
  rw [kWO, fHy] at oA
  exact oA
end PoincareMT.M64
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => Set.preimage (fun p : Plane => p 0) (Ioi (0 : ℝ))
private theorem oxD
    {H : Plane → ℝ} {x : Plane}
    (e : Jd Plane Plane) (hx : x ∈ e.target)
    (hei : Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (hflat : ∀ z ∈ e.source, e z ∈ aaP ↔ 0 < z 0)
    {r : ℝ} (hr : 0 < r) {J : Plane →L[ℝ] ℝ}
    (hJ : HasFDerivWithinAt (H ∘ e) J
      (closure (Metric.ball (e.symm x) r ∩ Half)) (e.symm x))
    {b : ℝ → Plane} {v : Plane} (hb : Qh b v 0) (hb0 : b 0 = x)
    (hbmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), b t ∈ aaP)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ≤ |H (b t) - H x|) : J ≠ 0 := by
  let p := e.symm ∘ b
  have b5z := (contMDiffAt_iff_contDiffAt.mp
    (hei.contMDiffAt (e.open_target.mem_nhds hx))).differentiableAt (by simp)
  have hp : Qh p (fderiv ℝ e.symm x v) 0 :=
    b5z.hasFDerivAt.comp_hasDerivAt_of_eq 0 hb hb0.symm
  have hp0 : p 0 = e.symm x := by simp only [p, Function.comp_apply, hb0]
  have a5s : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t ∈ Metric.ball (e.symm x) r := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact hp.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by rw [hp0]; exact Metric.mem_ball_self hr))
  have hbt : ∀ᶠ t in 𝓝[>] (0 : ℝ), b t ∈ e.target := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact hb.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (by rwa [hb0]))
  let S := p ⁻¹' closure (Metric.ball (e.symm x) r ∩ Half)
  have hS : S ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [a5s, hbt, hbmem] with t ht hte htA
    apply subset_closure
    refine ⟨ht, ?_⟩
    apply (hflat (p t) (e.map_target hte)).mp
    simpa only [p, Function.comp_apply, e.right_inv hte] using htA
  have hd : Qs ((H ∘ e) ∘ p) (J (fderiv ℝ e.symm x v)) S 0 :=
    hJ.comp_hasDerivWithinAt_of_eq 0 hp.hasDerivWithinAt (fun _ ht => ht) hp0.symm
  have hd' : Qs (H ∘ b) (J (fderiv ℝ e.symm x v)) (Ioi 0) 0 := by
    apply (hd.mono_of_mem_nhdsWithin hS).congr_of_eventuallyEq
    · filter_upwards [hbt] with t ht
      simp only [p, Function.comp_apply, e.right_inv ht]
    · simp only [p, Function.comp_apply, hb0, e.right_inv hx]
  have hlim := ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp hd').norm
  have hle : c ≤ ‖J (fderiv ℝ e.symm x v)‖ := by
    apply ge_of_tendsto hlim
    filter_upwards [hbound, self_mem_nhdsWithin] with t ht htpos
    change 0 < t at htpos
    simp only [slope_def_field, Function.comp_apply, hb0, sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_pos htpos]
    exact (le_div_iff₀ htpos).mpr ht
  intro hzero
  rw [hzero, zero_apply, norm_zero] at hle
  exact hc.not_ge hle
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem umu
    {H : Plane → ℝ} (hHc : Qd H)
    (hHs : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    {x : Plane} (hxnorm : ‖x‖ = 1 ∨ ‖x‖ = 2)
    (e : Jd Plane Plane) (hx : x ∈ e.target)
    (hei : Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (hflat : ∀ z ∈ e.source, e z ∈ aaP ↔ 0 < z 0)
    {r : ℝ} (hr : 0 < r) {J : Plane →L[ℝ] ℝ}
    (hJ : HasFDerivWithinAt (H ∘ e) J
      (closure (Metric.ball (e.symm x) r ∩ Half)) (e.symm x)) : J ≠ 0 := by
  obtain ⟨c, hc, hsep⟩ :=
    k7V D hHc hHs ab7 hinner o9
  have cQ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  rcases hxnorm with hnorm | hnorm
  · let b : ℝ → Plane := fun t => (1 + t) • x
    have hb : Qh b x 0 := by
      simpa only [b, id_eq, one_smul] using!
        ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const x
    have hb0 : b 0 = x := by simp [b]
    have fKp {t : ℝ} (ht : 0 < t) : ‖b t‖ = 1 + t := by
      simp only [b, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + t), hnorm, mul_one]
    have hbmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), b t ∈ aaP := by
      filter_upwards [cQ] with t ht
      change 1 < ‖b t‖ ∧ ‖b t‖ < 2
      rw [fKp ht.1]
      constructor <;> linarith
    apply oxD e hx hei hflat hr hJ hb hb0 hbmem hc
    filter_upwards [cQ, hbmem] with t ht htA
    have hs := (hsep (b t) ((csL _).mpr htA).le).1
    rw [fKp ht.1] at hs
    calc
      c * t ≤ H (b t) := by linarith
      _ ≤ |H (b t) - H x| := by rw [hinner x hnorm, sub_zero]; exact le_abs_self _
  · let b : ℝ → Plane := fun t => (1 - t / 2) • x
    have hb : Qh b ((-(1 / 2 : ℝ)) • x) 0 := by
      convert! ((hasDerivAt_const (0 : ℝ) 1).sub
        ((hasDerivAt_id (0 : ℝ)).div_const 2)).smul_const x using 1
      norm_num
    have hb0 : b 0 = x := by simp [b]
    have fKp {t : ℝ} (ht : t < 1) : ‖b t‖ = 2 - t := by
      rw [show b t = (1 - t / 2) • x from rfl, norm_smul,
        Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t / 2), hnorm]
      ring
    have hbmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), b t ∈ aaP := by
      filter_upwards [cQ] with t ht
      change 1 < ‖b t‖ ∧ ‖b t‖ < 2
      rw [fKp ht.2]
      constructor <;> linarith
    apply oxD e hx hei hflat hr hJ hb hb0 hbmem hc
    filter_upwards [cQ, hbmem] with t ht htA
    have hs := (hsep (b t) ((csL _).mpr htA).le).2
    rw [fKp ht.2] at hs
    calc
      c * t ≤ 1 - H (b t) := by linarith
      _ ≤ |H (b t) - H x| := by
        rw [o9 x hnorm]
        have h := neg_le_abs (H (b t) - 1)
        linarith
theorem ujo :
    ∃ H : Plane → ℝ,
      Qd H ∧ Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP ∧
      (∀ x ∈ aaP, D.laplacian H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 1 → H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 2 → H x = 1) ∧
      ∀ x : closure aaP, ‖(x : Plane)‖ = 1 ∨ ‖(x : Plane)‖ = 2 →
        ∃ (e : Jd Plane Plane) (O : Set Plane)
          (J : Plane → Plane →L[ℝ] ℝ),
          (x : Plane) ∈ e.target ∧ e.symm x ∈ closure O ∧ IsOpen O ∧ Convex ℝ O ∧
          Qu (closure O) ∧ closure O ⊆ e.source ∧
          Qf (𝓡 2) (𝓡 2) ∞ e e.source ∧
          Qf (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          (∀ z ∈ e.source, e z ∈ aaP ↔ 0 < z 0) ∧
          (∃ r : ℝ, 0 < r ∧ O = Metric.ball (e.symm (x : Plane)) r ∩ Half) ∧
          Qo J e.source ∧ EqOn (fderiv ℝ (H ∘ e)) J O ∧
          (∀ z ∈ closure O, HasFDerivWithinAt (H ∘ e) (J z) (closure O) z) ∧
          J (e.symm x) ≠ 0 := by
  obtain ⟨H, hHc, hHs, ab7, hinner, o9, fq⟩ :=
    uk8 D
  refine ⟨H, hHc, hHs, ab7, hinner, o9, ?_⟩
  intro x hxn
  obtain ⟨e, O, J, hx, xQ, hO, hconv, hOc, hOs, he, hei, hflat, hshape,
    hJc, bi1, d23⟩ := fq x
  obtain ⟨r, hr, oxE⟩ := hshape
  refine ⟨e, O, J, hx, xQ, hO, hconv, hOc, hOs, he, hei, hflat,
    ⟨r, hr, oxE⟩, hJc, bi1, d23, ?_⟩
  apply umu D hHc hHs ab7 hinner o9
    hxn e hx hei hflat hr
  rw [← oxE]
  exact d23 (e.symm x) xQ
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Band" => Set.prod (Ioo (1 : ℝ) 2) (Ioo (-(1 / 2 : ℝ)) (1 / 2))
variable {g : RiemannianMetric 2 Plane} (D : aO g)
private theorem oxs : Qd (g.zR id) :=
  continuous_iff_continuousAt.mpr fun x =>
    (g.aFq (f := id) (x := x) contMDiffAt_id
      (by simpa using Function.injective_id)).1.continuousAt
private theorem oxt : g.e6 =
    volume.withDensity (fun x => ENNReal.ofReal (g.zR id x)) := by
  have h := g.dxu (OpenPartialHomeomorph.refl Plane)
    contMDiffOn_id contMDiffOn_id
  simpa using h
theorem ulJ (F : Plane → ℝ) :
    (∫ x in aaP, F x ∂g.e6) =
      ∫ z in Band, (2 * Real.pi * z.1) * g.zR id (afM z) *
        F (afM z) := by
  have hnon (x : Plane) : 0 ≤ g.zR id x := Real.sqrt_nonneg _
  rw [oxt, restrict_withDensity a5t.measurableSet]
  erw [integral_withDensity_eq_integral_toReal_smul₀
      ((ENNReal.continuous_ofReal.comp (oxs (g := g))).aemeasurable)
      (by simp)]
  simp only [Function.comp_def, ENNReal.toReal_ofReal (hnon _), smul_eq_mul]
  rw [ukK]
  apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
  intro z _
  dsimp only
  ring
theorem ulI {F : Plane → ℝ}
    (hF : IntegrableOn F aaP g.e6) :
    IntegrableOn (fun z : Cover =>
      (2 * Real.pi * z.1) * g.zR id (afM z) *
        F (afM z)) Band := by
  have hnon (x : Plane) : 0 ≤ g.zR id x := Real.sqrt_nonneg _
  rw [IntegrableOn, oxt, restrict_withDensity a5t.measurableSet]
    at hF
  have h := (integrable_withDensity_iff_integrable_smul₀'
    ((ENNReal.continuous_ofReal.comp (oxs (g := g))).aemeasurable)
    (by simp)).mp hF
  have aqO : IntegrableOn (fun x => g.zR id x * F x)
      aaP := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hnon _), smul_eq_mul] using! h
  apply (owD aqO).congr_fun ?_
    (measurableSet_Ioo.prod measurableSet_Ioo)
  intro z _
  dsimp only
  ring
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak bOV
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem oxT
    {S : Set E} (hS : IsOpen S) (u : ℕ → E → ℝ)
    (hw : ∀ j, aLN 2 (u j) S)
    {A C : ℝ} (hA : ∀ j, (∫ p in S, u j p ^ 2) ≤ A)
    (hC : ∀ j i, (∫ p in S, ((hw j).ak8 p i) ^ 2) ≤ C)
    (phi : E → ℝ) (jw : Qg ℝ (⊤ : ℕ∞) phi)
    (hc : Qw phi) (hs : tsupport phi ⊆ S) :
    ∃ hU : ∀ j, MemLp (fun p => phi p * u j p) 2 volume,
      Qu (closure (range (fun j => (hU j).toLp (fun p => phi p * u j p)))) := by
  obtain ⟨P, hP⟩ := (hc.isCompact_range jw.continuous).isBounded.exists_norm_le
  obtain ⟨D, hD⟩ := ((hc.fderiv ℝ).isCompact_range
    (jw.continuous_fderiv (by simp))).isBounded.exists_norm_le
  have hP0 : 0 ≤ P := (norm_nonneg (phi 0)).trans (hP _ (mem_range_self _))
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ phi 0)).trans (hD _ (mem_range_self _))
  have hb (p : E) : |phi p| ≤ P := hP _ (mem_range_self p)
  have hd (p : E) : ‖fderiv ℝ phi p‖ ≤ D := hD _ (mem_range_self p)
  let U (j : ℕ) (p : E) := phi p * u j p
  let W (j : ℕ) := (hw j).dmD (by norm_num) hS jw hP0 hD0 hb hd
  obtain ⟨H, hH⟩ := Classical.axiomOfChoice (fun j =>
    oxU hS (W j) hc.mul_right (tsupport_mul_subset_left.trans hs))
  have hU (j : ℕ) : MemLp (U j) 2 volume := by simpa using (H j).memLp
  have hG (j : ℕ) (i : Fin d) : MemLp (fun p => (H j).ak8 p i) 2 volume := by
    simpa using (H j).aJC i
  have hP2 (p : E) : phi p ^ 2 ≤ P ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hP0).mpr (hb p)
  have hD2 (p : E) (i : Fin d) :
      (fderiv ℝ phi p (EuclideanSpace.single i 1)) ^ 2 ≤ D ^ 2 := by
    have hle : ‖fderiv ℝ phi p (EuclideanSpace.single i 1)‖ ≤ D := by
      calc
        _ ≤ ‖fderiv ℝ phi p‖ := by
          simpa using (fderiv ℝ phi p).le_opNorm (EuclideanSpace.single i 1)
        _ ≤ D := hd p
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) hD0).mpr hle
  have hiU (j : ℕ) := (hw j).memLp.integrable_sq
  have hiG (j : ℕ) (i : Fin d) := ((hw j).aJC i).integrable_sq
  have fEx (j : ℕ) : ‖(hU j).toLp (U j)‖ ^ 2 ≤ P ^ 2 * A := by
    rw [eqI]
    calc
      (∫ p, U j p ^ 2) = ∫ p in S, U j p ^ 2 := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro p hp
        simp only [U, image_eq_zero_of_notMem_tsupport (fun h => hp (hs h)), zero_mul,
          zero_pow (by decide : 2 ≠ 0)]
      _ ≤ ∫ p in S, P ^ 2 * u j p ^ 2 := by
        apply integral_mono (hU j).integrable_sq.integrableOn ((hiU j).const_mul _)
        intro p
        dsimp only [U]
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hP2 p) (sq_nonneg _)
      _ ≤ P ^ 2 * A := by rw [integral_const_mul]; gcongr; exact hA j
  have buS (j : ℕ) (i : Fin d) : ‖(hG j i).toLp (fun p => (H j).ak8 p i)‖ ^ 2 ≤
      2 * (P ^ 2 * C + D ^ 2 * A) := by
    rw [eqI]
    have oA (p : E) : (H j).ak8 p i = S.indicator
        (fun p => phi p * (hw j).ak8 p i +
          fderiv ℝ phi p (EuclideanSpace.single i 1) * u j p) p := by
      simpa only [W, aLN.dmD, PiLp.toLp_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hH j p i
    have heq : (∫ p, ((H j).ak8 p i) ^ 2) =
        ∫ p in S, (phi p * (hw j).ak8 p i +
          fderiv ℝ phi p (EuclideanSpace.single i 1) * u j p) ^ 2 := by
      rw [← integral_indicator hS.measurableSet]
      apply integral_congr_ae
      filter_upwards with p
      rw [oA]
      by_cases hp : p ∈ S <;> simp [hp]
    have hpoint (p : E) :
        (phi p * (hw j).ak8 p i +
          fderiv ℝ phi p (EuclideanSpace.single i 1) * u j p) ^ 2 ≤
        2 * (P ^ 2 * ((hw j).ak8 p i) ^ 2 + D ^ 2 * u j p ^ 2) := by
      nlinarith [sq_nonneg (phi p * (hw j).ak8 p i -
        fderiv ℝ phi p (EuclideanSpace.single i 1) * u j p),
        mul_le_mul_of_nonneg_right (hP2 p) (sq_nonneg ((hw j).ak8 p i)),
        mul_le_mul_of_nonneg_right (hD2 p i) (sq_nonneg (u j p))]
    calc
      _ ≤ ∫ p in S, 2 * (P ^ 2 * ((hw j).ak8 p i) ^ 2 + D ^ 2 * u j p ^ 2) := by
        rw [heq]
        apply integral_mono ?_
          (((hiG j i).const_mul _ |>.add ((hiU j).const_mul _)).const_mul 2) hpoint
        simpa only [W, aLN.dmD, PiLp.toLp_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          ((W j).aJC i).integrable_sq
      _ = 2 * (P ^ 2 * (∫ p in S, ((hw j).ak8 p i) ^ 2) +
          D ^ 2 * (∫ p in S, u j p ^ 2)) := by
        rw [integral_const_mul, integral_add ((hiG j i).const_mul _) ((hiU j).const_mul _),
          integral_const_mul, integral_const_mul]
      _ ≤ _ := by
        gcongr
        · exact hC j i
        · exact hA j
  let R := Real.sqrt (max (max (P ^ 2 * A) (2 * (P ^ 2 * C + D ^ 2 * A))) 0)
  refine ⟨hU, um2 U H hc ?_ hU hG (R := R)
    (Real.sqrt_nonneg _) ?_ ?_⟩
  · intro j
    exact tsupport_mul_subset_left
  · intro j
    apply Real.le_sqrt_of_sq_le
    exact (fEx j).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro j i
    apply Real.le_sqrt_of_sq_le
    exact (buS j i).trans ((le_max_right _ _).trans (le_max_left _ _))
end PoincareMT
end
end
section
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
theorem una
    {O : Set aW} (hO : IsOpen O) (u : aW → ℝ)
    (V : Fin 2 → aW → ℝ) (hu : MemLp u 2 (volume.restrict O))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict O))
    (aaj : ∀ i, aaK i (V i) u O)
    (oF : aW → ℝ) (alb : ContDiff ℝ ∞ oF)
    (hc : HasCompactSupport oF) (hs : tsupport oF ⊆ O) :
    let F := fun p => oF p * u p
    let W := fun i => O.indicator (fun p => oF p * V i p +
      fderiv ℝ oF p (EuclideanSpace.single i 1) * u p)
    MemLp F 2 volume ∧ (∀ i, MemLp (W i) 2 volume) ∧
      (∀ i, aaK i (W i) F univ) ∧
      ∃ f : ℕ → aW → ℝ, (∀ j, ContDiff ℝ ∞ (f j)) ∧
        Tendsto (fun j => eLpNorm (f j - F) 2 volume) atTop (𝓝 0) ∧
        ∀ i : Fin 2, Tendsto (fun j => eLpNorm
          (fun p => fderiv ℝ (f j) p (EuclideanSpace.single i 1) - W i p)
            2 volume) atTop (𝓝 0) := by
  let hw : aLN 2 u O := {
    memLp := hu
    ak8 := fun p => WithLp.toLp 2 (fun i => V i p)
    aJC := hV
    aWg := aaj }
  obtain ⟨P, hP⟩ := (hc.isCompact_range alb.continuous).isBounded.exists_norm_le
  obtain ⟨Q, hQ⟩ := ((hc.fderiv ℝ).isCompact_range
    (alb.continuous_fderiv (by simp))).isBounded.exists_norm_le
  have hP0 : 0 ≤ P := (norm_nonneg (oF 0)).trans (hP _ (mem_range_self _))
  have hQ0 : 0 ≤ Q := (norm_nonneg (fderiv ℝ oF 0)).trans (hQ _ (mem_range_self _))
  let hwc := hw.dmD (by norm_num : (1 : ENNReal) ≤ 2)
    hO alb hP0 hQ0 (fun p => hP _ (mem_range_self p)) (fun p => hQ _ (mem_range_self p))
  obtain ⟨H, hH⟩ := oxU hO hwc hc.mul_right
    (tsupport_mul_subset_left.trans hs)
  have oA (p : aW) (i : Fin 2) : H.ak8 p i =
      O.indicator (fun q => oF q * V i q +
        fderiv ℝ oF q (EuclideanSpace.single i 1) * u q) p := by
    simpa only [hwc, hw, aLN.dmD, PiLp.toLp_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      using hH p i
  let H2 : aLN (ENNReal.ofReal (2 : ℝ)) (fun p => oF p * u p) univ := {
    memLp := by simpa using H.memLp
    ak8 := H.ak8
    aJC := fun i => by simpa using H.aJC i
    aWg := H.aWg }
  obtain ⟨f, hf, _, _, hval, hcol⟩ := jvm
    (by norm_num : (1 : ℝ) < 2) H2 hc.mul_right
  refine ⟨by simpa using H.memLp, ?_, ?_, f, hf, ?_, ?_⟩
  · intro i
    simpa only [Measure.restrict_univ, oA] using H.aJC i
  · intro i
    simpa only [oA] using H.aWg i
  · simpa only [ENNReal.ofReal_ofNat, Pi.sub_def] using hval
  · intro i
    simpa only [H2, oA, ENNReal.ofReal_ofNat] using hcol i
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
noncomputable def cQp
    (P : oY.ac5 F circumference) (f : aW → M)
    (p : aW) : P.charts.Point :=
  (f p, P.circle.quotient (circumference * p 0 / c9))
theorem ucK
    (P : oY.ac5 F circumference) {f : aW → M}
    {p : aW} (hf : Qt (𝓡 2) (𝓡 n) 1 f p) :
    Qt (𝓡 2) (𝓡 (n + 1)) 1 (cQp P f) p := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  have jw : Qm (𝓡 2) 𝓘(ℝ, ℝ) 1
      (fun z : aW => circumference * z 0 / c9) :=
    contMDiff_iff_contDiff.mpr
      ((contDiff_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff).div_const _)
  exact (P.charts.bvg.of_le (m := 1) (by norm_num)).contMDiffAt.comp p
    (hf.prodMk ((P.circle.cr3.of_le (m := 1) (by norm_num)).contMDiffAt.comp p
      jw.contMDiffAt))
theorem ucL
    (P : oY.ac5 F circumference) {f : aW → M}
    {p : aW} (hf : Ql (𝓡 2) (𝓡 n) f p)
    (v : aW) :
    P.charts.split (cQp P f p)
        (mfderiv (𝓡 2) (𝓡 (n + 1)) (cQp P f) p v) =
      (mfderiv (𝓡 2) (𝓡 n) f p v,
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) P.circle.quotient
          (circumference * p 0 / c9) ((circumference / c9) * v 0)) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  let phi : aW → ℝ := fun z => circumference * z 0 / c9
  let L : aW →L[ℝ] ℝ :=
    (circumference / c9) • EuclideanSpace.proj 0
  have jw : Ja phi L p := by
    convert! L.hasFDerivAt (x := p) using 1
    funext z
    change circumference * z 0 / c9 = (circumference / c9) * z 0
    ring
  have hc : Ql (𝓡 2) (𝓡 1)
      (fun z => P.circle.quotient (phi z)) p :=
    (P.circle.cr3.mdifferentiableAt (by simp)).comp p
      jw.hasMFDerivAt.mdifferentiableAt
  have r7 : Ql (𝓡 2) (𝓡 (n + 1)) (cQp P f) p :=
    (P.charts.bvg.mdifferentiableAt (by simp)).comp p (hf.prodMk hc)
  apply Prod.ext
  · rw [P.charts.bmo]
    have h := mfderiv_comp_apply (f := cQp P f)
      (g := (Prod.fst : P.charts.Point → M)) p
      ((contMDiff_fst.comp P.charts.aI7).mdifferentiableAt (by simp)) r7 v
    exact h.symm
  · rw [P.charts.cG2]
    have h := mfderiv_comp_apply (f := cQp P f)
      (g := (Prod.snd : P.charts.Point → P.circle.Point)) p
      ((contMDiff_snd.comp P.charts.aI7).mdifferentiableAt (by simp)) r7 v
    have hq := mfderiv_comp_apply p
      (P.circle.cr3.mdifferentiableAt (by simp))
      jw.hasMFDerivAt.mdifferentiableAt v
    rw [jw.hasMFDerivAt.mfderiv] at hq
    exact h.symm.trans hq
theorem otC
    (P : oY.ac5 F circumference) (t : ℝ)
    {f : aW → M} {p : aW}
    (hf : Ql (𝓡 2) (𝓡 n) f p) (v : aW) :
    (P.flow.metric t).cV (cQp P f p)
        (mfderiv (𝓡 2) (𝓡 (n + 1)) (cQp P f) p v) ^ 2 =
      (F.metric t).cV (f p) (mfderiv (𝓡 2) (𝓡 n) f p v) ^ 2 +
        ((circumference / c9) * v 0) ^ 2 := by
  have hp : 0 ≤ (P.flow.metric t).inner (cQp P f p)
      (mfderiv (𝓡 2) (𝓡 (n + 1)) (cQp P f) p v)
      (mfderiv (𝓡 2) (𝓡 (n + 1)) (cQp P f) p v) :=
    ((P.flow.metric t).toRiemannianMetric.toCore _).re_inner_nonneg _
  have hb : 0 ≤ (F.metric t).inner (f p)
      (mfderiv (𝓡 2) (𝓡 n) f p v) (mfderiv (𝓡 2) (𝓡 n) f p v) :=
    ((F.metric t).toRiemannianMetric.toCore _).re_inner_nonneg _
  rw [RiemannianMetric.cV, Real.sq_sqrt hp,
    P.ahN, ucL P hf v]
  change (F.metric t).inner (f p) _ _ +
      P.circle.abN.inner
        (P.circle.quotient (circumference * p 0 / c9)) _ _ = _
  erw [P.circle.epV]
  unfold RiemannianMetric.cV
  rw [Real.sq_sqrt hb]
  ring
theorem ucM
    (P : oY.ac5 F circumference) (t : ℝ)
    {f : aW → M} {p : aW}
    (hf : Ql (𝓡 2) (𝓡 n) f p)
    {B epsilon : ℝ} (hB : 0 ≤ B) (hepsilon : 0 ≤ epsilon)
    (h0 : (F.metric t).cV (f p)
      (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B)
    (h1 : (F.metric t).cV (f p)
      (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ epsilon)
    (a0x : circumference ≤ c9) :
    (P.flow.metric t).cV (cQp P f p)
        (mfderiv (𝓡 2) (𝓡 (n + 1)) (cQp P f) p
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ B + 1 ∧
    (P.flow.metric t).cV (cQp P f p)
        (mfderiv (𝓡 2) (𝓡 (n + 1)) (cQp P f) p
          (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ epsilon := by
  have hs0 := otC P t hf
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hs1 := otC P t hf
    (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have he0 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = 1 := by
    simp [EuclideanSpace.basisFun_apply]
  have he1 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = 0 := by
    simp [EuclideanSpace.basisFun_apply]
  rw [he0, mul_one] at hs0
  rw [he1, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hs1
  have hk0 : 0 ≤ circumference / c9 :=
    (div_pos P.circle.positive Real.two_pi_pos).le
  have hk1 : circumference / c9 ≤ 1 :=
    (div_le_one Real.two_pi_pos).mpr a0x
  have hn0 : 0 ≤ (F.metric t).cV (f p)
      (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 0)) :=
    Real.sqrt_nonneg _
  have hn1 : 0 ≤ (F.metric t).cV (f p)
      (mfderiv (𝓡 2) (𝓡 n) f p (EuclideanSpace.basisFun (Fin 2) ℝ 1)) :=
    Real.sqrt_nonneg _
  constructor
  · nlinarith
  · nlinarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter Real Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Proofs.lT
theorem ucp
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {f : aW → M}
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    {r : ℝ} (hr : 0 < r) (theta : ℝ) :
    r * abV g (cQo f) (r • lO theta) ≤
      2 * abV g f (g8 theta (2 * r - 1)) := by
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let F := cQo f
  let p := g8 theta (2 * r - 1)
  have hp0 : p 0 = theta := rfl
  have hp1 : p 1 = 2 * r - 1 := rfl
  have hrad : (1 / 2 : ℝ) * (p 1 + 1) = r := by rw [hp1]; ring
  have yI : bx0 p = r • lO theta := by
    simp only [bx0, hrad, hp0]
  suffices h : r * abV g F (bx0 p) ≤
      2 * abV g f p by simpa only [F, p, yI] using h
  by_cases hF : Ql (𝓡 2) (𝓡 n) F (bx0 p)
  · have aeW (G : aW → M) (z : aW) :
        abV g G z =
          bOf
            (mfderiv (𝓡 2) (𝓡 n) G z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
            (mfderiv (𝓡 2) (𝓡 n) G z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) := by
      unfold abV bOf xZ
      rw [Matrix.det_fin_two]
      dsimp only
      rw [show g.inner (G z)
          (mfderiv (𝓡 2) (𝓡 n) G z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (mfderiv (𝓡 2) (𝓡 n) G z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
          g.inner (G z)
          (mfderiv (𝓡 2) (𝓡 n) G z (EuclideanSpace.basisFun (Fin 2) ℝ 0))
          (mfderiv (𝓡 2) (𝓡 n) G z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) from g.symm _ _ _]
      rw [pow_two]
      rfl
    let D := mfderiv (𝓡 2) (𝓡 n) F (bx0 p)
    let u := D (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    let v := D (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    have hrep (w : aW) : D w = w 0 • u + w 1 • v := by
      have hw : w = w 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          w 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
        simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w).symm
      calc
        D w = D (w 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
            w 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1) := congrArg D hw
        _ = _ := by erw [map_add, map_smul, map_smul]
    have hframe : bOf (D (r • aoc theta))
        (D ((1 / 2 : ℝ) • lO theta)) =
        (r / 2) * abV g F (bx0 p) := by
      rw [hrep, hrep]
      change bOf ((r * -sin theta) • u + (r * cos theta) • v)
        (((1 / 2 : ℝ) * cos theta) • u + ((1 / 2 : ℝ) * sin theta) • v) = _
      rw [gl6]
      have hdet : r * -sin theta * ((1 / 2 : ℝ) * sin theta) -
          r * cos theta * ((1 / 2 : ℝ) * cos theta) = -(r / 2) := by
        calc
          _ = -(r / 2) * (sin theta ^ 2 + cos theta ^ 2) := by ring
          _ = -(r / 2) := by rw [sin_sq_add_cos_sq, mul_one]
      rw [hdet, abs_neg, abs_of_pos (div_pos hr (by norm_num)), aeW]
    have aaV := (k6w p).hasMFDerivAt
    have c9y : mfderiv (𝓡 2) (𝓡 n) (F ∘ bx0) p
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) = D (r • aoc theta) := by
      rw [mfderiv_comp_apply p hF aaV.mdifferentiableAt]
      congr 1
      rw [aaV.mfderiv]
      change (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 •
          (((1 / 2 : ℝ) * (p 1 + 1)) • aoc (p 0)) +
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 •
          ((1 / 2 : ℝ) • lO (p 0)) = r • aoc theta
      rw [hrad, hp0]
      simp [EuclideanSpace.basisFun_apply]
    have dzN : mfderiv (𝓡 2) (𝓡 n) (F ∘ bx0) p
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) = D ((1 / 2 : ℝ) • lO theta) := by
      rw [mfderiv_comp_apply p hF aaV.mdifferentiableAt]
      congr 1
      rw [aaV.mfderiv]
      change (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 •
          (((1 / 2 : ℝ) * (p 1 + 1)) • aoc (p 0)) +
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 •
          ((1 / 2 : ℝ) • lO (p 0)) = (1 / 2 : ℝ) • lO theta
      simp [hp0, EuclideanSpace.basisFun_apply]
    have heq := ucq aDY
      (p := p) (by rw [hp1]; linarith)
    have uct : abV g (F ∘ bx0) p = abV g f p := by
      unfold abV xZ
      rw [heq.mfderiv_eq, heq.self_of_nhds]
    have h := aeW (F ∘ bx0) p
    rw [c9y, dzN, hframe, uct] at h
    nlinarith only [h]
  · have hzero : abV g F (bx0 p) = 0 := by
      simp only [abV, xZ, mfderiv_zero_of_not_mdifferentiableAt hF,
        zero_apply, map_zero, Matrix.det_fin_two,
        zero_mul, sub_zero, max_self, Real.sqrt_zero]
    rw [hzero, mul_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace PoincareMT
open Proofs.lT
def cZO : Set aW :=
  {p | 0 < p 0 ∧ p 0 < c9 ∧ 0 < p 1 ∧ p 1 < 1}
theorem k6y : IsOpen cZO := by
  have h0 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1 := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
theorem ucw : cZO ⊆ pJ :=
  fun _ hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
theorem ucx : cZO =ᵐ[volume] pJ := by
  have heq : cZO =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.pi Set.univ
        (fun i : Fin 2 => Set.Ioo ((0 : Fin 2 → ℝ) i) (![c9, 1] i))) := by
    ext p
    simp [cZO, Set.mem_pi, Fin.forall_fin_two, and_assoc]
  rw [heq]
  exact jum.symm
theorem k6z {p : aW} (hp : -1 < p 1) :
    ‖bx0 p‖ = (1 / 2 : ℝ) * (p 1 + 1) := by
  have hr : 0 < (1 / 2 : ℝ) * (p 1 + 1) := by linarith
  rw [bx0, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    amC, mul_one]
theorem otx : InjOn bx0 cZO := by
  intro p hp q hq heq
  have hp1 : -1 < p 1 := by linarith [hp.2.2.1]
  have hq1 : -1 < q 1 := by linarith [hq.2.2.1]
  have hn := congrArg norm heq
  rw [k6z hp1, k6z hq1] at hn
  have eMI : p 1 = q 1 := by linarith
  have hr : (1 / 2 : ℝ) * (p 1 + 1) ≠ 0 := ne_of_gt (by linarith [hp.2.2.1])
  have hang : lO (p 0) = lO (q 0) := by
    have heq' : ((1 / 2 : ℝ) * (p 1 + 1)) • lO (p 0) =
        ((1 / 2 : ℝ) * (p 1 + 1)) • lO (q 0) := by
      simpa only [bx0, ← eMI] using heq
    have h := congrArg (fun w : aW =>
      (((1 / 2 : ℝ) * (p 1 + 1))⁻¹) • w) heq'
    simpa only [smul_smul, inv_mul_cancel₀ hr, one_smul] using h
  have hexp : Circle.exp (p 0) = Circle.exp (q 0) := by
    rw [← c7A, ← c7A]
    exact congrArg enq (Subtype.ext hang)
  have ckM : p 0 = q 0 :=
    Circle.exp_injOn_Ico (a := 0) (b := c9) (by simp [c9])
      ⟨hp.1.le, hp.2.1⟩ ⟨hq.1.le, hq.2.1⟩ hexp
  ext i
  fin_cases i
  · exact ckM
  · exact eMI
theorem otz :
    bx0 '' cZO ⊆
      (closedBall (0 : aW) (1 / 2))ᶜ ∩ n7 := by
  rintro _ ⟨p, hp, rfl⟩
  have hp1 : -1 < p 1 := by linarith [hp.2.2.1]
  have hn := k6z hp1
  simp only [mem_inter_iff, mem_compl_iff, mem_closedBall, dist_zero_right,
    n7, not_le, hn]
  constructor <;> linarith [hp.2.2.1, hp.2.2.2]
theorem ucy : volume {z : aW | z 1 = 0} = 0 := by
  let S : Set (ℝ × ℝ) := univ ×ˢ {(0 : ℝ)}
  have hS : NullMeasurableSet S volume := by measurability
  have hzero : volume S = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have heq : bl5 ⁻¹' S = {z : aW | z 1 = 0} := by
    ext z
    simp [S, bl5, MeasurableEquiv.finTwoArrow_apply]
  rw [← heq, d3n.measure_preimage hS, hzero]
theorem ucz {z : aW} (hz : z ≠ 0) (w8 : z 1 ≠ 0) :
    ∃ theta ∈ Ioo (0 : ℝ) c9, ‖z‖ • lO theta = z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let q : q9 := ⟨‖z‖⁻¹ • z, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']⟩
  obtain ⟨theta, lX, hang⟩ := cOw q
  have hzero : theta ≠ 0 := by
    intro ht
    have h := congrArg (fun w : aW => w 1) hang
    change (lO theta) 1 = ‖z‖⁻¹ * z 1 at h
    simp only [ht, lO, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.sin_zero] at h
    exact (mul_ne_zero (inv_ne_zero hn.ne') w8) h.symm
  have p8 : theta ≠ c9 := by
    intro ht
    have h := congrArg (fun w : aW => w 1) hang
    change (lO theta) 1 = ‖z‖⁻¹ * z 1 at h
    simp only [ht, lO, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      c9, Real.sin_two_pi] at h
    exact (mul_ne_zero (inv_ne_zero hn.ne') w8) h.symm
  refine ⟨theta, ⟨lt_of_le_of_ne lX.1 hzero.symm,
    lt_of_le_of_ne lX.2 p8⟩, ?_⟩
  rw [hang]
  exact smul_inv_smul₀ hn.ne' z
theorem ucA :
    bx0 '' cZO =ᵐ[volume]
      ((closedBall (0 : aW) (1 / 2))ᶜ ∩ n7 : Set aW) := by
  filter_upwards [compl_mem_ae_iff.mpr ucy,
    q6.cYd volume (0 : aW) 1] with z w8 hball
  apply propext
  refine ⟨fun hz => otz hz, ?_⟩
  intro hz
  have hlo : 1 / 2 < ‖z‖ := by
    simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hz.1
  have hhi : ‖z‖ < 1 := mem_ball_zero_iff.mp (hball.mpr hz.2)
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨theta, lX, hang⟩ := ucz hn w8
  refine ⟨g8 theta (2 * ‖z‖ - 1),
    ⟨lX.1, lX.2, by change 0 < 2 * ‖z‖ - 1; linarith,
      by change 2 * ‖z‖ - 1 < 1; linarith⟩, ?_⟩
  change ((1 / 2 : ℝ) * (2 * ‖z‖ - 1 + 1)) • lO theta = z
  have hrad : (1 / 2 : ℝ) * (2 * ‖z‖ - 1 + 1) = ‖z‖ := by ring
  rw [hrad]
  exact hang
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Real
namespace PoincareMT
open Proofs.lT
theorem ucB (p : aW) :
    (fderiv ℝ bx0 p).det = -(p 1 + 1) / 4 := by
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).smulRight
      (((1 / 2 : ℝ) * (p 1 + 1)) • aoc (p 0)) +
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).smulRight
      ((1 / 2 : ℝ) • lO (p 0))
  have h0 : L (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      ((1 / 2 : ℝ) * (p 1 + 1)) • aoc (p 0) := by
    change (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 •
        (((1 / 2 : ℝ) * (p 1 + 1)) • aoc (p 0)) +
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 •
        ((1 / 2 : ℝ) • lO (p 0)) = _
    simp [EuclideanSpace.basisFun_apply]
  have h1 : L (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      (1 / 2 : ℝ) • lO (p 0) := by
    change (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 •
        (((1 / 2 : ℝ) * (p 1 + 1)) • aoc (p 0)) +
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 •
        ((1 / 2 : ℝ) • lO (p 0)) = _
    simp [EuclideanSpace.basisFun_apply]
  rw [(k6w p).fderiv]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr]
  change (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0 *
      (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1 -
    (L (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 0 *
      (L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 1 = _
  rw [h0, h1]
  change (((1 / 2 : ℝ) * (p 1 + 1)) * -sin (p 0)) * ((1 / 2 : ℝ) * sin (p 0)) -
      ((1 / 2 : ℝ) * cos (p 0)) * (((1 / 2 : ℝ) * (p 1 + 1)) * cos (p 0)) =
    -(p 1 + 1) / 4
  calc
    _ = (-(p 1 + 1) / 4) * (sin (p 0) ^ 2 + cos (p 0) ^ 2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq, mul_one]
theorem ucC {p : aW} (hp : -1 < p 1) :
    |(fderiv ℝ bx0 p).det| = (p 1 + 1) / 4 := by
  rw [ucB, neg_div, abs_neg, abs_of_pos]
  exact div_pos (by linarith) (by norm_num)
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
theorem oFC
    {gamma eta : ℝ → d6} (hg : Qg ℝ ∞ gamma) {a b p t : ℝ}
    (hinj : InjOn gamma (Icc a b)) (hp : p ∈ Icc a b) (l7 : deriv gamma p ≠ 0)
    (jh : Qr ℝ ∞ eta t) (hpoint : eta t = gamma p)
    (himage : ∀ᶠ s in 𝓝 t, eta s ∈ gamma '' Icc a b)
    (h9Z : deriv eta t ≠ 0) :
    ∃ phi : ℝ → ℝ, Qr ℝ ∞ phi t ∧ phi t = p ∧
      deriv phi t ≠ 0 ∧ eta =ᶠ[𝓝 t] gamma ∘ phi := by
  obtain ⟨l, r, G, L, h, hlp, hpr, hsource, _, _, _,
    _, hGi, _, _, r7, _, _, _⟩ :=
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
  have leD : eta t ∉ tail := by
    rintro ⟨s, hs, hst⟩
    have hsp : s = p := hinj hs.1 hp (hst.trans hpoint)
    exact hs.2 (hsp ▸ hpG)
  have gvP : (L (eta t)).1 ∈ G.target := by
    rw [hpoint, r7 p hpG]
    exact G.map_source hpG
  let phi : ℝ → ℝ := fun s => G.symm (L (eta s)).1
  have jw : Qr ℝ ∞ phi t :=
    (hGi.contDiffAt (G.open_target.mem_nhds gvP)).comp t
      ((L.contDiff.contDiffAt.comp t jh).fst)
  have d7c : phi t = p := by
    dsimp only [phi]
    rw [hpoint, r7 p hpG]
    exact G.left_inv hpG
  have heq : eta =ᶠ[𝓝 t] gamma ∘ phi := by
    filter_upwards [jh.continuousAt.preimage_mem_nhds
      (htail.isOpen_compl.mem_nhds leD), himage] with s hs hsi
    obtain ⟨x, hx, hxs⟩ := hsi
    have hxG : x ∈ G.source := by
      by_contra h
      exact hs ⟨x, ⟨hx, h⟩, hxs⟩
    change eta s = gamma (G.symm (L (eta s)).1)
    rw [← hxs, r7 x hxG, G.left_inv hxG]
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
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem feK (radius t : ℝ) :
    inner ℝ (r9 radius t) (r9 radius t) =
      radius ^ 2 := by
  calc
    _ = radius ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
      simp only [r9, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.inner_apply]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
theorem uQ1 (radius t : ℝ) :
    inner ℝ (r9 radius t)
      (jV (n := 2) (r9 radius) t) = 0 := by
  rw [jyh]
  simp only [r9, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.inner_apply]
  ring
theorem uQ2 {radius : ℝ} (aao : radius ≠ 0) (t : ℝ) :
    r9 radius t ≠ 0 := by
  intro hzero
  have h := feK radius t
  rw [hzero, inner_zero_left] at h
  exact aao (sq_eq_zero_iff.mp h.symm)
theorem uFc
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0) :
    ∃ normal : ℝ → d6, Qg ℝ ∞ normal ∧
      ∀ t : ℝ,
        N.metric.inner (r9 radius t) (normal t) (normal t) = 1 ∧
        N.metric.inner (r9 radius t) (normal t)
          (jV (n := 2) (r9 radius) t) = 0 ∧
        0 < inner ℝ (r9 radius t) (normal t) := by
  let gamma := r9 radius
  let B := fun t => N.metric.jd (gamma t)
  let V : ℝ → d6 := fun t => (B t).inverse (innerSL ℝ (gamma t))
  have kN := bqB radius
  have hB : Qg ℝ ∞ B :=
    (contDiff_iff_contDiffAt.mpr N.metric.afL).comp kN
  have hBi (t : ℝ) : (B t).IsInvertible := N.metric.akx (gamma t)
  have aVs : Qg ℝ ∞ (fun t => (B t).inverse) :=
    contDiff_iff_contDiffAt.mpr fun t => (hBi t).contDiffAt_map_inverse.comp t hB.contDiffAt
  have hV : Qg ℝ ∞ V := aVs.clm_apply ((innerSL ℝ).contDiff.comp kN)
  have ays (t : ℝ) (w : d6) :
      N.metric.inner (gamma t) (V t) w = inner ℝ (gamma t) w := by
    have h := congrArg (fun L : d6 →L[ℝ] ℝ => L w)
      ((hBi t).self_apply_inverse (innerSL ℝ (gamma t)))
    exact h
  have hVne (t : ℝ) : V t ≠ 0 := by
    intro hz
    have h := ays t (gamma t)
    rw [hz, map_zero, zero_apply] at h
    exact uQ2 aao t (inner_self_eq_zero.mp h.symm)
  have hVV (t : ℝ) : 0 < N.metric.inner (gamma t) (V t) (V t) :=
    N.metric.pos _ _ (hVne t)
  let speed : ℝ → ℝ := fun t => N.metric.cV (gamma t) (V t)
  have oM (t : ℝ) : 0 < speed t := Real.sqrt_pos.mpr (hVV t)
  have hsmooth : Qg ℝ ∞ speed :=
    ((hB.clm_apply hV).clm_apply hV).sqrt (fun t => (hVV t).ne')
  let normal : ℝ → d6 := fun t => (speed t)⁻¹ • V t
  refine ⟨normal, (hsmooth.inv (fun t => (oM t).ne')).smul hV, ?_⟩
  intro t
  have hsq : speed t ^ 2 = N.metric.inner (gamma t) (V t) (V t) :=
    Real.sq_sqrt (hVV t).le
  refine ⟨?_, ?_, ?_⟩
  · change N.metric.inner (gamma t) ((speed t)⁻¹ • V t) ((speed t)⁻¹ • V t) = 1
    simp only [map_smul, smul_apply, smul_eq_mul, ← hsq]
    field_simp [(oM t).ne']
  · change N.metric.inner (gamma t) ((speed t)⁻¹ • V t)
      (jV (n := 2) gamma t) = 0
    rw [map_smul, smul_apply, smul_eq_mul, ays, uQ1,
      mul_zero]
  · change 0 < inner ℝ (gamma t) ((speed t)⁻¹ • V t)
    rw [inner_smul_right, ← ays t (V t)]
    exact mul_pos (inv_pos.mpr (oM t)) (hVV t)
theorem uOd
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0)
    {normal : ℝ → d6} (hnormal : Qg ℝ ∞ normal)
    (hunit : ∀ t, N.metric.inner (r9 radius t)
      (normal t) (normal t) = 1)
    (horth : ∀ t, N.metric.inner (r9 radius t) (normal t)
      (jV (n := 2) (r9 radius) t) = 0)
    (t : ℝ) :
    -aD1 N.metric N.connection radius t ≤
      (aot N.metric radius t)⁻¹ *
        N.metric.inner (r9 radius t)
          (adf N.connection (r9 radius)
            normal t) (bFq N.metric radius t) := by
  let gamma := r9 radius
  let T := bFq N.metric radius
  let A := adf N.connection gamma T t
  have kN := bqB radius
  have hT := fKL N aao
  have hpair : (fun s => N.metric.inner (gamma s) (normal s) (T s)) = fun _ => 0 := by
    funext s
    change N.metric.inner (gamma s) (normal s)
      ((aot N.metric radius s)⁻¹ • jV (n := 2) gamma s) = 0
    rw [map_smul, smul_eq_mul, horth, mul_zero]
  have hd := oY.bSs N.connection (x := t)
    ((contMDiff_iff_contDiff.mpr kN).mdifferentiableAt (by simp))
    (iaK kN.contDiffAt hnormal.contDiffAt)
    (iaK kN.contDiffAt hT.contDiffAt)
  have hz : Qh (fun s => N.metric.inner (gamma s) (normal s) (T s)) 0 t := by
    rw [hpair]
    exact hasDerivAt_const t 0
  have heq := hd.unique hz
  have hnorm : N.metric.cV (gamma t) (normal t) = 1 := by
    change Real.sqrt (N.metric.inner (gamma t) (normal t) (normal t)) = 1
    rw [hunit, Real.sqrt_one]
  have habs := lfL N.metric (gamma t) (normal t) A
  rw [hnorm, one_mul] at habs
  have nW : -N.metric.cV (gamma t) A ≤
      N.metric.inner (gamma t)
        (adf N.connection gamma normal t) (T t) := by
    linarith [(abs_le.mp habs).2]
  have aqn := gu5 N aao t
  change aD1 N.metric N.connection radius t *
    aot N.metric radius t = N.metric.cV (gamma t) A at aqn
  rw [← aqn] at nW
  have hs := b5B N aao t
  have h := mul_le_mul_of_nonneg_left nW (inv_pos.mpr hs).le
  convert! h using 1
  field_simp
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
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uQZ
    (N : ajz) {radius a b : ℝ} (aao : radius ≠ 0) (hab : a ≤ b) :
    N.metric.pathELength (r9 radius) a b =
      ENNReal.ofReal (aki N.metric radius a b) := by
  exact N.metric.obP hab
    (bWE N aao).continuous.continuousOn
theorem uFr
    (N : ajz) {radius a b : ℝ} (aao : radius ≠ 0) (hab : a ≤ b) :
    a7Q N.metric (r9 radius) a b ≤
      ENNReal.ofReal (aki N.metric radius a b) := by
  rw [← uQZ N aao hab]
  exact oF5 N.metric
    ((contMDiff_iff_contDiff.mpr
      (bqB radius)).of_le (by simp)).contMDiffOn
theorem uFs
    (N : ajz) {γ : ℝ → d6} {a b : ℝ}
    (hγ : Qg ℝ ∞ γ)
    (hunit : ∀ t ∈ Icc a b, N.metric.inner (γ t) (deriv γ t) (deriv γ t) = 1) :
    a7Q N.metric γ a b ≤ ENNReal.ofReal (b - a) := by
  have uj : N.metric.pathELength γ a b = ENNReal.ofReal (b - a) := by
    have h := N.metric.cPA (C := 1) (by
      intro t ht
      change Real.sqrt (N.metric.inner (γ t) (jV (n := 2) γ t)
        (jV (n := 2) γ t)) = 1
      rw [a4e]
      exact (congrArg Real.sqrt (hunit t ht)).trans Real.sqrt_one)
    simpa only [ENNReal.ofReal_one, one_mul] using h
  rw [← uj]
  exact oF5 N.metric
    ((contMDiff_iff_contDiff.mpr hγ).of_le (by simp)).contMDiffOn
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem jyA {f : ℝ → d6} {P : ℝ}
    (hf : Function.Periodic f P) : Function.Periodic (deriv f) P := by
  intro x
  have hshift : (fun y => f (y + P)) = f := funext hf
  rw [← deriv_comp_add_const, hshift]
theorem ldC
    (N : ajz) (radius : ℝ) :
    Function.Periodic (aot N.metric radius) acA := by
  intro x
  simp only [aot, a4e,
    jyA (cs4 radius) x]
  change Real.sqrt (N.metric.jd
    (r9 radius (x + acA)) _ _) =
    Real.sqrt (N.metric.jd (r9 radius x) _ _)
  rw [cs4 radius x]
theorem oI1
    (N : ajz) (radius : ℝ) :
    Function.Periodic (bFq N.metric radius) acA := by
  intro x
  simp only [bFq, a4e,
    ldC N radius x,
    jyA (cs4 radius) x]
theorem uGn
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0) :
    Function.Periodic
      (fun x => aD1 N.metric N.connection radius x *
        aot N.metric radius x) acA := by
  intro x
  have hγ := bqB radius
  have hT := fKL N aao
  simp only [gu5 N aao,
    lhe N hγ hT,
    cs4 radius x,
    jyA (cs4 radius) x,
    oI1 N radius x,
    jyA (oI1 N radius) x]
  change Real.sqrt (N.metric.jd
    (r9 radius (x + acA)) _ _) =
    Real.sqrt (N.metric.jd (r9 radius x) _ _)
  rw [cs4 radius x]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uLh
    (N : ajz) {radius a b C S : ℝ} (aao : radius ≠ 0)
    (hab : a ≤ b) {Y : ℝ → d6}
    (hYc : Qo Y (Icc a b))
    (hY : ∀ x ∈ Ioo a b, Qr ℝ ∞ Y x)
    (hfocus : ∀ x ∈ Ioo a b,
      C * aot N.metric radius x ≤
        N.metric.inner (r9 radius x)
          (adf N.connection (r9 radius) Y x)
          (bFq N.metric radius x))
    (hbound : ∀ x ∈ Ioo a b,
      N.metric.cV (r9 radius x) (Y x) ≤ S)
    (ha : N.metric.inner (r9 radius a) (Y a)
      (bFq N.metric radius a) = 0)
    (hb : N.metric.inner (r9 radius b) (Y b)
      (bFq N.metric radius b) = 0) :
    C * aki N.metric radius a b ≤
      S * aMs N.metric N.connection radius a b := by
  let gamma := r9 radius
  let T := bFq N.metric radius
  let f : ℝ → ℝ := fun x => N.metric.inner (gamma x) (Y x) (T x)
  let df : ℝ → ℝ := fun x => N.metric.inner (gamma x)
    (adf N.connection gamma Y x) (T x) +
      N.metric.inner (gamma x) (Y x)
        (adf N.connection gamma T x)
  let phi : ℝ → ℝ := fun x => C * aot N.metric radius x -
    S * (aD1 N.metric N.connection radius x *
      aot N.metric radius x)
  have kN := bqB radius
  have hT := fKL N aao
  have hg : Qg ℝ ∞ N.metric.jd :=
    contDiff_iff_contDiffAt.mpr N.metric.afL
  have hcont : Qo f (Icc a b) :=
    (((hg.comp kN).continuous.continuousOn.clm_apply hYc).clm_apply
      hT.continuous.continuousOn)
  have hderiv (x : ℝ) (hx : x ∈ Ioo a b) : Qh f (df x) x := by
    exact oY.bSs N.connection
      ((contMDiff_iff_contDiff.mpr kN).mdifferentiableAt (by simp))
      (iaK kN.contDiffAt (hY x hx))
      (iaK kN.contDiffAt hT.contDiffAt)
  have bKZ : Qd phi :=
    ((bWE N aao).continuous.const_mul C).sub
      ((dQa N aao).const_mul S)
  have uLk (x : ℝ) (hx : x ∈ Ioo a b) : phi x ≤ df x := by
    let A := adf N.connection gamma T x
    have hA : 0 ≤ N.metric.cV (gamma x) A := Real.sqrt_nonneg _
    have habs := (lfL N.metric (gamma x) (Y x) A).trans
      (mul_le_mul_of_nonneg_right (hbound x hx) hA)
    have hneg := (abs_le.mp habs).1
    have ht := gu5 N aao x
    change aD1 N.metric N.connection radius x *
      aot N.metric radius x = N.metric.cV (gamma x) A at ht
    dsimp only [phi, df]
    rw [ht]
    have hfoc := hfocus x hx
    change C * aot N.metric radius x ≤
      N.metric.inner (gamma x)
        (adf N.connection gamma Y x) (T x) at hfoc
    linarith
  have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab hcont
    (fun x hx => (hderiv x hx).hasDerivWithinAt) bKZ.integrableOn_Icc uLk
  change (∫ x in a..b, phi x) ≤
    N.metric.inner (r9 radius b) (Y b)
        (bFq N.metric radius b) -
      N.metric.inner (r9 radius a) (Y a)
        (bFq N.metric radius a) at hint
  rw [ha, hb, sub_self] at hint
  dsimp only [phi] at hint
  have hYr := (bWE N aao).continuous.const_mul C
  have h8T := hYr.intervalIntegrable (μ := volume) a b
  have uLl := (dQa N aao).const_mul S
  have uLm := uLl.intervalIntegrable (μ := volume) a b
  rw [intervalIntegral.integral_sub h8T uLm,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  exact sub_nonpos.mp hint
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
theorem jxZ
    (N : ajz) {gamma V : ℝ → d6}
    {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (kN : Qq ℝ gamma t) (hV : Qj ℝ ∞ V J) :
    adf N.connection gamma V t =
      deriv V t + ajp N.metric.jd (gamma t)
        (deriv gamma t) (V t) := by
  have aaL (v : d6) :
      Proofs.M09.aaf 0 v = (fun _ : d6 => v) := by
    simp only [Proofs.M09.aaf, chartAt_self_eq]
    change VectorField.mpullback (𝓡 2) (𝓡 2) id (fun _ => v) = (fun _ => v)
    exact VectorField.mpullback_id
  have h := oY.epz N.connection 0 kN.mdifferentiableAt
    (by simp) hJ ht V hV
  simp only [aaL] at h
  rw [h, N.connection.bbL]
  congr 1
  rw [a4e]
  rfl
theorem uOD
    (N : ajz) {e : d6 → d6}
    {U : Set d6} (hU : IsOpen U) (he : Qj ℝ ∞ e U)
    {u V : ℝ → d6} {J : Set ℝ} (hJ : IsOpen J)
    (hu : Qj ℝ ∞ u J) (hV : Qj ℝ ∞ V J)
    (hmap : MapsTo u J U) {t : ℝ} (ht : t ∈ J)
    (hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (u t))) :
    adf N.connection (e ∘ u)
        (fun s => fderiv ℝ e (u s) (V s)) t =
      fderiv ℝ e (u t)
        (deriv V t + ajp (N.metric.c7 e) (u t)
          (deriv u t) (V t)) := by
  have heu := he.contDiffAt (hU.mem_nhds (hmap ht))
  have hut := hu.contDiffAt (hJ.mem_nhds ht)
  have hVt := hV.contDiffAt (hJ.mem_nhds ht)
  have hde : Qj ℝ ∞ (fderiv ℝ e) U := fun x hx =>
    ((he.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hpush : Qj ℝ ∞ (fun s => fderiv ℝ e (u s) (V s)) J :=
    (hde.comp hu hmap).clm_apply hV
  have hbase : Qq ℝ (e ∘ u) t :=
    (heu.differentiableAt (by simp)).comp t (hut.differentiableAt (by simp))
  have hif : Function.Injective (fderiv ℝ e (u t)) := by
    simpa only [mfderiv_eq_fderiv] using! hi
  have d7 (y a b : d6) :
      N.metric.c7 e y a b =
        N.metric.jd (e y) (fderiv ℝ e y a) (fderiv ℝ e y b) := by
    change N.metric.inner (e y) (mfderiv (𝓡 2) (𝓡 2) e y a)
      (mfderiv (𝓡 2) (𝓡 2) e y b) = _
    rw [mfderiv_eq_fderiv]
    rfl
  have h := ah8.n1Z
    ((N.metric.aii
      (contMDiffAt_iff_contDiffAt.mpr heu)).differentiableAt (by simp))
    ((N.metric.afL (e (u t))).differentiableAt (by simp))
    (N.metric.aVi hi) (N.metric.akx _)
    (Eventually.of_forall fun y a b => N.metric.symm _ _ _)
    (Eventually.of_forall fun y a b => N.metric.symm _ _ _)
    heu (LinearMap.surjective_of_injective (f := (fderiv ℝ e (u t)).toLinearMap) hif)
    (Eventually.of_forall d7)
    (hut.differentiableAt (by simp)) (hVt.differentiableAt (by simp)) (1 : ℝ)
  exact (jxZ N hJ ht hbase hpush).trans (by
    simpa only [ah8.aco, fderiv_eq_smul_deriv,
      one_smul] using! h)
theorem oHf
    (N : ajz) {gamma eta V : ℝ → d6}
    {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (kN : Qq ℝ gamma t) (jh : Qq ℝ eta t)
    (hV : Qj ℝ ∞ V J) (hge : gamma =ᶠ[𝓝 t] eta) :
    adf N.connection gamma V t =
      adf N.connection eta V t := by
  rw [jxZ N hJ ht kN hV,
    jxZ N hJ ht jh hV, hge.deriv_eq, hge.self_of_nhds]
theorem uOE
    (N : ajz) (e : d6 → d6)
    (x w : d6) (c : ℝ)
    (afr : ∀ v : d6,
      N.metric.c7 e x x v = inner ℝ x v) :
    N.metric.inner (e x) (fderiv ℝ e x (c • x)) (fderiv ℝ e x w) =
      c * inner ℝ x w := by
  have h : N.metric.c7 e x (c • x) w = c * inner ℝ x w := by
    rw [map_smul, smul_apply, smul_eq_mul, afr]
  change N.metric.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x (c • x))
    (mfderiv (𝓡 2) (𝓡 2) e x w) = _ at h
  simpa only [mfderiv_eq_fderiv] using! h
theorem uOF
    (N : ajz) (e : d6 → d6)
    {x : d6} (hx : 0 < ‖x‖) {kappa : ℝ} (aaS : 0 < kappa)
    (hpi : kappa * ‖x‖ < Real.pi)
    (afr : ∀ v : d6,
      N.metric.c7 e x x v = inner ℝ x v) :
    N.metric.cV (e x)
      (fderiv ℝ e x ((Real.sin (kappa * ‖x‖) / (kappa * ‖x‖)) • x)) =
        Real.sin (kappa * ‖x‖) / kappa := by
  let c := Real.sin (kappa * ‖x‖) / (kappa * ‖x‖)
  have hc : 0 < c := div_pos
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos aaS hx) hpi) (mul_pos aaS hx)
  rw [RiemannianMetric.cV,
    uOE N e x (c • x) c afr]
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  rw [show c * (c * ‖x‖ ^ 2) = (c * ‖x‖) ^ 2 by ring,
    Real.sqrt_sq (mul_pos hc hx).le]
  dsimp only [c]
  field_simp
theorem uLi
    (N : ajz) {e : d6 → d6}
    {U : Set d6} (hU : IsOpen U) (he : Qj ℝ ∞ e U)
    {u V : ℝ → d6} {J : Set ℝ} (hJ : IsOpen J)
    (hu : Qj ℝ ∞ u J) (hV : Qj ℝ ∞ V J)
    (hmap : MapsTo u J U) {radius : ℝ} (aao : radius ≠ 0)
    (fq : ∀ s ∈ J, e (u s) = r9 radius s)
    {t C : ℝ} (ht : t ∈ J)
    (hi : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e (u t)))
    (baf : C * N.metric.c7 e (u t) (deriv u t) (deriv u t) ≤
      N.metric.c7 e (u t)
        (deriv V t + ajp (N.metric.c7 e) (u t)
          (deriv u t) (V t)) (deriv u t)) :
    C * aot N.metric radius t ≤
      N.metric.inner (r9 radius t)
        (adf N.connection (r9 radius)
          (fun s => fderiv ℝ e (u s) (V s)) t)
        (bFq N.metric radius t) := by
  let gamma := r9 radius
  let W : ℝ → d6 := fun s => fderiv ℝ e (u s) (V s)
  let A := deriv V t + ajp (N.metric.c7 e) (u t)
    (deriv u t) (V t)
  have heu := he.contDiffAt (hU.mem_nhds (hmap ht))
  have hut := hu.contDiffAt (hJ.mem_nhds ht)
  have hde : Qj ℝ ∞ (fderiv ℝ e) U := fun x hx =>
    ((he.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hW : Qj ℝ ∞ W J := (hde.comp hu hmap).clm_apply hV
  have hbase : Qq ℝ (e ∘ u) t :=
    (heu.differentiableAt (by simp)).comp t (hut.differentiableAt (by simp))
  have kN : Qq ℝ gamma t :=
    (bqB radius).contDiffAt.differentiableAt (by simp)
  have hge : (e ∘ u) =ᶠ[𝓝 t] gamma := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact fq s hs
  have hv : jV (n := 2) gamma t = fderiv ℝ e (u t) (deriv u t) := by
    rw [a4e, ← hge.deriv_eq]
    exact ((heu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (l := e) (f := u) t (hut.differentiableAt (by simp)).hasDerivAt).deriv
  have hD : adf N.connection gamma W t =
      fderiv ℝ e (u t) A :=
    (oHf N hJ ht kN hbase hW hge.symm).trans
      (uOD N hU he hJ hu hV hmap ht hi)
  have hB (v w : d6) :
      N.metric.c7 e (u t) v w =
        N.metric.inner (gamma t) (fderiv ℝ e (u t) v) (fderiv ℝ e (u t) w) := by
    change N.metric.inner (e (u t)) (mfderiv (𝓡 2) (𝓡 2) e (u t) v)
      (mfderiv (𝓡 2) (𝓡 2) e (u t) w) = _
    rw [mfderiv_eq_fderiv, fq t ht]
    rfl
  have oM := b5B N aao t
  have lgL : aot N.metric radius t ^ 2 =
      N.metric.c7 e (u t) (deriv u t) (deriv u t) := by
    rw [hB, ← hv]
    exact Real.sq_sqrt (Real.sqrt_pos.mp oM).le
  change C * aot N.metric radius t ≤
    N.metric.inner (gamma t) (adf N.connection gamma W t)
      ((aot N.metric radius t)⁻¹ • jV (n := 2) gamma t)
  rw [hD, map_smul, smul_eq_mul, hv, ← hB]
  have h := mul_le_mul_of_nonneg_left baf (inv_pos.mpr oM).le
  rw [← lgL] at h
  convert! h using 1
  field_simp
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
namespace PoincareMT
theorem uCJ
    {a : ℝ} (ha : a ∈ Ico (0 : ℝ) acA) {x : d6}
    (hx : ‖x‖ = 1) (hne : x ≠ r9 1 a) :
    ∃ b : ℝ, a < b ∧ b - a < acA ∧ x = r9 1 b := by
  obtain ⟨b, hb, hpoint⟩ := oDQ hx
  have hba : b ≠ a := fun heq => hne (heq ▸ hpoint)
  by_cases hab : a < b
  · exact ⟨b, hab, by linarith only [ha.1, hb.2], hpoint⟩
  · have fMj : b < a := lt_of_le_of_ne (le_of_not_gt hab) hba
    refine ⟨b + acA, by linarith only [hb.1, ha.2],
      by linarith only [fMj], ?_⟩
    simpa only [cs4 1 b] using hpoint
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ENNReal
namespace PoincareMT
private theorem oFb
    (G : RiemannianMetric 2 d6) {f : ℝ → d6}
    {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      G.edist (f s) (f t) ≤ ENNReal.ofReal (C * |s - t|))
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b) :
    a7Q G (fun t => f (a + (b - a) * t)) 0 1 ≤
      ENNReal.ofReal ((b - a) * C) := by
  have u7 : MapsTo (fun t : ℝ => a + (b - a) * t) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    constructor <;> nlinarith [ha.1, hb.2, ht.1, ht.2]
  apply gvD G
    (mul_nonneg (sub_nonneg.mpr hab) hC)
  intro s hs t ht
  convert hlip _ (u7 hs) _ (u7 ht) using 1
  congr 1
  rw [show a + (b - a) * s - (a + (b - a) * t) = (b - a) * (s - t) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
  ring
theorem uGJ
    (G : RiemannianMetric 2 d6) {K O : Set d6}
    (hK : IsClosed K) {f : ℝ → d6}
    (hc : Qo f (Icc 0 1)) (h0 : f 0 ∈ K) (h1 : f 1 ∈ K)
    (hO : MapsTo f (Icc 0 1) O) {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      G.edist (f s) (f t) ≤ ENNReal.ofReal (C * |s - t|))
    (kH : ∀ p ∈ frontier K ∩ O, ∀ q ∈ frontier K ∩ O,
      ∃ g : ℝ → d6, Qo g (Icc 0 1) ∧
        g 0 = p ∧ g 1 = q ∧ MapsTo g (Icc 0 1) K ∧
        a7Q G g 0 1 ≤ G.edist p q) :
    ∃ g : ℝ → d6, Qo g (Icc 0 1) ∧
      g 0 = f 0 ∧ g 1 = f 1 ∧ MapsTo g (Icc 0 1) K ∧
      a7Q G g 0 1 ≤ ENNReal.ofReal C := by
  rcases uAe hK hc h0 h1 with abP | axW
  · exact ⟨f, hc, rfl, rfl, abP, gvD G hC hlip⟩
  obtain ⟨a, b, ha, hb, hab, hfa, hfb, hleft, hright⟩ := axW
  obtain ⟨g, hgc, hg0, hg1, lbW, ldk⟩ :=
    kH (f a) ⟨hfa, hO ha⟩ (f b) ⟨hfb, hO hb⟩
  let l := fun t : ℝ => f (0 + (a - 0) * t)
  let r := fun t : ℝ => f (b + (1 - b) * t)
  have fff : MapsTo (fun t : ℝ => 0 + (a - 0) * t) (Icc 0 1) (Icc 0 a) := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, ha.1]
  have aLk : MapsTo (fun t : ℝ => b + (1 - b) * t) (Icc 0 1) (Icc b 1) := by
    intro t ht
    constructor <;> nlinarith [ht.1, ht.2, hb.2]
  have hlc : Qo l (Icc 0 1) :=
    (hc.mono (Icc_subset_Icc le_rfl ha.2)).comp (by fun_prop) fff
  have hrc : Qo r (Icc 0 1) :=
    (hc.mono (Icc_subset_Icc hb.1 le_rfl)).comp (by fun_prop) aLk
  have hl1 : l 1 = g 0 := by simp only [l, sub_zero, zero_add, mul_one, hg0]
  obtain ⟨q, hqc, hq0, hq1, bg8, uGK⟩ :=
    ldl G hlc hgc hl1
  have hqr : q 1 = r 0 := by simp only [hq1, hg1, r, mul_zero, add_zero]
  obtain ⟨tau, htc, ht0, ht1, bAn, eNz⟩ :=
    ldl G hqc hrc hqr
  refine ⟨tau, htc, ?_, ?_, ?_, ?_⟩
  · simpa only [hq0, l, mul_zero, add_zero] using ht0
  · simpa only [r, mul_one, add_sub_cancel] using ht1
  · intro t ht
    rcases bAn t ht with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩
    · rw [← heq]
      rcases bg8 s hs with ⟨u, hu, heq'⟩ | ⟨u, hu, heq'⟩
      · rw [← heq']
        exact hleft (fff hu)
      · rw [← heq']
        exact lbW hu
    · rw [← heq]
      exact hright (aLk hs)
  · have uGL := oFb G hC hlip (by simp : (0 : ℝ) ∈ Icc 0 1) ha ha.1
    have uGM := oFb G hC hlip hb (by simp : (1 : ℝ) ∈ Icc 0 1) hb.2
    have uGN : a7Q G g 0 1 ≤ ENNReal.ofReal ((b - a) * C) := by
      have h := ldk.trans (hlip a ha b hb)
      simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, mul_comm] using h
    rw [eNz, uGK]
    apply (add_le_add (add_le_add uGL uGN) uGM).trans_eq
    rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ha.1) hC)
      (mul_nonneg (sub_nonneg.mpr hab) hC),
      ← ENNReal.ofReal_add
        (add_nonneg (mul_nonneg (sub_nonneg.mpr ha.1) hC)
          (mul_nonneg (sub_nonneg.mpr hab) hC))
        (mul_nonneg (sub_nonneg.mpr hb.2) hC)]
    congr 1
    ring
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
theorem oE7
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qu K) {γ : ℝ → d6} {L : ℝ}
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (γ s) (γ t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      ∀ τ : ℝ → d6, Qo τ (Icc 0 1) →
        τ 0 = γ a → τ 1 = γ b → MapsTo τ (Icc 0 1) K →
        ENNReal.ofReal (b - a) ≤ a7Q G τ 0 1)
    {u : ℝ} (hu : u ∈ Ioo 0 L) (hinterior : γ u ∈ interior K) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ Icc (u - epsilon) (u + epsilon) ⊆ Icc 0 L ∧
      ∀ s ∈ Icc (u - epsilon) (u + epsilon),
        ∀ t ∈ Icc (u - epsilon) (u + epsilon),
          G.edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  let : Bundle.RiemannianBundle (Qk (𝓡 2) : d6 → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let : Jb (Qa ℝ (Fin 2))
      (Qk (𝓡 2) : d6 → Type _) :=
    ⟨⟨G.inner, G.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  obtain ⟨c, hc, hcK⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 2)
    (mem_interior_iff_mem_nhds.mp hinterior)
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
      G.edist (γ u) (γ s) ≤ ENNReal.ofReal epsilon := by
    apply (hlip u ⟨hu.1.le, hu.2.le⟩ s (hJ hs)).trans
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hball (s : ℝ) (hs : s ∈ Icc (u - epsilon) (u + epsilon)) :
      G.ball (γ s) (R / 2) ⊆ K := by
    intro z hz
    apply hcK
    have hdist : G.edist (γ u) z < ENNReal.ofReal R := calc
      G.edist (γ u) z ≤ G.edist (γ u) (γ s) + G.edist (γ s) z :=
        Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal epsilon + G.edist (γ s) z := add_le_add (iJ s hs) le_rfl
      _ < ENNReal.ofReal epsilon + ENNReal.ofReal (R / 2) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hz
      _ = ENNReal.ofReal (epsilon + R / 2) :=
        (ENNReal.ofReal_add hepsilon.le (half_pos hR).le).symm
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by linarith)
    change G.edist (γ u) z < (c : ℝ≥0∞)
    simpa only [R, ENNReal.ofReal_coe_nnreal] using hdist
  refine ⟨epsilon, hepsilon, hJ, ?_⟩
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · have hcomm : G.edist (γ s) (γ t) = G.edist (γ t) (γ s) :=
      Manifold.riemannianEDist_comm
    rw [hcomm, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  apply le_antisymm (hlip s (hJ hs) t (hJ ht))
  have hcompact : Qu (closure (G.ball (γ s) (R / 2))) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal (hball s hs) hK.isClosed)
  have bxE : γ t ∈ G.ball (γ s) (R / 2) := by
    apply (hlip s (hJ hs) t (hJ ht)).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (half_pos hR)).mpr
    rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    linarith [hs.1, ht.2]
  obtain ⟨η, hη0, hη1, h9J, eKo⟩ :=
    G.hF3 (γ s) (γ t)
      (half_pos hR) hcompact bxE
  have hηc := G.hG6 (G.edist_ne_top (γ s) (γ t)) eKo
  have uGx : a7Q G η 0 1 ≤ G.edist (γ s) (γ t) := by
    have h := gvD G
      (C := (G.edist (γ s) (γ t)).toReal) ENNReal.toReal_nonneg (by
        intro a ha b hb
        rw [eKo a ha b hb, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (G.edist_ne_top (γ s) (γ t)), mul_comm])
    simpa only [ENNReal.ofReal_toReal (G.edist_ne_top (γ s) (γ t))] using h
  have h := (hmin s (hJ hs) t (hJ ht) hst η hηc hη0 hη1
    (fun a ha => hball s hs (h9J ha))).trans uGx
  simpa only [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using h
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
theorem oFt
    (G : RiemannianMetric 2 d6) {K : Set d6}
    {gamma : ℝ → d6} {L : ℝ}
    (hc : ContinuousOn gamma (Icc 0 L)) (abP : MapsTo gamma (Icc 0 L) K)
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
      ∀ tau : ℝ → d6, ContinuousOn tau (Icc 0 1) →
        tau 0 = gamma a → tau 1 = gamma b → MapsTo tau (Icc 0 1) K →
        ENNReal.ofReal (b - a) ≤ a7Q G tau 0 1)
    (H : OpenPartialHomeomorph d6 d6)
    (h0 : (0 : d6) ∈ H.source)
    (hH : ContMDiffOn (𝓡 2) (𝓡 2) ∞ H H.source)
    (hHi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ H.symm H.target)
    {C : Set d6} (hC : Convex ℝ C)
    (wD : ∀ᶠ z in 𝓝 (0 : d6), H z ∈ K ↔ z ∈ C)
    (A : d6 ≃L[ℝ] d6)
    (hA : ∀ v, ‖A v‖ = G.cV (H 0) (mfderiv (𝓡 2) (𝓡 2) H 0 v))
    {u : ℝ} (hu : u ∈ Ioo 0 L) (hpoint : gamma u = H 0)
    {theta : ℝ} (lX : 1 < theta) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ r : ℝ, 0 < r → r < epsilon →
      let x := H.symm (gamma (u - r))
      let y := H.symm (gamma (u + r))
      x ∈ C ∧ y ∈ C ∧ ‖A x‖ ≤ theta * r ∧ ‖A y‖ ≤ theta * r ∧
        2 * r ≤ theta * ‖A (y - x)‖ := by
  have fLx : 0 < theta := zero_lt_one.trans lX
  let T : ℝ≥0 := ⟨theta, fLx.le⟩
  obtain ⟨U, hU, h0U, hUH, hdist⟩ := G.fb5
    H hH hHi h0 A (show 1 < T from lX)
    (G.eKt (hH.contMDiffAt (H.open_source.mem_nhds h0))
      A hA (show 1 < T from lX))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds h0U) wD)
  have hgc : ContinuousAt gamma u := hc.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have htarget : gamma u ∈ H.target := by rw [hpoint]; exact H.map_source h0
  let q := fun s : ℝ => H.symm (gamma s)
  have hqc : ContinuousAt q u := (H.continuousAt_symm htarget).comp hgc
  have hq0 : q u = 0 := by dsimp only [q]; rw [hpoint, H.left_inv h0]
  have iJ : {s : ℝ | q s ∈ ball 0 R ∧ gamma s ∈ H.target} ∈ 𝓝 u := by
    apply inter_mem
    · change q ⁻¹' (ball (0 : d6) R) ∈ 𝓝 u
      apply hqc.preimage_mem_nhds
      rw [hq0]
      exact ball_mem_nhds _ hR
    · exact hgc.preimage_mem_nhds (H.open_target.mem_nhds htarget)
  obtain ⟨eta, jh, uHQ⟩ := Metric.mem_nhds_iff.mp iJ
  let epsilon := min eta (min u (L - u))
  refine ⟨epsilon, lt_min jh (lt_min hu.1 (sub_pos.mpr hu.2)), ?_⟩
  intro r hr azm
  have hre : r < eta := azm.trans_le (min_le_left _ _)
  have hru : r < u := azm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrL : r < L - u := azm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have lZ (s : ℝ) (hs : |s - u| ≤ r) : q s ∈ ball 0 R ∧ gamma s ∈ H.target :=
    uHQ (by rw [mem_ball, Real.dist_eq]; exact hs.trans_lt hre)
  have aec : u - r ∈ Icc 0 L := ⟨by linarith, by linarith [hu.2]⟩
  have aeB : u + r ∈ Icc 0 L := ⟨by linarith [hu.1], by linarith⟩
  have ld8 : |u - r - u| ≤ r := by rw [sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_pos hr]
  have ld9 : |u + r - u| ≤ r := by rw [add_sub_cancel_left, abs_of_pos hr]
  let x := q (u - r)
  let y := q (u + r)
  have hx : x ∈ ball 0 R := (lZ _ ld8).1
  have hy : y ∈ ball 0 R := (lZ _ ld9).1
  have hHx : H x = gamma (u - r) := H.right_inv (lZ _ ld8).2
  have hHy : H y = gamma (u + r) := H.right_inv (lZ _ ld9).2
  have hxC : x ∈ C := (hball hx).2.mp (by rw [hHx]; exact abP aec)
  have hyC : y ∈ C := (hball hy).2.mp (by rw [hHy]; exact abP aeB)
  have hnorm (s : ℝ) (hs : s ∈ Icc 0 L) (habs : |s - u| ≤ r) :
      ‖A (q s)‖ ≤ theta * r := by
    have hn := (hdist (q s) (hball (lZ s habs).1).1 0 h0U).2
    rw [map_zero, edist_dist, dist_zero_right, H.right_inv (lZ s habs).2,
      ← hpoint] at hn
    have hh := hn.trans (mul_le_mul_right ((hlip s hs u ⟨hu.1.le, hu.2.le⟩).trans
      (ENNReal.ofReal_le_ofReal habs)) (T : ℝ≥0∞))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul T.coe_nonneg] at hh
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg fLx.le hr.le)).mp hh
  let line : ℝ → d6 := AffineMap.lineMap x y
  have w8 (s : ℝ) (hs : s ∈ Icc 0 1) : line s ∈ ball 0 R :=
    (convex_ball (0 : d6) R).lineMap_mem hx hy hs
  have uHR (s : ℝ) (hs : s ∈ Icc 0 1) : line s ∈ C :=
    hC.lineMap_mem hxC hyC hs
  have hsource : MapsTo line (Icc 0 1) H.source := fun s hs => hUH (hball (w8 s hs)).1
  have jxp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ line :=
    contMDiff_iff_contDiff.mpr (by dsimp only [line]; fun_prop)
  have hsmooth := hH.comp jxp.contMDiffOn hsource
  have uj : a7Q G (H ∘ line) 0 1 ≤
      ENNReal.ofReal (theta * ‖A (y - x)‖) := by
    apply gvD G (mul_nonneg fLx.le (norm_nonneg _))
    intro s hs t ht
    have hh := (hdist (line s) (hball (w8 s hs)).1 (line t) (hball (w8 t ht)).1).1
    rw [edist_dist, dist_eq_norm, ← map_sub,
      show line s - line t = (s - t) • (y - x) by
        dsimp only [line]
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        module,
      map_smul, norm_smul, Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul T.coe_nonneg] at hh
    have halg : theta * ‖A (y - x)‖ * |s - t| =
        (T : ℝ) * (|s - t| * ‖A (y - x)‖) := by
      change theta * ‖A (y - x)‖ * |s - t| = theta * (|s - t| * ‖A (y - x)‖)
      ring
    rw [halg]
    exact hh
  refine ⟨hxC, hyC, hnorm _ aec ld8, hnorm _ aeB ld9, ?_⟩
  have ai4 := hmin (u - r) aec (u + r) aeB (by linarith)
    (H ∘ line) hsmooth.continuousOn (by simpa [line] using hHx)
    (by simpa [line] using hHy) (fun s hs => (hball (w8 s hs)).2.mpr (uHR s hs))
  rw [show (u + r) - (u - r) = 2 * r by ring] at ai4
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg fLx.le (norm_nonneg _))).mp
    (ai4.trans uj)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT
theorem ldb
    {gamma : ℝ → d6} (hg : Qd gamma) {T : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : Jd ℝ ℝ) (h : ℝ → ℝ)
    {a b l r : ℝ} (hab : a ≤ b) (ha : 0 < a) (hb : b < T)
    (hla : l < a) (hbr : b < r) (hsource : G.source = Ioo l r)
    (hmono : StrictMonoOn G G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, h (G t))) :
    ∃ W : Set d6, IsOpen W ∧ gamma '' Icc a b ⊆ W ∧
      ∀ z ∈ W, (L z).1 ∈ G.target ∧
        (z ∈ gamma '' Icc 0 T ↔ (L z).2 = h (L z).1) := by
  let c := (max l 0 + a) / 2
  let d := (b + min r T) / 2
  have hc : max l 0 < c ∧ c < a := by
    have hlt := max_lt hla ha
    dsimp only [c]
    constructor <;> linarith
  have hd : b < d ∧ d < min r T := by
    have hlt := lt_min hbr hb
    dsimp only [d]
    constructor <;> linarith
  have hcd : c < d := hc.2.trans_le hab |>.trans hd.1
  have hc0 : 0 < c := (le_max_right l 0).trans_lt hc.1
  have hdT : d < T := hd.2.trans_le (min_le_right r T)
  have hJ : Icc c d ⊆ G.source := by
    rw [hsource]
    exact fun _ ht => ⟨(le_max_left l 0).trans_lt (hc.1.trans_le ht.1),
      ht.2.trans_lt (hd.2.trans_le (min_le_left r T))⟩
  have hI : Icc a b ⊆ Ioo c d :=
    fun _ ht => ⟨hc.2.trans_le ht.1, ht.2.trans_lt hd.1⟩
  let tail : Set d6 := gamma '' (Icc 0 c ∪ Icc d T)
  have htail : IsClosed tail :=
    ((isCompact_Icc.union isCompact_Icc).image hg).isClosed
  let W : Set d6 := {z | (L z).1 ∈ Ioo (G c) (G d)} \ tail
  have hW : IsOpen W := (isOpen_Ioo.preimage L.continuous.fst).sdiff htail
  have kO (x : ℝ) (hx : x ∈ Icc a b) : gamma x ∉ tail := by
    rintro ⟨y, hy, hyx⟩
    have hxI : x ∈ Ico 0 T := ⟨ha.le.trans hx.1, hx.2.trans_lt hb⟩
    have hyI : y ∈ Icc 0 T := by
      rcases hy with hy | hy
      · exact ⟨hy.1, hy.2.trans (hcd.le.trans hdT.le)⟩
      · exact ⟨(hc0.le.trans hcd.le).trans hy.1, hy.2⟩
    have hylt : y < T := by
      by_contra hn
      have hyT : y = T := le_antisymm hyI.2 (le_of_not_gt hn)
      have h0x : gamma 0 = gamma x := j6.trans (hyT ▸ hyx)
      have hx0 := hinj ⟨le_rfl, ha.trans_le hab |>.trans hb⟩ hxI h0x
      linarith [ha.trans_le hx.1]
    have hyx' := hinj ⟨hyI.1, hylt⟩ hxI hyx
    subst y
    rcases hy with hy | hy
    · exact not_le_of_gt (hI hx).1 hy.2
    · exact not_le_of_gt (hI hx).2 hy.1
  have himage : G '' Icc c d = Icc (G c) (G d) :=
    (G.continuousOn.mono hJ).image_Icc_of_monotoneOn hcd.le (hmono.monotoneOn.mono hJ)
  refine ⟨W, hW, ?_, ?_⟩
  · rintro z ⟨t, ht, rfl⟩
    have htG := hJ (Ioo_subset_Icc_self (hI ht))
    refine ⟨?_, kO t ht⟩
    change (L (gamma t)).1 ∈ Ioo (G c) (G d)
    rw [r7 t htG]
    exact ⟨hmono (hJ (left_mem_Icc.mpr hcd.le)) htG (hI ht).1,
      hmono htG (hJ (right_mem_Icc.mpr hcd.le)) (hI ht).2⟩
  · intro z hz
    have aIa : (L z).1 ∈ G '' Icc c d := by
      rw [himage]
      exact Ioo_subset_Icc_self hz.1
    have dA0 : (L z).1 ∈ G.target := by
      obtain ⟨t, ht, heq⟩ := aIa
      rw [← heq]
      exact G.map_source (hJ ht)
    refine ⟨dA0, ?_⟩
    constructor
    · rintro ⟨t, ht, rfl⟩
      have dNq : t ∈ Ioo c d := by
        constructor
        · by_contra hn
          exact hz.2 ⟨t, Or.inl ⟨ht.1, le_of_not_gt hn⟩, rfl⟩
        · by_contra hn
          exact hz.2 ⟨t, Or.inr ⟨le_of_not_gt hn, ht.2⟩, rfl⟩
      rw [r7 t (hJ (Ioo_subset_Icc_self dNq))]
    · intro ia7
      obtain ⟨t, ht, heq⟩ := aIa
      refine ⟨t, ⟨hc0.le.trans ht.1, ht.2.trans hdT.le⟩, ?_⟩
      apply L.injective
      rw [r7 t (hJ ht), heq]
      exact Prod.ext rfl ia7.symm
theorem uFa
    {gamma : ℝ → d6} (hg : Qg ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (hp : p ∈ Ioo (0 : ℝ) T) (l7 : deriv gamma p ≠ 0) :
    ∃ (L : d6 ≃L[ℝ] (ℝ × ℝ)) (h : ℝ → ℝ)
      (X : Set ℝ) (W : Set d6),
      IsOpen X ∧ Qj ℝ ∞ h X ∧ IsOpen W ∧ gamma p ∈ W ∧
      ∀ z ∈ W, (L z).1 ∈ X ∧ (z ∈ gamma '' Icc 0 T ↔ (L z).2 = h (L z).1) := by
  let v := deriv gamma p
  have hderiv : Qd (deriv gamma) := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have hpos : {t | 0 < inner ℝ v (deriv gamma t)} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_const.inner hderiv)).mem_nhds
      (real_inner_self_pos.mpr l7)
  obtain ⟨l, r, ⟨hlp, hpr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hp) hpos)
  let a := (l + p) / 2
  let b := (p + r) / 2
  have hap : a < p := by dsimp only [a]; linarith
  have hpb : p < b := by dsimp only [b]; linarith
  have hla : l < a := by dsimp only [a]; linarith
  have hbr : b < r := by dsimp only [b]; linarith
  have hab : a < b := hap.trans hpb
  have hI : Icc a b ⊆ Ioo l r :=
    fun _ ht => ⟨hla.trans_le ht.1, ht.2.trans_lt hbr⟩
  obtain ⟨l', r', G, L, h, hl'a, glj, hsource, hG, _, hmono,
    _, _, _, hh, r7, _, _, _⟩ :=
    Poincare.Topology.Plane.Curves.feU hg hab.le
      (fun t ht => (hsub (hI ht)).2)
  have feV : StrictMonoOn G G.source := by
    intro x hx y hy hxy
    simpa only [hG] using hmono hx hy hxy
  obtain ⟨W, hW, afn, dmR⟩ := ldb hg.continuous
    j6 hinj L G h hab.le (hsub (hI (left_mem_Icc.mpr hab.le))).1.1
      (hsub (hI (right_mem_Icc.mpr hab.le))).1.2 hl'a glj hsource feV r7
  exact ⟨L, h, G.target, W, G.open_target, hh, hW,
    afn ⟨p, ⟨hap.le, hpb.le⟩, rfl⟩, dmR⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology Manifold ContDiff Bundle Matrix intervalIntegral
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oIM
    (N : ajz) {radius a b r : ℝ} (aao : radius ≠ 0)
    (hab : a < b) (hr : 0 < r)
    (uj : r < aki N.metric radius a b) :
    ∃ c ∈ Ioo a b, aki N.metric radius a c = r := by
  let f := aot N.metric radius
  let F : ℝ → ℝ := fun t => ∫ x in a..t, f x
  have hf : Qd f := (bWE N aao).continuous
  have bxg (t : ℝ) : Qh F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have bzN : Qd F := continuous_iff_continuousAt.mpr
    (fun t => (bxg t).continuousAt)
  have dAP : StrictMono F := strictMono_of_deriv_pos fun t => by
    rw [(bxg t).deriv]
    exact b5B N aao t
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hFb : F b = aki N.metric radius a b := rfl
  obtain ⟨c, _, hc⟩ : ∃ c ∈ Icc a b, F c = r := by
    apply intermediate_value_Icc hab.le bzN.continuousOn
    constructor
    · simpa only [hFa] using hr.le
    · simpa only [hFb] using uj.le
  refine ⟨c, ⟨?_, ?_⟩, hc⟩
  · apply dAP.lt_iff_lt.mp
    simpa only [hFa, hc] using hr
  · apply dAP.lt_iff_lt.mp
    simpa only [hFb, hc] using uj
theorem gvh
    (N : ajz)
    {e : d6 → d6} {x : d6}
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ v : d6,
      c ^ 2 * (aot N.metric 1 (x 0) ^ 2 * (v 0) ^ 2 +
        (v 1) ^ 2) ≤
      N.metric.inner (e x) (fderiv ℝ e x v) (fderiv ℝ e x v)) :
    Function.Injective (fderiv ℝ e x) := by
  refine (injective_iff_map_eq_zero (fderiv ℝ e x)).mpr ?_
  intro v hv
  have h := hbound v
  rw [hv, map_zero] at h
  have hsum : aot N.metric 1 (x 0) ^ 2 * (v 0) ^ 2 +
      (v 1) ^ 2 ≤ 0 :=
    (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp
      (by simpa only [mul_zero] using h)
  have hv1 : v 1 = 0 := by
    nlinarith [mul_nonneg (sq_nonneg (aot N.metric 1 (x 0)))
      (sq_nonneg (v 0))]
  have oM : 0 < aot N.metric 1 (x 0) :=
    b5B N one_ne_zero (x 0)
  have hv0 : v 0 = 0 := by
    have hprod : aot N.metric 1 (x 0) ^ 2 * (v 0) ^ 2 ≤ 0 := by
      nlinarith
    have hsq : (v 0) ^ 2 ≤ 0 :=
      (mul_le_mul_iff_right₀ (sq_pos_of_pos oM)).mp
        (by simpa only [mul_zero] using hprod)
    nlinarith [sq_nonneg (v 0)]
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
theorem lb3
    {e : d6 → d6} {a t : ℝ}
    (he : Qq ℝ e !₂[a, t]) :
    deriv (fun s => e !₂[a, s]) t =
      fderiv ℝ e !₂[a, t] !₂[0, 1] := by
  let q : ℝ → d6 := fun s => !₂[a, 0] + s • !₂[0, 1]
  have hq : q = fun s => !₂[a, s] := by
    funext s
    ext i
    fin_cases i <;> simp [q]
  have w8 : Qh q (!₂[0, 1] : d6) t := by
    simpa only [q, id_eq, one_smul] using!
      ((hasDerivAt_id t).smul_const (!₂[0, 1] : d6)).const_add !₂[a, 0]
  rw [hq] at w8
  exact (he.hasFDerivAt.comp_hasDerivAt t w8).deriv
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PoincareMT
theorem uF6
    {C U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hcover : U ∪ V = Cᶜ)
    (cW : frontier U = C) (hcompact : Qu (closure U))
    (htrace : C ⊆ ap4) :
    closure U ⊆ ap4 ∨ ball (0 : d6) 1 ⊆ U := by
  have hball : ball (0 : d6) 1 ⊆ U ∪ V := by
    rw [hcover]
    intro x hx hC
    have hxnorm : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    exact not_lt_of_ge (htrace hC).1 hxnorm
  rcases (convex_ball (0 : d6) (1 : ℝ)).isPreconnected.subset_or_subset
      hU hV hdisj hball with hleft | hright
  · exact Or.inr hleft
  · apply Or.inl
    apply oES hcompact ?_ (cW ▸ htrace)
    have hzV : (0 : d6) ∈ V := hright (mem_ball_self zero_lt_one)
    intro hzU
    obtain ⟨x, hxV, hxU⟩ := mem_closure_iff.mp hzU V hV hzV
    exact disjoint_left.mp hdisj hxU hxV
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT
theorem oDp
    (N : ajz) {delta r : ℝ} (hdelta : 0 < delta) (hr : 0 < r)
    (fO : r < aki N.metric 1 0 acA)
    (aqn : N.bdL delta r) :
    aMs N.metric N.connection 1 0 acA <
      (2 * delta / r) * aki N.metric 1 0 acA := by
  let L := aki N.metric 1 0 acA
  have hL : 0 < L := hr.trans fO
  have hratio : 1 < L / r := (one_lt_div hr).mpr fO
  let n := Nat.ceil (L / r)
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hL hr)
  have h9X : (0 : ℝ) < n := by exact_mod_cast hn
  have uLC : (n : ℝ) < 2 * (L / r) := by
    have cOq := Nat.ceil_lt_add_one (div_pos hL hr).le
    change (n : ℝ) < L / r + 1 at cOq
    linarith
  have hLn : L / n ≤ r := by
    apply (div_le_iff₀ h9X).mpr
    have cOq := Nat.le_ceil (L / r)
    change L / r ≤ (n : ℝ) at cOq
    have hmul := (div_le_iff₀ hr).mp cOq
    linarith
  obtain ⟨p, hp0, hpn, hp, hcell⟩ :=
    uH7 N (by norm_num : (1 : ℝ) ≠ 0) hn
  have uLD (k : ℕ) (hk : k < n) :
      aMs N.metric N.connection 1 (p k) (p (k + 1)) <
        delta := by
    apply aqn (p k) (p (k + 1)) (hcell k hk).1.le
    · have ha := (hp k hk.le).1
      have hb := (hp (k + 1) (Nat.add_one_le_iff.mpr hk)).2
      linarith
    · rw [(hcell k hk).2]
      exact hLn
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
    (fun k hk => uLD k (Finset.mem_range.mp hk))
  have jxT := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := p) (n := n)
    (fun k _ => (dQa N
      (by norm_num : (1 : ℝ) ≠ 0)).intervalIntegrable (p k) (p (k + 1)))
  change (∑ k ∈ Finset.range n,
    aMs N.metric N.connection 1 (p k) (p (k + 1))) =
    aMs N.metric N.connection 1 (p 0) (p n) at jxT
  rw [jxT, hp0, hpn] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hcount := mul_lt_mul_of_pos_right uLC hdelta
  apply hsum.trans
  convert hcount using 1
  ring
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
def ay3 : Set aW :=
  (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.pi Set.univ
    (fun i : Fin 2 => Set.Ioo ((0 : Fin 2 → ℝ) i)
      (![c9, 1] i)))
theorem a8W : IsOpen ay3 := by
  apply (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage
  exact PiLp.continuous_ofLp 2 _
theorem cfM :
    pJ =ᵐ[volume] ay3 := by
  exact jum
theorem eMJ
    (g : RiemannianMetric n M) {c0 c1 : ℝ → M}
    (f : aW → M)
    (afe : Qo f pJ)
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    (jG : ∀ x : ℝ, f (g8 x 0) = c0 x)
    (j4 : ∀ x : ℝ, f (g8 x 1) = c1 x)
    {L : ℝ} (hL : 0 ≤ L)
    (zO : ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        ENNReal.ofReal L * ENNReal.ofReal ‖(x : aW) - y‖)
    (hfinite : volume ay3 ≠ (⊤ : ENNReal))
    {zeta : ℝ}
    (aeW : (∫ z in pJ, abV g f z) < zeta) :
    ∃ A : agw g c0 c1, A.map = f ∧ A.area < zeta := by
  let S := ay3
  have hS : IsOpen S := a8W
  have hSsub : S ⊆ pJ := by
    intro x hx
    simp only [S, ay3, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      Set.mem_Ioo] at hx
    change 0 ≤ x 0 ∧ x 0 ≤ c9 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1
    have h0 := hx 0 trivial
    have h1 := hx 1 trivial
    simpa using ⟨h0.1.le, h0.2.le, h1.1.le, h1.2.le⟩
  have jwO : ∀ x ∈ S, ∀ y ∈ S,
      g.edist (f x) (f y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖ := by
    intro x hx y hy
    exact zO ⟨x, hSsub hx⟩ ⟨y, hSsub hy⟩
  have uCh := nR0 g hS hL jwO
  have car : ∀ᵐ z ∂volume,
      z ∈ pJ → Ql (𝓡 2) (𝓡 n) f z := by
    filter_upwards [uCh, cfM] with z hz hzi
    intro aVF
    exact hz (hzi.mp aVF)
  have lbS := g8m g hS hfinite hL jwO
  have hInt : IntegrableOn (abV g f) pJ volume := by
    exact (integrableOn_congr_set_ae cfM).mpr lbS.1
  let A : agw g c0 c1 := {
    map := f
    d54 := afe
    periodic := aDY
    bFl := jG
    bLx := j4
    axD := L
    aLK := hL
    dme := zO
    beY := car
    a2y := hInt }
  refine ⟨A, rfl, ?_⟩
  exact aeW
omit [T2Space M] in
theorem uCi
    {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
    (A : agw g c0 c1) {k : ℕ} (hk : 0 < k)
    (cut : Fin (k + 1) → ℝ) (j8 : StrictMono cut)
    (h8Q : cut 0 = 0)
    (h8R : cut (Fin.last k) = c9)
    (fKV : ∀ j : Fin k, Qf (𝓡 2) (𝓡 n) 1 A.map
      {p | cut j.castSucc <= p 0 ∧ p 0 <= cut j.succ ∧
        0 <= p 1 ∧ p 1 <= 1}) :
    eqT A := by
  exact ⟨k, hk, cut, j8, h8Q, h8R, fKV⟩
omit [T2Space M] in
theorem uCj
    {g : RiemannianMetric n M} {D : aO g}
    {c0 c1 : ℝ → M} (A : agw g c0 c1)
    (side : ∀ x : ℝ,
      cfk g D 1 (c0 x) (c1 x))
    (hmap : ∀ x s : ℝ,
      A.map (g8 x s) = (side x).map s) :
    eqU D A := by
  intro x
  exact ⟨side x, fun s _ => hmap x s⟩
theorem uCk
    (g : RiemannianMetric n M) (D : aO g)
    {c0 c1 : ℝ → M} (f : aW → M)
    (afe : Qo f pJ)
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    (jG : ∀ x : ℝ, f (g8 x 0) = c0 x)
    (j4 : ∀ x : ℝ, f (g8 x 1) = c1 x)
    {L : ℝ} (hL : 0 ≤ L)
    (zO : ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        ENNReal.ofReal L * ENNReal.ofReal ‖(x : aW) - y‖)
    (hfinite : volume ay3 ≠ (⊤ : ENNReal))
    {zeta : ℝ}
    (aeW : (∫ z in pJ, abV g f z) < zeta)
    {k : ℕ} (hk : 0 < k) (cut : Fin (k + 1) → ℝ)
    (j8 : StrictMono cut) (h8Q : cut 0 = 0)
    (h8R : cut (Fin.last k) = c9)
    (fKV : ∀ j : Fin k, Qf (𝓡 2) (𝓡 n) 1 f
      {p | cut j.castSucc <= p 0 ∧ p 0 <= cut j.succ ∧
        0 <= p 1 ∧ p 1 <= 1})
    (side : ∀ x : ℝ,
      cfk g D 1 (c0 x) (c1 x))
    (hmap : ∀ x s : ℝ,
      f (g8 x s) = (side x).map s) :
    ∃ A : agw g c0 c1,
      eqT A ∧ eqU D A ∧
        0 ≤ A.area ∧ A.area < zeta := by
  obtain ⟨A, bcg, uCl⟩ := eMJ g f afe aDY
    jG j4 hL zO hfinite aeW
  have hnonneg : 0 ≤ A.area := by
    unfold agw.area cfH
    exact integral_nonneg (fun _ => ckn g A.map _)
  refine ⟨A, uCi A hk cut j8 h8Q
    h8R (by simpa [bcg] using fKV),
    uCj A side (by simpa [bcg] using hmap), hnonneg,
    uCl⟩
omit [T2Space M] [Qi (𝓡 n) ∞ M] in
theorem oC6
    {U : Set (M × M)} {H : ℝ × (M × M) → M}
    (hH : Qf
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ U))
    {p q : M} (hpq : (p, q) ∈ U) :
    Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞
      (fun t : ℝ => H (t, p, q)) (Ioo (-1 : ℝ) 2) := by
  let i : ℝ → ℝ × (M × M) := fun t => (t, (p, q))
  have hp : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞
      (fun _ : ℝ => p) (Ioo (-1 : ℝ) 2) := contMDiffOn_const
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞
      (fun _ : ℝ => q) (Ioo (-1 : ℝ) 2) := contMDiffOn_const
  have hi : Qf 𝓘(ℝ, ℝ)
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) ∞ i
      (Ioo (-1 : ℝ) 2) := by
    exact contMDiffOn_id.prodMk (hp.prodMk hq)
  have himage : Ioo (-1 : ℝ) 2 ⊆ i ⁻¹' (Ioo (-1 : ℝ) 2 ×ˢ U) := by
    intro t ht
    exact ⟨ht, hpq⟩
  have hc := hH.comp hi himage
  simpa only [i, Function.comp_def] using hc
omit [T2Space M] [Qi (𝓡 n) ∞ M] in
theorem uCm
    {U : Set (M × M)} {V : Set ℝ} {H : ℝ × (M × M) → M}
    {gamma side upper : ℝ → M} {left : ℝ} {S : Set aW}
    (hH : Qf
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ U))
    (kN : Qf 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma Set.univ)
    (kH : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ side V)
    (htime : ∀ p ∈ S, p 1 ∈ Ioo (-1 : ℝ) 2)
    (hleft : ∀ p ∈ S, p 0 - left ∈ V)
    (hpair : ∀ p ∈ S, (gamma (p 0), side (p 0 - left)) ∈ U)
    (j4 : ∀ p ∈ S, upper (p 0) = side (p 0 - left)) :
    Qf (𝓡 2) (𝓡 n) 1
      (fun p : aW => H (p 1, gamma (p 0), upper (p 0))) S := by
  let p0 : aW → ℝ := fun p => p 0
  let p1 : aW → ℝ := fun p => p 1
  have hp0 : Qf (𝓡 2) 𝓘(ℝ, ℝ) 1 p0 Set.univ := by
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff
      (n := ∞) |>.of_le (m := 1) (by norm_num) |>.contMDiff.contMDiffOn
  have hp1 : Qf (𝓡 2) 𝓘(ℝ, ℝ) 1 p1 Set.univ := by
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff
      (n := ∞) |>.of_le (m := 1) (by norm_num) |>.contMDiff.contMDiffOn
  have h8M : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ p0 Set.univ := by
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff
      (n := ∞) |>.contMDiff.contMDiffOn
  have uCn := hp0.mono (subset_univ S)
  have hp1S := hp1.mono (subset_univ S)
  have lbT : Qf (𝓡 2) (𝓡 n) 1
      (fun p => gamma (p 0)) S := by
    have hc := kN.comp uCn (fun _ _ => mem_univ _)
    simpa only [p0, Function.comp_def] using hc
  let phi : aW → ℝ := fun p => p 0 - left
  have jw : Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ phi Set.univ := by
    have hc := h8M.add (contMDiffOn_const :
      Qf (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : aW => -left) Set.univ)
    change ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun p => p0 p + -left) Set.univ at hc
    simpa only [phi, sub_eq_add_neg] using hc
  have eNq := jw.mono (subset_univ S)
  have lbU : Qf (𝓡 2) (𝓡 n) 1
      (fun p => side (p 0 - left)) S := by
    have hc := kH.comp eNq (fun p hp => hleft p hp)
    have hc1 := hc.of_le (m := 1) (by norm_num)
    simpa only [phi, p0, Function.comp_def] using hc1
  have uCo : Qf (𝓡 2) ((𝓡 n).prod (𝓡 n)) 1
      (fun p => (gamma (p 0), side (p 0 - left))) S :=
    lbT.prodMk lbU
  have anc : Qf (𝓡 2)
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) 1
      (fun p => (p 1, (gamma (p 0), side (p 0 - left)))) S :=
    hp1S.prodMk uCo
  have himage : S ⊆ (fun p : aW =>
      (p 1, (gamma (p 0), side (p 0 - left)))) ⁻¹'
      (Ioo (-1 : ℝ) 2 ×ˢ U) := by
    intro p hp
    exact ⟨htime p hp, hpair p hp⟩
  have hH1 := hH.of_le (m := 1) (by norm_num)
  have hc := hH1.comp anc himage
  have hcomp : Qf (𝓡 2) (𝓡 n) 1
      (fun p : aW => H (p 1, gamma (p 0), side (p 0 - left))) S := by
    simpa only [Function.comp_def] using hc
  exact hcomp.congr (fun p hp =>
    congrArg (fun q => H (p 1, gamma (p 0), q)) (j4 p hp))
noncomputable def dAA (N : ℕ) : Fin (N + 1) → ℝ :=
  fun j => (j.val : ℝ) * agY N
theorem uBK {N : ℕ} (hN : 0 < N) :
    StrictMono (dAA N) := by
  intro i j hij
  have hval : i.val < j.val := hij
  have hreal : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hval
  dsimp [dAA]
  exact mul_lt_mul_of_pos_right hreal (bve hN)
theorem uBL {N : ℕ} : dAA N 0 = 0 := by
  simp [dAA]
theorem uBM {N : ℕ} (hN : 0 < N) :
    dAA N (Fin.last N) = c9 := by
  simp only [dAA, Fin.val_last]
  exact bLm hN
noncomputable def baj {N : ℕ} (j : Fin N) : Set aW :=
  {p | acv N j ≤ p 0 ∧ p 0 ≤ acv N j + agY N ∧
    0 ≤ p 1 ∧ p 1 ≤ 1}
omit [T2Space M] in
theorem uBI
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (polygon : aO2 g D N)
    {gamma : ℝ → M} {U : Set (M × M)} {H : ℝ × (M × M) → M}
    (hH : Qf
      ((𝓘(ℝ, ℝ)).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ U))
    (kN : Qf 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma Set.univ)
    (hpair : ∀ j : Fin N, ∀ p ∈ baj j,
      (gamma (p 0), (polygon.side j).map
        (p 0 - acv N j)) ∈ U) :
    ∀ j : Fin N, Qf (𝓡 2) (𝓡 n) 1
      (fun p : aW => H (p 1, gamma (p 0), polygon.map (p 0)))
      (baj j) := by
  intro j
  let S := baj j
  have htime : ∀ p ∈ S, p 1 ∈ Ioo (-1 : ℝ) 2 := by
    intro p hp
    exact ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  have hleft : ∀ p ∈ S, p 0 - acv N j ∈
      (polygon.side j).domain := by
    intro p hp
    apply (polygon.side j).adn
    constructor <;> linarith [hp.1, hp.2.1]
  have aT8 : ∀ p ∈ S,
      (gamma (p 0), (polygon.side j).map
        (p 0 - acv N j)) ∈ U := by
    exact hpair j
  have j4 : ∀ p ∈ S,
      polygon.map (p 0) = (polygon.side j).map
        (p 0 - acv N j) := by
    intro p hp
    have hs : p 0 - acv N j ∈
        Icc (0 : ℝ) (agY N) := by
      constructor <;> linarith [hp.1, hp.2.1]
    have hc := polygon.d42 j _ hs
    convert hc using 1
    ring_nf
  exact uCm hH kN
    (polygon.side j).smooth htime hleft aT8 j4
theorem uBH {N : ℕ} (j : Fin N) :
    {p : aW |
      dAA N j.castSucc ≤ p 0 ∧
      p 0 ≤ dAA N j.succ ∧
      0 ≤ p 1 ∧ p 1 ≤ 1} = baj j := by
  ext p
  constructor
  · intro hp
    rcases hp with ⟨hleft, hright, h0, h1⟩
    dsimp [dAA] at hleft hright
    dsimp [baj]
    have bN6 : p 0 ≤ acv N j + agY N := by
      simpa only [acv, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hright
    exact ⟨hleft, bN6, h0, h1⟩
  · intro hp
    rcases hp with ⟨hleft, hright, h0, h1⟩
    dsimp [dAA]
    dsimp [baj] at hleft hright
    have bN6 : p 0 ≤ (↑(j.val + 1) : ℝ) * agY N := by
      simpa only [acv, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hright
    exact ⟨hleft, bN6, h0, h1⟩
omit [T2Space M] in
theorem uCp
    {g : RiemannianMetric n M} {f : aW → M}
    {K0 K1 : ℝ} (hK0 : 0 ≤ K0)
    (hfinite : volume pJ ≠ (⊤ : ENNReal))
    (hInt : IntegrableOn (abV g f) pJ volume)
    (c9y : ∀ᵐ z ∂volume.restrict pJ,
      g.cV (f z)
          (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ K0)
    (dzN : ∀ᵐ z ∂volume.restrict pJ,
      g.cV (f z)
          (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ K1) :
    (∫ z in pJ, abV g f z) ≤
      K0 * K1 * volume.real pJ := by
  apply k6U hfinite hInt
  filter_upwards [c9y, dzN] with z hz0 hz1
  have h1 : 0 ≤ g.cV (f z)
      (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) :=
    Real.sqrt_nonneg _
  exact (ovh g f z).trans
    (mul_le_mul hz0 hz1 h1 hK0)
theorem otE
    (g : RiemannianMetric n M) {f : aW → M}
    {L K0 K1 : ℝ} (hL : 0 ≤ L) (hK0 : 0 ≤ K0)
    (zO : ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        ENNReal.ofReal L * ENNReal.ofReal ‖(x : aW) - y‖)
    (hfinite : volume ay3 ≠ (⊤ : ENNReal))
    (c9y : ∀ᵐ z ∂volume.restrict pJ,
      g.cV (f z)
          (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ K0)
    (dzN : ∀ᵐ z ∂volume.restrict pJ,
      g.cV (f z)
          (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ K1) :
    (∫ z in pJ, abV g f z) ≤
      K0 * K1 * volume.real pJ := by
  let S := ay3
  have hS : IsOpen S := a8W
  have hSsub : S ⊆ pJ := by
    intro x hx
    simp only [S, ay3, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, Set.mem_Ioo] at hx
    change 0 ≤ x 0 ∧ x 0 ≤ c9 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1
    have h0 := hx 0 trivial
    have h1 := hx 1 trivial
    simpa using ⟨h0.1.le, h0.2.le, h1.1.le, h1.2.le⟩
  have jwO : ∀ x ∈ S, ∀ y ∈ S,
      g.edist (f x) (f y) ≤ ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖ := by
    intro x hx y hy
    exact zO ⟨x, hSsub hx⟩ ⟨y, hSsub hy⟩
  have lbS := g8m g hS hfinite hL jwO
  have hInt : IntegrableOn (abV g f) pJ volume := by
    exact (integrableOn_congr_set_ae cfM).mpr lbS.1
  have aE4 : volume pJ = volume ay3 :=
    measure_congr cfM
  refine uCp hK0 ?_ hInt c9y dzN
  rw [aE4]
  exact hfinite
theorem uBJ
    (g : RiemannianMetric n M) (D : aO g)
    {c0 c1 : ℝ → M} (f : aW → M)
    (afe : Qo f pJ)
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    (jG : ∀ x : ℝ, f (g8 x 0) = c0 x)
    (j4 : ∀ x : ℝ, f (g8 x 1) = c1 x)
    {L K0 K1 : ℝ} (hL : 0 ≤ L) (hK0 : 0 ≤ K0)
    (zO : ∀ x y : pJ,
      g.edist (f x) (f y) ≤
        ENNReal.ofReal L * ENNReal.ofReal ‖(x : aW) - y‖)
    (hfinite : volume ay3 ≠ (⊤ : ENNReal))
    (c9y : ∀ᵐ z ∂volume.restrict pJ,
      g.cV (f z)
          (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) ≤ K0)
    (dzN : ∀ᵐ z ∂volume.restrict pJ,
      g.cV (f z)
          (mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ K1)
    {zeta : ℝ}
    (hstrict : K0 * K1 * volume.real pJ < zeta)
    {k : ℕ} (hk : 0 < k) (cut : Fin (k + 1) → ℝ)
    (j8 : StrictMono cut) (h8Q : cut 0 = 0)
    (h8R : cut (Fin.last k) = c9)
    (fKV : ∀ j : Fin k, Qf (𝓡 2) (𝓡 n) 1 f
      {p | cut j.castSucc <= p 0 ∧ p 0 <= cut j.succ ∧
        0 <= p 1 ∧ p 1 <= 1})
    (side : ∀ x : ℝ,
      cfk g D 1 (c0 x) (c1 x))
    (hmap : ∀ x s : ℝ,
      f (g8 x s) = (side x).map s) :
    ∃ A : agw g c0 c1,
      eqT A ∧ eqU D A ∧
        0 ≤ A.area ∧ A.area < zeta := by
  have k6K := otE
    g hL hK0 zO hfinite c9y dzN
  have aeW : (∫ z in pJ, abV g f z) < zeta :=
    k6K.trans_lt hstrict
  exact uCk g D f afe aDY jG j4
    hL zO hfinite aeW hk cut j8 h8Q h8R fKV side hmap
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem uAR
    (D : aO g) {gamma : ℝ → M} {U : Set ℝ}
    (hU : IsOpen U) (hsmooth : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma U)
    (bVO : ∀ t ∈ U, adf D gamma
      (fun s => jV (n := n) gamma s) t = 0) :
    g.og gamma U := by
  intro t ht
  let E := Qa ℝ (Fin n)
  let p := gamma t
  let c := chartAt E p
  let V := U ∩ gamma ⁻¹' c.source
  have hV : IsOpen V := hsmooth.continuousOn.isOpen_inter_preimage hU c.open_source
  have htV : t ∈ V := ⟨ht, mem_chart_source E p⟩
  let q : ℝ → E := fun s => c (gamma s)
  let w : ℝ → E := deriv q
  have hq : Qj ℝ ∞ q V :=
    (contMDiffOn_chart.comp (hsmooth.mono inter_subset_left) (fun _ hs => hs.2)).contDiffOn
  have hw : ContDiffOn ℝ ∞ w V := hq.deriv_of_isOpen hV (by simp)
  have hdiff (s : ℝ) (hs : s ∈ V) : Ql 𝓘(ℝ, ℝ) (𝓡 n) gamma s :=
    (hsmooth.contMDiffAt (hU.mem_nhds hs.1)).mdifferentiableAt (by simp)
  have hqd (s : ℝ) (hs : s ∈ V) : Qh q (w s) s :=
    ((hq.contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have abx (s : ℝ) (hs : s ∈ V) :
      aaf p (w s) (gamma s) = jV (n := n) gamma s :=
    bOK p gamma s (w s) hs.2 (hdiff s hs) (hqd s hs)
  have azn (s : ℝ) (hs : s ∈ V) : Qh w
      (-ajp (g.c7 c.symm) (q s) (w s) (w s)) s := by
    have hconn := u9.gq2 D p (q s)
      (c.map_source hs.2) (w s) (w s)
    have hbase : c.symm (q s) = gamma s := c.left_inv hs.2
    rw [hbase] at hconn
    have hzero : aaf p
        (deriv w s + ajp (g.c7 c.symm)
          (q s) (w s) (w s)) (gamma s) = 0 := by
      calc
        _ = aaf p (deriv w s) (gamma s) +
            aaf p (ajp (g.c7 c.symm)
              (q s) (w s) (w s)) (gamma s) := by
          simp only [aaf, VectorField.mpullback, map_add]
        _ = aaf p (deriv w s) (gamma s) +
            D.connection (aaf p (w s)) (gamma s)
              (jV gamma s) := by rw [hconn, abx s hs]
        _ = adf D gamma
            (fun u => aaf p (w u) (gamma u)) s :=
          (oY.epz D p (hdiff s hs) hs.2 hV hs w hw).symm
        _ = adf D gamma
            (fun u => jV gamma u) s := oY.bsN D (by
          filter_upwards [hV.mem_nhds hs] with u hu
          exact abx u hu)
        _ = 0 := bVO s hs.1
    have hinv : (mfderiv (𝓡 n) (𝓡 n) c (gamma s)).IsInvertible :=
      ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hs.2, rfl⟩
    have jU := congrArg (mfderiv (𝓡 n) (𝓡 n) c (gamma s)) hzero
    change (mfderiv (𝓡 n) (𝓡 n) c (gamma s))
      ((mfderiv (𝓡 n) (𝓡 n) c (gamma s)).inverse
        (deriv w s + ajp (g.c7 c.symm)
          (q s) (w s) (w s))) = _ at jU
    rw [hinv.self_apply_inverse, map_zero] at jU
    exact ((hw.contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
      |>.congr_deriv (eq_neg_of_add_eq_zero_left jU)
  have he : extChartAt (𝓡 n) p = c.toPartialEquiv := by
    ext x <;> simp [c]
  refine ⟨p, q, w, ?_⟩
  filter_upwards [hV.mem_nhds htV] with s hs
  rw [he]
  exact ⟨(c.left_inv hs.2).symm, c.map_source hs.2, hqd s hs, azn s hs⟩
theorem uAS
    {D : aO g} {ell : ℝ} {p q : M}
    (side : cfk g D ell p q) :
    g.og side.map (Icc (0 : ℝ) ell) :=
  fun _ ht => uAR D
    side.aHN side.smooth side.equation _ (side.adn ht)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT
open Proofs.M09 aRH
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem uxH (g : RiemannianMetric n M) (p : M)
    {q : M} (hq : q ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (v : Qa ℝ (Fin n)) :
    g.cV q (aaf p v q) =
      Real.sqrt (g.c7 (chartAt (Qa ℝ (Fin n)) p).symm
        ((chartAt (Qa ℝ (Fin n)) p) q) v v) := by
  have hv := aUn p v ((chartAt (Qa ℝ (Fin n)) p) q)
    ((chartAt (Qa ℝ (Fin n)) p).map_source hq)
  rw [(chartAt (EuclideanSpace ℝ (Fin n)) p).left_inv hq] at hv
  unfold RiemannianMetric.cV
  rw [hv]
  change _ = Real.sqrt (g.inner
    ((chartAt (Qa ℝ (Fin n)) p).symm
      ((chartAt (Qa ℝ (Fin n)) p) q)) _ _)
  rw [(chartAt (EuclideanSpace ℝ (Fin n)) p).left_inv hq]
  rfl
theorem oBD
    (D : aO g) (p : M)
    {gE : RiemannianMetric n (Qa ℝ (Fin n))} (DE : aO gE)
    {c : ℝ → M} {x : ℝ}
    (hc : Ql 𝓘(ℝ, ℝ) (𝓡 n) c x)
    (hsource : c x ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    {Y : (s : ℝ) → Qk (𝓡 n) (c s)}
    {v : ℝ → Qa ℝ (Fin n)} (hv : Qr ℝ 1 v x)
    (aaL : ∀ᶠ s in 𝓝 x, Y s = aaf p (v s) (c s))
    (d7 : gE.jd =ᶠ[𝓝 ((chartAt (Qa ℝ (Fin n)) p) (c x))]
      g.c7 (chartAt (Qa ℝ (Fin n)) p).symm) :
    g.cV (c x) (adf D c Y x) =
      gE.cV ((chartAt (Qa ℝ (Fin n)) p) (c x))
        (deriv v x + DE.ajw
          ((chartAt (Qa ℝ (Fin n)) p) (c x))
          (deriv ((chartAt (Qa ℝ (Fin n)) p) ∘ c) x) (v x)) := by
  have ahj (a b : Qa ℝ (Fin n)) :
      DE.ajw ((chartAt (Qa ℝ (Fin n)) p) (c x)) a b =
      ajp (g.c7
        (chartAt (Qa ℝ (Fin n)) p).symm)
        ((chartAt (Qa ℝ (Fin n)) p) (c x)) a b := by
    rw [DE.glv]
    simp only [ajp, d7.self_of_nhds, d7.fderiv_eq]
  rw [oBQ D p hc hsource hv aaL,
    uxH g p hsource, ahj]
  change Real.sqrt (g.c7
      (chartAt (Qa ℝ (Fin n)) p).symm
      ((chartAt (Qa ℝ (Fin n)) p) (c x)) _ _) =
    Real.sqrt (gE.jd _ _ _)
  rw [d7.self_of_nhds]
theorem uxI
    (D : aO g)
    {h : RiemannianMetric m (Qa ℝ (Fin m))} (Dh : aO h)
    {j : Qa ℝ (Fin m) → M}
    {c W : ℝ → Qa ℝ (Fin m)} {x : ℝ}
    (hj : ∀ᶠ q in 𝓝 (c x), Qt (𝓡 m) (𝓡 n) ∞ j q)
    (hc : Qr ℝ 1 c x) (hW : Qr ℝ 1 W x)
    (d7 : ∀ᶠ q in 𝓝 (c x), ∀ a b, h.inner q a b =
      g.inner (j q) (mfderiv (𝓡 m) (𝓡 n) j q a) (mfderiv (𝓡 m) (𝓡 n) j q b)) :
    h.cV (c x) (adf Dh c W x) ≤
      g.cV (j (c x))
        (adf D (j ∘ c)
          (fun s => mfderiv (𝓡 m) (𝓡 n) j (c s) (W s)) x) := by
  let p := j (c x)
  let e := chartAt (Qa ℝ (Fin n)) p
  let f := e ∘ j
  let B := g.c7 e.symm
  have he (q : Qa ℝ (Fin m)) (hq : j q ∈ e.source) :
      Qt (𝓡 n) (𝓡 n) ∞ e (j q) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hq)
  have lC : ∀ᶠ q in 𝓝 (c x), j q ∈ e.source :=
    hj.self_of_nhds.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source _ p))
  have hf : ∀ᶠ q in 𝓝 (c x), Qr ℝ ∞ f q := by
    filter_upwards [hj, lC] with q hq hqc
    exact contMDiffAt_iff_contDiffAt.mp ((he q hqc).comp q hq)
  have hdu (q : Qa ℝ (Fin m))
      (hq : Qt (𝓡 m) (𝓡 n) ∞ j q) (hqc : j q ∈ e.source)
      (v : Qa ℝ (Fin m)) :
      fderiv ℝ f q v = mfderiv (𝓡 n) (𝓡 n) e (j q)
        (mfderiv (𝓡 m) (𝓡 n) j q v) := by
    have hd := mfderiv_comp q ((he q hqc).mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact congrArg (fun L => L v) hd
  obtain ⟨gE, DE, hgE⟩ := aO.fC0 g p
  have hB : gE.jd =ᶠ[𝓝 (f (c x))] B := by
    filter_upwards [hgE] with y hy
    ext a b
    exact hy a b
  have uxJ : ∀ᶠ q in 𝓝 (c x), ∀ a b, h.inner q a b =
      gE.inner (f q) (fderiv ℝ f q a) (fderiv ℝ f q b) := by
    filter_upwards [d7, hj, lC, hf.self_of_nhds.continuousAt.eventually hB]
      with q hq hqj hqe hqB a b
    change h.inner q a b = gE.jd (f q)
      (fderiv ℝ f q a) (fderiv ℝ f q b)
    rw [hqB, hdu q hqj hqe a, hdu q hqj hqe b]
    exact (hq a b).trans (c7J g p
      (by simpa only [extChartAt_source, e] using hqe) _ _).symm
  let v := fun s => fderiv ℝ f (c s) (W s)
  have hv : Qr ℝ 1 v x :=
    (((hf.self_of_nhds.fderiv_right (m := 1) (by norm_cast)).comp x hc).clm_apply hW)
  have aaL : ∀ᶠ s in 𝓝 x,
      mfderiv (𝓡 m) (𝓡 n) j (c s) (W s) =
        aaf p (v s) (j (c s)) := by
    filter_upwards [hc.continuousAt.eventually hj, hc.continuousAt.eventually lC]
      with s hs hse
    rw [show v s = mfderiv (𝓡 n) (𝓡 n) e (j (c s))
      (mfderiv (𝓡 m) (𝓡 n) j (c s) (W s)) from hdu (c s) hs hse (W s)]
    have hi : (mfderiv (𝓡 n) (𝓡 n) e (j (c s))).IsInvertible :=
      ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hse, rfl⟩
    exact (hi.inverse_apply_self _).symm
  have hcj : Ql 𝓘(ℝ, ℝ) (𝓡 n) (j ∘ c) x :=
    (hj.self_of_nhds.mdifferentiableAt (by simp)).comp x hc.differentiableAt_one.mdifferentiableAt
  have hnorm := oBD D p DE hcj
    lC.self_of_nhds hv aaL hB
  calc
    _ = h.cV (c x)
        (deriv W x + Dh.ajw (c x) (deriv c x) (W x)) :=
      congrArg (h.cV (c x))
        (uxF Dh hc.differentiableAt_one hW)
    _ ≤ gE.cV (f (c x))
        (deriv v x + DE.ajw (f (c x))
          (deriv (f ∘ c) x) (v x)) :=
      uxE DE Dh hf.self_of_nhds
        hc.differentiableAt_one hW.differentiableAt_one uxJ
    _ = _ := hnorm.symm
end PoincareMT
end
end
section
set_option warningAsError true
open Set Topology
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M64.aES
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {W : Type v} [Qn W] [Qv ℝ W] [FiniteDimensional ℝ W]
theorem uxi
    {e : M → W} (he : Qm (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qf 𝓘(ℝ, W) (𝓡 n) ∞ rho U)
    (hre : ∀ p, rho (e p) = p)
    {period : ℝ} (p8 : 0 < period) {gamma : ℝ → M}
    (kN : Qm 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma)
    (hp : Function.Periodic gamma period)
    {O : Set (W × W × W)} (hO : IsOpen O)
    (nQ : ∀ x, ((e ∘ gamma) x, deriv (e ∘ gamma) x,
      deriv (deriv (e ∘ gamma)) x) ∈ O)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ sigma : ℝ → M, Qm 𝓘(ℝ, ℝ) (𝓡 n) ∞ sigma ∧
      Function.Periodic sigma period ∧
      (∀ x, ((e ∘ sigma) x, deriv (e ∘ sigma) x,
        deriv (deriv (e ∘ sigma)) x) ∈ O) ∧
      ∀ x, ‖(e ∘ sigma) x - (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (e ∘ sigma) x - deriv (e ∘ gamma) x‖ < epsilon ∧
        ‖deriv (deriv (e ∘ sigma)) x - deriv (deriv (e ∘ gamma)) x‖ < epsilon := by
  let c := e ∘ gamma
  have hc : Qg ℝ 2 c :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp kN).contDiff
  have hcp : Function.Periodic c period := hp.comp e
  have hc1 : Qg ℝ 1 (deriv c) := hc.deriv' (n := 1)
  have hp1 := hcp.a2J (hc.differentiable (by norm_num))
  have hp2 := hp1.a2J (hc1.differentiable (by norm_num))
  let jet := fun x => (c x, deriv c x, deriv (deriv c) x)
  have h8u : Function.Periodic jet period := by
    intro x
    dsimp only [jet]
    rw [hcp x, hp1 x, hp2 x]
  have epQ : Qd jet :=
    hc.continuous.prodMk (hc1.continuous.prodMk hc1.continuous_deriv_one)
  have hcompact : Qu (range jet) :=
    h8u.compact_of_continuous p8.ne' epQ
  have hsub : range jet ⊆ O := by
    rintro _ ⟨x, rfl⟩
    exact nQ x
  obtain ⟨eta, jh, hthick⟩ := hcompact.exists_thickening_subset_open hO hsub
  let tolerance := min epsilon (eta / 2)
  have a2B : 0 < tolerance := lt_min hepsilon (half_pos jh)
  have kZV : tolerance < eta :=
    (min_le_right _ _).trans_lt (half_lt_self jh)
  have hP : Qj ℝ ∞ (e ∘ rho) U :=
    (u9.boq he hU heU jD hre).1
  have hPU : MapsTo (e ∘ rho) U U := fun z _ => heU (mem_range_self (rho z))
  have hPP (z : W) (_hz : z ∈ U) : (e ∘ rho) ((e ∘ rho) z) = (e ∘ rho) z := by
    simp only [Function.comp_apply, hre]
  have hcU : range c ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact heU (mem_range_self (gamma x))
  have hfix (x : ℝ) : (e ∘ rho) (c x) = c x := by
    simp only [Function.comp_apply, c, hre]
  obtain ⟨q, hq, hqp, fc7, iJ⟩ :=
    u9.oig
      hU hP hPU hPP p8 hc hcp hcU hfix a2B
  let sigma := rho ∘ q
  have oO : Qm 𝓘(ℝ, ℝ) (𝓡 n) ∞ sigma :=
    jD.comp_contMDiff hq.contMDiff (fun x => (fc7 x).1)
  have heq : e ∘ sigma = q := funext fun x => (fc7 x).2
  refine ⟨sigma, oO, hqp.comp rho, ?_, ?_⟩
  · intro x
    rw [heq]
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨jet x, mem_range_self x, ?_⟩
    rw [dist_eq_norm]
    exact (max_le (iJ x).1.le
      (max_le (iJ x).2.1.le (iJ x).2.2.le)).trans_lt kZV
  · intro x
    rw [heq]
    exact ⟨(iJ x).1.trans_le (min_le_left _ _),
      (iJ x).2.1.trans_le (min_le_left _ _),
      (iJ x).2.2.trans_le (min_le_left _ _)⟩
end PoincareMT.M64.aES
end
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff Interval
namespace Complex
def h6k (A : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, A (t • z) z
private def eMy (A : ℂ → ℂ →L[ℝ] ℂ) (z : ℂ) (t : ℝ) : ℂ →L[ℝ] ℂ :=
  A (t • z) + t • fderiv ℝ A (t • z) z
private theorem t7u (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : Qg ℝ ∞ A) : Qd (fun p : ℂ × ℝ => eMy A p.1 p.2) := by
  have ht : Qd (fun p : ℂ × ℝ => p.2 • p.1) := continuous_snd.smul continuous_fst
  exact (hA.continuous.comp ht).add (continuous_snd.smul
    (((hA.continuous_fderiv (by simp)).comp ht).clm_apply continuous_fst))
private theorem t7v (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : Qg ℝ ∞ A)
    (hclosed : ∀ x u v, fderiv ℝ A x u v = fderiv ℝ A x v u) (z : ℂ) (t : ℝ) :
    Ja (fun y => A (t • y) y) (eMy A z t) z := by
  have hcomp := ((hA.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z
    ((hasFDerivAt_id z).const_smul t)
  have hd := hcomp.clm_apply (hasFDerivAt_id z)
  convert! hd using 1
  ext v
  simp only [eMy, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, map_smul,
    Function.comp_apply, Pi.smul_apply, id_eq]
  rw [hclosed (t • z) z v]
private theorem t7w (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : Qg ℝ ∞ A) (z v : ℂ) (t : ℝ) :
    Qh (fun s : ℝ => s • A (s • z) v) (eMy A z t v) t := by
  have w8 : Qh (fun s : ℝ => s • z) z t := by
    simpa only [one_smul, id_eq] using! (hasDerivAt_id t).smul_const z
  have hcomp := ((hA.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
    t w8
  have heval := hcomp.clm_apply (hasDerivAt_const t v)
  convert! (hasDerivAt_id t).smul heval using 1
  simp only [eMy, add_apply, smul_apply, map_zero, add_zero, one_smul,
    Function.comp_apply, id_eq]
  exact _root_.add_comm _ _
theorem orr (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : Qg ℝ ∞ A)
    (hclosed : ∀ x u v, fderiv ℝ A x u v = fderiv ℝ A x v u) (z : ℂ) :
    Ja (h6k A) (A z) z := by
  have hD := t7u A hA
  have hDz : Qd (eMy A z) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hInt (x : ℂ) : Qd (fun t : ℝ => A (t • x) x) :=
    (hA.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))).exists_bound_of_continuousOn hD.continuousOn
  have hderiv : Ja (h6k A)
      (∫ t in (0 : ℝ)..1, eMy A z t) z := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := eMy A) (bound := fun _ => C)
      (closedBall_mem_nhds z zero_lt_one)
    · exact Eventually.of_forall (fun x => (hInt x).aestronglyMeasurable)
    · exact (hInt z).intervalIntegrable _ _
    · exact hDz.aestronglyMeasurable
    · filter_upwards with t ht x hx
      apply hC (x, t)
      simp only [Set.mem_prod] at ⊢
      refine ⟨hx, ?_⟩
      have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
      exact ⟨ht'.1.le, ht'.2⟩
    · exact intervalIntegrable_const
    · filter_upwards with t _ x _
      exact t7v A hA hclosed x t
  have heq : (∫ t in (0 : ℝ)..1, eMy A z t) = A z := by
    ext v
    rw [ContinuousLinearMap.intervalIntegral_apply (hDz.intervalIntegrable _ _)]
    have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => t7w A hA z v t)
      ((hDz.clm_apply continuous_const).intervalIntegrable (0 : ℝ) 1)
    simpa only [one_smul, zero_smul, sub_zero] using avp
  exact heq ▸ hderiv
theorem t6Z (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : Qg ℝ ∞ A)
    (hclosed : ∀ x u v, fderiv ℝ A x u v = fderiv ℝ A x v u) :
    Qg ℝ ∞ (h6k A) := by
  have hderiv := orr A hA hclosed
  apply contDiff_infty_iff_fderiv.mpr
  refine ⟨fun z => (hderiv z).differentiableAt, ?_⟩
  have heq : fderiv ℝ (h6k A) = A := funext (fun z => (hderiv z).fderiv)
  rw [heq]
  exact hA
end Complex
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qi (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)} {circumference : ℝ}
noncomputable def onk
    (P : oY.ac5 F circumference) (t : ℝ)
    {c0 c1 : ℝ → M} (f : aW → M) (hf : Qm (𝓡 2) (𝓡 3) 1 f)
    (hp : ∀ x s, f (g8 (x + c9) s) = f (g8 x s))
    (h0 : ∀ x, f (g8 x 0) = c0 x)
    (h1 : ∀ x, f (g8 x 1) = c1 x) :
    agw (P.flow.metric t)
      (fun x => (c0 x, P.circle.quotient 0))
      (fun x => (c1 x, P.circle.quotient 0)) := by
  let := P.charts.chartedSpace
  have hreg : Qm (𝓡 2) (𝓡 4) 1
      (fun p => (f p, P.circle.quotient 0) : aW → P.charts.Point) :=
    (P.charts.bvg.of_le (by norm_num)).comp
      (hf.prodMk contMDiff_const)
  exact jsr (P.flow.metric t) _ hreg
    (fun x s => congrArg (fun q => (q, P.circle.quotient 0)) (hp x s))
    (fun x => congrArg (fun q => (q, P.circle.quotient 0)) (h0 x))
    (fun x => congrArg (fun q => (q, P.circle.quotient 0)) (h1 x))
theorem tVE
    (P : oY.ac5 F circumference) (t : ℝ)
    (disks : d51 P t)
    (gamma eta : yW (M := M))
    (f : aW → M) (hf : Qm (𝓡 2) (𝓡 3) 1 f)
    (hp : ∀ x s, f (g8 (x + c9) s) = f (g8 x s))
    (h0 : ∀ x, f (g8 x 0) = qo gamma x)
    (h1 : ∀ x, f (g8 x 1) = qo eta x)
    (onl : aok (F.metric t) eta) :
    ∃ _Dgamma : aok (F.metric t) gamma,
      |als (F.metric t) eta - als (F.metric t) gamma| ≤
        cfH (F.metric t) f := by
  let A := onk P t f hf hp h0 h1
  have a7D := disks _ _ A gamma eta (fun _ => rfl) (fun _ => rfl)
  obtain ⟨onm, _⟩ := a7D.reverse 1 zero_lt_one onl
  exact ⟨onm, a7D.infimum ⟨onm⟩ ⟨onl⟩⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qi (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {G : bbY F}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem t9X (C : bmm G Gamma zeta)
    (circumference : ℝ) (h : 0 < circumference) (hlt : circumference < 1)
    (z : abk) {s left step r B : ℝ}
    (hs : s ∈ Ioo a b) (href : s ∈ Ioo left (left + step))
    (hstep : 0 < step) (hr : 0 < r) (hr1 : r < 1)
    (oT : 4 * step ≤
      (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2)
    (ko : s +
      (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2 < b)
    (uj : r ≤ aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) s)
    (zQ : h6z C circumference h z s ≤ B)
    (jg : r * B ≤
      (C.a93.aeY * C.a93.b9H ^ 2) ^ 2) :
    ∀ t ∈ Icc (left + 2 * step) (left + 3 * step), ∀ i x,
      aiN (G.product circumference h).flow
        ((C.solutions circumference h).curve z) i t x ≤
          C.a93.constant i / step ^ (i + 1) := by
  intro t ht i x
  have hsep : step < t - s := by linarith [ht.1, href.2]
  have hlocal : t ∈ Ioo s
      (s + (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2) :=
    ⟨by linarith, by linarith [ht.2, href.1]⟩
  have nQ := osD C circumference h hlt z hs hr hr1
    ko uj zQ jg t hlocal i x
  exact nQ.trans (div_le_div_of_nonneg_left (C.a93.joN i)
    (pow_pos hstep _) (pow_le_pow_left₀ hstep.le hsep.le _))
theorem t9Y (C : bmm G Gamma zeta)
    (circumference : ℝ) (h : 0 < circumference) (hlt : circumference < 1)
    (z : abk) {s left step r B : ℝ}
    (hs : s ∈ Ioo a b) (href : s ∈ Ioo left (left + step))
    (hstep : 0 < step) (hr : 0 < r) (hr1 : r < 1)
    (oT : 4 * step ≤
      (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2)
    (ko : s +
      (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2 < b)
    (uj : r ≤ aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) s)
    (zQ : h6z C circumference h z s ≤ B)
    (jg : r * B ≤
      (C.a93.aeY * C.a93.b9H ^ 2) ^ 2) :
    ∀ t ∈ Icc (left + 3 * step / 2) (left + 7 * step / 2), ∀ i x,
      aiN (G.product circumference h).flow
        ((C.solutions circumference h).curve z) i t x ≤
          C.a93.constant i / (step / 2) ^ (i + 1) := by
  intro t ht i x
  have hsep : step / 2 < t - s := by linarith [ht.1, href.2]
  have hlocal : t ∈ Ioo s
      (s + (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2) :=
    ⟨by linarith, by linarith [ht.2, href.1]⟩
  have nQ := osD C circumference h hlt z hs hr hr1
    ko uj zQ jg t hlocal i x
  exact nQ.trans (div_le_div_of_nonneg_left (C.a93.joN i)
    (pow_pos (half_pos hstep) _) (pow_le_pow_left₀ (half_pos hstep).le hsep.le _))
end PoincareMT
end
section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
namespace PoincareMT
private theorem t9L
    {ι X Y : Type*} [Qc X] [Qc Y]
    {l : Filter ι} (f : ι → C(X, Y)) (g : C(X, Y))
    (h : ∀ x, Tendsto (fun p : ι × X => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Tendsto f l (𝓝 g) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK W hW hKW
  have hall : {p : ι × X | f p.1 p.2 ∈ W} ∈ l ×ˢ 𝓝ˢ K :=
    hK.mem_prod_nhdsSet_of_forall (fun x hx => (h x).eventually (hW.mem_nhds (hKW hx)))
  exact eventually_prod_principal_iff.mp
    ((Filter.prod_mono le_rfl principal_le_nhdsSet) hall)
private theorem osy
    {ι Y : Type*} [Qc Y] {l : Filter ι}
    (f : ι → C(q9, Y)) (g : C(q9, Y))
    (h : ∀ x, Tendsto (fun p : ι × ℝ =>
      f p.1 ⟨Proofs.lT.lO p.2, Proofs.lT.amC p.2⟩)
      (l ×ˢ 𝓝 x) (𝓝 (g ⟨Proofs.lT.lO x, Proofs.lT.amC x⟩))) :
    Tendsto f l (𝓝 g) := by
  apply t9L f g
  intro z
  obtain ⟨x, rfl⟩ := gtI z
  rw [← jub x, Filter.prod_map_right, tendsto_map'_iff]
  exact h x
theorem k50
    {ι M : Type*} [Qc M] [Qe lQ M]
    [Qi (𝓡 3) ∞ M] {l : Filter ι}
    (loops : ι → yW (M := M)) (gamma : yW (M := M))
    (hvalue : ∀ x, Tendsto (fun p : ι × ℝ => qo (loops p.1) p.2)
      (l ×ˢ 𝓝 x) (𝓝 (qo gamma x)))
    (azZ : ∀ x, Tendsto (fun p : ι × ℝ =>
      (⟨qo (loops p.1) p.2, jV (qo (loops p.1)) p.2⟩ :
        Qp (𝓡 3) M)) (l ×ˢ 𝓝 x)
      (𝓝 (⟨qo gamma x, jV (qo gamma) x⟩ :
        Qp (𝓡 3) M))) :
    Tendsto loops l (𝓝 gamma) := by
  let values (c : yW (M := M)) : C(q9, M) := ⟨c.toFun, c.continuous⟩
  have heq (c : yW (M := M)) (x : ℝ) : qo c x =
      values c ⟨Proofs.lT.lO x, Proofs.lT.amC x⟩ :=
    c.boundary ⟨Proofs.lT.lO x, Proofs.lT.amC x⟩
  have hv : Tendsto (fun i => values (loops i)) l (𝓝 (values gamma)) := by
    apply osy
    intro x
    simpa only [heq] using hvalue x
  have ht : Tendsto (fun i => aSw (loops i)) l (𝓝 (aSw gamma)) := by
    apply osy
    intro x
    simpa only [jss] using azZ x
  have hi : Topology.IsInducing (fun c : yW (M := M) =>
      (values c, aSw c)) := ⟨rfl⟩
  exact hi.tendsto_nhds_iff.mpr (hv.prodMk_nhds ht)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qi (𝓡 3) ∞ M]
  {a b : ℝ} (F : bY 3 M (Set.Icc a b))
theorem t9W
    (s t A fs ft error : ℝ) (h : ft ≤ cQh F s fs t + error) :
    Real.exp (∫ r in a..t, aSJ F r / 2) *
        (ft - aVD F A t) ≤
      Real.exp (∫ r in a..s, aSJ F r / 2) *
        (fs - aVD F A s) +
      Real.exp (∫ r in a..t, aSJ F r / 2) * error := by
  let P : ℝ → ℝ := fun t => ∫ r in a..t, aSJ F r / 2
  have hdiff := k3k F s fs A t
  have hstep : ft - aVD F A t ≤
      Real.exp (P s - P t) * (fs - aVD F A s) + error := by
    linarith
  have hexp : Real.exp (P t) * Real.exp (P s - P t) = Real.exp (P s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ Real.exp (P t) *
        (Real.exp (P s - P t) * (fs - aVD F A s) + error) :=
      mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)
    _ = _ := by rw [mul_add, ← mul_assoc, hexp]
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qi (𝓡 3) ∞ M]
  {a b : ℝ} (F : bY 3 M (Icc a b))
structure bFj (J : Set ℝ) where
  loops : ℝ → yW (M := M)
  aoa : Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
    (fun z : ℝ × ℝ => qo (loops z.2) z.1) (univ ×ˢ J)
  immersed : ∀ t ∈ J, ∀ x : ℝ,
    jV (n := 3) (qo (loops t)) x ≠ 0
  filled : ∀ t ∈ J, Nonempty (aok (F.metric t) (loops t))
def jr0 : Prop :=
  ∀ (J : Set ℝ), IsOpen J → J ⊆ Ioo a b →
    ∀ (C : bFj F J) (q : ℝ), q ∈ J →
      Function.Injective (C.loops q : q9 → M) →
      ∀ epsilon : ℝ, 0 ≤ epsilon →
      (∀ x : ℝ, (F.metric q).cV (qo (C.loops q) x)
        (jV (n := 3) (fun t => qo (C.loops t) x) q -
          adK F (fun y t => qo (C.loops t) y) q x) ≤ epsilon) →
      ∀ delta : ℝ, 0 < delta → ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (als (F.metric (q + h)) (C.loops (q + h)) -
          als (F.metric q) (C.loops q)) / h ≤
        -2 * Real.pi - aSJ F q *
          als (F.metric q) (C.loops q) / 2 +
          epsilon * ayZ (F.metric q) (C.loops q) + delta
def h6p : Prop :=
  ∀ (J : Set ℝ), IsOpen J → J ⊆ Ioo a b →
    ∀ C : bFj F J,
      (∀ t ∈ J, ∀ x : ℝ,
        jV (n := 3) (fun q => qo (C.loops q) x) t =
          adK F (fun y q => qo (C.loops q) y) t x) →
      ∀ s t : ℝ, s ≤ t → Icc s t ⊆ J →
        als (F.metric t) (C.loops t) ≤
          cQh F s (als (F.metric s) (C.loops s)) t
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
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
theorem osP (c : ℝ → ℝ → M)
    (hc : aeE F c) {phi : ℝ → ℝ} {t x d : ℝ}
    (jw : Qh phi d x) (hd : 0 < d) (ht : t ∈ Icc a b) :
    afv F (fun y r => c (phi y) r) t x =
      afv F c t (phi x) := by
  unfold afv
  rw [h6D c hc jw hd ht]
  have aev := fJa
    ((hc.wA_regular t ht (phi x)).mdifferentiableAt (by norm_num)) jw
  change jV (n := n) (fun y => c (phi y) t) x = _ at aev
  rw [aev, smul_smul]
  congr 1
  field_simp
theorem otk (c : ℝ → ℝ → M)
    (hc : aeE F c) {phi : ℝ → ℝ} {t x d : ℝ}
    {Y : ∀ y, Qk (𝓡 n) (c y t)}
    (hY : Ql 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n))
      (fun y => (⟨c y t, Y y⟩ : Qp (𝓡 n) M)) (phi x))
    (jw : Qh phi d x) (hd : 0 < d) (ht : t ∈ Icc a b) :
    arh F (fun y r => c (phi y) r) t (fun y => Y (phi y)) x =
      arh F c t Y (phi x) := by
  unfold arh
  rw [h6D c hc jw hd ht]
  have hpull := ubC (F.connection t) hY jw
  change adf (F.connection t)
    (fun y => c (phi y) t) (fun y => Y (phi y)) x = _ at hpull
  rw [hpull, smul_smul]
  congr 1
  field_simp
theorem k6c (c : ℝ → ℝ → M)
    (hc : aeE F c) {phi : ℝ → ℝ}
    (jw : Je ℝ phi) (hpos : ∀ x, 0 < deriv phi x)
    {t : ℝ} (ht : t ∈ Icc a b) (x : ℝ) :
    adK F (fun y r => c (phi y) r) t x =
      adK F c t (phi x) := by
  have hunit : afv F (fun y r => c (phi y) r) t =
      fun y => afv F c t (phi y) := by
    funext y
    exact osP c hc (jw y).hasDerivAt (hpos y) ht
  unfold adK
  rw [hunit]
  exact otk c hc
    ((oY.dO3 F c hc ht (phi x)).mdifferentiableAt (by simp))
    (jw x).hasDerivAt (hpos x) ht
theorem ubD (c : ℝ → ℝ → M)
    (hc : aeE F c) {phi : ℝ → ℝ}
    (jw : Je ℝ phi) (hpos : ∀ x, 0 < deriv phi x)
    {t : ℝ} (ht : t ∈ Icc a b)
    (qO : ∀ i y, Ql 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n))
      (fun r => (⟨c r t, abb F c i t r⟩ : Qp (𝓡 n) M)) y)
    (i : ℕ) (x : ℝ) :
    abb F (fun y r => c (phi y) r) i t x =
      abb F c i t (phi x) := by
  induction i generalizing x with
  | zero => exact k6c c hc jw hpos ht x
  | succ i ih =>
    change arh F (fun y r => c (phi y) r) t
      (fun y => abb F (fun r s => c (phi r) s) i t y) x = _
    have heq : (fun y => abb F (fun r s => c (phi r) s) i t y) =
        fun y => abb F c i t (phi y) := funext ih
    rw [heq]
    exact otk c hc (qO i (phi x))
      (jw x).hasDerivAt (hpos x) ht
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
set_option maxHeartbeats 1000000 in
theorem tRj (u : ℝ → aW → M)
    {t : ℝ} {z : aW}
    (hu : Qt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) 2 (Function.uncurry u) (t, z))
    (i : Fin 2) :
    Qt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) ((𝓡 n).prod (𝓡 n)) 1
      (fun p : ℝ × aW => (⟨u p.1 p.2,
        mfderiv (𝓡 2) (𝓡 n) (u p.1) p.2 (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩ :
          Qp (𝓡 n) M)) (t, z) := by
  have hp : Qt (((𝓘(ℝ, ℝ)).prod (𝓡 2)).prod (𝓡 2)) (𝓡 n) 2
      (Function.uncurry (fun p : ℝ × aW => u p.1)) ((t, z), z) :=
    hu.comp ((t, z), z) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
  have jU := hp.mfderiv (fun p : ℝ × aW => u p.1) Prod.snd (m := 1)
    contMDiffAt_snd (by norm_num)
  have hv : Qt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) 1
      (fun p : ℝ × aW => (⟨p.2, EuclideanSpace.basisFun (Fin 2) ℝ i⟩ :
        Qp (𝓡 2) aW)) (t, z) := by
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_snd, by simpa using contMDiffAt_const⟩
  exact ContMDiffAt.clm_apply_of_inCoordinates
    (IB₁ := 𝓡 2) (IB₂ := 𝓡 n) (IM := (𝓘(ℝ, ℝ)).prod (𝓡 2))
    (E₁ := Qk (𝓡 2)) (E₂ := Qk (𝓡 n))
    (b₁ := Prod.snd) (b₂ := Function.uncurry u)
    (ϕ := fun p : ℝ × aW => mfderiv (𝓡 2) (𝓡 n) (u p.1) p.2)
    (v := fun _ => EuclideanSpace.basisFun (Fin 2) ℝ i)
    jU hv (hu.of_le (by norm_num))
variable {a b : ℝ} (F : bY n M (Icc a b))
theorem tRi (u : ℝ → aW → M)
    {t : ℝ} {z : aW} (ht : t ∈ Ioo a b)
    (hu : Qt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) 2 (Function.uncurry u) (t, z)) :
    Qh (fun s => agl (F.metric s) (u s) z)
      (-(∑ i : Fin 2, (F.connection t).e4 (u t z)
        (mfderiv (𝓡 2) (𝓡 n) (u t) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 n) (u t) z (EuclideanSpace.basisFun (Fin 2) ℝ i))) +
      ∑ i : Fin 2, (F.metric t).inner (u t z)
        (adf (F.connection t) (fun s => u s z)
          (fun s => mfderiv (𝓡 2) (𝓡 n) (u s) z
            (EuclideanSpace.basisFun (Fin 2) ℝ i)) t)
        (mfderiv (𝓡 2) (𝓡 n) (u t) z (EuclideanSpace.basisFun (Fin 2) ℝ i))) t := by
  let e : (s : ℝ) → Fin 2 → Qk (𝓡 n) (u s z) := fun s i =>
    mfderiv (𝓡 2) (𝓡 n) (u s) z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let A : Fin 2 → Qk (𝓡 n) (u t z) := fun i =>
    adf (F.connection t) (fun s => u s z) (fun s => e s i) t
  have hbase := (hu.of_le (show (1 : WithTop ℕ∞) ≤ 2 from by norm_num)).comp t
    (contMDiffAt_id.prodMk contMDiffAt_const)
  have hcol (i : Fin 2) := (tRj u hu i).comp t
    (contMDiffAt_id.prodMk contMDiffAt_const)
  have hpair (i : Fin 2) := oY.fcP F ht
    (hbase.mdifferentiableAt (by decide))
    ((hcol i).mdifferentiableAt (by decide)) ((hcol i).mdifferentiableAt (by decide))
  have h := ((hpair 0).add (hpair 1)).const_mul (1 / 2 : ℝ)
  convert! h using 1
  · funext s
    simp only [agl, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      xZ, Function.comp_def, Function.uncurry_apply_pair, id_eq, Pi.add_apply]
  · let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    have hsymm (i : Fin 2) : (F.metric t).inner (u t z) (e t i) (A i) =
        (F.metric t).inner (u t z) (A i) (e t i) := real_inner_comm (A i) (e t i)
    change -(∑ i, (F.connection t).e4 (u t z) (e t i) (e t i)) +
      (∑ i, (F.metric t).inner (u t z) (A i) (e t i)) =
        (1 / 2 : ℝ) *
          ((-2 * (F.connection t).e4 (u t z) (e t 0) (e t 0) +
            (F.metric t).inner (u t z) (A 0) (e t 0) +
            (F.metric t).inner (u t z) (e t 0) (A 0)) +
          (-2 * (F.connection t).e4 (u t z) (e t 1) (e t 1) +
            (F.metric t).inner (u t z) (A 1) (e t 1) +
            (F.metric t).inner (u t z) (e t 1) (A 1)))
    rw [hsymm 0, hsymm 1]
    simp only [Fin.sum_univ_two]
    ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem tQB (g : RiemannianMetric n M)
    (u : ℝ → aW → M) {t : ℝ} {z : aW}
    (hu : Qt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (Function.uncurry u) (t, z)) :
    (∑ i : Fin 2, deriv (fun r : ℝ => d5V g u t i
      (z + r • EuclideanSpace.basisFun (Fin 2) ℝ i)) 0) =
      ∑ i : Fin 2, inner ℝ
        (fderiv ℝ (gsH g u t) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  let X := gsH g u t
  have hX : Qq ℝ X z :=
    (olh g u hu).differentiableAt (by simp)
  apply Finset.sum_congr rfl
  intro i _
  let v := EuclideanSpace.basisFun (Fin 2) ℝ i
  have w8 : Qh (fun r : ℝ => z + r • v) v 0 := by
    simpa +instances only [zero_add, one_smul] using!
      (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hX' : Qh (fun r : ℝ => X (z + r • v)) (fderiv ℝ X z v) 0 := by
    have hd : Ja X (fderiv ℝ X z) (z + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hX.hasFDerivAt
    simpa +instances only [Function.comp_def] using! hd.comp_hasDerivAt 0 w8
  have hd := (hX'.inner ℝ (hasDerivAt_const (0 : ℝ) v)).deriv
  have jU (w : aW) : inner ℝ (X w) v = d5V g u t i w := by
    rw [EuclideanSpace.inner_basisFun_real]
    fin_cases i <;> rfl
  simpa only [jU, inner_zero_right, zero_add, X, v] using hd
end PoincareMT
end
section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Real
open scoped ContDiff Topology intervalIntegral
namespace PoincareMT.ak2
theorem tRo
    (X : aW → aW) (d : aW → ℝ) (S : Set aW)
    (hS : S.Countable) (hX : Qo X n7)
    (hXi : ∀ z ∈ Metric.ball (0 : aW) 1 \ S, Qr ℝ 1 X z)
    (hd : IntegrableOn d n7)
    (hdiv : ∀ z ∈ Metric.ball (0 : aW) 1 \ S,
      (∑ i : Fin 2, inner ℝ ((fderiv ℝ X z) (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) = d z) :
    (∫ z in n7, d z) =
      ∫ θ in (-π)..π, inner ℝ (X (Proofs.lT.lO θ))
        (Proofs.lT.lO θ) := by
  let polar : ℝ × ℝ → aW := fun p => p.1 • Proofs.lT.lO p.2
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-π) π
  let O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π
  let N := O ∩ polar ⁻¹' S
  let P : ℝ × ℝ → ℝ := Function.uncurry (c9t X)
  let Q : ℝ × ℝ → ℝ := Function.uncurry (cHk X)
  have hπ : -π ≤ π := by linarith [pi_pos]
  have aA8 : Qg ℝ 1 polar :=
    contDiff_fst.smul ((Proofs.lT.aDi.of_le (by simp)).comp contDiff_snd)
  have hτ : Qg ℝ 1 Proofs.lT.aoc := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact contDiff_sin.neg
    · exact contDiff_cos
  have hmem (p : ℝ × ℝ) (hp : p ∈ K) : polar p ∈ n7 := by
    rw [n7, mem_closedBall_zero_iff]
    change ‖p.1 • Proofs.lT.lO p.2‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.1.1,
      Proofs.lT.amC, mul_one]
    exact hp.1.2
  have eLY (p : ℝ × ℝ) (hp : p ∈ O) : polar p ∈ Metric.ball (0 : aW) 1 := by
    rw [mem_ball_zero_iff]
    change ‖p.1 • Proofs.lT.lO p.2‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp.1.1,
      Proofs.lT.amC, mul_one]
    exact hp.1.2
  have htarget (p : ℝ × ℝ) (hp : p ∈ O) : p ∈ polarCoord.target := ⟨hp.1.1, hp.2⟩
  have tRp : InjOn polar O := by
    intro p hp q hq heq
    apply polarCoord.symm.injOn (htarget p hp) (htarget q hq)
    apply Proofs.lT.bl5.symm.injective
    simpa only [Proofs.lT.d3o, polar] using heq
  have hN : N.Countable :=
    (show MapsTo polar N S from fun _ hp => hp.2).countable_of_injOn
      (tRp.mono inter_subset_left) hS
  have ajQ (p : ℝ × ℝ) (hp : p ∈ O \ N) :
      polar p ∈ Metric.ball (0 : aW) 1 \ S :=
    ⟨eLY p hp.1, fun hs => hp.2 ⟨hp.1, hs⟩⟩
  have hPC : Qo P K :=
    continuousOn_fst.mul ((hX.comp aA8.continuous.continuousOn hmem).inner (𝕜 := ℝ)
      (Proofs.lT.aDi.continuous.comp continuous_snd).continuousOn)
  have hQC : Qo Q K :=
    (hX.comp aA8.continuous.continuousOn hmem).inner (𝕜 := ℝ)
      (hτ.continuous.comp continuous_snd).continuousOn
  have hP (p : ℝ × ℝ) (hp : p ∈ O \ N) : Qr ℝ 1 P p :=
    contDiffAt_fst.mul (((hXi _ (ajQ p hp)).comp p aA8.contDiffAt).inner
      ℝ ((Proofs.lT.aDi.of_le (by simp)).comp contDiff_snd).contDiffAt)
  have hQ (p : ℝ × ℝ) (hp : p ∈ O \ N) : Qr ℝ 1 Q p :=
    ((hXi _ (ajQ p hp)).comp p aA8.contDiffAt).inner ℝ
      (hτ.comp contDiff_snd).contDiffAt
  have hD (p : ℝ × ℝ) (hp : p ∈ O \ N) :
      fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1) = p.1 * d (polar p) := by
    have hPr : fderiv ℝ P p (1, 0) =
        deriv (fun r : ℝ => c9t X r p.2) p.1 := by
      have h := ((hP p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      simpa +instances only [P, Function.comp_def, Function.uncurry_apply_pair, Prod.eta,
        id_eq] using! h.deriv.symm
    have hQr : fderiv ℝ Q p (0, 1) =
        deriv (fun t : ℝ => cHk X p.1 t) p.2 := by
      have h := ((hQ p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      simpa +instances only [Q, Function.comp_def, Function.uncurry_apply_pair, Prod.eta,
        id_eq] using! h.deriv.symm
    rw [hPr, hQr, jrV X (hXi _ (ajQ p hp)),
      jrW, hdiv _ (ajQ p hp)]
  have hOK : O =ᵐ[volume] K :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have fdE : ∀ᵐ p ∂volume.restrict K, p ∈ O := by
    rw [← Measure.restrict_congr_set hOK]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  let d0 := n7.indicator d
  have hd0 : Integrable d0 := hd.integrable_indicator measurableSet_closedBall
  have hp0 : Integrable (fun p => d0 (aqW.ad2 0 p))
      aqW.b95 :=
    (aqW.csr 0).integrable_comp_of_integrable (g := d0) hd0
  have hw0 : IntegrableOn (fun p : ℝ × ℝ => p.1 * d0 (polar p)) polarCoord.target := by
    have hh := (integrable_withDensity_iff_integrable_smul'
      (μ := volume.restrict polarCoord.target)
      (g := fun p => d0 (aqW.ad2 0 p))
      (measurable_fst.ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hp0
    apply hh.congr
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    simp only [ENNReal.toReal_ofReal hp.1.le, smul_eq_mul, aqW.ad2,
      zero_add, polar]
  have hWO : IntegrableOn (fun p : ℝ × ℝ => p.1 * d (polar p)) O := by
    apply (hw0.mono_set htarget).congr_fun _ (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    change p.1 * d0 (polar p) = p.1 * d (polar p)
    rw [show d0 (polar p) = d (polar p) from
      indicator_of_mem (Metric.ball_subset_closedBall (eLY p hp)) d]
  have hWI : IntegrableOn (fun p : ℝ × ℝ => p.1 * d (polar p)) K :=
    (integrableOn_congr_set_ae hOK).mp hWO
  have b90 : (fun p : ℝ × ℝ => fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1))
      =ᵐ[volume.restrict K] fun p => p.1 * d (polar p) := by
    filter_upwards [fdE, ae_restrict_of_ae (hN.ae_notMem volume)] with p hp hn
    exact hD p ⟨hp, hn⟩
  have hDI : IntegrableOn
      (fun p : ℝ × ℝ => fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1)) K :=
    hWI.congr b90.symm
  have afm := integral2_divergence_prod_of_hasFDerivAt_off_countable
    P Q (fderiv ℝ P) (fderiv ℝ Q) 0 (-π) 1 π N hN
    (by simpa only [uIcc_of_le zero_le_one, uIcc_of_le hπ] using hPC)
    (by simpa only [uIcc_of_le zero_le_one, uIcc_of_le hπ] using hQC)
    (by
      intro p hp
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one,
        min_eq_left hπ, max_eq_right hπ] at hp
      exact ((hP p hp).differentiableAt (by simp)).hasFDerivAt)
    (by
      intro p hp
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one,
        min_eq_left hπ, max_eq_right hπ] at hp
      exact ((hQ p hp).differentiableAt (by simp)).hasFDerivAt)
    (by simpa only [uIcc_of_le zero_le_one, uIcc_of_le hπ] using hDI)
  have hprod : (∫ r in (0 : ℝ)..1, ∫ θ in (-π)..π,
      fderiv ℝ P (r, θ) (1, 0) + fderiv ℝ Q (r, θ) (0, 1)) =
      ∫ p in K, fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1) := by
    simp only [intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le hπ,
      setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    exact (setIntegral_prod _ hDI).symm
  calc
    (∫ z in n7, d z) = ∫ p in K, p.1 * d (polar p) := by
      rw [Proofs.lT.e9F]
      exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioo_ae_eq_Icc)
    _ = ∫ p in K, fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1) :=
      integral_congr_ae b90.symm
    _ = _ := by
      rw [← hprod, afm]
      have fdF : (fun r : ℝ => Q (r, π)) = fun r : ℝ => Q (r, -π) := by
        funext r
        simp [Q, cHk, Proofs.lT.lO, Proofs.lT.aoc]
      rw [fdF, sub_self, zero_add]
      simp only [P, Function.uncurry_apply_pair, c9t,
        one_smul, one_mul, zero_mul, intervalIntegral.integral_zero, sub_zero]
end PoincareMT.ak2
end
section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ak2
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem tSk (x u v : Qa ℝ (Fin n)) :
    |g.jd x u v| ≤
      (g.jd x u u + g.jd x v v) / 2 := by
  have hpos (w : Qa ℝ (Fin n)) : 0 ≤ g.jd x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (g.pos x w hw).le
  have hp := hpos (u + v)
  have hm := hpos (u - v)
  simp only [map_add, add_apply, map_sub, sub_apply] at hp hm
  have hs : g.jd x v u = g.jd x u v := g.symm x v u
  rw [hs] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem ol3 (D : aO g)
    {F : aW → EuclideanSpace ℝ (Fin n)} {K U : Set aW}
    (hK : IsCompact K) (hU : IsOpen U) (hF : ContinuousOn F K)
    (hFs : ContDiffOn ℝ ∞ F U) {lam : aW → ℝ}
    (aq3 : ContinuousOn lam K) (gsN : ContDiffOn ℝ ∞ lam U)
    (abP : ∀ x ∈ U, 0 < lam x ∧
      xZ g F x = lam x • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hN : ∀ i j : Fin 2, IntegrableOn (fun x =>
      let B := cZH D F x (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)
      g.inner (F x) B B / lam x) (K ∩ U) volume) :
    IntegrableOn (fun x => -(∑ i : Fin 2, fderiv ℝ (fun y =>
      fderiv ℝ (fun z => Real.log (lam z)) y (EuclideanSpace.basisFun (Fin 2) ℝ i))
        x (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2) (K ∩ U) volume := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let N (i j : Fin 2) (x : aW) := cZH D F x (e i) (e j)
  let q (i j : Fin 2) (x : aW) :=
    g.jd (F x) (N i j x) (N i j x) / lam x
  let G := fun x => -(∑ i : Fin 2, fderiv ℝ (fun y =>
    fderiv ℝ (fun z => Real.log (lam z)) y (e i)) x (e i)) / 2
  have tSl : ContinuousOn (fun x => g.jd (F x)) K :=
    (contDiff_iff_contDiffAt.mpr g.afL).continuous.comp_continuousOn hF
  obtain ⟨a, C, ha, _hC, d7⟩ := Proofs.M03.fI5 hK tSl
    (fun x _ v hv => g.pos (F x) v hv)
  have hRC : ContinuousOn (fun x => h4E D (F x)) K :=
    (tRD D).comp_continuousOn hF
  obtain ⟨CR, hCR⟩ := hK.exists_bound_of_continuousOn hRC
  let B := max CR 0 / a ^ 2
  have arJ : IntegrableOn (fun x => B * lam x + (q 0 0 x + q 1 1 x) / 2 + q 0 1 x)
      (K ∩ U) volume :=
    (((aq3.const_mul B).integrableOn_compact hK).mono_set inter_subset_left).add
      (((hN 0 0).add (hN 1 1)).div_const 2) |>.add (hN 0 1)
  have hlog : ContDiffOn ℝ ∞ (fun z => Real.log (lam z)) U :=
    gsN.log (fun x hx => (abP x hx).1.ne')
  have hpartial (i : Fin 2) :
      ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun z => Real.log (lam z)) y (e i)) U :=
    (hlog.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
  have kJ (i : Fin 2) : ContinuousOn (fun x => fderiv ℝ (fun y =>
      fderiv ℝ (fun z => Real.log (lam z)) y (e i)) x (e i)) U :=
    ((hpartial i).fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn.clm_apply continuousOn_const
  have hGC : ContinuousOn G U :=
    ((continuousOn_finsetSum Finset.univ (fun i _ => kJ i)).neg).div_const 2
  have hKU : MeasurableSet (K ∩ U) := hK.measurableSet.inter hU.measurableSet
  apply arJ.mono' ((hGC.mono inter_subset_right).aestronglyMeasurable hKU)
  filter_upwards [ae_restrict_mem hKU] with x hx
  let u := fderiv ℝ F x (e 0)
  let v := fderiv ℝ F x (e 1)
  have h4I := (abP x hx.2).1
  have hcol (i : Fin 2) : ‖fderiv ℝ F x (e i)‖ ^ 2 ≤ lam x / a := by
    have he : g.jd (F x) (fderiv ℝ F x (e i))
        (fderiv ℝ F x (e i)) = lam x := by
      have hh := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i i) (abP x hx.2).2
      simpa +instances only [xZ, mfderiv_eq_fderiv, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] using! hh
    apply (le_div_iff₀ ha).mpr
    simpa only [he, mul_comm] using (d7 x hx.1 (fderiv ℝ F x (e i))).1
  have k2L : |D.jW (F x) u v u v| / lam x ≤ B * lam x := by
    have hb0 : 0 ≤ max CR 0 := le_max_right _ _
    have kq := tRE D (F x) u v
    have hcoef : h4E D (F x) ≤ max CR 0 :=
      (le_abs_self _).trans ((hCR x hx.1).trans (le_max_left _ _))
    have c9y : ‖u‖ ^ 2 ≤ lam x / a := hcol 0
    have dzN : ‖v‖ ^ 2 ≤ lam x / a := hcol 1
    have hnorm : |D.jW (F x) u v u v| ≤
        max CR 0 * (lam x / a) * (lam x / a) :=
      kq.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖u‖)) (sq_nonneg ‖v‖)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left c9y hb0) dzN
            (sq_nonneg ‖v‖) (mul_nonneg hb0 (div_nonneg h4I.le ha.le))))
    calc
      _ ≤ (max CR 0 * (lam x / a) * (lam x / a)) / lam x :=
        div_le_div_of_nonneg_right hnorm h4I.le
      _ = _ := by dsimp only [B]; field_simp
  have hpos (w : EuclideanSpace ℝ (Fin n)) : 0 ≤ g.jd (F x) w w :=
    (mul_nonneg ha.le (sq_nonneg ‖w‖)).trans (d7 x hx.1 w).1
  have hpair : |g.jd (F x) (N 0 0 x) (N 1 1 x)| / lam x ≤
      (q 0 0 x + q 1 1 x) / 2 := by
    calc
      _ ≤ ((g.jd (F x) (N 0 0 x) (N 0 0 x) +
          g.jd (F x) (N 1 1 x) (N 1 1 x)) / 2) / lam x :=
        div_le_div_of_nonneg_right (tSk (F x) (N 0 0 x) (N 1 1 x))
          h4I.le
      _ = _ := by dsimp only [q]; ring
  have hG := tRK D hU hx.2 hFs gsN
    (fun y hy => (abP y hy).1) (fun y hy => (abP y hy).2)
  change G x = (D.jW (F x) u v u v +
    g.jd (F x) (N 0 0 x) (N 1 1 x) -
    g.jd (F x) (N 0 1 x) (N 0 1 x)) / lam x at hG
  change ‖G x‖ ≤ B * lam x + (q 0 0 x + q 1 1 x) / 2 + q 0 1 x
  rw [Real.norm_eq_abs, hG, abs_div, abs_of_pos h4I]
  calc
    _ ≤ (|D.jW (F x) u v u v| +
        |g.jd (F x) (N 0 0 x) (N 1 1 x)| +
        |g.jd (F x) (N 0 1 x) (N 0 1 x)|) / lam x :=
      div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) h4I.le
    _ = |D.jW (F x) u v u v| / lam x +
        |g.jd (F x) (N 0 0 x) (N 1 1 x)| / lam x + q 0 1 x := by
      rw [abs_of_nonneg (hpos (N 0 1 x))]
      dsimp only [q]
      ring
    _ ≤ _ := add_le_add (add_le_add k2L hpair) le_rfl
end PoincareMT.ak2
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {h : RiemannianMetric 2 aW}
noncomputable def d5W (D : aO g)
    (Ds : aO h) (f : aW → M) (x u v : aW) :
    Qk (𝓡 n) (f x) :=
  h4q D f x u v -
    mfderiv (𝓡 2) (𝓡 n) f x (ak2.ajw Ds x u v)
theorem k2o
    (D : aO g) (Ds : aO h)
    {gE : RiemannianMetric n (Qa ℝ (Fin n))}
    (DE : aO gE) (p : M)
    {f : aW → M} {U : Set aW} (hU : IsOpen U)
    (hf : Qf (𝓡 2) (𝓡 n) ∞ f U) {x : aW} (hx : x ∈ U)
    (hsource : f x ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (d7 : ∀ᶠ y in 𝓝 ((chartAt (Qa ℝ (Fin n)) p) (f x)),
      ∀ a b : Qa ℝ (Fin n),
        gE.inner y a b = g.inner ((chartAt (Qa ℝ (Fin n)) p).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm y a)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm y b))
    (u v : aW) :
    d5W D Ds f x u v =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm
        ((chartAt (Qa ℝ (Fin n)) p) (f x))
        (ak2.ayE DE Ds
          ((chartAt (Qa ℝ (Fin n)) p) ∘ f) x u v) := by
  let c := chartAt (Qa ℝ (Fin n)) p
  have hfx := ((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdf (a : aW) : mfderiv (𝓡 2) (𝓡 n) f x a =
      mfderiv (𝓡 n) (𝓡 n) c.symm (c (f x)) (fderiv ℝ (c ∘ f) x a) := by
    rw [← h4k p hfx hsource a]
    have he := Proofs.M09.aUn p
      (fderiv ℝ (c ∘ f) x a) (c (f x)) (c.map_source hsource)
    rw [show (chartAt (EuclideanSpace ℝ (Fin n)) p).symm (c (f x)) = f x from
      c.left_inv hsource] at he
    exact he
  unfold d5W
  rw [ak2.k2l D DE p hU hf hx hsource d7, hdf]
  simpa +instances only [ak2.ayE, c] using!
    ((mfderiv (𝓡 n) (𝓡 n) c.symm (c (f x))).map_sub
      (ak2.a5a DE (c ∘ f) x u v)
      (fderiv ℝ (c ∘ f) x (ak2.ajw Ds x u v))).symm
theorem tRd
    (D : aO g) (Ds : aO h)
    (f : aW → M) {x : aW} {c : aW → ℝ}
    (abP : ∀ᶠ y in 𝓝 x, ∀ i j : Fin 2,
      h.inner y (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) = if i = j then c y else 0) :
    (∑ i : Fin 2, d5W D Ds f x
      (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) = b91 D f x := by
  simp only [d5W, Finset.sum_sub_distrib,
    ← map_sum, ak2.tRe Ds abP, map_zero, sub_zero]
  exact (olD D f x).symm
end PoincareMT
end
section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace PoincareMT.avb
local notation "E" => EuclideanSpace ℝ (Fin 2)
private theorem t49 {R : ℝ} (hR : 0 < R) (x : E) :
    let r := fun n : ℕ => R * (1 / 2 : ℝ) ^ n
    let S := fun n : ℕ => closedBall x (r n) \ closedBall x (r (n + 1))
    (∀ n, 0 < r n ∧ r n ≤ R) ∧
      Pairwise (fun n m => Disjoint (S n) (S m)) ∧ (⋃ n, S n) = closedBall x R \ {x} := by
  classical
  dsimp only
  let q : ℝ := 1 / 2
  let r := fun n : ℕ => R * q ^ n
  let S := fun n : ℕ => closedBall x (r n) \ closedBall x (r (n + 1))
  change (∀ n, 0 < r n ∧ r n ≤ R) ∧
    Pairwise (fun n m => Disjoint (S n) (S m)) ∧ (⋃ n, S n) = closedBall x R \ {x}
  have hq : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hr (n : ℕ) : 0 < r n := mul_pos hR (pow_pos hq n)
  have hmono : Antitone r := by
    intro n m hnm
    apply mul_le_mul_of_nonneg_left _ hR.le
    exact pow_le_pow_of_le_one hq.le hq1.le hnm
  have hrR (n : ℕ) : r n ≤ R := by simpa only [r, pow_zero, mul_one] using hmono (Nat.zero_le n)
  refine ⟨fun n => ⟨hr n, hrR n⟩, ?_, ?_⟩
  · intro n m hnm
    have hd (i j : ℕ) (hij : i < j) : Disjoint (S i) (S j) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      exact hz.2 (closedBall_subset_closedBall (hmono (Nat.succ_le_of_lt hij)) hz'.1)
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · exact hd n m hlt
    · exact (hd m n hgt).symm
  · ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      refine ⟨closedBall_subset_closedBall (hrR n) hn.1, ?_⟩
      intro hz
      have hzx : z = x := Set.mem_singleton_iff.mp hz
      exact hn.2 (hzx ▸ mem_closedBall_self (hr (n + 1)).le)
    · intro hz
      have hdist : 0 < dist z x := dist_pos.mpr (by simpa using hz.2)
      have hratio : dist z x / R ≤ 1 := (div_le_one hR).mpr (mem_closedBall.mp hz.1)
      obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hdist hR) hratio hq hq1
      apply mem_iUnion.mpr
      refine ⟨n, mem_closedBall.mpr ?_, ?_⟩
      · have hh := (div_le_iff₀ hR).mp hn'
        simpa only [r, mul_comm] using hh
      · intro hball
        have hh := (lt_div_iff₀ hR).mp hn
        have hd := mem_closedBall.mp hball
        dsimp only [r] at hd
        nlinarith only [hh, hd]
private theorem t5a {R α σ : ℝ} (hR : 0 < R) (n : ℕ) :
    (R * (1 / 2 : ℝ) ^ (n + 1)) ^ (-α) *
        (R * (1 / 2 : ℝ) ^ n) ^ σ =
      (R ^ (σ - α) * (1 / 2 : ℝ) ^ (-α)) *
        ((1 / 2 : ℝ) ^ (σ - α)) ^ n := by
  have hq : 0 < (1 / 2 : ℝ) := by norm_num
  rw [pow_succ, ← mul_assoc, Real.mul_rpow (mul_nonneg hR.le (pow_nonneg hq.le _)) hq.le,
    mul_right_comm, ← Real.rpow_add (mul_pos hR (pow_pos hq n))]
  rw [show -α + σ = σ - α by ring, Real.mul_rpow hR.le (pow_nonneg hq.le n)]
  have hp : ((1 / 2 : ℝ) ^ n) ^ (σ - α) = ((1 / 2 : ℝ) ^ (σ - α)) ^ n := by
    rw [← Real.rpow_natCast_mul hq.le, mul_comm (n : ℝ), Real.rpow_mul hq.le,
      Real.rpow_natCast]
  rw [hp]
  ring
theorem t5b {R α σ C : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hασ : α < σ) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∀ (x : E) (F : E → ℝ), Integrable F → (∀ z, 0 ≤ F z) →
      (∀ r : ℝ, 0 < r → r ≤ R → (∫ z in closedBall x r, F z) ≤ C * r ^ σ) →
      IntegrableOn (fun z => ‖z - x‖ ^ (-α) * F z) (closedBall x R) ∧
      (∫ z in closedBall x R, ‖z - x‖ ^ (-α) * F z) ≤ K := by
  classical
  let q : ℝ := (1 / 2 : ℝ) ^ (σ - α)
  let B := C * (R ^ (σ - α) * (1 / 2 : ℝ) ^ (-α))
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hασ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsum : Summable (fun n : ℕ => B * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left B
  refine ⟨B * (1 - q)⁻¹, mul_nonneg hB (inv_nonneg.mpr (sub_pos.mpr hq1).le), ?_⟩
  intro x F hF hF0 avF
  let r := fun n : ℕ => R * (1 / 2 : ℝ) ^ n
  let S := fun n : ℕ => closedBall x (r n) \ closedBall x (r (n + 1))
  let G := fun z : E => ‖z - x‖ ^ (-α) * F z
  obtain ⟨hr, hdisjoint, hcover⟩ := t49 hR x
  change (∀ n, 0 < r n ∧ r n ≤ R) at hr
  change Pairwise (fun n m => Disjoint (S n) (S m)) at hdisjoint
  change (⋃ n, S n) = closedBall x R \ {x} at hcover
  have hS (n : ℕ) : MeasurableSet (S n) :=
    isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
  have hG0 (z : E) : 0 ≤ G z := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hF0 z)
  have hmeas : AEStronglyMeasurable G volume :=
    (by fun_prop : Measurable (fun z : E => ‖z - x‖ ^ (-α))).aestronglyMeasurable.mul hF.1
  have hpoint (n : ℕ) (z : E) (hz : z ∈ S n) :
      G z ≤ (r (n + 1)) ^ (-α) * F z := by
    have hd : r (n + 1) < ‖z - x‖ := by
      simpa only [mem_closedBall, dist_eq_norm, not_le] using hz.2
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (hr (n + 1)).1 hd.le (neg_nonpos.mpr hα.le)) (hF0 z)
  have hGi (n : ℕ) : IntegrableOn G (S n) := by
    apply ((hF.const_mul ((r (n + 1)) ^ (-α))).integrableOn).mono' hmeas.restrict
    filter_upwards [ae_restrict_mem (hS n)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
    exact hpoint n z hz
  have hbound (n : ℕ) : (∫ z in S n, G z) ≤ B * q ^ n := by
    calc
      _ ≤ ∫ z in S n, (r (n + 1)) ^ (-α) * F z :=
        integral_mono_ae (hGi n) ((hF.const_mul _).integrableOn)
          (ae_restrict_of_forall_mem (hS n) (hpoint n))
      _ = (r (n + 1)) ^ (-α) * ∫ z in S n, F z := integral_const_mul _ _
      _ ≤ (r (n + 1)) ^ (-α) * ∫ z in closedBall x (r n), F z := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hr (n + 1)).1.le _)
        exact setIntegral_mono_set hF.integrableOn (ae_of_all _ hF0) sdiff_subset.eventuallyLE
      _ ≤ (r (n + 1)) ^ (-α) * (C * (r n) ^ σ) :=
        mul_le_mul_of_nonneg_left (avF _ (hr n).1 (hr n).2)
          (Real.rpow_nonneg (hr (n + 1)).1.le _)
      _ = C * ((r (n + 1)) ^ (-α) * (r n) ^ σ) := by ring
      _ = B * q ^ n := by rw [t5a hR]; exact (mul_assoc _ _ _).symm
  have hnorm (n : ℕ) : (∫ z in S n, ‖G z‖) = ∫ z in S n, G z := by
    apply integral_congr_ae
    filter_upwards [] with z
    exact Real.norm_of_nonneg (hG0 z)
  have oqC : Summable (fun n : ℕ => ∫ z in S n, G z) :=
    hsum.of_nonneg_of_le (fun _ => integral_nonneg hG0) hbound
  have oqD : IntegrableOn G (⋃ n, S n) := by
    apply integrableOn_iUnion_of_summable_integral_norm hGi
    simpa only [hnorm] using oqC
  have heq : (⋃ n, S n) =ᵐ[volume] closedBall x R := by
    rw [hcover]
    exact sdiff_null_ae_eq_self (measure_singleton x)
  have hball : IntegrableOn G (closedBall x R) :=
    (integrableOn_congr_set_ae heq).mp oqD
  refine ⟨hball, ?_⟩
  calc
    (∫ z in closedBall x R, G z) = ∫ z in ⋃ n, S n, G z :=
      setIntegral_congr_set heq.symm
    _ = ∑' n : ℕ, ∫ z in S n, G z := integral_iUnion hS hdisjoint oqD
    _ ≤ ∑' n : ℕ, B * q ^ n := oqC.tsum_le_tsum hbound hsum
    _ = B * (1 - q)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
end PoincareMT.avb
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal Matrix.Norms.Elementwise
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem tXT
    (g : RiemannianMetric n M) {f : aW → M} {s : Set aW} {z : aW}
    (hs : s ∈ 𝓝 z) (hf : Ql (𝓡 2) (𝓡 n) f z) (C : ℝ≥0)
    (zO : ∀ x ∈ s, ∀ y ∈ s, g.edist (f x) (f y) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖) (v : aW) :
    g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z v) ≤ 2 * C * ‖v‖ := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qk (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Jb (Qa ℝ (Fin n))
      (Qk (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  let e := chartAt (Qa ℝ (Fin n)) (f z)
  have he : e.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_chart _
  have hx : f z ∈ e.source := mem_chart_source _ _
  let oF := M40.bzU e he hx
  have alb : f z ∈ oF.source := by
    simpa only [oF, M40.cOO] using hx
  obtain ⟨R, hR, _, _, yI⟩ :=
    M40.dxO e he hx
      contMDiffOn_chart contMDiffOn_chart_symm 2 (by norm_num)
  have hfl : LipschitzOnWith C f s := by
    intro x hx y hy
    change g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y
    simpa only [edist_dist, dist_eq_norm] using zO x hx y hy
  let U := (s ∩ f ⁻¹' oF.source) ∩ (oF ∘ f) ⁻¹' ball (oF (f z)) R
  have hU : U ∈ 𝓝 z := inter_mem
    (inter_mem hs (hf.continuousAt.preimage_mem_nhds (oF.open_source.mem_nhds alb)))
    (((oF.continuousAt alb).comp hf.continuousAt).preimage_mem_nhds (ball_mem_nhds _ hR))
  have hlocal : LipschitzOnWith (2 * C) (oF ∘ f) U := by
    apply yI.comp (hfl.mono (fun _ hu => hu.1.1))
    intro y hy
    exact ⟨oF (f y), hy.2, oF.left_inv hy.1.2⟩
  have hD : ‖fderiv ℝ (oF ∘ f) z‖ ≤ 2 * (C : ℝ) := by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
      norm_fderiv_le_of_lipschitzOn ℝ hU hlocal
  have tXU : Ql (𝓡 n) 𝓘(ℝ, Qk (𝓡 n) (f z)) oF (f z) :=
    ((M40.dxN e he hx contMDiffOn_chart).contMDiffAt
      (oF.open_source.mem_nhds alb)).mdifferentiableAt (by simp)
  have hident : fderiv ℝ (oF ∘ f) z v = mfderiv (𝓡 2) (𝓡 n) f z v := by
    calc
      _ = NormedSpace.fromTangentSpace (oF (f z))
          (mfderiv (𝓡 2) 𝓘(ℝ, Qk (𝓡 n) (f z)) (oF ∘ f) z v) := by
        rw [mfderiv_eq_fderiv]
        rfl
      _ = NormedSpace.fromTangentSpace (oF (f z))
          (mfderiv (𝓡 n) 𝓘(ℝ, Qk (𝓡 n) (f z)) oF (f z)
            (mfderiv (𝓡 2) (𝓡 n) f z v)) := by rw [mfderiv_comp z tXU hf]; rfl
      _ = _ := M40.eID e he hx _
  have hnorm : g.cV (f z) (mfderiv (𝓡 2) (𝓡 n) f z v) =
      ‖mfderiv (𝓡 2) (𝓡 n) f z v‖ := by
    simpa only [RiemannianMetric.cV] using!
      (norm_eq_sqrt_real_inner (mfderiv (𝓡 2) (𝓡 n) f z v)).symm
  rw [hnorm, ← hident]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg v))
theorem oof {M : Type u} [Qc M] [T2Space M]
    [Qe lQ M] [Qi (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {γ : yW (M := M)}
    (D : aok g γ) :
    ∀ᵐ z ∂volume.restrict n7,
      ‖xZ g D.map z‖ ≤ (2 * D.axD) ^ 2 := by
  let : Bundle.RiemannianBundle (Qk (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let C : ℝ≥0 := ⟨D.axD, D.aLK⟩
  have hC : ENNReal.ofReal D.axD = (C : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal D.aLK
  have aaW : ∀ᵐ z ∂volume, z ∉ sphere (0 : aW) 1 :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : aW) 1)
  filter_upwards [ae_restrict_of_ae D.beY,
    ae_restrict_of_ae aaW, ae_restrict_mem (isClosed_closedBall.measurableSet)]
      with z hdiff hn hz
  have hlt : ‖z‖ < 1 :=
    (lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz)).resolve_right
      (fun heq => hn (mem_sphere_zero_iff_norm.mpr heq))
  have hnhds : n7 ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)) ball_subset_closedBall
  have hbound (v : aW) : ‖mfderiv (𝓡 2) (𝓡 3) D.map z v‖ ≤
      2 * D.axD * ‖v‖ := by
    have hh := tXT g hnhds (hdiff hz) C
      (fun x hx y hy => by
        simpa only [hC] using D.bZR ⟨x, hx⟩ ⟨y, hy⟩) v
    have heq : g.cV (D.map z) (mfderiv (𝓡 2) (𝓡 3) D.map z v) =
        ‖mfderiv (𝓡 2) (𝓡 3) D.map z v‖ := by
      simpa only [RiemannianMetric.cV] using!
        (norm_eq_sqrt_real_inner (mfderiv (𝓡 2) (𝓡 3) D.map z v)).symm
    rw [heq] at hh
    exact hh
  apply (Matrix.norm_le_iff (sq_nonneg (2 * D.axD))).mpr
  intro i j
  change ‖inner ℝ (mfderiv (𝓡 2) (𝓡 3) D.map z (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (mfderiv (𝓡 2) (𝓡 3) D.map z (EuclideanSpace.basisFun (Fin 2) ℝ j))‖ ≤ _
  have hi := hbound (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hj := hbound (EuclideanSpace.basisFun (Fin 2) ℝ j)
  rw [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one] at hi hj
  calc
    _ ≤ ‖mfderiv (𝓡 2) (𝓡 3) D.map z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ *
        ‖mfderiv (𝓡 2) (𝓡 3) D.map z (EuclideanSpace.basisFun (Fin 2) ℝ j)‖ :=
      norm_inner_le_norm _ _
    _ ≤ (2 * D.axD) * (2 * D.axD) :=
      mul_le_mul hi hj (norm_nonneg _) (mul_nonneg (by norm_num) D.aLK)
    _ = _ := (pow_two _).symm
end PoincareMT
end
section
open Set Metric MeasureTheory
open scoped Topology ContDiff Convolution SchwartzMap InnerProductSpace LineDeriv
namespace PoincareMT.aqW
private theorem on6 {r : ℝ} (hr : 0 < r) (x : aW) :
    Qw (fun z => a2Q r (x - z)) := by
  apply HasCompactSupport.intro (isCompact_closedBall x r)
  intro z hz
  by_contra hne
  apply hz
  rw [mem_closedBall_iff_norm']
  exact mem_closedBall_zero_iff.mp (gs3 hr hne)
private noncomputable def k3I {r : ℝ} (hr : 0 < r) (x : aW) :
    𝓢(aW, ℝ) :=
  (on6 hr x).toSchwartzMap
    ((eqf r).comp (by fun_prop))
private noncomputable def tXB {r : ℝ} (hr : 0 < r)
    (x : aW) (i : Fin 2) : 𝓢(aW, ℝ) :=
  ((on6 hr x).mul_left
    (f := fun z : aW => (x i - z i) / r)).toSchwartzMap
      ((by fun_prop : ContDiff ℝ ∞ (fun z : aW => (x i - z i) / r)).mul
        ((eqf r).comp (by fun_prop)))
private theorem tXC {r : ℝ} (hr : 0 < r) (x z v : aW) :
    fderiv ℝ (k3I hr x) z v = -fderiv ℝ (a2Q r) (x - z) v := by
  have hk : Qq ℝ (a2Q r) (x - z) :=
    ((eqf r).differentiable (by simp)) (x - z)
  have ha : Ja (fun y : aW => x - y)
      (0 - ContinuousLinearMap.id ℝ aW) z :=
    (hasFDerivAt_const x z).sub (hasFDerivAt_id z)
  have hd := hk.hasFDerivAt.comp z ha
  change HasFDerivAt (k3I hr x) _ z at hd
  rw [hd.fderiv]
  simp
theorem onF
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    {r : ℝ} (hr : 0 < r) (x : aW) (i : Fin 2) :
    fderiv ℝ (a7L u r) x (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      ∫ z, a2Q r (x - z) * d i z := by
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hk := eqf r
  have hc := h5v hr
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu
    (hk.of_le (by simp)) x
  change HasFDerivAt (a7L u r) _ x at hd
  have hint := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR aW) hu
    (hk.continuous_fderiv (by simp)) x
  rw [hd.fderiv, convolution, ContinuousLinearMap.integral_apply hint]
  change (∫ z, u z * fderiv ℝ (a2Q r) (x - z)
    (EuclideanSpace.basisFun (Fin 2) ℝ i)) = _
  have h := hw i (k3I hr x)
  rw [bFo.bLz] at h
  simp only [tXC, mul_neg, integral_neg, neg_neg] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with z
  change d i z * a2Q r (x - z) = _
  ring
theorem tWA
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    {r : ℝ} (hr : 0 < r) (x : aW) :
    Qh (fun s => a7L u s x)
      (-(∫ z, a2Q r (x - z) *
        ∑ i : Fin 2, ((x i - z i) / r) * d i z)) r := by
  let φ := tXB hr x
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num)
  apply (tXD hu hr x).congr_deriv
  change (∫ z, u z * ∑ i : Fin 2, fderiv ℝ (φ i) z (b i)) = _
  have hi (i : Fin 2) : Integrable (fun z => u z * fderiv ℝ (φ i) z (b i)) := by
    exact (Lp.memLp u).integrable_mul ((∂_{b i} (φ i)).memLp 2 volume)
  have hj (i : Fin 2) : Integrable (fun z => d i z * φ i z) :=
    (Lp.memLp (d i)).integrable_mul ((φ i).memLp 2 volume)
  have heq (i : Fin 2) :
      (∫ z, u z * fderiv ℝ (φ i) z (b i)) = -(∫ z, d i z * φ i z) := by
    have h := hw i (φ i)
    rw [bFo.bLz] at h
    dsimp only [b]
    linarith only [h]
  simp only [Fin.sum_univ_two, mul_add]
  rw [integral_add (hi 0) (hi 1), heq 0, heq 1, ← neg_add, ← integral_add (hj 0) (hj 1)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  change d 0 z * (((x 0 - z 0) / r) * a2Q r (x - z)) +
    d 1 z * (((x 1 - z 1) / r) * a2Q r (x - z)) = _
  ring
end PoincareMT.aqW
end
section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff intervalIntegral
namespace PoincareMT
private theorem t0X
    {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {u : ℕ → Lp ℝ 2 (volume.restrict (Icc a b))}
    {u0 : Lp ℝ 2 (volume.restrict (Icc a b))}
    (hu : Tendsto u atTop (𝓝 u0)) :
    Tendsto (fun n => ∫ x in s..t, u n x) atTop (𝓝 (∫ x in s..t, u0 x)) := by
  have aj4 {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      Tendsto (fun n => ∫ x in s..t, u n x) atTop
        (𝓝 (∫ x in s..t, u0 x)) := by
    let mu := volume.restrict (Icc a b)
    have hfin : mu (Ioc s t) ≠ ⊤ := measure_ne_top _ _
    have hpair (v : Lp ℝ 2 mu) :
        ⟪indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ), v⟫_ℝ =
          ∫ x in s..t, v x := by
      rw [L2.inner_indicatorConstLp_one, intervalIntegral.integral_of_le hst]
      rw [Measure.restrict_restrict_of_subset (show Ioc s t ⊆ Icc a b from
        fun x hx => ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩)]
    have hconv : Tendsto (fun n =>
        ⟪indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ), u n⟫_ℝ) atTop
        (𝓝 ⟪indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℝ), u0⟫_ℝ) :=
      tendsto_const_nhds.inner hu
    simpa only [hpair] using hconv
  rcases le_total s t with hst | hts
  · exact aj4 hs ht hst
  · simpa only [← intervalIntegral.integral_symm] using (aj4 ht hs hts).neg
theorem oo7
    {a b : ℝ} (hab : a < b) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Qg ℝ 1 (f n))
    (u d : ℕ → Lp ℝ 2 (volume.restrict (Icc a b)))
    (u0 d0 : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hu : ∀ n, u n =ᵐ[volume.restrict (Icc a b)] f n)
    (hd : ∀ n, d n =ᵐ[volume.restrict (Icc a b)] deriv (f n))
    (hu0 : Tendsto u atTop (𝓝 u0)) (hd0 : Tendsto d atTop (𝓝 d0)) :
    ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v a b ∧
      v =ᵐ[volume.restrict (Icc a b)] u0 ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        v t - v s = ∫ x in s..t, d0 x := by
  obtain ⟨σ, hσ, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hu0).exists_seq_tendsto_ae
  have adD : ∀ᵐ x ∂volume.restrict (Icc a b),
      Tendsto (fun n => f (σ n) x) atTop (𝓝 (u0 x)) := by
    filter_upwards [hpoint, ae_all_iff.mpr hu] with x hx hux
    exact hx.congr (fun n => hux (σ n))
  have hvol : volume (Icc a b) ≠ 0 := by
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨c, hc, hfc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol adD
  have b9S : IntegrableOn d0 (Icc a b) volume :=
    MemLp.integrable (by norm_num) (Lp.memLp d0)
  have k4m {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      IntervalIntegrable d0 volume s t :=
    (b9S.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
  let v : ℝ → ℝ := fun t => u0 c + ∫ x in c..t, d0 x
  have jeO (t : ℝ) (ht : t ∈ Icc a b) :
      Tendsto (fun n => f (σ n) t) atTop (𝓝 (v t)) := by
    have fJc := (t0X hc ht hd0).comp hσ.tendsto_atTop
    have avp (n : ℕ) : f (σ n) c + (∫ x in c..t, d (σ n) x) = f (σ n) t := by
      have heq : (∫ x in c..t, d (σ n) x) = ∫ x in c..t, deriv (f (σ n)) x := by
        apply intervalIntegral.integral_congr_ae_restrict
        exact ae_restrict_of_ae_restrict_of_subset
          ((uIoc_subset_uIcc).trans (uIcc_subset_Icc hc ht)) (hd (σ n))
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt]
      · ring
      · intro x _
        exact ((hf (σ n)).differentiable one_ne_zero x).hasDerivAt
      · exact ((hf (σ n)).continuous_deriv (by norm_num)).intervalIntegrable c t
    exact (hfc.add fJc).congr avp
  refine ⟨v, ?_, ?_, ?_⟩
  · have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => u0 c) a b :=
      contDiffOn_const.absolutelyContinuousOnInterval
    exact hconst.add
      ((k4m ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩).absolutelyContinuousOnInterval_intervalIntegral
        (by simpa only [uIcc_of_le hab.le] using hc))
  · filter_upwards [adD, ae_restrict_mem measurableSet_Icc] with t hft ht
    exact tendsto_nhds_unique (jeO t ht) hft
  · intro s hs t ht
    dsimp only [v]
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (k4m hc ht) (k4m hc hs)]
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff LineDeriv
universe u v
namespace PoincareMT.aLT
def restrict_map {M : Type u} {N : ℕ} {e : M → Qa ℝ (Fin N)}
    {S T : Set aW} (F : atO e S) (hTS : T ⊆ S) :
    atO e T where
  value := F.value
  derivative := F.derivative
  bmw K hK hKT := F.bmw K hK (hKT.trans hTS)
  a0B i K hK hKT := F.a0B i K hK (hKT.trans hTS)
  aUg φ hc hs i j := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ i
    have hleft (V : Set aW) (hV : tsupport φ ⊆ V) :
        (∫ z in V, φ z * F.derivative i z j) = ∫ z, φ z * F.derivative i z j :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hV hm)), zero_mul])
    have hright (V : Set aW) (hV : tsupport φ ⊆ V) :
        (∫ z in V, fderiv ℝ φ z b * e (F.value z) j) =
          ∫ z, fderiv ℝ φ z b * e (F.value z) j :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun hm => hz (hV hm)), zero_apply, zero_mul])
    have hw := F.aUg φ hc (hs.trans hTS) i j
    rw [hleft S (hs.trans hTS), hright S (hs.trans hTS)] at hw
    rw [hleft T hs, hright T hs]
    exact hw
def jsY {M : Type u} {N : ℕ} {e : M → Qa ℝ (Fin N)}
    {S : Set aW} (F : atO e S) (q : aW → M)
    (hq : (fun z => e (q z)) =ᵐ[volume.restrict S] fun z => e (F.value z)) :
    atO e S where
  value := q
  derivative := F.derivative
  bmw K hK hKS := (F.bmw K hK hKS).ae_eq
    (ae_restrict_of_ae_restrict_of_subset hKS hq.symm)
  a0B := F.a0B
  aUg φ hc hs i j := by
    rw [F.aUg φ hc hs i j]
    congr 1
    apply integral_congr_ae
    filter_upwards [hq] with z hz
    rw [hz]
theorem jsF {M : Type u} {M' : Type v} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {e' : M' → Qa ℝ (Fin N)}
    {S : Set aW} (hS : IsOpen S) (F : atO e S)
    (G : atO e' S)
    (heq : (fun z => e (F.value z)) =ᵐ[volume.restrict S]
      fun z => e' (G.value z)) (i : Fin 2) :
    F.derivative i =ᵐ[volume.restrict S] G.derivative i := by
  have t1G (j : Fin N) : LocallyIntegrableOn (fun z => F.derivative i z j) S volume := by
    apply (locallyIntegrableOn_iff hS.isLocallyClosed).mpr
    intro K hKS hK
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact ((F.a0B i K hK hKS).eval_piLp j).integrable (by norm_num)
  have t1H (j : Fin N) : LocallyIntegrableOn (fun z => G.derivative i z j) S volume := by
    apply (locallyIntegrableOn_iff hS.isLocallyClosed).mpr
    intro K hKS hK
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact ((G.a0B i K hK hKS).eval_piLp j).integrable (by norm_num)
  have hj (j : Fin N) : ∀ᵐ z ∂volume, z ∈ S →
      F.derivative i z j - G.derivative i z j = 0 := by
    apply hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((t1G j).sub (t1H j))
    intro ψ hψ hc hs
    let φ : 𝓢(aW, ℝ) := hc.toSchwartzMap hψ
    have hwF := F.aUg φ hc hs i j
    have hwG := G.aUg φ hc hs i j
    have hright : (∫ z in S, fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) *
        e (F.value z) j) =
      ∫ z in S, fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e' (G.value z) j := by
      apply integral_congr_ae
      filter_upwards [heq] with z hz
      rw [hz]
    have hleft : (∫ z in S, φ z * F.derivative i z j) =
        ∫ z in S, φ z * G.derivative i z j := by rw [hwF, hwG, hright]
    calc
      _ = ∫ z in S, φ z * F.derivative i z j - φ z * G.derivative i z j := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
          rw [show φ z = 0 from image_eq_zero_of_notMem_tsupport (fun hm => hz (hs hm))]
          simp only [zero_mul, sub_self])]
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          change ψ z * (F.derivative i z j - G.derivative i z j) =
            ψ z * F.derivative i z j - ψ z * G.derivative i z j
          ring
      _ = 0 := by
        rw [integral_sub (F.eL6 φ hc hs i j)
          (G.eL6 φ hc hs i j), hleft, sub_self]
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hj), ae_restrict_mem hS.measurableSet]
    with z hz hzs
  ext j
  exact sub_eq_zero.mp (hz j hzs)
end PoincareMT.aLT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Topology SchwartzMap LineDeriv InnerProductSpace ContDiff NNReal
  BoundedContinuousFunction
namespace PoincareMT
open bOV b99 bFo
theorem tZm {f : aW → ℝ} {C : ℝ≥0}
    (hf : Qx C f) (aCX : MemLp f 2 volume) {ε : ℝ} (hε : 0 < ε)
    (x : aW) : |aW5 hε (aCX.toLp f) x - f x| ≤ C * ε := by
  rw [ooM hε hf.continuous aCX x]
  have hi : Integrable (fun y => aKO hε y * |f (x - y) - f x|) volume :=
    gte hε
      ((hf.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).abs
  calc
    |∫ y, aKO hε y * (f (x - y) - f x)| ≤
        ∫ y, aKO hε y * |f (x - y) - f x| := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (d57 hε _)] using
        norm_integral_le_integral_norm (fun y => aKO hε y * (f (x - y) - f x))
    _ ≤ ∫ y : aW, aKO hε y * (C * ε) := by
      apply integral_mono hi ((d58 hε).mul_const _)
      intro y
      by_cases hy : aKO hε y = 0
      · simp only [hy, zero_mul, le_refl]
      · apply mul_le_mul_of_nonneg_left _ (d57 hε y)
        have hbound : |f (x - y) - f x| ≤ C * ‖y‖ := by
          simpa only [dist_eq_norm, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using
            hf.dist_le_mul (x - y) x
        exact hbound.trans (mul_le_mul_of_nonneg_left
          (h5A hε hy) C.coe_nonneg)
    _ = C * ε := by rw [integral_mul_const, eMf, one_mul]
private theorem tZn {f : aW → ℝ} {C : ℝ≥0}
    (hf : Qx C f) (hs : Qw f) (i : Fin 2) :
    MemLp (fun x => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 2) ℝ i)) 2 volume := by
  apply (hs.fderiv_apply ℝ _).memLp_of_bound
    (measurable_fderiv_apply_const ℝ f _).aestronglyMeasurable (C : ℝ)
  apply ae_of_all
  intro x
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by
    rw [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ hf)
private theorem tZo
    {f : aW → ℝ} {C : ℝ≥0} (hf : Qx C f)
    (hs : Qw f) (aCX : MemLp f 2 volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (S : ℕ → 𝓢(aW, ℝ))
    (hS : ∀ n x, S n x = aW5 (hε n) (aCX.toLp f) x)
    (d59 : MemLp (fun θ => f (Proofs.lT.lO θ)) 2
      (volume.restrict (Icc (-Real.pi) Real.pi))) :
    ∃ b : ℕ → Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi)),
      (∀ n, b n =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
        fun θ => S n (Proofs.lT.lO θ)) ∧
      Tendsto b atTop (𝓝 (d59.toLp (fun θ => f (Proofs.lT.lO θ)))) := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hf.continuous
  let fB : aW →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous B hB
  have hconv : Tendsto (fun n => (S n).toBoundedContinuousFunction) atTop (𝓝 fB) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
    · intro n
      apply (BoundedContinuousFunction.norm_le (mul_nonneg C.coe_nonneg (hε n).le)).mpr
      intro x
      change |S n x - f x| ≤ _
      rw [hS]
      exact tZm hf aCX (hε n) x
    · simpa only [mul_zero] using (tendsto_const_nhds (x := (C : ℝ))).mul hε0
  let circle : C(ℝ, aW) :=
    ⟨Proofs.lT.lO, Proofs.lT.aDi.continuous⟩
  let mu : Measure ℝ := volume.restrict (Icc (-Real.pi) Real.pi)
  let b (n : ℕ) : Lp ℝ 2 mu := BoundedContinuousFunction.toLp 2 mu ℝ
    ((S n).toBoundedContinuousFunction.compContinuous circle)
  have hlim := ((BoundedContinuousFunction.toLp 2 mu ℝ).continuous.tendsto
    (fB.compContinuous circle)).comp
      ((BoundedContinuousFunction.continuous_compContinuous circle).tendsto fB |>.comp hconv)
  have heq : BoundedContinuousFunction.toLp 2 mu ℝ (fB.compContinuous circle) =
      d59.toLp (fun θ => f (Proofs.lT.lO θ)) := by
    apply Lp.ext
    exact (BoundedContinuousFunction.coeFn_toLp 2 mu ℝ (fB.compContinuous circle)).trans
      d59.coeFn_toLp.symm
  refine ⟨b, ?_, ?_⟩
  · intro n
    exact BoundedContinuousFunction.coeFn_toLp 2 mu ℝ _
  · rw [heq] at hlim
    exact hlim
theorem tZp {f : aW → ℝ} {C : ℝ≥0}
    (hf : Qx C f) (hs : Qw f) :
    ∃ (u : Lp ℝ 2 (volume.restrict n7))
      (d : Fin 2 → Lp ℝ 2 (volume.restrict n7))
      (b : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))),
      u =ᵐ[volume.restrict n7] f ∧
      (∀ i, d i =ᵐ[volume.restrict n7]
        fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) ∧
      b =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
        (fun θ => f (Proofs.lT.lO θ)) ∧ bvq u d b := by
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  have aCX : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have dPu (i : Fin 2) : MemLp (fun x => fderiv ℝ f x (B i)) 2 volume :=
    tZn hf hs i
  have d59 : MemLp (fun θ => f (Proofs.lT.lO θ)) 2
      (volume.restrict (Icc (-Real.pi) Real.pi)) := by
    have hc := hf.continuous.comp Proofs.lT.aDi.continuous
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  let ug : ahl 2 := aCX.toLp f
  let dg (i : Fin 2) : ahl 2 := (dPu i).toLp (fun x => fderiv ℝ f x (B i))
  have huK : ∀ᵐ x ∂volume, x ∉ tsupport f → ug x = 0 := by
    filter_upwards [aCX.coeFn_toLp] with x hx hxs
    exact hx.trans (image_eq_zero_of_notMem_tsupport hxs)
  have aaj (i : Fin 2) (test : 𝓢(aW, ℝ)) :
      ⟪dg i, test.toLp 2 volume⟫_ℝ =
        -(∫ x, ug x * fderiv ℝ test x (B i)) :=
    hf.tZq hs aCX (B i) (dPu i) test
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let S : ℕ → 𝓢(aW, ℝ) := fun n => dzX (hε n) ug hs huK
  have hS (n : ℕ) (x : aW) : S n x = aW5 (hε n) ug x := rfl
  have hvg : Tendsto (fun n => (S n).toLp 2 volume) atTop (𝓝 ug) := by
    simpa only [S, ooN] using dzU ε hε hε0 ug
  have hdg (i : Fin 2) :
      Tendsto (fun n => (∂_{B i} (S n)).toLp 2 volume) atTop (𝓝 (dg i)) := by
    have heq (n : ℕ) : (∂_{B i} (S n)).toLp 2 volume = bCt (hε n) (dg i) :=
      k36 (hε n) ug (dg i) hs huK (B i) (aaj i)
    simp only [heq]
    exact dzU ε hε hε0 (dg i)
  let u : Lp ℝ 2 (volume.restrict n7) := (aCX.restrict n7).toLp f
  let d (i : Fin 2) : Lp ℝ 2 (volume.restrict n7) :=
    ((dPu i).restrict n7).toLp (fun x => fderiv ℝ f x (B i))
  let b := d59.toLp (fun θ => f (Proofs.lT.lO θ))
  obtain ⟨bn, hbn, eMd⟩ := tZo hf hs aCX hε hε0 S hS d59
  have jnm : Tendsto (fun n => cHr (S n)) atTop (𝓝 u) := by
    have h := ((LpToLpRestrictCLM aW ℝ ℝ volume 2 n7).continuous.tendsto
      ug).comp hvg
    simpa only [Function.comp_def, SchwartzMap.toLp, ooO,
      ug, u, cHr] using h
  have fJc (i : Fin 2) :
      Tendsto (fun n => cHr (∂_{B i} (S n))) atTop (𝓝 (d i)) := by
    have h := ((LpToLpRestrictCLM aW ℝ ℝ volume 2 n7).continuous.tendsto
      (dg i)).comp (hdg i)
    simpa only [Function.comp_def, SchwartzMap.toLp, ooO,
      dg, d, cHr] using h
  have htrace (n : ℕ) : bvq (cHr (S n))
      (fun i => cHr (∂_{B i} (S n))) (bn n) := by
    have hbS : MemLp (fun θ => S n (Proofs.lT.lO θ)) 2
        (volume.restrict (Icc (-Real.pi) Real.pi)) := by
      have hc := (S n).continuous.comp Proofs.lT.aDi.continuous
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
        ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    have heq : bn n = hbS.toLp (fun θ => S n (Proofs.lT.lO θ)) :=
      Lp.ext ((hbn n).trans hbS.coeFn_toLp.symm)
    rw [heq]
    exact js1 (S n) ((S n).smooth 1)
      (((S n).memLp 2 volume).restrict n7)
      (fun i => ((∂_{B i} (S n)).memLp 2 volume).restrict n7) hbS
  refine ⟨u, d, b, (aCX.restrict n7).coeFn_toLp,
    fun i => ((dPu i).restrict n7).coeFn_toLp, d59.coeFn_toLp, ?_⟩
  exact h5C htrace jnm
    (fun i v => (fJc i).inner tendsto_const_nhds) eMd
private theorem tZr {f : aW → ℝ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f n7) :
    ∃ (g : aW → ℝ) (K : ℝ≥0),
      Qx K g ∧ Qw g ∧ EqOn f g n7 := by
  obtain ⟨F, hF, hext⟩ := hf.extend_real
  let R : ℝ := ‖f 0‖ + C + 1
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have aDS (x : aW) (hx : x ∈ n7) : |f x| ≤ R := by
    have hz : (0 : aW) ∈ n7 := mem_closedBall_self (by norm_num)
    have hdiff : |f x - f 0| ≤ C * ‖x‖ := by
      simpa only [dist_eq_norm, sub_zero, Real.norm_eq_abs] using hf.dist_le_mul x hx 0 hz
    have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hnorm := norm_le_norm_sub_add (f x) (f 0)
    simp only [Real.norm_eq_abs] at hnorm
    have hmul := mul_le_mul_of_nonneg_left hxnorm C.coe_nonneg
    dsimp only [R]
    rw [Real.norm_eq_abs]
    nlinarith
  let H := fun x : aW => min (max (F x) (-R)) R
  have hH : Qx C H := (hF.max_const (-R)).min_const R
  have bpX (x : aW) : |H x| ≤ R := by
    apply abs_le.mpr
    exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have aYL (x : aW) (hx : x ∈ n7) : H x = f x := by
    dsimp only [H]
    rw [← hext hx, max_eq_left (abs_le.mp (aDS x hx)).1,
      min_eq_left (abs_le.mp (aDS x hx)).2]
  let χ := fun x : aW => min (max (2 - ‖x‖) 0) 1
  have z8 : Qx 1 (fun x : aW => 2 - ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (2 - ‖x‖) (2 - ‖y‖) = |‖y‖ - ‖x‖| := by rw [Real.dist_eq]; congr 1; ring
      _ = dist ‖x‖ ‖y‖ := by rw [Real.dist_eq, abs_sub_comm]
      _ ≤ _ := lipschitzWith_one_norm.dist_le_mul x y
  have hχ : Qx 1 χ := (z8.max_const 0).min_const 1
  have c7Y (x : aW) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
    exact min_le_right _ _
  have kPn (x : aW) (hx : x ∈ n7) : χ x = 1 := by
    have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    dsimp only [χ]
    rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  let g := fun x => χ x * H x
  have hg : Qx (C + ⟨R, hR⟩) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have gqk : |H x - H y| ≤ C * dist x y := by
      simpa only [Real.dist_eq] using hH.dist_le_mul x y
    have tZs : |χ x - χ y| ≤ dist x y := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hχ.dist_le_mul x y
    change |χ x * H x - χ y * H y| ≤ (C + R) * dist x y
    calc
      _ = |χ x * (H x - H y) + (χ x - χ y) * H y| := by congr 1; ring
      _ ≤ |χ x| * |H x - H y| + |χ x - χ y| * |H y| := by
        simpa only [abs_mul] using abs_add_le (χ x * (H x - H y)) ((χ x - χ y) * H y)
      _ ≤ 1 * (C * dist x y) + dist x y * R :=
        add_le_add
          (mul_le_mul (c7Y x) gqk (abs_nonneg _) (by norm_num))
          (mul_le_mul tZs (bpX y) (abs_nonneg _) (dist_nonneg))
      _ = _ := by ring
  have hs : Qw g := by
    apply (isCompact_closedBall (0 : aW) 2).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra apn
    have hxnorm : 2 < ‖x‖ := lt_of_not_ge (fun h => apn (mem_closedBall_zero_iff.mpr h))
    have hzero : χ x = 0 := by
      dsimp only [χ]
      rw [max_eq_right (by linarith), min_eq_left zero_le_one]
    exact hx (by simp only [g, hzero, zero_mul])
  refine ⟨g, C + ⟨R, hR⟩, hg, hs, ?_⟩
  intro x hx
  dsimp only [g]
  rw [kPn x hx, aYL x hx, one_mul]
theorem tZt {f : aW → ℝ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f n7) :
    ∃ (u : Lp ℝ 2 (volume.restrict n7))
      (d : Fin 2 → Lp ℝ 2 (volume.restrict n7))
      (b : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))),
      u =ᵐ[volume.restrict n7] f ∧
      (∀ i, d i =ᵐ[volume.restrict n7]
        fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) ∧
      b =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
        (fun θ => f (Proofs.lT.lO θ)) ∧ bvq u d b := by
  obtain ⟨g, K, hg, hs, hext⟩ := tZr hf
  obtain ⟨u, d, b, hu, hd, hb, htrace⟩ := tZp hg hs
  have hball : ∀ᵐ x ∂volume.restrict n7, x ∈ ball (0 : aW) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
        (Measure.addHaar_sphere_of_ne_zero volume (0 : aW) one_ne_zero))] with x hx hxs
    change dist x 0 ≤ 1 at hx
    rw [mem_sphere] at hxs
    exact hx.lt_of_ne hxs
  refine ⟨u, d, b, ?_, ?_, ?_, htrace⟩
  · filter_upwards [hu, ae_restrict_mem measurableSet_closedBall] with x hx tZu
    exact hx.trans (hext tZu).symm
  · intro i
    filter_upwards [hd i, hball] with x hx hxi
    have heq : f =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_ball.mem_nhds hxi] with y hy
      exact hext (ball_subset_closedBall hy)
    exact hx.trans (congrArg (fun A : aW →L[ℝ] ℝ =>
      A (EuclideanSpace.basisFun (Fin 2) ℝ i)) heq.fderiv_eq.symm)
  · filter_upwards [hb] with θ hθ
    exact hθ.trans (hext (mem_closedBall_zero_iff.mpr (Proofs.lT.amC θ).le)).symm
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Topology SchwartzMap LineDeriv InnerProductSpace ContDiff
namespace PoincareMT
theorem k4l
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))}
    (htrace : bvq u d b) (test : 𝓢(aW, ℝ)) (i : Fin 2) :
    (∫ z in n7, d i z * test z) +
      (∫ z in n7, u z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        ∫ θ in Icc (-Real.pi) Real.pi, b θ * b5r test i θ := by
  have hleft (v : Lp ℝ 2 (volume.restrict n7)) (φ : 𝓢(aW, ℝ)) :
      ⟪v, cHr φ⟫_ℝ = ∫ z in n7, v z * φ z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [((φ.memLp 2 volume).restrict n7).coeFn_toLp] with z hz
    simp only [cHr, hz, Real.inner_apply]
  have hright : ⟪b, d6c test i⟫_ℝ =
      ∫ θ in Icc (-Real.pi) Real.pi, b θ * b5r test i θ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have hae : d6c test i =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
        b5r test i := by
      unfold d6c
      exact MemLp.coeFn_toLp _
    filter_upwards [hae] with θ hθ
    simp only [hθ, Real.inner_apply]
  simpa only [hleft, hright, SchwartzMap.lineDerivOp_apply_eq_fderiv] using htrace test i
theorem oox
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))}
    (htrace : bvq u d b) (test : 𝓢(aW, ℝ))
    (hsupport : tsupport test ⊆ ball (0 : aW) 1) (i : Fin 2) :
    (∫ z in n7, d i z * test z) =
      -(∫ z in n7, u z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  have hz (θ : ℝ) : test (Proofs.lT.lO θ) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hh := hsupport hx
    simp only [mem_ball_zero_iff, Proofs.lT.amC, lt_self_iff_false] at hh
  have aDA : (∫ θ in Icc (-Real.pi) Real.pi,
      b θ * b5r test i θ) = 0 := by
    apply integral_eq_zero_of_ae
    exact ae_of_all _ (fun θ => by
      simp only [b5r, hz θ, zero_mul, mul_zero, Pi.zero_apply])
  have h := k4l htrace test i
  rw [aDA] at h
  exact eq_neg_of_add_eq_zero_left h
private theorem k4y (θ : 𝓢(aW, ℝ))
    (u : Lp ℝ 2 (volume.restrict n7)) :
    MemLp (fun z => θ z * u z) 2 (volume.restrict n7) := by
  apply (Lp.memLp u).of_le_mul (c := SchwartzMap.seminorm ℝ 0 0 θ)
    (θ.continuous.aestronglyMeasurable.mul (Lp.memLp u).1)
  exact ae_of_all _ (fun z => by
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (θ.norm_le_seminorm ℝ z) (norm_nonneg _))
private theorem opA (f : aW → ℝ)
    (hf : MemLp f 2 (volume.restrict n7)) (φ : 𝓢(aW, ℝ)) :
    let hF := (memLp_indicator_iff_restrict
      (show MeasurableSet n7 from measurableSet_closedBall)).mpr hf
    ⟪hF.toLp (n7.indicator f), φ.toLp 2 volume⟫_ℝ =
      ∫ z in n7, f z * φ z := by
  intro hF
  rw [L2.inner_def, ← integral_indicator
    (show MeasurableSet n7 from measurableSet_closedBall)]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, φ.coeFn_toLp 2 volume] with z hz hφ
  rw [hz, hφ, Real.inner_apply]
  by_cases hzd : z ∈ n7
  · rw [indicator_of_mem hzd, indicator_of_mem hzd]
  · rw [indicator_of_notMem hzd, indicator_of_notMem hzd, zero_mul]
theorem ooZ
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))}
    (htrace : bvq u d b) (θ : 𝓢(aW, ℝ))
    (hsupport : tsupport θ ⊆ ball (0 : aW) 1) :
    ∃ (U : Lp ℝ 2 (volume : Measure aW))
      (D : Fin 2 → Lp ℝ 2 (volume : Measure aW)),
      (U =ᵐ[volume] n7.indicator (fun z => θ z * u z)) ∧
      (∀ i, D i =ᵐ[volume] n7.indicator (fun z => θ z * d i z +
        fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * u z)) ∧
      ∀ i (φ : 𝓢(aW, ℝ)),
        ⟪D i, φ.toLp 2 volume⟫_ℝ = -⟪U,
          (∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} φ).toLp 2 volume⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let A (i : Fin 2) (z : aW) := θ z * d i z + fderiv ℝ θ z (e i) * u z
  have hU := k4y θ u
  have hA (i : Fin 2) : MemLp (A i) 2 (volume.restrict n7) :=
    (k4y θ (d i)).add
      (k4y (∂_{e i} θ) u)
  have hUG := (memLp_indicator_iff_restrict measurableSet_closedBall).mpr hU
  have hAG (i : Fin 2) := (memLp_indicator_iff_restrict measurableSet_closedBall).mpr (hA i)
  let U := hUG.toLp (n7.indicator (fun z => θ z * u z))
  let D (i : Fin 2) := (hAG i).toLp (n7.indicator (A i))
  refine ⟨U, D, hUG.coeFn_toLp, fun i => (hAG i).coeFn_toLp, ?_⟩
  intro i φ
  let p := SchwartzMap.smulLeftCLM ℝ θ φ
  have hp : (p : aW → ℝ) = fun z => θ z * φ z := by
    exact SchwartzMap.smulLeftCLM_apply θ.hasTemperateGrowth φ
  have t12 : tsupport p ⊆ ball (0 : aW) 1 :=
    (SchwartzMap.tsupport_smulLeftCLM_subset θ φ).trans
      ((inter_subset_right).trans hsupport)
  have hpD (z : aW) :
      fderiv ℝ p z (e i) = θ z * fderiv ℝ φ z (e i) +
        fderiv ℝ θ z (e i) * φ z := by
    rw [hp]
    change fderiv ℝ ((θ : aW → ℝ) * (φ : aW → ℝ)) z (e i) = _
    rw [fderiv_mul θ.differentiableAt φ.differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have jsq := (φ.memLp 2 volume).restrict n7
  have t13 := ((∂_{e i} φ).memLp 2 volume).restrict n7
  have hsum : (∫ z in n7, A i z * φ z) +
      (∫ z in n7, θ z * u z * fderiv ℝ φ z (e i)) =
      (∫ z in n7, d i z * p z) +
      (∫ z in n7, u z * fderiv ℝ p z (e i)) := by
    have hL := integral_add ((hA i).integrable_mul jsq) (hU.integrable_mul t13)
    have hR := integral_add ((Lp.memLp (d i)).integrable_mul
      ((p.memLp 2 volume).restrict n7))
      ((Lp.memLp u).integrable_mul
        (((∂_{e i} p).memLp 2 volume).restrict n7))
    simp only [Pi.mul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv] at hL hR
    rw [← hL, ← hR]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    rw [hpD, hp]
    dsimp only [A]
    ring
  have aaj := oox htrace p t12 i
  have hUI := opA (fun z => θ z * u z) hU (∂_{e i} φ)
  have hDI := opA (A i) (hA i) φ
  change ⟪D i, φ.toLp 2 volume⟫_ℝ = -⟪U, (∂_{e i} φ).toLp 2 volume⟫_ℝ
  rw [hDI, hUI]
  change (∫ z in n7, A i z * φ z) =
    -(∫ z in n7, θ z * u z * fderiv ℝ φ z (e i))
  linarith only [hsum, aaj]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Topology SchwartzMap InnerProductSpace ContDiff intervalIntegral
namespace PoincareMT
set_option maxHeartbeats 1600000 in
theorem t1u (f : aW → ℝ) (hf : Qg ℝ 1 f) :
    (∫ t in (-Real.pi)..Real.pi, f (Proofs.lT.lO t) ^ 2) ≤
      3 * (∫ z in n7, f z ^ 2) +
        ∑ i : Fin 2, ∫ z in n7,
          (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) ^ 2 := by
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  let X := fun z : aW => f z ^ 2 • z
  have hX : Qg ℝ 1 X := (hf.pow 2).smul contDiff_id
  have hdiv (z : aW) :
      (∑ i : Fin 2, inner ℝ (fderiv ℝ X z (B i)) (B i)) =
        2 * f z ^ 2 + 2 * f z *
          ∑ i : Fin 2, z i * fderiv ℝ f z (B i) := by
    have hd := ((hf.differentiable one_ne_zero z).hasFDerivAt.pow 2).smul
      (hasFDerivAt_id z)
    rw [show ((fun w => f w ^ 2) • id : aW → aW) =
      (fun w => f w ^ 2 • w) from rfl] at hd
    change (∑ i : Fin 2, inner ℝ
      (fderiv ℝ (fun w => f w ^ 2 • w) z (B i)) (B i)) = _
    rw [hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, B.inner_eq_one, mul_one, B,
      EuclideanSpace.inner_basisFun_real, Fin.sum_univ_two, pow_one,
      id_eq, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul]
    ring
  have aqc : (∫ z in n7, ∑ i : Fin 2,
      inner ℝ (fderiv ℝ X z (B i)) (B i)) =
        ∫ t in (-Real.pi)..Real.pi, f (Proofs.lT.lO t) ^ 2 := by
    rw [k3c X (fun _ _ => hX.contDiffAt)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [X, real_inner_smul_left, real_inner_self_eq_norm_sq,
      Proofs.lT.amC, one_pow, mul_one]
  have a6j (i : Fin 2) : Qd
      (fun z => fderiv ℝ f z (B i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfI : IntegrableOn (fun z => f z ^ 2) n7 volume :=
    (hf.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1)
  have hdI (i : Fin 2) : IntegrableOn
      (fun z => (fderiv ℝ f z (B i)) ^ 2) n7 volume :=
    ((a6j i).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : aW) 1)
  have hDI : IntegrableOn (fun z => 2 * f z ^ 2 + 2 * f z *
      ∑ i : Fin 2, z i * fderiv ℝ f z (B i)) n7 volume := by
    have hc : Qd (fun z => 2 * f z ^ 2 + 2 * f z *
        ∑ i : Fin 2, z i * fderiv ℝ f z (B i)) :=
      ((continuous_const.mul (hf.continuous.pow 2)).add
      ((continuous_const.mul hf.continuous).mul
        (continuous_finsetSum _ fun i _ =>
          (EuclideanSpace.proj i).continuous.mul (a6j i))))
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : aW) 1)
  have hbound (z : aW) (hz : z ∈ n7) :
      2 * f z ^ 2 + 2 * f z * ∑ i : Fin 2, z i * fderiv ℝ f z (B i) ≤
        3 * f z ^ 2 + ∑ i : Fin 2, (fderiv ℝ f z (B i)) ^ 2 := by
    have jte : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have t1W : (z 0) ^ 2 + (z 1) ^ 2 ≤ 1 := by
      have hnorm := sq_le_sq₀ (norm_nonneg z) zero_le_one |>.mpr jte
      simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs, one_pow] using hnorm
    have h0 := sq_nonneg (f z * z 0 - fderiv ℝ f z (B 0))
    have h1 := sq_nonneg (f z * z 1 - fderiv ℝ f z (B 1))
    have hprod := mul_nonneg (sq_nonneg (f z)) (sub_nonneg.mpr t1W)
    simp only [Fin.sum_univ_two]
    nlinarith
  rw [← aqc]
  calc
    _ = ∫ z in n7, 2 * f z ^ 2 + 2 * f z *
        ∑ i : Fin 2, z i * fderiv ℝ f z (B i) := by
      apply setIntegral_congr_fun measurableSet_closedBall
      exact fun z _ => hdiv z
    _ ≤ ∫ z in n7, 3 * f z ^ 2 +
        ∑ i : Fin 2, (fderiv ℝ f z (B i)) ^ 2 := by
      apply integral_mono_ae hDI
        ((hfI.const_mul 3).add (integrable_finsetSum _ fun i _ => hdI i))
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      exact hbound z hz
    _ = _ := by
      rw [integral_add (hfI.const_mul 3) (integrable_finsetSum _ fun i _ => hdI i),
        integral_const_mul, integral_finsetSum _ fun i _ => hdI i]
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qi (𝓡 3) ∞ M]
  {a b : ℝ} (F : bY 3 M (Set.Icc a b))
noncomputable def aNI (t : ℝ) : ℝ :=
  Real.exp (∫ r in a..t, aSJ F r / 2)
noncomputable def bFm (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  aNI F t * f t + 2 * Real.pi * ∫ r in a..t, aNI F r
theorem h5h (t : ℝ) : 0 < aNI F t := Real.exp_pos _
@[simp] theorem tWu (f : ℝ → ℝ) : bFm F f a = f a := by
  simp [bFm, aNI]
theorem h5i (f : ℝ → ℝ) (A t : ℝ) :
    bFm F f t - A =
      aNI F t * (f t - aVD F A t) := by
  let P := ∫ r in a..t, aSJ F r / 2
  have hexp : Real.exp P * Real.exp (-P) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change Real.exp P * f t + 2 * Real.pi * (∫ r in a..t, aNI F r) - A =
    Real.exp P * (f t - Real.exp (-P) * (A - 2 * Real.pi * ∫ r in a..t, aNI F r))
  linear_combination
    (A - 2 * Real.pi * ∫ r in a..t, aNI F r) * hexp
theorem jsw (compact : Qu (Set.univ : Set M)) :
    Qo (aNI F) (Set.Icc a b) :=
  (tWr F compact).rexp
theorem onE (compact : Qu (Set.univ : Set M))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Qs (aNI F)
      ((aSJ F t / 2) * aNI F t) (Set.Icc a b) t := by
  change HasDerivWithinAt
    (fun r => Real.exp (∫ v in a..r, aSJ F v / 2))
    ((aSJ F t / 2) *
      Real.exp (∫ r in a..t, aSJ F r / 2)) (Set.Icc a b) t
  exact ((tWt F compact ht).exp).congr_deriv (mul_comm _ _)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qi (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {K0 K1 K2 : ℝ}
theorem onw
    (bounds : awg F K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {gamma : yW (M := M)} (D : aok (F.metric s) gamma) :
    IntegrableOn (bxx (F.metric t) D.map) n7 volume := by
  have hmeas := tV5 (F.metric t)
    (isCompact_closedBall (0 : aW) 1) D.b4t D.beY
  exact (D.a2y.const_mul (Real.exp ((2 * K2) * |t - s|))).mono_nonneg hmeas
    (Eventually.of_forall (fun _ => Real.sqrt_nonneg _))
    (Eventually.of_forall (onu F bounds hs ht D.map))
noncomputable def k3g
    (bounds : awg F K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {gamma : yW (M := M)} (D : aok (F.metric s) gamma) :
    aok (F.metric t) gamma where
  map := D.map
  b4t := D.b4t
  beY := D.beY
  reparameterization := D.reparameterization
  aBy := D.aBy
  axD := Real.exp (K2 * |t - s|) * D.axD
  aLK := mul_nonneg (Real.exp_nonneg _) D.aLK
  bZR := by
    intro x y
    have hdist := tV1 F bounds hs ht (D.map x) (D.map y)
    calc
      _ ≤ ENNReal.ofReal (Real.exp (K2 * |t - s|)) *
          (ENNReal.ofReal D.axD * ENNReal.ofReal ‖(x : aW) - y‖) :=
        hdist.trans (mul_le_mul_right (D.bZR x y) _)
      _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
  a2y := onw bounds hs ht D
  bKV := integral_nonneg (fun _ => Real.sqrt_nonneg _)
theorem tV6
    (bounds : awg F K0 K1 K2)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {gamma : yW (M := M)} (D : aok (F.metric s) gamma) :
    (k3g bounds hs ht D).area ≤
      Real.exp ((2 * K2) * |t - s|) * D.area :=
  tV7 F bounds hs ht D.map n7 D.a2y
    (onw bounds hs ht D)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
noncomputable def d52 (c : ℝ → ℝ → M) (s t : ℝ) (p : aW) : M :=
  c (p 0) (s + (t - s) * Real.smoothTransition (p 1))
theorem eqa {s t : ℝ} (hst : s ≤ t) (y : ℝ) :
    s + (t - s) * Real.smoothTransition y ∈ Set.Icc s t := by
  have h0 := mul_nonneg (sub_nonneg.mpr hst) (Real.smoothTransition.nonneg y)
  have h1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one y) (sub_nonneg.mpr hst)
  constructor <;> linarith
theorem k3j {c : ℝ → ℝ → M} (hc : aeE F c)
    {s t : ℝ} (has : a < s) (hst : s ≤ t) (htb : t < b) :
    Qm (𝓡 2) (𝓡 n) ∞ (d52 c s t) := by
  have hp : Qg ℝ ∞
      (fun p : aW => (p 0, s + (t - s) * Real.smoothTransition (p 1))) := by
    fun_prop
  exact hc.aoa.comp_contMDiff hp.contMDiff (fun p =>
    ⟨Set.mem_univ _, has.trans_le (eqa hst (p 1)).1,
      (eqa hst (p 1)).2.trans_lt htb⟩)
noncomputable def gsZ (g : RiemannianMetric n M)
    {c : ℝ → ℝ → M} (hc : aeE F c)
    {s t : ℝ} (has : a < s) (hst : s ≤ t) (htb : t < b) :
    agw g (fun x => c x s) (fun x => c x t) :=
  jsr g (d52 c s t)
    ((k3j hc has hst htb).of_le (by simp))
    (by
      intro x y
      change c (x + c9) (s + (t - s) * Real.smoothTransition y) =
        c x (s + (t - s) * Real.smoothTransition y)
      exact hc.periodic _ ⟨has.le.trans (eqa hst y).1,
        (eqa hst y).2.trans htb.le⟩ x)
    (by
      intro x
      change c x (s + (t - s) * Real.smoothTransition 0) = c x s
      rw [Real.smoothTransition.zero, mul_zero, add_zero])
    (by
      intro x
      change c x (s + (t - s) * Real.smoothTransition 1) = c x t
      rw [Real.smoothTransition.one, mul_one, add_sub_cancel])
@[simp] theorem tV9 (g : RiemannianMetric n M)
    {c : ℝ → ℝ → M} (hc : aeE F c)
    {s t : ℝ} (has : a < s) (hst : s ≤ t) (htb : t < b) :
    (gsZ g hc has hst htb).map = d52 c s t := rfl
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [T2Space M] [SecondCountableTopology M]
  [Qe lQ M] [Qi (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem t70 (aoN : aLi.{u})
    (compact : Qu (Set.univ : Set M)) (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta)
    (E : dPD V.flow.geometry C)
    {s eta : ℝ} (jh : 0 < eta) (has : a ≤ s) (hsb : s < b)
    (hgrowth : Real.exp (V.flow.geometry.K2 * (b - s)) < 4 / 3)
    (pointwise : ∀ w : abk, ∃ cutoff : ℝ, 0 < cutoff ∧
      ∀ circumference (h : 0 < circumference), circumference < 1 → circumference < cutoff →
        als (F.metric b)
            ((C.solutions circumference h).projected ⟨b, has.trans hsb.le, le_rfl⟩ w) ≤
          aVD F (als (F.metric a) (C.approximation.family w)) b +
            eta / 2 ∨
          ∀ t ∈ Set.Icc s b, aik (V.flow.geometry.product circumference h).flow
            ((C.solutions circumference h).curve w) t < eta / 2) :
    ∃ circumference : ℝ, ∃ h : 0 < circumference, circumference < 1 ∧
      ∀ z : abk,
        ayZ (F.metric b)
            ((C.solutions circumference h).projected ⟨b, has.trans hsb.le, le_rfl⟩ z) < eta ∨
          als (F.metric b)
              ((C.solutions circumference h).projected ⟨b, has.trans hsb.le, le_rfl⟩ z) ≤
            aVD F (als (F.metric a) (C.approximation.family z)) b +
              eta := by
  classical
  obtain ⟨t71, k5U, aeW⟩ := t72 aoN compact V C
    (has.trans hsb.le) jh
  obtain ⟨t73, t74, tO⟩ := t75 V C E jh has hsb hgrowth
  let mu := min t71 t73
  have hmu : 0 < mu := lt_min k5U t74
  obtain ⟨net⟩ := V.gtH C.approximation.family mu hmu
  choose cutoff mo cak using pointwise
  obtain ⟨circumference, h, hlt, d6k, aix⟩ :=
    t76 net cutoff (fun i => mo (net.nodes i))
  refine ⟨circumference, h, hlt, ?_⟩
  intro z
  obtain ⟨i, hcover⟩ := net.covers z
  obtain ⟨A, hA⟩ := hcover circumference h d6k
  rcases cak (net.nodes i) circumference h hlt (aix i) with hbound | cQ
  · exact Or.inr (aeW circumference h z (net.nodes i) A
      (hA.trans_le (min_le_left _ _)) hbound)
  · exact Or.inl (tO circumference h hlt z (net.nodes i) A
      (hA.trans_le (min_le_right _ _)) cQ)
end PoincareMT
end
section
open Set
open scoped ContDiff Topology
namespace PoincareMT.u9
theorem tJK
    {E : Type*} [Qn E] [Qv ℝ E] [FiniteDimensional ℝ E]
    {O : Set (E × E)} (hO : IsOpen O) {f : E × E → ℝ}
    (hf : Qj ℝ 1 f O) {L : ℝ} (hL : 0 < L)
    {c : ℝ → E} (hc : Qg ℝ 2 c) (hp : Function.Periodic c L)
    (hcO : ∀ x, (c x, deriv c x) ∈ O) {eps : ℝ} (oQ : 0 < eps) :
    ∃ δ > 0, ∀ r : ℝ → E, Qg ℝ 2 r → Function.Periodic r L →
      (∀ x, ‖r x - c x‖ < δ ∧ ‖deriv r x - deriv c x‖ < δ ∧
        ‖deriv (deriv r) x - deriv (deriv c) x‖ < δ) →
      (∀ x, (r x, deriv r x) ∈ O) ∧
      Qg ℝ 1 (fun x => f (r x, deriv r x)) ∧
      ∀ x, |f (r x, deriv r x) - f (c x, deriv c x)| < eps ∧
        |deriv (fun y => f (r y, deriv r y)) x -
          deriv (fun y => f (c y, deriv c y)) x| < eps := by
  let : Fact (0 < L) := ⟨hL⟩
  let J := fun x => (c x, deriv c x)
  have hc1 : Qg ℝ 1 (deriv c) := hc.deriv' (n := 1)
  have hp1 := hp.a2J (hc.differentiable (by norm_num))
  have k0u : Function.Periodic J L := by
    intro x
    dsimp only [J]
    rw [hp x, hp1 x]
  have hJ : ContDiff ℝ 1 J := (hc.of_le (by norm_num)).prodMk hc1
  have hK : Qu (range J) := k0u.compact_of_continuous hL.ne' hJ.continuous
  obtain ⟨G, hG, _hGc, V, hV, hKV, hVO, hGf⟩ :=
    k0m 1 hK hO (by rintro _ ⟨x, rfl⟩; exact hcO x) f hf
  have hDG : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  let dQ : C(E × E × E, ℝ × ℝ) :=
    ⟨fun z => (G (z.1, z.2.1), fderiv ℝ G (z.1, z.2.1) (z.2.1, z.2.2)),
      (G.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((hDG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
          ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))⟩
  let jet (d : ℝ → E) (hd : Qg ℝ 2 d) (hdp : Function.Periodic d L) :
      C(Qb L, E × E × E) := by
    have hd1 : Qg ℝ 1 (deriv d) := hd.deriv' (n := 1)
    have hp1 := hdp.a2J (hd.differentiable (by norm_num))
    have hp2 := hp1.a2J (hd1.differentiable (by norm_num))
    let K := fun x => (d x, deriv d x, deriv (deriv d) x)
    have hK : Function.Periodic K L := by
      intro x
      dsimp only [K]
      rw [hdp x, hp1 x, hp2 x]
    exact ⟨hK.lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
        (hd.continuous.prodMk (hd1.continuous.prodMk hd1.continuous_deriv_one))⟩
  have nQ (d : ℝ → E) (hd : Qg ℝ 2 d) (hdp : Function.Periodic d L) (x : ℝ) :
      jet d hd hdp (x : Qb L) = (d x, deriv d x, deriv (deriv d) x) := rfl
  have aaV (d : ℝ → E) (hd : Qg ℝ 2 d) (hdp : Function.Periodic d L) (x : ℝ) :
      dQ (jet d hd hdp (x : Qb L)) =
        (G (d x, deriv d x), deriv (fun y => G (d y, deriv d y)) x) := by
    have hd1 : Qg ℝ 1 (deriv d) := hd.deriv' (n := 1)
    have hcomp := ((hG.differentiable (by norm_num) (d x, deriv d x)).hasFDerivAt).comp_hasDerivAt
      x (((hd.differentiable (by norm_num) x).hasDerivAt).prodMk
        (hd1.differentiable (by norm_num) x).hasDerivAt)
    change (G (d x, deriv d x), fderiv ℝ G (d x, deriv d x)
      (deriv d x, deriv (deriv d) x)) = _
    exact Prod.ext rfl hcomp.deriv.symm
  let Jc := jet c hc hp
  obtain ⟨eta, jh, iJ⟩ := (Metric.continuousAt_iff (a := Jc)).mp
    (dQ.continuous_postcomp (X := Qb L)).continuousAt eps oQ
  obtain ⟨rho, jD, hthick⟩ := hK.exists_thickening_subset_open hV hKV
  let δ := min (eta / 2) (rho / 2)
  have hδ : 0 < δ := lt_min (half_pos jh) (half_pos jD)
  have hδη : δ < eta := (min_le_left _ _).trans_lt (half_lt_self jh)
  have tM1 : δ < rho := (min_le_right _ _).trans_lt (half_lt_self jD)
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrp happ
  have hrV (x : ℝ) : (r x, deriv r x) ∈ V := by
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨J x, mem_range_self x, ?_⟩
    change dist (r x, deriv r x) (c x, deriv c x) < rho
    rw [dist_eq_norm]
    exact (max_le (happ x).1.le (happ x).2.1.le).trans_lt tM1
  have hGr : (fun x => G (r x, deriv r x)) = fun x => f (r x, deriv r x) :=
    funext fun x => hGf (hrV x)
  have hGc : (fun x => G (c x, deriv c x)) = fun x => f (c x, deriv c x) :=
    funext fun x => hGf (hKV (mem_range_self x))
  have hreg : Qg ℝ 1 (fun x => f (r x, deriv r x)) := by
    rw [← hGr]
    exact hG.comp ((hr.of_le (by norm_num)).prodMk (hr.deriv' (n := 1)))
  let Jr := jet r hr hrp
  have hnorm : ‖Jr - Jc‖ ≤ δ := by
    apply (ContinuousMap.norm_le _ hδ.le).mpr
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    change ‖jet r hr hrp (y : AddCircle L) - jet c hc hp (y : AddCircle L)‖ ≤ δ
    rw [nQ r hr hrp y, nQ c hc hp y]
    exact max_le (happ y).1.le (max_le (happ y).2.1.le (happ y).2.2.le)
  have himage : ‖dQ.comp Jr - dQ.comp Jc‖ < eps := by
    have hdist : dist Jr Jc < eta := by simpa only [dist_eq_norm] using hnorm.trans_lt hδη
    simpa only [dist_eq_norm] using iJ hdist
  refine ⟨fun x => hVO (hrV x), hreg, ?_⟩
  intro x
  have hval := ((dQ.comp Jr - dQ.comp Jc).norm_coe_le_norm
    (x : Qb L)).trans_lt himage
  change ‖dQ (jet r hr hrp (x : AddCircle L)) -
    dQ (jet c hc hp (x : Qb L))‖ < eps at hval
  rw [aaV r hr hrp x, aaV c hc hp x] at hval
  have aDn := congrFun hGr x
  have azf := congrFun hGc x
  rw [aDn, azf, hGr, hGc] at hval
  exact ⟨(norm_fst_le _).trans_lt hval, (norm_snd_le _).trans_lt hval⟩
end PoincareMT.u9
end
section
open MeasureTheory AddCircle Filter
open scoped ENNReal Topology
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
omit [Fact (0 < L)] in
private theorem tMl {τ t : ℝ} (hτ : 0 < τ) (ht : τ ≤ t)
    (n : ℤ) :
    Real.exp (-(2 * Real.pi * (n : ℝ) / L) ^ 2 * t) ≤
      (1 + τ⁻¹) * (1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)) := by
  let a : ℝ := (2 * Real.pi * (n : ℝ) / L) ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have htpos : 0 < t := lt_of_lt_of_le hτ ht
  have agR : 0 < Real.sqrt (1 + a) := Real.sqrt_pos.mpr (by positivity)
  have hs : Real.sqrt (1 + a) ≤ 1 + a := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + a by positivity), Real.sqrt_nonneg (1 + a)]
  have he : Real.exp (-a * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hae : a * Real.exp (-a * t) ≤ t⁻¹ := by
    simpa only [abs_of_nonneg (mul_nonneg ha (Real.exp_nonneg _)), mul_comm a t,
      neg_mul, mul_neg] using
      PoincareMT.amv.ojd htpos ha
  have hi : t⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ ht
  have hb : Real.sqrt (1 + a) * Real.exp (-a * t) ≤ 1 + τ⁻¹ := by
    calc
      _ ≤ (1 + a) * Real.exp (-a * t) :=
        mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
      _ = Real.exp (-a * t) + a * Real.exp (-a * t) := by ring
      _ ≤ 1 + τ⁻¹ := add_le_add he (hae.trans hi)
  change Real.exp (-a * t) ≤ (1 + τ⁻¹) * (1 / Real.sqrt (1 + a))
  rw [mul_one_div, le_div_iff₀ agR]
  simpa only [mul_comm] using hb
theorem oje {t : ℝ} (ht : 0 < t) :
    Memℓp (fun n : ℤ =>
      (Real.exp (-(2 * Real.pi * (n : ℝ) / L) ^ 2 * t) : ℂ)) 2 := by
  apply ((csf (Fact.out : 0 < L)).const_mul (1 + t⁻¹)).mono
  intro n
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact tMl ht le_rfl n
noncomputable def fc9 (t : ℝ) (ht : 0 < t) :
    Lp ℂ 2 (haarAddCircle (T := L)) →L[ℂ] C(Qb L, ℂ) :=
  (b9U ⟨fun n : ℤ =>
    (Real.exp (-(2 * Real.pi * (n : ℝ) / L) ^ 2 * t) : ℂ),
    oje ht⟩).comp
      fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap
theorem oi8 (t : ℝ) (ht : 0 < t)
    (f : C(Qb L, ℂ)) :
    fc9 t ht (ContinuousMap.toLp 2 haarAddCircle ℂ f) =
      aJI t f := by
  classical
  let G : C(Qb L, ℂ) →L[ℂ] C(Qb L, ℂ) :=
    { toLinearMap :=
        { toFun := aJI t
          map_add' := (aJI t).map_add
          map_smul' := fun c g => by
            have h := tJB
              ((ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ) t g
            change aJI t (c • g) = c • aJI t g at h
            exact h }
      cont := (aJI t).continuous }
  let A : C(Qb L, ℂ) →L[ℂ] C(Qb L, ℂ) :=
    (fc9 t ht).comp (ContinuousMap.toLp 2 haarAddCircle ℂ)
  have d5y (n : ℤ) : A (fourier n) = G (fourier n) := by
    have hc : (fourierBasis (T := L)).repr
        (ContinuousMap.toLp 2 haarAddCircle ℂ (fourier n)) =
        lp.single 2 n (1 : ℂ) := by
      simpa only [coe_fourierBasis] using (fourierBasis (T := L)).repr_self n
    let w : lp (fun _ : ℤ => ℂ) 2 :=
      ⟨fun m : ℤ => (Real.exp (-(2 * Real.pi * (m : ℝ) / L) ^ 2 * t) : ℂ),
        oje ht⟩
    have hs := dlU (L := L) w (lp.single 2 n (1 : ℂ))
    have bFe (m : ℤ) : (w m * lp.single (E := fun _ : ℤ => ℂ) 2 n 1 m) •
        (fourier m : C(Qb L, ℂ)) =
        if m = n then w n • fourier n else 0 := by
      by_cases hm : m = n
      · subst m
        simp
      · simp [lp.single_apply, hm]
    simp_rw [bFe] at hs
    have heq := hs.unique (hasSum_ite_eq n (w n • (fourier n : C(Qb L, ℂ))))
    change b9U _ (fourierBasis.repr
      (ContinuousMap.toLp 2 haarAddCircle ℂ (fourier n))) = aJI t (fourier n)
    rw [hc, heq]
    simpa only [one_smul, one_mul, w] using
      (tJA t ht.le (1 : ℂ) n).symm
  have hAG : A = G := ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_fourier_closure_eq_top)
    (by rintro g ⟨n, rfl⟩; exact d5y n)
  exact congrArg (fun B : C(Qb L, ℂ) →L[ℂ] C(Qb L, ℂ) => B f) hAG
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped ContDiff Topology Bundle
theorem tGd {L T0 : ℝ}
    (hL : 0 < L) (hT0 : 0 < T0) (v : ℝ → ℝ → ℝ)
    (hper : ∀ t, Function.Periodic (v t) L)
    (hv : Qj ℝ ∞ (Function.uncurry v) (Ico 0 T0 ×ˢ univ)) :
    ∃ δ > 0, δ ≤ T0 / 4 ∧ δ ≤ 1 / 2 ∧ ∃ ψ : ℝ → ℝ → ℝ,
      (∀ x, ψ 0 x = x) ∧
      (∀ t ∈ Icc 0 δ, ∀ x, ψ t (x + L) = ψ t x + L) ∧
      Qj ℝ ∞ (Function.uncurry ψ) (Icc 0 δ ×ˢ univ) ∧
      (∀ t ∈ Icc 0 δ, ∀ x,
        Qs (fun s => ψ s x) (v t (ψ t x)) (Icc 0 δ) t) ∧
      (∀ t ∈ Icc 0 δ, ∀ x, 0 < deriv (ψ t) x) ∧
      ∀ t ∈ Icc 0 δ, Function.Bijective (ψ t) := by
  obtain ⟨X, hX, grr, hXv⟩ := jqM
    hL hT0 1 v hper (hv.of_le (by simp))
  obtain ⟨ε, hε, A, hA0, hAt, fIr, _hAsm, agt, dwV⟩ :=
    k0b hL (le_refl 1) X hX grr
  let δ := min (ε / 4) (min (T0 / 4) (1 / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδT : δ ≤ T0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let H := 2 * δ
  have hH : 0 < H := by dsimp only [H]; positivity
  have hHT : H ≤ T0 / 2 := by dsimp only [H]; linarith
  have hH1 : H ≤ 1 := by dsimp only [H]; linarith
  have hHε : H < ε := by dsimp only [H]; linarith
  have hδH : δ < H := by dsimp only [H]; linarith
  have hstart : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  let ψ : ℝ → ℝ → ℝ := fun t x => A 0 x t
  have hψ0 (x : ℝ) : ψ 0 x = x := hA0 0 hstart x
  have hψt (t : ℝ) (ht : t ∈ Ioo (-ε) ε) (x : ℝ) :
      Qh (fun r => ψ r x) (X t (ψ t x)) t := by
    simpa only [ψ, zero_add] using hAt 0 hstart x t ht
  have ko {t : ℝ} (ht : t ∈ Icc 0 δ) : t ∈ Ioo (-ε) ε :=
    ⟨by linarith [ht.1], (ht.2.trans_lt hδH).trans hHε⟩
  have hsmooth : Qj ℝ ∞ (Function.uncurry ψ) (Icc 0 δ ×ˢ univ) := by
    apply contDiffOn_infty.mpr
    intro k
    obtain ⟨Y, hY, kZ9, hYv⟩ := jqM
      hL hT0 (k + 1) v hper
        (hv.of_le (by exact_mod_cast (le_top : (k + 1 : ℕ∞) ≤ ⊤)))
    obtain ⟨η, hη, B, hB0, hBt, _hBper, k0a, _hBpos, _hBbij⟩ :=
      k0b hL (by omega : 1 ≤ k + 1) Y hY kZ9
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (half_pos hη)
    let N : ℕ := l + 1
    let c : ℝ := (N : ℝ)⁻¹
    have hN : 0 < (N : ℝ) := by dsimp only [N]; positivity
    have hc : 0 ≤ c := (inv_pos.mpr hN).le
    have hNc : (N : ℝ) * c = 1 := mul_inv_cancel₀ (ne_of_gt hN)
    have hcη : c < η / 2 := by
      simpa only [c, N, Nat.cast_add, Nat.cast_one, one_div] using hl
    have hbounds {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : j ≤ N) :
        0 ≤ (j : ℝ) * c * t ∧ (j : ℝ) * c * t ≤ t := by
      refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hc) ht, ?_⟩
      calc
        (j : ℝ) * c * t = (j : ℝ) * (c * t) := mul_assoc _ _ _
        _ ≤ (N : ℝ) * (c * t) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (mul_nonneg hc ht)
        _ = t := by rw [← mul_assoc, hNc, one_mul]
    have cQ {t : ℝ} (ht : t ∈ Ico 0 H) : c * t ∈ Ioo (-η) η := by
      have hct : c * t ≤ c := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht.2.le.trans hH1) hc
      exact ⟨by linarith [mul_nonneg hc ht.1], by linarith⟩
    let Q : ℕ → ℝ → ℝ → ℝ := Nat.rec (fun _ x => x)
      (fun j q t x => B ((j : ℝ) * c * t) (q t x) (c * t))
    have k0c : ∀ j ≤ N, Qj ℝ (k + 1 : ℕ)
        (fun z : ℝ × ℝ => Q j z.1 z.2) (Icc 0 δ ×ˢ univ) := by
      intro j
      induction j with
      | zero => intro _; exact contDiffOn_snd
      | succ j ih =>
        intro hj
        have hjN := Nat.le_of_succ_le hj
        change ContDiffOn ℝ (k + 1 : ℕ)
          (fun z : ℝ × ℝ => B ((j : ℝ) * c * z.1) (Q j z.1 z.2) (c * z.1)) _
        apply k0a.comp
          ((contDiffOn_const.mul contDiffOn_fst).prodMk
            ((ih hjN).prodMk (contDiffOn_const.mul contDiffOn_fst)))
        intro z hz
        have hb := hbounds hz.1.1 hjN
        exact ⟨⟨by linarith [hb.1], by linarith [hb.2, hz.1.2]⟩,
          mem_univ _, cQ ⟨hz.1.1, hz.1.2.trans_lt hδH⟩⟩
    let V : ℝ × ℝ → ℝ × ℝ := fun p => (1, X p.1 p.2)
    have hV : Qm 𝓘(ℝ, ℝ × ℝ)
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 1
        (fun p => (⟨p, V p⟩ : Qp 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
      contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.prodMk hX)
    have aoW (t : ℝ) (ht : t ∈ Ico 0 H) :
        ∀ j ≤ N, ∀ x, Q j t x = ψ ((j : ℝ) * c * t) x := by
      intro j
      induction j with
      | zero =>
        intro _ x
        simpa only [Q, Nat.rec_zero, Nat.cast_zero, zero_mul] using (hψ0 x).symm
      | succ j ih =>
        intro hj x
        let s := (j : ℝ) * c * t
        let d := c * t
        have hs := hbounds ht.1 (Nat.le_of_succ_le hj)
        have hsd := hbounds ht.1 hj
        have hsH : s < H := hs.2.trans_lt ht.2
        have tLk : s + d < H := by
          simpa only [s, d, Nat.cast_succ, add_mul, one_mul] using hsd.2.trans_lt ht.2
        have h1h : s ∈ Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [hs.1], hsH.trans_le hH1⟩
        let D := min η (H - s)
        have hD : 0 < D := lt_min hη (sub_pos.mpr hsH)
        have htime {r : ℝ} (hr : r ∈ Ico 0 D) :
            s + r ∈ Icc 0 (T0 / 2) ∧ s + r ∈ Ioo (-ε) ε := by
          have hrH := hr.2.trans_le (min_le_right η (H - s))
          have hnonneg : 0 ≤ s + r := add_nonneg hs.1 hr.1
          exact ⟨⟨hnonneg, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have hleft : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ))
            (fun r => (s + r, B s (ψ s x) r)) V (Ico 0 D) := by
          intro r hr
          have hrη : r ∈ Ioo (-η) η :=
            ⟨by linarith [hr.1], hr.2.trans_le (min_le_left _ _)⟩
          have hd := hBt s h1h (ψ s x) r hrη
          rw [hYv (s + r) (htime hr).1, ← hXv (s + r) (htime hr).1] at hd
          have hpair := ((hasDerivAt_id r).const_add s).prodMk hd
          exact hpair.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
        have hright : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ))
            (fun r => (s + r, ψ (s + r) x)) V (Ico 0 D) := by
          intro r hr
          have hd := (hψt (s + r) (htime hr).2 x).comp r
            ((hasDerivAt_id r).const_add s)
          simp only [mul_one] at hd
          have hpair := ((hasDerivAt_id r).const_add s).prodMk hd
          exact hpair.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
        have acM :=
          PoincareMT.gr4.k0d
            hV hD hleft hright (by simp only [add_zero, hB0 s h1h])
        have hdD : d ∈ Ico 0 D :=
          ⟨mul_nonneg hc ht.1, lt_min (cQ ht).2 (by linarith)⟩
        change B s (Q j t x) d = ψ (((j + 1 : ℕ) : ℝ) * c * t) x
        rw [ih (Nat.le_of_succ_le hj) x]
        simpa only [s, d, Nat.cast_succ, add_mul, one_mul] using
          congrArg Prod.snd (acM hdD)
    have hfinite : Qj ℝ (k + 1 : ℕ) (Function.uncurry ψ)
        (Icc 0 δ ×ˢ univ) := (k0c N le_rfl).congr (by
      intro z hz
      simpa only [hNc, one_mul, Function.uncurry_def] using
        (aoW z.1 ⟨hz.1.1, hz.1.2.trans_lt hδH⟩ N le_rfl z.2).symm)
    exact hfinite.of_le (by exact_mod_cast Nat.le_succ k)
  refine ⟨δ, hδ, hδT, hδ1, ψ, hψ0, ?_, hsmooth, ?_, ?_, ?_⟩
  · intro t ht x
    exact fIr 0 hstart x t (ko ht)
  · intro t ht x
    have hd := hψt t (ko ht) x
    rw [hXv t ⟨ht.1, by linarith [ht.2]⟩] at hd
    exact hd.hasDerivWithinAt
  · intro t ht x
    exact agt 0 hstart t (ko ht) x
  · intro t ht
    exact dwV 0 hstart t (ko ht)
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped ContDiff Topology Bundle
theorem tDP {L T0 S : ℝ}
    (hL : 0 < L) (hT0 : 0 < T0) (hS : 0 < S)
    (hST : S ≤ T0 / 4) (hS1 : S ≤ 1 / 2) (v : ℝ → ℝ → ℝ)
    (hper : ∀ t, Function.Periodic (v t) L)
    (hv : Qj ℝ ∞ (Function.uncurry v) (Ico 0 T0 ×ˢ univ)) :
    ∃ ψ : ℝ → ℝ → ℝ, (∀ x, ψ 0 x = x) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ψ t (x + L) = ψ t x + L) ∧
      Qj ℝ ∞ (Function.uncurry ψ) (Icc 0 S ×ˢ univ) ∧
      (∀ t ∈ Icc 0 S, ∀ x,
        Qs (fun s => ψ s x) (v t (ψ t x)) (Icc 0 S) t) ∧
      (∀ t ∈ Icc 0 S, ∀ x, 0 < deriv (ψ t) x) ∧
      ∀ t ∈ Icc 0 S, Function.Bijective (ψ t) := by
  obtain ⟨X, hX, grr, hXv⟩ := jqM
    hL hT0 1 v hper (hv.of_le (by simp))
  let H := 2 * S
  have hH : 0 < H := by dsimp only [H]; positivity
  have hHT : H ≤ T0 / 2 := by dsimp only [H]; linarith
  have hH1 : H ≤ 1 := by dsimp only [H]; linarith
  have hSH : S < H := by dsimp only [H]; linarith
  obtain ⟨ψ, hψ0, hψt⟩ := tLh hL hH X hX grr
  have hfinite (k : ℕ) :
      Qj ℝ (k + 1 : ℕ) (Function.uncurry ψ) (Icc 0 S ×ˢ univ) ∧
      (∀ t ∈ Icc 0 S, ∀ x, ψ t (x + L) = ψ t x + L) ∧
      (∀ t ∈ Icc 0 S, ∀ x, 0 < deriv (ψ t) x) ∧
      ∀ t ∈ Icc 0 S, Function.Bijective (ψ t) := by
    obtain ⟨Y, hY, kZ9, hYv⟩ := jqM
      hL hT0 (k + 1) v hper
        (hv.of_le (by exact_mod_cast (le_top : (k + 1 : ℕ∞) ≤ ⊤)))
    obtain ⟨η, hη, B, hB0, hBt, jqy, k0a, am1, tLj⟩ :=
      k0b hL (by omega : 1 ≤ k + 1) Y hY kZ9
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (half_pos hη)
    let N : ℕ := l + 1
    let c : ℝ := (N : ℝ)⁻¹
    have hN : 0 < (N : ℝ) := by dsimp only [N]; positivity
    have hc : 0 ≤ c := (inv_pos.mpr hN).le
    have hNc : (N : ℝ) * c = 1 := mul_inv_cancel₀ (ne_of_gt hN)
    have hcη : c < η / 2 := by
      simpa only [c, N, Nat.cast_add, Nat.cast_one, one_div] using hl
    have hbounds {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : j ≤ N) :
        0 ≤ (j : ℝ) * c * t ∧ (j : ℝ) * c * t ≤ t := by
      refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg j) hc) ht, ?_⟩
      calc
        (j : ℝ) * c * t = (j : ℝ) * (c * t) := mul_assoc _ _ _
        _ ≤ (N : ℝ) * (c * t) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (mul_nonneg hc ht)
        _ = t := by rw [← mul_assoc, hNc, one_mul]
    have cQ {t : ℝ} (ht : t ∈ Ico 0 H) : c * t ∈ Ioo (-η) η := by
      have hct : c * t ≤ c := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht.2.le.trans hH1) hc
      exact ⟨by linarith [mul_nonneg hc ht.1], by linarith⟩
    let Q : ℕ → ℝ → ℝ → ℝ := Nat.rec (fun _ x => x)
      (fun j q t x => B ((j : ℝ) * c * t) (q t x) (c * t))
    have k0c : ∀ j ≤ N, Qj ℝ (k + 1 : ℕ)
        (fun z : ℝ × ℝ => Q j z.1 z.2) (Icc 0 S ×ˢ univ) := by
      intro j
      induction j with
      | zero => intro _; exact contDiffOn_snd
      | succ j ih =>
        intro hj
        have hjN := Nat.le_of_succ_le hj
        change ContDiffOn ℝ (k + 1 : ℕ)
          (fun z : ℝ × ℝ => B ((j : ℝ) * c * z.1) (Q j z.1 z.2) (c * z.1)) _
        apply k0a.comp
          ((contDiffOn_const.mul contDiffOn_fst).prodMk
            ((ih hjN).prodMk (contDiffOn_const.mul contDiffOn_fst)))
        intro z hz
        have hb := hbounds hz.1.1 hjN
        exact ⟨⟨by linarith [hb.1], by linarith [hb.2, hz.1.2]⟩,
          mem_univ _, cQ ⟨hz.1.1, hz.1.2.trans_lt hSH⟩⟩
    let V : ℝ × ℝ → ℝ × ℝ := fun p => (1, X p.1 p.2)
    have hV : Qm 𝓘(ℝ, ℝ × ℝ)
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 1
        (fun p => (⟨p, V p⟩ : Qp 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
      contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.prodMk hX)
    have aoW (t : ℝ) (ht : t ∈ Ico 0 H) :
        ∀ j ≤ N, ∀ x, Q j t x = ψ ((j : ℝ) * c * t) x := by
      intro j
      induction j with
      | zero =>
        intro _ x
        simpa only [Q, Nat.rec_zero, Nat.cast_zero, zero_mul] using (hψ0 x).symm
      | succ j ih =>
        intro hj x
        let s := (j : ℝ) * c * t
        let d := c * t
        have hs := hbounds ht.1 (Nat.le_of_succ_le hj)
        have hsd := hbounds ht.1 hj
        have hsH : s < H := hs.2.trans_lt ht.2
        have tLk : s + d < H := by
          simpa only [s, d, Nat.cast_succ, add_mul, one_mul] using hsd.2.trans_lt ht.2
        have h1h : s ∈ Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [hs.1], hsH.trans_le hH1⟩
        let D := min η (H - s)
        have hD : 0 < D := lt_min hη (sub_pos.mpr hsH)
        have htime {r : ℝ} (hr : r ∈ Ico 0 D) :
            s + r ∈ Icc 0 (T0 / 2) ∧ s + r ∈ Icc 0 H := by
          have hrH := hr.2.trans_le (min_le_right η (H - s))
          have hnonneg : 0 ≤ s + r := add_nonneg hs.1 hr.1
          exact ⟨⟨hnonneg, by linarith⟩, ⟨hnonneg, by linarith⟩⟩
        have hleft : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ))
            (fun r => (s + r, B s (ψ s x) r)) V (Ico 0 D) := by
          intro r hr
          have hrη : r ∈ Ioo (-η) η :=
            ⟨by linarith [hr.1], hr.2.trans_le (min_le_left _ _)⟩
          have hd := hBt s h1h (ψ s x) r hrη
          rw [hYv (s + r) (htime hr).1, ← hXv (s + r) (htime hr).1] at hd
          have hpair := ((hasDerivAt_id r).const_add s).prodMk hd
          exact hpair.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
        have hright : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ))
            (fun r => (s + r, ψ (s + r) x)) V (Ico 0 D) := by
          intro r hr
          have hd := (hψt (s + r) (htime hr).2 x).comp r
            (((hasDerivAt_id r).const_add s).hasDerivWithinAt)
            (fun z hz => (htime hz).2)
          simp only [mul_one] at hd
          have hpair := (((hasDerivAt_id r).const_add s).hasDerivWithinAt).prodMk hd
          exact hpair.hasFDerivWithinAt.hasMFDerivWithinAt
        have acM :=
          PoincareMT.gr4.k0d
            hV hD hleft hright (by simp only [add_zero, hB0 s h1h])
        have hdD : d ∈ Ico 0 D :=
          ⟨mul_nonneg hc ht.1, lt_min (cQ ht).2 (by linarith)⟩
        change B s (Q j t x) d = ψ (((j + 1 : ℕ) : ℝ) * c * t) x
        rw [ih (Nat.le_of_succ_le hj) x]
        simpa only [s, d, Nat.cast_succ, add_mul, one_mul] using
          congrArg Prod.snd (acM hdD)
    have hQN (t : ℝ) (ht : t ∈ Icc 0 S) : Q N t = ψ t := by
      funext x
      simpa only [hNc, one_mul] using
        aoW t ⟨ht.1, ht.2.trans_lt hSH⟩ N le_rfl x
    have k0e : ∀ j ≤ N, ∀ t ∈ Icc 0 S,
        (∀ x, Q j t (x + L) = Q j t x + L) ∧
        (∀ x, 0 < deriv (Q j t) x) ∧ Function.Bijective (Q j t) := by
      intro j
      induction j with
      | zero =>
        intro _ t _
        refine ⟨fun _ => rfl, ?_, Function.bijective_id⟩
        intro x
        change 0 < deriv (fun y : ℝ => y) x
        simp
      | succ j ih =>
        intro hj t ht
        have aeH := ih (Nat.le_of_succ_le hj) t ht
        have hb := hbounds ht.1 (Nat.le_of_succ_le hj)
        have hs : (j : ℝ) * c * t ∈ Ioo (-1 : ℝ) 1 :=
          ⟨by linarith [hb.1], by linarith [hb.2, ht.2]⟩
        have hd := cQ ⟨ht.1, ht.2.trans_lt hSH⟩
        refine ⟨?_, ?_, (tLj _ hs _ hd).comp aeH.2.2⟩
        · intro x
          change B ((j : ℝ) * c * t) (Q j t (x + L)) (c * t) =
            B ((j : ℝ) * c * t) (Q j t x) (c * t) + L
          rw [aeH.1 x]
          exact jqy _ hs _ _ hd
        · intro x
          have hpos := am1 _ hs _ hd (Q j t x)
          have hdB := differentiableAt_of_deriv_ne_zero (ne_of_gt hpos)
          have hdQ := differentiableAt_of_deriv_ne_zero (ne_of_gt (aeH.2.1 x))
          change 0 < deriv ((fun y => B ((j : ℝ) * c * t) y (c * t)) ∘ Q j t) x
          rw [deriv_comp x hdB hdQ]
          exact mul_pos hpos (aeH.2.1 x)
    refine ⟨(k0c N le_rfl).congr (fun z hz => ?_), ?_, ?_, ?_⟩
    · exact congrFun (hQN z.1 hz.1).symm z.2
    · intro t ht
      rw [← hQN t ht]
      exact (k0e N le_rfl t ht).1
    · intro t ht
      rw [← hQN t ht]
      exact (k0e N le_rfl t ht).2.1
    · intro t ht
      rw [← hQN t ht]
      exact (k0e N le_rfl t ht).2.2
  have hsmooth : Qj ℝ ∞ (Function.uncurry ψ) (Icc 0 S ×ˢ univ) := by
    apply contDiffOn_infty.mpr
    intro k
    exact (hfinite k).1.of_le (by exact_mod_cast Nat.le_succ k)
  refine ⟨ψ, hψ0, (hfinite 0).2.1, hsmooth, ?_,
    (hfinite 0).2.2.1, (hfinite 0).2.2.2⟩
  intro t ht x
  have hd := hψt t ⟨ht.1, ht.2.trans hSH.le⟩ x
  rw [hXv t ⟨ht.1, by linarith [ht.2]⟩] at hd
  exact hd.mono (Icc_subset_Icc_right hSH.le)
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.u9
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)} {circumference : ℝ}
theorem kWU (P : oY.ac5 F circumference)
    {gamma : ℝ → M} {x : ℝ} (kN : Ql 𝓘(ℝ, ℝ) (𝓡 n) gamma x)
    (t : ℝ) :
    oc P.flow (fun y _ => aOo P gamma y) t x =
      Real.sqrt (oc F (fun y _ => gamma y) t x ^ 2 +
        (circumference / c9) ^ 2) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  have hnonneg : 0 ≤ (F.metric t).inner (gamma x) (jV gamma x)
      (jV gamma x) := by
    by_cases hz : jV (n := n) gamma x = 0
    · simp [hz]
    · exact ((F.metric t).pos _ _ hz).le
  unfold oc RiemannianMetric.cV
  rw [P.ahN, kWV P kN]
  simp only [map_smul, smul_apply, smul_eq_mul,
    (oY.d47 P.circle).gq3, mul_one]
  rw [Real.sq_sqrt hnonneg]
  congr 1
  dsimp only [aOo]
  ring
theorem tCL (P : oY.ac5 F circumference)
    {gamma : ℝ → M} {x : ℝ} (kN : Ql 𝓘(ℝ, ℝ) (𝓡 n) gamma x)
    (t : ℝ) : 0 < oc P.flow (fun y _ => aOo P gamma y) t x := by
  rw [kWU P kN]
  apply Real.sqrt_pos.mpr
  have hA : 0 < circumference / c9 := div_pos P.circle.positive Real.two_pi_pos
  nlinarith [sq_nonneg (oc F (fun y _ => gamma y) t x), sq_pos_of_pos hA]
theorem kWW (P : oY.ac5 F circumference)
    {gamma : ℝ → M} (kN : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) gamma) (t : ℝ) :
    aKM P (aOo P gamma) t := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  let phi : ℝ → ℝ := fun x => circumference * x / c9
  have jw : Je ℝ phi :=
    ((differentiable_const circumference).mul differentiable_id).div_const _
  have r7 : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (aOo P gamma) :=
    (P.charts.bvg.mdifferentiable (by simp)).comp
      (kN.prodMk ((P.circle.cr3.mdifferentiable (by simp)).comp
        jw.mdifferentiable))
  intro x
  rw [jo6 P r7 jw (fun _ => rfl)]
  have hd : Qh phi (circumference / c9) x := by
    simpa [phi] using ((hasDerivAt_id x).const_mul circumference).div_const c9
  rw [hd.deriv]
  exact div_pos (div_pos P.circle.positive Real.two_pi_pos)
    (tCL P (kN x) t)
theorem oel (P : oY.ac5 F circumference)
    {gamma : ℝ → M} (kN : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma) (t : ℝ) :
    aik P.flow (fun x _ => aOo P gamma x) t ≤
      aik F (fun x _ => gamma x) t + circumference := by
  let := P.charts.chartedSpace
  let v : ℝ → ℝ := fun x => oc F (fun y _ => gamma y) t x
  let w : ℝ → ℝ := fun x => oc P.flow (fun y _ => aOo P gamma y) t x
  have hv : Qd v := M04.bR2 (F.metric t) kN
  have hw : Qd w := M04.bR2 (P.flow.metric t)
    (jo7 P (by decide) kN)
  have hA : 0 < circumference / c9 := div_pos P.circle.positive Real.two_pi_pos
  have hpoint (x : ℝ) : w x ≤ v x + circumference / c9 := by
    rw [show w x = Real.sqrt (v x ^ 2 + (circumference / c9) ^ 2) from
      kWU P (kN.mdifferentiableAt (by norm_num)) t]
    have hvx : 0 ≤ v x := Real.sqrt_nonneg _
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg hvx hA.le, by nlinarith⟩
  have hmono : (∫ x in (0 : ℝ)..c9, w x) ≤
      ∫ x in (0 : ℝ)..c9, v x + circumference / c9 :=
    intervalIntegral.integral_mono (μ := MeasureTheory.volume)
      (show (0 : ℝ) ≤ c9 from Real.two_pi_pos.le)
      (hw.intervalIntegrable 0 c9)
      ((hv.intervalIntegrable 0 c9).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hv.intervalIntegrable 0 c9) intervalIntegrable_const,
    intervalIntegral.integral_const] at hmono
  have hconstant : c9 * (circumference / c9) = circumference := by
    have p8 : c9 ≠ 0 := ne_of_gt Real.two_pi_pos
    field_simp
  change (∫ x in (0 : ℝ)..c9, w x) ≤ (∫ x in (0 : ℝ)..c9, v x) + circumference
  simpa only [sub_zero, smul_eq_mul, hconstant] using hmono
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology unitInterval
universe u v
namespace PoincareMT.u9
open Proofs.lT
theorem odY
    {M : Type u} [Qc M] [T2Space M]
    [Qe lQ M] [Qi (𝓡 3) ∞ M]
    {Z : Type v} [Qc Z]
    (g : RiemannianMetric 3 M) (hcompact : Qu (univ : Set M)) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ Gamma0 Gamma1 : ContinuousMap Z (yW (M := M)),
        (∀ z (x : q9),
          g.edist (Gamma1 z x) (Gamma0 z x) < ENNReal.ofReal delta) →
        Gamma0.Homotopic Gamma1 ∧
          ∀ z, a9Q (Gamma0 z) → a9Q (Gamma1 z) := by
  classical
  obtain ⟨C, U, _B, _hU, _hdiag, _hB, h0, h1, _hfix, hC, _hp, _hq, cQ⟩ :=
    nRm g hcompact
  obtain ⟨delta, hdelta, hpair⟩ := cQ 1 zero_lt_one
  refine ⟨delta, hdelta, ?_⟩
  intro Gamma0 Gamma1 lZ
  let ad9 : Z → ℝ → M := fun z => qo (Gamma0 z)
  let agM : Z → ℝ → M := fun z => qo (Gamma1 z)
  have aqI (z : Z) (x : ℝ) : (agM z x, ad9 z x) ∈ U := by
    let q : q9 := ⟨lO x, amC x⟩
    have heq (gamma : yW (M := M)) : qo gamma x = gamma q :=
      gamma.boundary q
    apply (hpair _ _ ?_).1
    change g.edist (qo (Gamma1 z) x) (qo (Gamma0 z) x) < _
    rw [heq, heq]
    exact lZ z q
  let beta : (I × Z) → ℝ → M := fun w x => C (w.1, agM w.2 x, ad9 w.2 x)
  have l7 (w : I × Z) (x : ℝ) :
      Qt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (w.1, agM w.2 x, ad9 w.2 x) :=
    hC _ ⟨w.1.2, aqI w.2 x⟩
  have odZ (z : Z) : Qm 𝓘(ℝ, ℝ) (𝓡 3) 1 (ad9 z) :=
    bn9 (Gamma0 z)
  have od0 (z : Z) : Qm 𝓘(ℝ, ℝ) (𝓡 3) 1 (agM z) :=
    bn9 (Gamma1 z)
  have p8 (w : I × Z) : Function.Periodic (beta w) c9 := by
    intro x
    change C (w.1, qo (Gamma1 w.2) (x + acA),
      qo (Gamma0 w.2) (x + acA)) = _
    rw [bEE (Gamma1 w.2), bEE (Gamma0 w.2)]
  have oD (w : I × Z) : Qm 𝓘(ℝ, ℝ) (𝓡 3) 1 (beta w) := by
    intro x
    exact (l7 w x).comp x
      (contMDiffAt_const.prodMk ((od0 w.2 x).prodMk (odZ w.2 x)))
  have hj0 : Qd (fun w : (I × Z) × ℝ =>
      bsK (n := 3) (ad9 w.1.2) w.2) :=
    fcw.comp
      ((Gamma0.continuous.comp continuous_fst.snd).prodMk continuous_snd)
  have hj1 : Qd (fun w : (I × Z) × ℝ =>
      bsK (n := 3) (agM w.1.2) w.2) :=
    fcw.comp
      ((Gamma1.continuous.comp continuous_fst.snd).prodMk continuous_snd)
  have hv0 : Qd (fun w : (I × Z) × ℝ => ad9 w.1.2 w.2) :=
    (FiberBundle.continuous_proj lQ (Qk (𝓡 3))).comp hj0
  have hv1 : Qd (fun w : (I × Z) × ℝ => agM w.1.2 w.2) :=
    (FiberBundle.continuous_proj lQ (Qk (𝓡 3))).comp hj1
  have ht : Qd (fun w : (I × Z) × ℝ => (w.1.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst.fst
  have anc : Qd (fun w : (I × Z) × ℝ =>
      ((w.1.1 : ℝ), agM w.1.2 w.2, ad9 w.1.2 w.2)) :=
    ht.prodMk (hv1.prodMk hv0)
  have hvalue : Qd (fun w : (I × Z) × ℝ => beta w.1 w.2) :=
    continuous_iff_continuousAt.mpr fun w =>
      (l7 w.1 w.2).continuousAt.comp
        (f := fun v : (I × Z) × ℝ =>
          ((v.1.1 : ℝ), agM v.1.2 v.2, ad9 v.1.2 v.2))
        anc.continuousAt
  have aBR : Qd (fun w : (I × Z) × ℝ =>
      (⟨(w.1.1 : ℝ), 0⟩ : Qp 𝓘(ℝ, ℝ) ℝ)) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).comp ht
  have tB2 : Qd (fun w : (I × Z) × ℝ =>
      (⟨(agM w.1.2 w.2, ad9 w.1.2 w.2),
        (jV (agM w.1.2) w.2, jV (ad9 w.1.2) w.2)⟩ :
        Qp ((𝓡 3).prod (𝓡 3)) (M × M))) :=
    (contMDiff_equivTangentBundleProd_symm («I» := 𝓡 3) (I' := 𝓡 3)
      (M := M) (M' := M) (n := 0)).continuous.comp (hj1.prodMk hj0)
  have fHt : Qd (fun w : (I × Z) × ℝ =>
      (⟨((w.1.1 : ℝ), agM w.1.2 w.2, ad9 w.1.2 w.2),
        (0, jV (agM w.1.2) w.2, jV (ad9 w.1.2) w.2)⟩ :
        Qp (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (ℝ × (M × M)))) :=
    (contMDiff_equivTangentBundleProd_symm («I» := 𝓘(ℝ, ℝ))
      (I' := (𝓡 3).prod (𝓡 3)) (M := ℝ) (M' := M × M) (n := 0)).continuous.comp
        (aBR.prodMk tB2)
  have azZ : Qd (fun w : (I × Z) × ℝ =>
      tangentMap (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        ⟨((w.1.1 : ℝ), agM w.1.2 w.2, ad9 w.1.2 w.2),
          (0, jV (agM w.1.2) w.2, jV (ad9 w.1.2) w.2)⟩) :=
    continuous_iff_continuousAt.mpr fun w =>
      (c7z (l7 w.1 w.2)).comp
        fHt.continuousAt
  have fO : Qd (fun w : (I × Z) × ℝ =>
      bsK (n := 3) (beta w.1) w.2) := by
    apply azZ.congr
    intro w
    have hd0 := (odZ w.1.2 w.2).mdifferentiableAt one_ne_zero
    have hd1 := (od0 w.1.2 w.2).mdifferentiableAt one_ne_zero
    have hchain := mfderiv_comp_apply
      (f := fun x => ((w.1.1 : ℝ), agM w.1.2 x, ad9 w.1.2 x)) (g := C) w.2
      ((l7 w.1 w.2).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_const.prodMk (hd1.prodMk hd0)) (1 : ℝ)
    erw [mfderiv_prodMk mdifferentiableAt_const (hd1.prodMk hd0),
      mfderiv_prodMk hd1 hd0] at hchain
    simp only [mfderiv_const] at hchain
    apply TotalSpace.ext
    · rfl
    · exact heq_of_eq hchain.symm
  obtain ⟨K, hK⟩ := joU beta p8 oD hvalue fO
  let H : I × Z → yW (M := M) := fun w =>
    if w.1 = 0 then Gamma0 w.2 else if w.1 = 1 then Gamma1 w.2 else K w
  have hH0 (z : Z) : H (0, z) = Gamma0 z := by simp only [H, if_true]
  have hH1 (z : Z) : H (1, z) = Gamma1 z := by simp only [H, one_ne_zero, if_false, if_true]
  have aTm (w : I × Z) (x : ℝ) : qo (H w) x = beta w x := by
    rcases w with ⟨t, z⟩
    dsimp only [H]
    split_ifs with ht0 ht1
    · subst t
      exact (h0 _ _).symm
    · subst t
      exact (h1 _ (aqI z x)).symm
    · exact hK _ _
  have aap (w : I × Z) (q : q9) :
      H w q = K w q ∧ aSw (H w) q = aSw (K w) q := by
    obtain ⟨x, _hx, hxq⟩ := cOw q
    have hq : (⟨lO x, amC x⟩ : q9) = q :=
      Subtype.ext hxq
    have heq : qo (H w) = qo (K w) :=
      funext fun y => (aTm w y).trans (hK w y).symm
    have fq (gamma : yW (M := M)) :
        qo gamma x = gamma q := by
      change gamma.extension (lO x) = gamma q
      rw [← hq]
      exact gamma.boundary ⟨lO x, amC x⟩
    constructor
    · exact (fq (H w)).symm.trans ((congrFun heq x).trans (fq (K w)))
    · have hj (gamma : yW (M := M)) :
          bsK (qo gamma) x = aSw gamma q := by
        simpa only [hq] using joV gamma x
      rw [← hj (H w), ← hj (K w), heq]
  have hH : Qd H := by
    have hcan := (c7O _).mp K.continuous
    apply (c7O H).mpr
    constructor
    · exact hcan.1.congr (fun w => ContinuousMap.ext (fun q => (aap w q).1.symm))
    · exact hcan.2.congr (fun w => ContinuousMap.ext (fun q => (aap w q).2.symm))
  let hom : Gamma0.Homotopy Gamma1 :=
    { toFun := H
      continuous_toFun := hH
      map_zero_left := hH0
      map_one_left := hH1 }
  refine ⟨⟨hom⟩, ?_⟩
  intro z aag
  let p : Path (Gamma0 z) (Gamma1 z) :=
    ⟨⟨fun t => hom (t, z), hom.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      hom.apply_zero z, hom.apply_one z⟩
  exact joW p.symm aag
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem RiemannianMetric.ckU (g : RiemannianMetric n M)
    (p : M) (r : ℝ) (v : Qk (𝓡 n) p) :
    g.cV p (r • v) = |r| * g.cV p v := by
  simp only [RiemannianMetric.cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
theorem u9.tBY [T2Space M]
    (g : RiemannianMetric n M) (D : aO g) {ell : ℝ} (hell : 0 < ell)
    (p q : M) {R : ℝ} (hR : 0 < R) (hcompact : Qu (closure (g.ball p R)))
    (hq : q ∈ g.ball p R) : Nonempty (cfk g D ell p q) := by
  obtain ⟨epsilon, hepsilon, gamma, kN, hstart, ax8, hmin⟩ :=
    g.cro p q hR hcompact hq
  obtain ⟨C, hC⟩ := kN.bxo (by linarith)
  let alpha : ℝ → M := fun s => gamma (ell⁻¹ * s)
  let U : Set ℝ := (fun s : ℝ => ell⁻¹ * s) ⁻¹' Ioo (-epsilon) (1 + epsilon)
  have hU : IsOpen U := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  have hunit : Icc (0 : ℝ) 1 ⊆ Ioo (-epsilon) (1 + epsilon) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have jg (s : ℝ) (hs : s ∈ Icc 0 ell) : ell⁻¹ * s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hell.le) hs.1, ?_⟩
    calc
      ell⁻¹ * s ≤ ell⁻¹ * ell := mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hell.le)
      _ = 1 := inv_mul_cancel₀ hell.ne'
  have hsub : Icc 0 ell ⊆ U := fun s hs => hunit (jg s hs)
  have aal : g.og alpha U := kN.comp_mul ell⁻¹
  have oM (s : ℝ) (hs : s ∈ Icc 0 ell) :
      g.cV (alpha s) (jV alpha s) = (C : ℝ) / ell := by
    have hdiff := (kN.contMDiffAt_infty (hsub hs)).mdifferentiableAt (by simp)
    have u7 : Qh (fun r : ℝ => ell⁻¹ * r) ell⁻¹ s := by
      simpa using (hasDerivAt_id s).const_mul ell⁻¹
    have hCs : g.cV (gamma (ell⁻¹ * s))
        (jV gamma (ell⁻¹ * s)) = (C : ℝ) := hC _ (hsub hs)
    change g.cV (gamma (ell⁻¹ * s))
      (jV (fun r => gamma (ell⁻¹ * r)) s) = _
    rw [u9.b47 hdiff u7, g.ckU,
      abs_of_nonneg (inv_nonneg.mpr hell.le), hCs]
    exact (div_eq_inv_mul _ _).symm
  have uj : g.pathELength alpha 0 ell = ENNReal.ofReal (C : ℝ) := by
    rw [g.cPA oM, sub_zero]
    calc
      _ = ENNReal.ofReal (((C : ℝ) / ell) * ell) :=
        (ENNReal.ofReal_mul (div_nonneg C.2 hell.le)).symm
      _ = _ := congrArg ENNReal.ofReal (div_mul_cancel₀ (C : ℝ) hell.ne')
  have bon : g.pathELength gamma 0 1 = ENNReal.ofReal (C : ℝ) := by
    simpa using g.cPA (fun s hs => hC s (hunit hs))
  refine ⟨{
    map := alpha
    domain := U
    aHN := hU
    adn := hsub
    smooth := aal.contMDiffOn_infty
    start := by simpa [alpha] using hstart
    finish := by simpa [alpha, inv_mul_cancel₀ hell.ne'] using ax8
    speed := (C : ℝ) / ell
    eK1 := div_nonneg C.2 hell.le
    epr := oM
    equation := fun _ hs => aal.joT D hs
    minimizing := uj.trans (bon.symm.trans
      (kN.hF4 hepsilon hstart hmin)) }⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) (d : ℝ → ℝ → M)
theorem jpJ (hd : aeE F d)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨d y t, afv F d t y⟩ : Qp (𝓡 n) M)) := by
  intro x
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ x, ht⟩
  have hj := ((oY.czy F d hd).contMDiffAt
    (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hs : Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ => (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  exact hj.comp x hs
theorem bsO [T2Space M] (hd : aeE F d)
    (i : ℕ) :
    Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ =>
        (⟨d z.1 z.2, abb F d i z.2 z.1⟩ : Qp (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
  induction i with
  | zero => exact oY.dlO F d hd
  | succ i ih =>
    exact oY.h3j F d hd
      (fun z => abb F d i z.2 z.1) ih
theorem grv [T2Space M] (hd : aeE F d)
    {t : ℝ} (ht : t ∈ Ioo a b) (i : ℕ) :
    MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨d y t, abb F d i t y⟩ : Qp (𝓡 n) M)) := by
  intro x
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ x, ht⟩
  have hj := ((bsO F d hd i).contMDiffAt
    (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hs : Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ => (y, t)) x :=
    (differentiableAt_id.prodMk (differentiableAt_const t)).mdifferentiableAt
  exact hj.comp x hs
theorem oha [T2Space M] (hd : aeE F d)
    {phi : ℝ → ℝ} (jw : Je ℝ phi) (hpos : ∀ x, 0 < deriv phi x)
    {t : ℝ} (ht : t ∈ Ioo a b) (i : ℕ) (x : ℝ) :
    abb F (fun y s => d (phi y) s) i t x =
      abb F d i t (phi x) := by
  exact jpX F d
    ((hd.wA_regular t (Ioo_subset_Icc_self ht)).mdifferentiable (by norm_num))
    jw hpos (fun y => jpJ F d hd ht (phi y))
    (fun j y => grv F d hd ht j (phi y)) i x
theorem ojJ [T2Space M] (hd : aeE F d)
    {phi : ℝ → ℝ} (jw : Je ℝ phi) (hpos : ∀ x, 0 < deriv phi x)
    {t : ℝ} (ht : t ∈ Ioo a b) (i : ℕ) (x : ℝ) :
    aiN F (fun y s => d (phi y) s) i t x =
      aiN F d i t (phi x) := by
  unfold aiN
  rw [oha F d hd jw hpos ht i x]
section h4b
end h4b
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
open oY
theorem tOg :
    ∃ psi : ℝ → ℝ, ∃ P1 P2 : ℝ,
      0 ≤ P1 ∧ 0 ≤ P2 ∧ Qg ℝ ∞ psi ∧
      (∀ z, 0 ≤ psi z ∧ psi z ≤ 1) ∧
      (∀ z, |z| ≤ (3 / 8 : ℝ) → psi z = 1) ∧
      tsupport psi ⊆ Set.Ioo (-(9 / 20 : ℝ)) (9 / 20 : ℝ) ∧
      (∀ z, |deriv psi z| ≤ P1) ∧
      (∀ z, |deriv (deriv psi) z| ≤ P2) := by
  let f : ContDiffBump (0 : ℝ) :=
    { rIn := 3 / 8
      rOut := 7 / 16
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hf : Qg ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  have hd1 := (contDiff_infty_iff_deriv.mp hf).2
  have hd2 := (contDiff_infty_iff_deriv.mp hd1).2
  obtain ⟨P1, hP1⟩ := hd1.continuous.bounded_above_of_compact_support
    f.hasCompactSupport.deriv
  obtain ⟨P2, hP2⟩ := hd2.continuous.bounded_above_of_compact_support
    f.hasCompactSupport.deriv.deriv
  have okf (z : ℝ) : |deriv (f : ℝ → ℝ) z| ≤ P1 := by
    simpa only [Real.norm_eq_abs] using hP1 z
  have okg (z : ℝ) : |deriv (deriv (f : ℝ → ℝ)) z| ≤ P2 := by
    simpa only [Real.norm_eq_abs] using hP2 z
  refine ⟨f, P1, P2, (abs_nonneg _).trans (okf 0),
    (abs_nonneg _).trans (okg 0), hf, ?_, ?_, ?_, okf, okg⟩
  · intro z
    exact ⟨f.nonneg, f.le_one⟩
  · intro z hz
    apply f.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, f] using hz
  · intro z hz
    rw [f.tsupport_eq] at hz
    have habs : |z| ≤ (7 / 16 : ℝ) := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, f] using hz
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem tN1 (hc : aeE F c)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (x0 r : ℝ)
    (psi : ℝ → ℝ) (aad : Qg ℝ 2 psi) :
    Qg ℝ 2 (fun x => psi (akH F c t x0 x / r)) := by
  have hv : Qg ℝ 1 (oc F c t) := c8U F c hc ht
  let sigma := fun x => akH F c t x0 x
  have oO (x : ℝ) : Qh sigma (oc F c t x) x :=
    (hv.continuous.integral_hasStrictDerivAt x0 x).hasDerivAt
  have heq : deriv sigma = oc F c t := funext fun x => (oO x).deriv
  have hsmooth : Qg ℝ 2 sigma := by
    change ContDiff ℝ ((1 : ℕ∞ω) + 1) sigma
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (oO x).differentiableAt, by simp, ?_⟩
    rw [heq]
    exact hv
  exact aad.comp (hsmooth.div_const r)
theorem tN3 (hc : aeE F c)
    {t r : ℝ} (ht : t ∈ Set.Icc a b) (hr : 0 < r) (alpha beta x0 : ℝ)
    (psi : ℝ → ℝ) (aad : Qg ℝ 2 psi)
    (b9W : tsupport psi ⊆ Set.Ioo (-(9 / 20 : ℝ)) (9 / 20 : ℝ))
    (clh : (9 / 20 : ℝ) * r ≤ akH F c t alpha x0)
    (b9X : (9 / 20 : ℝ) * r ≤ akH F c t x0 beta) :
    psi (akH F c t x0 alpha / r) = 0 ∧
      psi (akH F c t x0 beta / r) = 0 ∧
      ab4 F c t (fun y => psi (akH F c t x0 y / r)) alpha = 0 ∧
      ab4 F c t (fun y => psi (akH F c t x0 y / r)) beta = 0 := by
  have hrev : akH F c t x0 alpha = -akH F c t alpha x0 :=
    intervalIntegral.integral_symm alpha x0
  have hleft : akH F c t x0 alpha / r ≤ -(9 / 20 : ℝ) := by
    apply (div_le_iff₀ hr).mpr
    rw [hrev]
    nlinarith only [clh]
  have hright : (9 / 20 : ℝ) ≤ akH F c t x0 beta / r :=
    (le_div_iff₀ hr).mpr b9X
  have okh : akH F c t x0 alpha / r ∉ tsupport psi := by
    intro hmem
    exact (not_lt_of_ge hleft) (b9W hmem).1
  have oki : akH F c t x0 beta / r ∉ tsupport psi := by
    intro hmem
    exact (not_lt_of_ge hright) (b9W hmem).2
  refine ⟨image_eq_zero_of_notMem_tsupport okh,
    image_eq_zero_of_notMem_tsupport oki, ?_, ?_⟩
  · rw [(k1v F c hc ht hr x0 alpha psi aad).2.1,
      deriv_of_notMem_tsupport okh, zero_div]
  · rw [(k1v F c hc ht hr x0 beta psi aad).2.1,
      deriv_of_notMem_tsupport oki, zero_div]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem okj (hc : aeE F c)
    (x0 x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Qh (fun tau => akH F c tau x0 x)
      (-(∫ y in x0..x,
        (abB F c t y + ajm F c t y) *
          oc F c t y)) t := by
  rcases le_total x0 x with horder | horder
  · exact gsx F c hc horder ht
  · have heq : (fun tau => akH F c tau x0 x) =
        (fun tau => -akH F c tau x x0) := by
      funext tau
      exact intervalIntegral.integral_symm x x0
    rw [heq]
    apply ((gsx F c hc horder ht).neg).congr_deriv
    rw [intervalIntegral.integral_symm x x0]
theorem tOn (hc : aeE F c)
    {K0 K1 K2 : ℝ} (af6 : awg F K0 K1 K2)
    (hK2 : 0 ≤ K2) {alpha beta x0 x : ℝ} (_hab : alpha ≤ beta)
    (hx0 : x0 ∈ Set.Icc alpha beta) (hx : x ∈ Set.Icc alpha beta)
    {t r B P1 : ℝ} (ht : t ∈ Set.Ioo a b) (hr : 0 < r) (hB : 0 ≤ B)
    (hcap : ∀ y ∈ Set.Icc alpha beta, ah2 F c t y ≤ B)
    (psi : ℝ → ℝ) (hP1 : 0 ≤ P1)
    (aad : Qq ℝ psi (akH F c t x0 x / r))
    (k1x : |deriv psi (akH F c t x0 x / r)| ≤ P1) :
    Qh (fun tau => psi (akH F c tau x0 x / r))
      ((deriv psi (akH F c t x0 x / r) / r) *
        (-(∫ y in x0..x,
          (abB F c t y + ajm F c t y) *
            oc F c t y))) t ∧
      |deriv (fun tau => psi (akH F c tau x0 x / r)) t| ≤
        (P1 / r) * (K2 * akH F c t alpha beta +
          B * aNF F c t alpha beta) := by
  let d : ℝ := -(∫ y in x0..x,
    (abB F c t y + ajm F c t y) * oc F c t y)
  have hd : Qh (fun tau => akH F c tau x0 x) d t :=
    okj F c hc x0 x ht
  have hchain : Qh (fun tau => psi (akH F c tau x0 x / r))
      ((deriv psi (akH F c t x0 x / r) / r) * d) t := by
    apply (aad.hasDerivAt.comp t (hd.div_const r)).congr_deriv
    ring
  refine ⟨hchain, ?_⟩
  have hclosed := Set.Ioo_subset_Icc_self ht
  have hV : Qd (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, hclosed⟩)
  have hK : Qd (ah2 F c t) :=
    (dl5 F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, hclosed⟩)
  have aj4 (l u : ℝ) (hlu : l ≤ u)
      (hl : l ∈ Set.Icc alpha beta) (hu : u ∈ Set.Icc alpha beta) :
      |deriv (fun tau => akH F c tau l u) t| ≤
        K2 * akH F c t alpha beta +
          B * aNF F c t alpha beta := by
    have cQ : ∀ y ∈ Set.Icc l u, ah2 F c t y ≤ B :=
      fun y hy => hcap y ⟨hl.1.trans hy.1, hy.2.trans hu.2⟩
    have hL : akH F c t l u ≤ akH F c t alpha beta :=
      intervalIntegral.integral_mono_interval hl.1 hlu hu.2
        (Filter.Eventually.of_forall (aPJ F c t)) (hV.intervalIntegrable _ _)
    have hT : aNF F c t l u ≤
        aNF F c t alpha beta :=
      intervalIntegral.integral_mono_interval hl.1 hlu hu.2
        (Filter.Eventually.of_forall fun y =>
          mul_nonneg (bIe F c t y) (aPJ F c t y))
        ((hK.mul hV).intervalIntegrable _ _)
    exact (okk F c hc af6 hlu ht cQ).trans
      (add_le_add (mul_le_mul_of_nonneg_left hL hK2) (mul_le_mul_of_nonneg_left hT hB))
  have fIM : |d| ≤ K2 * akH F c t alpha beta +
      B * aNF F c t alpha beta := by
    rw [← hd.deriv]
    rcases le_total x0 x with horder | horder
    · exact aj4 x0 x horder hx0 hx
    · have heq : (fun tau => akH F c tau x0 x) =
          (fun tau => -akH F c tau x x0) := by
        funext tau
        exact intervalIntegral.integral_symm x x0
      rw [heq, deriv.fun_neg, abs_neg]
      exact aj4 x x0 horder hx hx0
  rw [hchain.deriv, abs_mul, abs_div, abs_of_pos hr]
  exact mul_le_mul (div_le_div_of_nonneg_right k1x hr.le) fIM
    (abs_nonneg d) (div_nonneg hP1 hr.le)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tJu (F : bY n M (Icc a b))
    (c : ℝ → ℝ → M) (hc : aeE F c) {K0 K1 K2 R : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (hE : epu F c K0 K1 K2) (hR : 0 < R)
    (tO : (2 + aPK K0 K1 K2) * R * (b - a) ≤ 1 / 2)
    (oC : ∀ x, abB F c a x + 1 ≤ R) :
    ∀ x t, t ∈ Icc a b →
      abB F c t x + 1 ≤
        R / (1 - (2 + aPK K0 K1 K2) * R * (t - a)) ∧
      R / (1 - (2 + aPK K0 K1 K2) * R * (t - a)) ≤ 2 * R := by
  have hab : a < b := by
    obtain ⟨s, hs, r, hr, hne⟩ := F.nontrivial
    by_contra! h
    exact hne (by linarith [hs.1, hs.2, hr.1, hr.2])
  have hC : 0 ≤ aPK K0 K1 K2 := by unfold aPK; positivity
  apply Poincare.acI.tMx
    (U := fun x t => abB F c t x + 1)
    (V := fun x t => d5M F c t x)
    (p := c9) (by unfold c9; positivity) hab
    (by positivity) hR tO
    ((oY.c8X F c hc).add continuousOn_const)
    (fun t ht x => by simp only [k0E F c hc ht x])
    (fun x t ht => (oY.epZ F c hc ht x).add_const 1)
    _ oC
  intro x t ht hmax
  have gsr : IsLocalMax (abB F c t) x := by
    filter_upwards [hmax] with y hy
    change abB F c t y + 1 ≤ abB F c t x + 1 at hy
    change abB F c t y ≤ abB F c t x
    linarith
  have hq : Qg ℝ ∞ (abB F c t) :=
    (oY.cG9 F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hv : Qg ℝ ∞ (oc F c t) :=
    (oY.bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hvi := hv.inv (fun y => (oY.aDl F c hc (Ioo_subset_Icc_self ht) y).ne')
  have hdiff : am2 F c t (abB F c t) x ≤ 0 :=
    Poincare.acI.tME gsr hq.continuous.continuousAt
      (hvi.differentiable (by simp) x)
      ((contDiff_infty_iff_deriv.mp hq).2.differentiable (by simp) x)
  have hnormal : 0 ≤ (F.metric t).inner (c x t) (bxT F c t x)
      (bxT F c t x) :=
    ((F.metric t).toRiemannianMetric.toCore (c x t)).re_inner_nonneg _
  have hqn := oY.bOJ F c t x
  have hksq := oY.bLo F c t x
  have hk : ah2 F c t x ≤ abB F c t x + 1 := by
    nlinarith [sq_nonneg (ah2 F c t x - 1)]
  have hsum : abB F c t x + ah2 F c t x ≤
      (abB F c t x + 1) ^ 2 := by
    nlinarith [sq_nonneg (abB F c t x)]
  have aek : (abB F c t x) ^ 2 ≤
      (abB F c t x + 1) ^ 2 := by nlinarith
  have hbound := hE.epX t ht x
  rw [(oY.epZ F c hc ht x).deriv] at hbound
  nlinarith only [hbound, hdiff, hnormal, aek, mul_le_mul_of_nonneg_left hsum hC]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ}
theorem jpH {gamma : ℝ → M}
    (kN : Qm 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma) :
    Qm 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun x => (⟨gamma x, jV (n := n) gamma x⟩ :
        Qp (𝓡 n) M)) := by
  have hone : Qm 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent 1
      (fun x : ℝ => (⟨x, 1⟩ : Qp 𝓘(ℝ, ℝ) ℝ)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  exact (kN.contMDiff_tangentMap (m := 1) (by norm_num)).comp hone
theorem fHM (F : bY n M (Set.Icc a b))
    (q : ℝ → ℝ → M) {t : ℝ}
    (oD : Qm 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun x => q x t))
    (ajq : ∀ x, jV (n := n) (fun y => q y t) x ≠ 0) :
    Qg ℝ 1 (oc F q t) := by
  have hX := jpH oD
  have kN : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun x => q x t) :=
    oD.of_le (by norm_num)
  have hpair : Qm 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, ℝ)) 1
      (fun x => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (q x t)
        ((F.metric t).inner (q x t) (jV (fun y => q y t) x)
          (jV (fun y => q y t) x))) :=
    (((F.metric t).contMDiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp
      kN).clm_bundle_apply₂ hX hX
  have hsq : Qm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (fun x => (F.metric t).inner (q x t) (jV (fun y => q y t) x)
        (jV (fun y => q y t) x)) := by
    intro x
    exact (Bundle.contMDiffAt_totalSpace.mp (hpair x)).2
  exact hsq.contDiff.sqrt fun x => ((F.metric t).pos _ _ (ajq x)).ne'
theorem b9M (F : bY n M (Set.Icc a b))
    (q : ℝ → ℝ → M) {t : ℝ}
    (oD : Qm 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun x => q x t))
    (ajq : ∀ x, jV (n := n) (fun y => q y t) x ≠ 0) :
    Qm 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun x => (⟨q x t, afv F q t x⟩ : Qp (𝓡 n) M)) := by
  have hX := jpH oD
  have alA (x : ℝ) : 0 < oc F q t x :=
    Real.sqrt_pos.mpr ((F.metric t).pos _ _ (ajq x))
  have hv : Qm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun x => (oc F q t x)⁻¹) :=
    ((fHM F q oD ajq).inv (fun x => (alA x).ne')).contMDiff
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(oD.of_le (by norm_num) x), ?_⟩
  have jU := (hv x).smul (Bundle.contMDiffAt_totalSpace.mp (hX x)).2
  apply jU.congr_of_eventuallyEq
  let e := trivializationAt (Qa ℝ (Fin n)) (Qk (𝓡 n)) (q x t)
  have iJ : ∀ᶠ y in 𝓝 x, q y t ∈ e.baseSet :=
    oD.continuous.continuousAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (q x t)))
  filter_upwards [iJ] with y hy
  change (e ⟨q y t, (oc F q t y)⁻¹ • jV (fun z => q z t) y⟩).2 =
    (oc F q t y)⁻¹ • (e ⟨q y t, jV (fun z => q z t) y⟩).2
  simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hy] using
    (e.continuousLinearMapAt ℝ (q y t)).map_smul
      (oc F q t y)⁻¹ (jV (fun z => q z t) y)
theorem tFk
    (F : bY n M (Set.Icc a b)) (q : ℝ → ℝ → M) (psi : ℝ → ℝ → ℝ)
    {t x : ℝ}
    (hq : Ql ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 n)
      (fun z : ℝ × ℝ => q z.1 z.2) (psi x t, t))
    (oD : Qm 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => q y t))
    (ajq : ∀ y, jV (n := n) (fun z => q z t) y ≠ 0)
    (ae0 : Je ℝ (fun y => psi y t))
    (hpos : ∀ y, 0 < deriv (fun z => psi z t) y)
    (hgauge : jV (n := n) (fun r => q (psi x t) r) t =
      (oc F q t (psi x t) ^ 2)⁻¹ •
        adf (F.connection t) (fun y => q y t)
          (fun y => jV (n := n) (fun z => q z t) y) (psi x t))
    (azn : Qh (psi x)
      (-(deriv (oc F q t) (psi x t) / oc F q t (psi x t) ^ 3)) t) :
    jV (n := n) (fun r => q (psi x r) r) t =
      adK F (fun y r => q (psi y r) r) t x := by
  exact tDO F q psi hq
    (oD.mdifferentiable (by norm_num))
    ((b9M F q oD ajq _).mdifferentiableAt (by simp))
    ae0 hpos ((jpH oD _).mdifferentiableAt (by simp))
    ((fHM F q oD ajq).differentiable (by simp) _).hasDerivAt
    (Real.sqrt_pos.mpr ((F.metric t).pos _ _ (ajq (psi x t)))).ne' hgauge azn
end PoincareMT.u9
end
section
open MeasureTheory Filter
namespace PoincareMT.u9
open amv cfq
variable {iota E : Type*} [Countable iota]
  [Qn E] [Qv ℝ E]
  [SecondCountableTopology E]
  [Qz (State iota)] [BorelSpace (State iota)]
theorem tIN (lambda : iota → NNReal) (w : State iota)
    {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    (M : E →L[ℝ] State iota →L[ℝ] State iota)
    (a : ℝ → State iota → E) (b : ℝ → State iota → State iota)
    (ha : Qd (Function.uncurry a)) (hb : Qd (Function.uncurry b))
    (eps A B : NNReal)
    (hlocal : ∀ᵐ t ∂aeL T,
      ‖a t 0‖ ≤ eps ∧
      (∀ z z', ‖z‖ ≤ r → ‖z'‖ ≤ r → ‖a t z - a t z'‖ ≤ A * ‖z - z'‖) ∧
      (∀ z z', ‖z‖ ≤ r → ‖z'‖ ≤ r → ‖b t z - b t z'‖ ≤ B * ‖z - z'‖))
    (hb0 : MemLp (fun t => b t 0) 2 (aeL T)) :
    ∃ N : csa lambda w T,
      N.bV9 = ‖M‖₊ * eps ∧
      N.aI9 = 2 * ‖M‖₊ * A ∧
      N.aOp = 2 * B ∧
      ∀ᵐ t ∂aeL T, ∀ x,
        N.toFun t x =
          M (a t (aea lambda (bsU lambda r x)))
            (aII lambda w t + x) +
          b t (aea lambda (bsU lambda r x)) ∧
        (‖aea lambda x‖ ≤ r →
          N.toFun t x = M (a t (aea lambda x))
            (aII lambda w t + x) + b t (aea lambda x)) := by
  let C := fun x => aea lambda (bsU lambda r x)
  have hC : Qd C :=
    (aea lambda).continuous.comp (ohO lambda hr)
  have hP : MemLp (aII lambda w) 2 (aeL T) :=
    (czp lambda w hT).1
  let P := hP.aestronglyMeasurable.mk (aII lambda w)
  have hPs : StronglyMeasurable P := hP.aestronglyMeasurable.stronglyMeasurable_mk
  have aQg : aII lambda w =ᵐ[aeL T] P :=
    hP.aestronglyMeasurable.ae_eq_mk
  have hPm : MemLp P 2 (aeL T) := (memLp_congr_ae aQg).mp hP
  let N := fun t x => M (a t (C x)) (P t + x) + b t (C x)
  have hac : Qd (fun z : ℝ × State iota => a z.1 (C z.2)) :=
    ha.comp (continuous_fst.prodMk (hC.comp continuous_snd))
  have hbc : Qd (fun z : ℝ × State iota => b z.1 (C z.2)) :=
    hb.comp (continuous_fst.prodMk (hC.comp continuous_snd))
  have awd : Qd (fun z : ℝ × State iota => M (a z.1 (C z.2)) z.2 + b z.1 (C z.2)) :=
    (M.continuous₂.comp (hac.prodMk continuous_snd)).add hbc
  have hbase : StronglyMeasurable (fun z : ℝ × State iota => M (a z.1 (C z.2)) (P z.1)) :=
    M.continuous₂.comp_stronglyMeasurable
      (hac.stronglyMeasurable.prodMk (hPs.comp_measurable measurable_fst))
  have hNm : Measurable (Function.uncurry N) := by
    convert awd.measurable.add_stronglyMeasurable hbase using 1
    funext z
    change M (a z.1 (C z.2)) (P z.1 + z.2) + b z.1 (C z.2) = _
    simp only [map_add, Pi.add_apply]
    abel
  have ha0 : Qd (fun t => a t 0) :=
    ha.comp (continuous_id.prodMk continuous_const)
  have hzero : MemLp (fun t => M (a t 0) (P t)) 2 (aeL T) := by
    apply hPm.of_le_mul (c := ‖M‖ * (eps : ℝ)) (M.aestronglyMeasurable_comp₂
      ha0.stronglyMeasurable.aestronglyMeasurable hPm.aestronglyMeasurable)
    filter_upwards [hlocal] with t ht
    calc
      _ ≤ ‖M‖ * ‖a t 0‖ * ‖P t‖ := M.le_opNorm₂ _ _
      _ ≤ (‖M‖ * (eps : ℝ)) * ‖P t‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht.1 (norm_nonneg M)) (norm_nonneg _)
  have c9f : MemLp (fun t => N t 0) 2 (aeL T) := by
    simp only [N, C, tIO, map_zero, add_zero]
    exact hzero.add hb0
  let R : csa lambda w T := {
    toFun := N
    measurable := hNm
    czq := c9f
    bV9 := ‖M‖₊ * eps
    aI9 := 2 * ‖M‖₊ * A
    aOp := 2 * B
    mixed := by
      filter_upwards [hlocal, aQg] with t ht hPt
      intro x y
      simpa only [N, C, hPt, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm] using
        tIP lambda hr M (a t) (b t)
          eps.coe_nonneg A.coe_nonneg B.coe_nonneg ht.1 ht.2.1 ht.2.2
          (P t) x y }
  refine ⟨R, rfl, rfl, rfl, ?_⟩
  filter_upwards [aQg] with t ht
  intro x
  constructor
  · simp only [R, N, C, ht]
  · intro hx
    simp only [R, N, C, ht, ohP lambda hr hx]
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.u9.csa
open amv
variable {iota : Type*} [Countable iota]
  [Qz (State iota)] [BorelSpace (State iota)]
  {lambda : iota → NNReal} {w : State iota} {T r : ℝ}
  (N : csa lambda w T)
theorem ogt (hT : 0 ≤ T) (hT1 : T ≤ 1) (hr : 0 ≤ r)
    (cQ : 2 * N.bV9 + 8 * N.aI9 * r +
      2 * N.aI9 *
        ‖(czp lambda w hT).1.toLp (aII lambda w)‖ +
      2 * N.aOp * Real.sqrt T < 1)
    (hzero : ‖N.czq.toLp (fun t => N.toFun t 0)‖ ≤
      (1 - (2 * N.bV9 + 8 * N.aI9 * r +
        2 * N.aI9 *
          ‖(czp lambda w hT).1.toLp (aII lambda w)‖ +
        2 * N.aOp * Real.sqrt T)) * r) :
    ∃ (F : aiB iota T) (U D G : ℝ → State iota),
      ‖F‖ ≤ r ∧
      U = (fun t => aKK lambda t.toNNReal (aea lambda w) +
        aD0 lambda F t) ∧
      D = (fun t => -bff lambda w t + a2M lambda F t) ∧
      G = (fun t => bff lambda w t + bsP lambda F t) ∧
      N.a8U hT F = F ∧
      U 0 = aea lambda w ∧ Qo U (Icc (0 : ℝ) T) ∧
      MemLp D 2 (aeL T) ∧ MemLp G 2 (aeL T) ∧
      (∀ᵐ t ∂aeL T, Qh U (D t) t) ∧
      (∀ᵐ t ∂aeL T, D t + G t = N.toFun t (awD hT lambda F t)) ∧
      (∀ᵐ t ∂aeL T, ∀ i, G t i = (lambda i : ℝ) * U t i) ∧
      (∀ᵐ t ∂aeL T, ∀ i,
        (aII lambda w t + awD hT lambda F t) i =
          (1 + (lambda i : ℝ)) * U t i) ∧
      (∫ t, ‖D t‖ ^ 2 ∂aeL T) + (∫ t, ‖G t‖ ^ 2 ∂aeL T) ≤
        2 * ‖w‖ ^ 2 + 2 * r ^ 2 ∧
      Tendsto (fun m : ℕ => (N.a8U hT)^[m] 0) atTop (𝓝 F) := by
  let P := (czp lambda w hT).1.toLp (aII lambda w)
  let kappa : NNReal :=
    ⟨2 * N.bV9 + 8 * N.aI9 * r +
      2 * N.aI9 * ‖P‖ + 2 * N.aOp * Real.sqrt T, by positivity⟩
  have kZA : ‖N.a8U hT 0‖ ≤ (1 - (kappa : ℝ)) * r := by
    rw [N.ogI]
    exact hzero
  obtain ⟨F, hF, hfix, hiter, _⟩ := ohR (N.a8U hT)
    hr (show kappa < 1 from cQ) kZA
    (fun V W hV hW => N.grA hT hT1 hr V W hV hW)
  let U := fun t => aKK lambda t.toNNReal (aea lambda w) +
    aD0 lambda F t
  let D := fun t => -bff lambda w t + a2M lambda F t
  let G := fun t => bff lambda w t + bsP lambda F t
  obtain ⟨hG0, ae0n⟩ := hT9 lambda w hT
  have hD1 := jqh hT (Lp.memLp F) lambda
  have hG1 := jpo hT (Lp.memLp F) lambda
  have hsource := N.d5z hT F
  rw [hfix] at hsource
  refine ⟨F, U, D, G, hF, rfl, rfl, rfl, hfix, ?_, ?_, hG0.neg.add hD1,
    hG0.add hG1, ?_, ?_, ?_, ?_, ?_, hiter⟩
  · simp [U, kZf, hD7]
  · exact ((grM lambda (aea lambda w)).comp
      continuous_real_toNNReal).continuousOn.add
        (grX hT (Lp.memLp F) lambda)
  · filter_upwards [tH4 lambda w hT,
      tIQ hT (Lp.memLp F) lambda] with t h0 h1
    exact h0.add h1
  · filter_upwards [dOB hT (Lp.memLp F) lambda,
      hsource] with t ht hN
    calc
      _ = a2M lambda F t + bsP lambda F t := by dsimp [D, G]; abel
      _ = F t := ht
      _ = _ := hN
  · filter_upwards [dOV hT (Lp.memLp F) lambda,
      ae_restrict_mem measurableSet_Ioc] with t ht hmem
    intro i
    change bff lambda w t i + bsP lambda F t i =
      (lambda i : ℝ) * (aKK lambda t.toNNReal (aea lambda w) i +
        aD0 lambda F t i)
    rw [hY5 lambda w hmem.1, ohm, fIj,
      Real.coe_toNNReal t hmem.1.le, ht i]
    ring
  · filter_upwards [kZB hT lambda F,
      ae_restrict_mem measurableSet_Ioc] with t ht hmem
    intro i
    change aII lambda w t i + awD hT lambda F t i =
      (1 + (lambda i : ℝ)) *
        (aKK lambda t.toNNReal (aea lambda w) i + aD0 lambda F t i)
    rw [ohl lambda w hmem.1, ht i, fIj,
      Real.coe_toNNReal t hmem.1.le]
    ring
  · have hsum (u v : ℝ → State iota) (hu : MemLp u 2 (aeL T))
        (hv : MemLp v 2 (aeL T)) :
        (∫ t, ‖u t + v t‖ ^ 2 ∂aeL T) ≤
          2 * (∫ t, ‖u t‖ ^ 2 ∂aeL T) + 2 * (∫ t, ‖v t‖ ^ 2 ∂aeL T) := by
      have hui := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
      have hvi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
      calc
        _ ≤ ∫ t, 2 * ‖u t‖ ^ 2 + 2 * ‖v t‖ ^ 2 ∂aeL T := by
          apply integral_mono_ae
            ((memLp_two_iff_integrable_sq_norm (hu.add hv).aestronglyMeasurable).mp (hu.add hv))
            ((hui.const_mul 2).add (hvi.const_mul 2))
          exact Eventually.of_forall (fun t => by
            have hn := pow_le_pow_left₀ (norm_nonneg (u t + v t)) (norm_add_le (u t) (v t)) 2
            change ‖u t + v t‖ ^ 2 ≤ 2 * ‖u t‖ ^ 2 + 2 * ‖v t‖ ^ 2
            nlinarith [sq_nonneg (‖u t‖ - ‖v t‖)])
        _ = _ := by
          rw [integral_add (hui.const_mul 2) (hvi.const_mul 2),
            integral_const_mul, integral_const_mul]
    have hDE := hsum (-bff lambda w) (a2M lambda F) hG0.neg hD1
    have hGE := hsum (bff lambda w) (bsP lambda F) hG0 hG1
    simp only [Pi.neg_apply, norm_neg] at hDE
    have hRE := kZC hT (Lp.memLp F) lambda
    rw [← fc1] at hRE
    have hFr := (sq_le_sq₀ (norm_nonneg F) hr).mpr hF
    change (∫ t, ‖-bff lambda w t + a2M lambda F t‖ ^ 2
      ∂aeL T) + (∫ t, ‖bff lambda w t + bsP lambda F t‖ ^ 2
      ∂aeL T) ≤ _
    nlinarith
end PoincareMT.u9.csa
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem ogY {g : RiemannianMetric n M}
    (D : aO g) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (p q : M) (hq : q ∈ (chartAt E p).source) (u v : E) :
    let φ : E → ℝ := f ∘ (chartAt E p).symm
    D.k8 f q (aaf p u q) (aaf p v q) =
      fderiv ℝ (fderiv ℝ φ) ((chartAt E p) q) u v -
        fderiv ℝ φ ((chartAt E p) q)
          (ajp (g.c7 (chartAt E p).symm)
            ((chartAt E p) q) u v) := by
  let A := abq.aaZ
    (g.c7 (chartAt E p).symm) ((chartAt E p) q) u
  apply kYY D f p q hq univ isOpen_univ (mem_univ q)
    hf.contMDiffOn u v A
  intro w
  have h := gq2 D p ((chartAt E p) q)
    ((chartAt E p).map_source hq) u w
  rw [(chartAt E p).left_inv hq] at h
  exact h.symm
theorem tHz {a b : ℝ} (F : bY n M (Icc a b))
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (p : M) :
    Qj ℝ ∞
      (fun z : (ℝ × E) × E =>
        (F.connection z.1.1).k8 f ((chartAt E p).symm z.1.2)
          (aaf p z.2 ((chartAt E p).symm z.1.2))
          (aaf p z.2 ((chartAt E p).symm z.1.2)))
      ((Icc a b ×ˢ (chartAt E p).target) ×ˢ univ) := by
  let c := chartAt E p
  let φ : E → ℝ := f ∘ c.symm
  let S : Set ((ℝ × E) × E) := (Icc a b ×ˢ c.target) ×ˢ univ
  have hφ : Qj ℝ ∞ φ c.target :=
    (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 n) (x := p))).contDiffOn
  have hD := hφ.fderiv_of_isOpen c.open_target (m := ∞) (by simp)
  have hDD := hD.fderiv_of_isOpen c.open_target (m := ∞) (by simp)
  have hy : Qj ℝ ∞ (fun z : (ℝ × E) × E => z.1.2) S :=
    contDiff_fst.snd.contDiffOn
  have hDy : Qj ℝ ∞ (fun z : (ℝ × E) × E => fderiv ℝ φ z.1.2) S :=
    hD.comp hy (fun _ hz => hz.1.2)
  have tHA : Qj ℝ ∞
      (fun z : (ℝ × E) × E => fderiv ℝ (fderiv ℝ φ) z.1.2) S :=
    hDD.comp hy (fun _ hz => hz.1.2)
  have hexpr := ((tHA.clm_apply contDiffOn_snd).clm_apply contDiffOn_snd).sub
    (hDy.clm_apply (tDN F p))
  apply hexpr.congr
  intro z hz
  have h := ogY (F.connection z.1.1) hf p (c.symm z.1.2)
    (c.map_target hz.1.2) z.2 z.2
  dsimp only at h
  rw [c.right_inv hz.1.2] at h
  exact h
end PoincareMT.u9
end
section
open AddCircle PoincareMT.amv
open scoped ContDiff
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
noncomputable def dzg :
    (C(Qb L, ℝ) × C(Qb L, ℝ)) →L[ℝ] State (ℤ × Fin 2) :=
  aDm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ |>.comp
      ((ContinuousMap.toLp 2 haarAddCircle ℂ).restrictScalars ℝ |>.comp
        ((Complex.ofRealCLM.compLeftContinuous ℝ (Qb L)).comp
          (ContinuousLinearMap.fst ℝ _ _ - ContinuousLinearMap.snd ℝ _ _))))
theorem kYq (f f1 f2 : C(Qb L, ℝ))
    (h1 : ∀ x : ℝ, Qh (fun y : ℝ => f (y : Qb L)) (f1 (x : Qb L)) x)
    (h2 : ∀ x : ℝ, Qh (fun y : ℝ => f1 (y : Qb L)) (f2 (x : Qb L)) x) :
    (∀ n : ℤ, aDm.symm (dzg (f, f2)) n =
      ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
        fourierCoeff (Complex.ofRealCLM.compLeftContinuous ℝ (Qb L) f) n) ∧
    b9N (L := L) 1 0 (by omega) (dzg (f, f2)) = f ∧
    b9N (L := L) 0 0 (by omega)
      (aea (aTn L) (dzg (f, f2))) = f := by
  let A := Complex.ofRealCLM.compLeftContinuous ℝ (Qb L)
  have hc1 (x : ℝ) : Qh (fun y : ℝ => A f (y : Qb L))
      (A f1 (x : Qb L)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (h1 x)
  have hc2 (x : ℝ) : Qh (fun y : ℝ => A f1 (y : Qb L))
      (A f2 (x : Qb L)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (h2 x)
  have hcoeff (n : ℤ) : aDm.symm (dzg (f, f2)) n =
      ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) * fourierCoeff (A f) n := by
    change aDm.symm (aDm
      (fourierBasis.repr (ContinuousMap.toLp 2 haarAddCircle ℂ (A (f - f2))))) n = _
    simp only [LinearIsometryEquiv.symm_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply]
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_toLp,
      hY6 (A f1) (A f2) hc2,
      hY6 (A f) (A f1) hc1]
    push_cast
    linear_combination -(fourierCoeff (A f) n *
      (2 * (Real.pi : ℂ) * n / (L : ℂ)) ^ 2) * Complex.I_sq
  have heq1 : deriv (fun x : ℝ => f (x : Qb L)) =
      fun x : ℝ => f1 (x : Qb L) := funext (fun x => (h1 x).deriv)
  have heq2 : deriv (fun x : ℝ => f1 (x : Qb L)) =
      fun x : ℝ => f2 (x : Qb L) := funext (fun x => (h2 x).deriv)
  have hf : Qg ℝ 2 (fun x : ℝ => f (x : Qb L)) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x => (h1 x).differentiableAt, by norm_num, ?_⟩
    rw [heq1, contDiff_one_iff_deriv]
    refine ⟨fun x => (h2 x).differentiableAt, ?_⟩
    rw [heq2]
    exact f2.continuous.comp (AddCircle.continuous_mk' L)
  obtain ⟨w, hw, hrec, tIc⟩ := tId f hf
  have jp8 : dzg (f, f2) = w := by
    apply aDm.symm.injective
    apply lp.ext
    funext n
    exact (hcoeff n).trans (hw n).symm
  exact ⟨hcoeff, jp8 ▸ hrec, jp8 ▸ tIc⟩
end PoincareMT.u9
end
section
open scoped ContDiff
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
variable {E : Type*} [Qn E] [Qv ℝ E] [Qy E]
theorem tF1 (f : C(Qb L, E))
    (hf : Qg ℝ 2 (fun x : ℝ => f (x : Qb L))) :
    ∃ f1 f2 : C(Qb L, E),
      (∀ x : ℝ, Qh (fun y : ℝ => f (y : Qb L)) (f1 (x : Qb L)) x) ∧
      (∀ x : ℝ, Qh (fun y : ℝ => f1 (y : Qb L)) (f2 (x : Qb L)) x) ∧
      ∀ t : ℝ, Qg ℝ 2 (fun x : ℝ => aJI t f (x : Qb L)) ∧
        (∀ x : ℝ, Qh (fun y : ℝ => aJI t f (y : Qb L))
          (aJI t f1 (x : Qb L)) x) ∧
        (∀ x : ℝ, Qh (fun y : ℝ => aJI t f1 (y : Qb L))
          (aJI t f2 (x : Qb L)) x) := by
  let u := fun x : ℝ => f (x : Qb L)
  have hu : Differentiable ℝ u := hf.differentiable (by norm_num)
  have hu1 : Qg ℝ 1 (deriv u) := hf.deriv' (n := 1)
  have hd1 : Differentiable ℝ (deriv u) := hu1.differentiable (by norm_num)
  have hp : Function.Periodic u L := by
    intro x
    simp only [u, AddCircle.coe_add_period]
  have hp1 : Function.Periodic (deriv u) L := by
    intro x
    have h : Qh (fun y => u (y + L)) (deriv u (x + L)) x := by
      simpa only [Function.comp_def, one_smul, id_eq] using
        (hu (x + L)).hasDerivAt.scomp x ((hasDerivAt_id x).add_const L)
    rw [show (fun y => u (y + L)) = u from funext hp] at h
    exact h.unique (hu x).hasDerivAt
  have hp2 : Function.Periodic (deriv (deriv u)) L := by
    intro x
    have h : Qh (fun y => deriv u (y + L)) (deriv (deriv u) (x + L)) x := by
      simpa only [Function.comp_def, one_smul, id_eq] using
        (hd1 (x + L)).hasDerivAt.scomp x ((hasDerivAt_id x).add_const L)
    rw [show (fun y => deriv u (y + L)) = deriv u from funext hp1] at h
    exact h.unique (hd1 x).hasDerivAt
  let f1 : C(Qb L, E) := ⟨hp1.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
      hu1.continuous⟩
  let f2 : C(Qb L, E) := ⟨hp2.lift,
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
      hu1.continuous_deriv_one⟩
  have h1 (x : ℝ) : Qh (fun y : ℝ => f (y : Qb L)) (f1 (x : Qb L)) x :=
    (hu x).hasDerivAt
  have h2 (x : ℝ) : Qh (fun y : ℝ => f1 (y : Qb L)) (f2 (x : Qb L)) x :=
    (hd1 x).hasDerivAt
  refine ⟨f1, f2, h1, h2, fun t => ?_⟩
  have hG1 := oic t f f1 h1
  have hG2 := oic t f1 f2 h2
  have heq1 : deriv (fun x : ℝ => aJI t f (x : Qb L)) =
      fun x : ℝ => aJI t f1 (x : Qb L) :=
    funext (fun x => (hG1 x).deriv)
  have heq2 : deriv (fun x : ℝ => aJI t f1 (x : Qb L)) =
      fun x : ℝ => aJI t f2 (x : Qb L) :=
    funext (fun x => (hG2 x).deriv)
  refine ⟨?_, hG1, hG2⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hG1 x).differentiableAt, by norm_num, ?_⟩
  rw [heq1, contDiff_one_iff_deriv]
  refine ⟨fun x => (hG2 x).differentiableAt, ?_⟩
  rw [heq2]
  exact (aJI t f2).continuous.comp (AddCircle.continuous_mk' L)
end PoincareMT.u9
end
section
open MeasureTheory
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
  {E : Type*} [Qn E] [Qv ℝ E]
theorem kZR (t : ℝ) (f : C(Qb L, E)) :
    Integrable (fun s : ℝ => ((-2 * s) * aKa 1 s) •
      aAv (2 * Real.sqrt t * s) f) := by
  have hK1 : Integrable (fun s : ℝ => (-2 * s) * aKa 1 s) := by
    convert! (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (-2 * (Real.sqrt (Real.pi / 1))⁻¹) using 1
    funext s
    dsimp only [aKa]
    ring
  have hKc : Qd (aKa 1) :=
    continuous_iff_continuousAt.mpr (fun _ => jqr.continuousAt)
  have hc : Qd (fun s : ℝ => ((-2 * s) * aKa 1 s) •
      aAv (2 * Real.sqrt t * s) f) :=
    ((continuous_const.mul continuous_id).mul hKc).smul
      (epR.comp
        ((continuous_const.mul continuous_id).prodMk continuous_const))
  apply (hK1.norm.mul_const ‖f‖).mono' hc.stronglyMeasurable.aestronglyMeasurable
  filter_upwards [] with s
  rw [norm_smul, (aAv _).norm_map]
variable [Qy E]
theorem oia {t : ℝ} (ht : 0 < t)
    (f g : C(Qb L, E))
    (hf : ∀ x : ℝ, Qh (fun y : ℝ => f (y : Qb L)) (g (x : Qb L)) x) :
    (∀ x : ℝ, aJI t g (x : Qb L) =
      (2 * Real.sqrt t)⁻¹ • ∫ s : ℝ, ((-2 * s) * aKa 1 s) •
        f ((x : Qb L) - ((2 * Real.sqrt t * s : ℝ) : Qb L))) ∧
    ‖aJI t g‖ ≤
      ((∫ s : ℝ, ‖(-2 * s) * aKa 1 s‖) / (2 * Real.sqrt t)) * ‖f‖ := by
  let A := 2 * Real.sqrt t
  have hA : 0 < A := by dsimp [A]; positivity
  have hK1 : Integrable (fun s : ℝ => (-2 * s) * aKa 1 s) := by
    convert! (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (-2 * (Real.sqrt (Real.pi / 1))⁻¹) using 1
    funext s
    dsimp only [aKa]
    ring
  have hi (h : C(Qb L, E)) (x : ℝ) :
      Integrable (fun s : ℝ => aKa 1 s •
        h ((x : Qb L) - ((A * s : ℝ) : Qb L))) :=
    (ContinuousMap.evalCLM ℝ (x : Qb L)).integrable_comp
      (d5A t h)
  have hi1 (x : ℝ) : Integrable (fun s : ℝ => ((-2 * s) * aKa 1 s) •
      f ((x : Qb L) - ((A * s : ℝ) : Qb L))) :=
    (ContinuousMap.evalCLM ℝ (x : Qb L)).integrable_comp
      (kZR t f)
  have oA (x : ℝ) : aJI t g (x : Qb L) =
      A⁻¹ • ∫ s : ℝ, ((-2 * s) * aKa 1 s) •
        f ((x : Qb L) - ((A * s : ℝ) : Qb L)) := by
    have hv (s : ℝ) : Qh
        (fun r : ℝ => f ((x : Qb L) - ((A * r : ℝ) : Qb L)))
        ((-A) • g ((x : Qb L) - ((A * s : ℝ) : Qb L))) s := by
      simpa only [Function.comp_def, id_eq, mul_one, QuotientAddGroup.mk_sub] using
        (hf (x - A * s)).scomp s (((hasDerivAt_id s).const_mul A).const_sub x)
    have hiv : Integrable (fun s : ℝ => aKa 1 s •
        ((-A) • g ((x : Qb L) - ((A * s : ℝ) : Qb L)))) := by
      convert! (hi g x).smul (-A) using 1
      funext s
      exact smul_comm _ _ _
    have h := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (u := aKa 1) (u' := fun s => (-2 * s) * aKa 1 s)
      (v := fun s : ℝ => f ((x : Qb L) - ((A * s : ℝ) : Qb L)))
      (v' := fun s : ℝ => (-A) • g ((x : Qb L) - ((A * s : ℝ) : Qb L)))
      (fun s _ => by simpa only [mul_one] using
        (jqr          (b := 1) (x := s)))
      (fun s _ => hv s) hiv (hi1 x) (hi f x)
    simp only [ContinuousLinearMap.lsmul_apply] at h
    simp_rw [smul_comm (aKa 1 _) (-A)] at h
    rw [integral_smul] at h
    have heq : A • aJI t g (x : Qb L) =
        ∫ s : ℝ, ((-2 * s) * aKa 1 s) •
          f ((x : Qb L) - ((A * s : ℝ) : Qb L)) := by
      rw [jqq]
      simpa only [A, neg_smul, neg_inj] using h
    calc
      _ = A⁻¹ • (A • aJI t g (x : Qb L)) := by
        rw [smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
      _ = _ := congrArg (fun z => A⁻¹ • z) heq
  refine ⟨oA, (ContinuousMap.norm_le _ (by positivity)).mpr ?_⟩
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [oA, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA)]
  have hnorm : ‖∫ s : ℝ, ((-2 * s) * aKa 1 s) •
      f ((x : Qb L) - ((A * s : ℝ) : Qb L))‖ ≤
      (∫ s : ℝ, ‖(-2 * s) * aKa 1 s‖) * ‖f‖ := by
    calc
      _ ≤ ∫ s : ℝ, ‖(-2 * s) * aKa 1 s‖ * ‖f‖ := by
        apply norm_integral_le_of_norm_le (hK1.norm.mul_const ‖f‖)
        filter_upwards [] with s
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _)
      _ = _ := integral_mul_const _ _
  calc
    _ ≤ A⁻¹ * ((∫ s : ℝ, ‖(-2 * s) * aKa 1 s‖) * ‖f‖) :=
      mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hA.le)
    _ = _ := by dsimp only [A]; ring
end PoincareMT.u9
end
section
open PoincareMT.amv
namespace PoincareMT.u9
variable {L : ℝ} {ι : Type*} [Fintype ι]
noncomputable def hYj :
    State ((ℤ × Fin 2) × ι) →L[ℝ] ((Fin 2 × ι) → lp (fun _ : ℤ => ℂ) 2) :=
  ContinuousLinearMap.pi (fun p : Fin 2 × ι =>
    ((czt (L := L) p.1 (by omega)).restrictScalars ℝ).comp
      (aDm.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj p.2).comp
          (aC4 ℝ).toContinuousLinearMap)))
variable [Fact (0 < L)]
theorem jpW (u : State ((ℤ × Fin 2) × ι)) :
    ‖hYj (L := L) u‖ ≤ ‖u‖ ∧
      (∀ p : Fin 2 × ι,
        aAw (L := L) 0 0 (by omega)
          (hYj (L := L) u p) =
        aAw (L := L) 1 p.1 (by omega)
          (aDm.symm (aC4 ℝ u p.2))) ∧
      ∀ (p : Fin 2 × ι) (x : Qb L),
        (aAw (L := L) 0 0 (by omega)
          (hYj (L := L) u p) x).re =
        akB (L := L) 1 p.1 (by omega) u x p.2 := by
  have hc (p : Fin 2 × ι) := jp9 (L := L)
    p.1 (by omega) (aDm.symm (aC4 ℝ u p.2))
  refine ⟨?_, fun p => (hc p).2, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
    intro p
    exact (hc p).1.trans (by
      rw [LinearIsometryEquiv.norm_map]
      exact (norm_le_pi_norm (aC4 ℝ u) p.2).trans (kZk ℝ u))
  · intro p x
    change (aAw (L := L) 0 0 (by omega)
      (czt (L := L) p.1 (by omega)
        (aDm.symm (aC4 ℝ u p.2))) x).re = _
    rw [(hc p).2]
    rfl
theorem ohw :
    let D := aAw (L := L) 0 0 (by omega)
    let Z := fun (u : State ((ℤ × Fin 2) × ι)) (i : ι) =>
      aDm.symm (aC4 ℝ u i)
    ∃ M : lp (fun _ : ℤ => ℂ) 2 →L[ℝ]
        State ((ℤ × Fin 2) × ι) →L[ℝ] State ((ℤ × Fin 2) × ι),
      (∀ a u i, D (Z (M a u) i) = D a * D (Z u i)) ∧
      ‖M‖ ≤ (1 + (Fintype.card ι : ℝ)) * 4 *
        ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
          csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖ ∧
      ∀ a, (∀ x, (D a x).im = 0) → ∀ u x i,
        akB (L := L) 0 0 (by omega) (M a u) x i =
          (D a x).re * akB (L := L) 0 0 (by omega) u x i := by
  let H := lp (fun _ : ℤ => ℂ) 2
  let S := aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ
  let R := aDm (ι := ℤ)
  let D := aAw (L := L) 0 0 (by omega)
  let Z := fun (u : State ((ℤ × Fin 2) × ι)) (i : ι) => R.symm (S u i)
  let d := ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
    csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖
  obtain ⟨B, hB, bHU⟩ := tIi (L := L)
  let BR := B.bilinearRestrictScalars ℝ
  let W : H →ₗ[ℝ] State ((ℤ × Fin 2) × ι) →ₗ[ℝ] State ((ℤ × Fin 2) × ι) :=
    LinearMap.mk₂ ℝ (fun a u => S.symm (fun i => R (BR a (Z u i))))
      (by
        intro a b u
        simp only [map_add, add_apply, ← Pi.add_def])
      (by
        intro c a u
        simp only [map_smul, smul_apply, ← Pi.smul_def])
      (by
        intro a u v
        simp only [Z, map_add, Pi.add_apply, ← Pi.add_def])
      (by
        intro c a u
        simp only [Z, map_smul, Pi.smul_apply, ← Pi.smul_def])
  have hW (a : H) (u : State ((ℤ × Fin 2) × ι)) :
      ‖W a u‖ ≤ ((1 + (Fintype.card ι : ℝ)) * 4 * d) * ‖a‖ * ‖u‖ := by
    have xO (i : ι) : ‖R (BR a (Z u i))‖ ≤ (4 * d) * ‖a‖ * ‖u‖ := by
      rw [R.norm_map]
      have hZ : ‖Z u i‖ ≤ ‖u‖ := by
        change ‖R.symm (S u i)‖ ≤ _
        rw [R.symm.norm_map]
        exact (norm_le_pi_norm (S u) i).trans (kZk ℝ u)
      calc
        _ ≤ ‖B‖ * ‖a‖ * ‖Z u i‖ := B.le_opNorm₂ _ _
        _ ≤ (4 * d) * ‖a‖ * ‖u‖ := by gcongr
    have hp : ‖(fun i => R (BR a (Z u i)))‖ ≤ (4 * d) * ‖a‖ * ‖u‖ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr xO
    calc
      _ ≤ (1 + (Fintype.card ι : ℝ)) * ‖(fun i => R (BR a (Z u i)))‖ :=
        ogV ℝ _
      _ ≤ (1 + (Fintype.card ι : ℝ)) * ((4 * d) * ‖a‖ * ‖u‖) := by gcongr
      _ = _ := by ring
  let M := W.mkContinuous₂ ((1 + (Fintype.card ι : ℝ)) * 4 * d) hW
  have hM (a : H) (u : State ((ℤ × Fin 2) × ι)) (i : ι) :
      D (Z (M a u) i) = D a * D (Z u i) := by
    change D (R.symm (S (S.symm (fun i => R (BR a (Z u i)))) i)) = _
    rw [S.apply_symm_apply, R.symm_apply_apply]
    exact hB a (Z u i)
  refine ⟨M, hM, W.mkContinuous₂_norm_le (by positivity) hW, ?_⟩
  intro a ha u x i
  change (D (Z (M a u) i) x).re = (D a x).re * (D (Z u i) x).re
  rw [hM]
  change ((D a x) * (D (Z u i) x)).re = _
  rw [Complex.mul_re, ha x, zero_mul, sub_zero]
end PoincareMT.u9
end
section
open PoincareMT.amv
namespace PoincareMT.u9
variable {L : ℝ} {ι : Type*} [Fintype ι]
noncomputable def arK (a : ℝ) :
    State ((ℤ × Fin 2) × ι) →L[ℝ] State ((ℤ × Fin 2) × ι) :=
  (aC4 ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.piMap (fun _ : ι => d5v (L := L) a)).comp
      (aC4 ℝ).toContinuousLinearMap)
theorem epJ (a : ℝ) (u : State ((ℤ × Fin 2) × ι)) :
    (∀ i, aC4 ℝ (arK (L := L) a u) i =
      d5v (L := L) a (aC4 ℝ u i)) ∧
      ‖arK (L := L) a u‖ = ‖u‖ := by
  have hs (i : ι) : aC4 ℝ (arK (L := L) a u) i =
      d5v (L := L) a (aC4 ℝ u i) := by
    change aC4 ℝ ((aC4 ℝ).symm
      (fun j => d5v (L := L) a (aC4 ℝ u j))) i = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hsq : ‖arK (L := L) a u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [jqa ℝ (arK (L := L) a u),
      jqa ℝ u]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs i, (fcU a _).2]
  refine ⟨hs, ?_⟩
  nlinarith [norm_nonneg u, norm_nonneg (arK (L := L) a u)]
theorem kZe :
    Qd (fun p : ℝ × State ((ℤ × Fin 2) × ι) =>
      arK (L := L) p.1 p.2) := by
  let S := aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ
  have harg (i : ι) : Qd (fun p : ℝ × State ((ℤ × Fin 2) × ι) =>
      (p.1, S p.2 i)) :=
    continuous_fst.prodMk ((continuous_apply i).comp (S.continuous.comp continuous_snd))
  have h (i : ι) := (tGU (L := L)).comp (harg i)
  exact S.symm.continuous.comp (continuous_pi h)
theorem kZi (m : ℤ × ι → ℝ)
    (u v : State ((ℤ × Fin 2) × ι))
    (h : ∀ p, v p = m (p.1.1, p.2) * u p) (a : ℝ) :
    ∀ p, arK (L := L) a v p =
      m (p.1.1, p.2) * arK (L := L) a u p := by
  have hs (i : ι) (p : ℤ × Fin 2) :
      aC4 ℝ v i p = m (p.1, i) * aC4 ℝ u i p := h (p, i)
  intro p
  change aC4 ℝ (arK (L := L) a v) p.2 p.1 =
    m (p.1.1, p.2) *
      aC4 ℝ (arK (L := L) a u) p.2 p.1
  rw [(epJ a v).1 p.2,
    (epJ a u).1 p.2]
  exact tGW (fun n => m (n, p.2))
    (aC4 ℝ u p.2) (aC4 ℝ v p.2) (hs p.2) a p.1
theorem ofr [Fact (0 < L)]
    (k j : ℕ) (hj : j ≤ k) (u : State ((ℤ × Fin 2) × ι)) (a : ℝ) :
    akB (L := L) k j hj (arK (L := L) a u) =
      aAv a (akB (L := L) k j hj u) := by
  ext x i
  change b9N (L := L) k j hj
    (aC4 ℝ (arK (L := L) a u) i) x =
      b9N (L := L) k j hj (aC4 ℝ u i) (x - (a : Qb L))
  rw [(epJ a u).1 i, tGX]
  rfl
theorem jpP :
    arK (L := L) (ι := ι) 0 = ContinuousLinearMap.id ℝ _ := by
  ext u p
  rcases p with ⟨p, i⟩
  have hs : aC4 ℝ (arK (L := L) 0 u) i =
      aC4 ℝ u i := by
    rw [(epJ 0 u).1 i]
    apply aDm.symm.injective
    rw [(fcU 0 _).1,
      (tIm (L := L)).1]
    rfl
  exact congrArg (fun v : State (ℤ × Fin 2) => v p) hs
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ}
theorem oeG
    {F : bY n M (Icc a b)} {circumference T : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hcont : Qo (fun z : ℝ × ℝ => c z.1 z.2) (univ ×ˢ Icc a T))
    (hper : ∀ t ∈ Icc a T, Function.Periodic (fun x => c x t) c9)
    (hreg : ∀ t ∈ Icc a T, Qm 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 (fun x => c x t))
    (a0y : ∀ t ∈ Icc a T, aKM P (fun x => c x t) t)
    (L0 : cPI P (fun x => c x a)) {t : ℝ} (ht : t ∈ Icc a T) :
    ∃ Lt : cPI P (fun x => c x t), Lt.degree = L0.degree := by
  let := P.charts.chartedSpace
  have htime (s : unitInterval) : a + (s : ℝ) * (t - a) ∈ Icc a T := by
    have hleft := mul_nonneg s.property.1 (sub_nonneg.mpr ht.1)
    have hright := mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr ht.1)
    constructor <;> nlinarith only [hleft, hright, ht.2]
  have afe : Qd
      (fun z : unitInterval × ℝ => c z.2 (a + (z.1 : ℝ) * (t - a))) :=
    hcont.comp_continuous
      (continuous_snd.prodMk (continuous_const.add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))
      (fun z => ⟨mem_univ _, htime z.1⟩)
  let H : C(unitInterval × ℝ, Qb circumference) :=
    ⟨fun z => (c z.2 (a + (z.1 : ℝ) * (t - a))).2, afe.snd⟩
  obtain ⟨L, _, r8, hshift⟩ := AddCircle.tLg
    H ⟨L0.lift, L0.regular.continuous⟩
    (fun x => by simpa [H, oY.a37.quotient] using (L0.fcu x).symm)
    (fun s x => congrArg Prod.snd (hper _ (htime s) x)) L0.bz4
  have hL : Qd (fun x => L (1, x)) :=
    L.continuous.comp (continuous_const.prodMk continuous_id)
  have hquot (x : ℝ) : P.circle.quotient (L (1, x)) = (c x t).2 := by
    simpa [H, oY.a37.quotient]
      using r8 (1, x)
  have tNb : Qm 𝓘(ℝ, ℝ) (𝓡 1) 2 (fun x => (c x t).2) :=
    (contMDiff_snd.comp P.charts.aI7).of_le (by decide) |>.comp (hreg t ht)
  have l7 := ojr P.circle tNb hL hquot
  have mo (x : ℝ) : 0 < deriv (fun y => L (1, y)) x := by
    have h := a0y t ht x
    rw [jo6 P ((hreg t ht).mdifferentiable (by norm_num))
      (l7.differentiable (by norm_num)) hquot] at h
    have hv : 0 ≤ oc P.flow (fun y _ => c y t) t x := Real.sqrt_nonneg _
    rcases div_pos_iff.mp h with h | h
    · exact h.1
    · exact (not_lt_of_ge hv h.2).elim
  exact ⟨⟨(fun x => L (1, x)), l7, L0.degree, L0.joR,
    hquot, hshift 1, mo⟩, rfl⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {a b : ℝ}
theorem yTk [T2Space M] [SecondCountableTopology M]
    (F : bY n M (Set.Icc a b)) {K0 K1 K2 : ℝ}
    (af6 : awg F K0 K1 K2)
    (circumference : ℝ) (hp : 0 < circumference) :
    Nonempty (ok1 F circumference K0 K1 K2) := by
  obtain ⟨P⟩ := k6M F circumference hp
  let := P.charts.chartedSpace
  obtain ⟨T⟩ := qar P.flow
  have hP := P.k7I af6
  exact ⟨{
    product := P
    joH := ck1 P
    bounds := hP
    hOx := T
    k11 := P.k11 T.e9
    slope := fun c hc => yTl P c hc hP
  }⟩
theorem yTj [T2Space M] [SecondCountableTopology M]
    (F : bY n M (Set.Icc a b)) (hcompact : Qu (Set.univ : Set M)) :
    Nonempty (jrv F) := by
  obtain ⟨K0, K1, K2, hK, af6⟩ := jqo F hcompact
  obtain ⟨T⟩ := qar F
  exact ⟨{
    K0 := K0
    K1 := K1
    K2 := K2
    nonnegative := hK
    bounds := af6
    hOx := T
    jrw := fun circumference hp => yTk F af6 circumference hp
  }⟩
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.nF
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {N : Type*} [Qc N] [T2Space N]
  [Qe E N] [Qi (𝓡 3) ∞ N]
theorem u8r
    (h : RiemannianMetric 3 N) (e : PartialDiffeomorph (𝓡 3) (𝓡 3) E N ∞)
    {a : ℝ} (ha : 0 < a) (hsource : ball (0 : E) a ⊆ e.source)
    (jG : ∀ z ∈ ball (0 : E) a, ∀ v : E,
      (1 / 8 : ℝ) * ‖v‖ ^ 2 ≤ h.inner (e z)
        (mfderiv (𝓡 3) (𝓡 3) e z v) (mfderiv (𝓡 3) (𝓡 3) e z v))
    {x : E} (hx : x ∈ closedBall (0 : E) (a / 64)) :
    let V : TopologicalSpace.Opens E := ⟨ball 0 a, isOpen_ball⟩
    let W : TopologicalSpace.Opens N :=
      ⟨e '' (V : Set E), e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        V.isOpen hsource⟩
    ∀ p : W, (p : N) = e x →
      p ∈ baB (ag0 h W) (a / 8) := by
  let V : TopologicalSpace.Opens E := ⟨ball 0 a, isOpen_ball⟩
  let W : TopologicalSpace.Opens N :=
    ⟨e '' (V : Set E), e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      V.isOpen hsource⟩
  have hxV : x ∈ (V : Set E) := closedBall_subset_ball (by linarith) hx
  have hKV : closedBall (0 : E) (a / 2) ⊆ (V : Set E) :=
    closedBall_subset_ball (by linarith)
  have hbound : ∀ z ∈ (V : Set E), ∀ v : TangentSpace (𝓡 3) z,
      (RiemannianMetric.aFI 3).inner z v v ≤ (3 : ℝ) ^ 2 *
        h.inner (e z) (mfderiv (𝓡 3) (𝓡 3) e z v)
          (mfderiv (𝓡 3) (𝓡 3) e z v) := by
    intro z hz v
    rw [RiemannianMetric.a8E, real_inner_self_eq_norm_sq]
    nlinarith [jG z hz v, sq_nonneg ‖(v : E)‖]
  have hball : (RiemannianMetric.aFI 3).ball x (3 * (a / 8)) ⊆
      closedBall (0 : E) (a / 2) := by
    intro y hy
    change (RiemannianMetric.aFI 3).edist x y <
      ENNReal.ofReal (3 * (a / 8)) at hy
    rw [RiemannianMetric.epf, edist_dist] at hy
    have hxy : dist x y < 3 * (a / 8) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hy
    have hx0 : dist x 0 ≤ a / 64 := hx
    have hy0 := dist_triangle y x (0 : E)
    rw [dist_comm y x] at hy0
    change dist y 0 ≤ a / 2
    linarith
  change ∀ p : W, (p : N) = e x →
    p ∈ baB (ag0 h W) (a / 8)
  intro p hp
  have heq : (⟨e x, x, hxV, rfl⟩ : W) = p := Subtype.ext hp.symm
  rw [← heq]
  exact oPt
    (RiemannianMetric.aFI 3) h e V hsource
    (isCompact_closedBall 0 (a / 2)) hKV (by norm_num : (0 : ℝ) < 3)
    hbound hxV (by positivity) hball
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.asG
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qc (M k)]
  [∀ k, Qe (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qi (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
theorem jBo (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (K : Set G.f9.carrier), IsCompact K →
      ∀ tau : ℝ, 0 < tau → ∀ᶠ k in atTop, ∀ x ∈ K,
        ∀ v : TangentSpace (𝓡 n) x,
          (1 + tau)⁻¹ * G.adP.inner x v v ≤
            (g (G.subsequence k)).inner (G.embedding k x)
              (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) x v)
              (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) x v) ∧
          (g (G.subsequence k)).inner (G.embedding k x)
            (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) x v)
            (mfderiv (𝓡 n) (𝓡 n) (G.embedding k) x v) ≤
              (1 + tau) * G.adP.inner x v v := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let : LocallyCompactSpace G.f9.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) G.f9.carrier
  intro K hK tau kB
  obtain ⟨s, C, hC, hcover⟩ :=
    hK.fNT (𝓡 n) isOpen_univ (subset_univ _)
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ
    (fun j => subset_closure.trans (G.bkG j))
  obtain ⟨j, hj⟩ := hK.elim_directed_cover G.exhaustion G.ae9
    (by rw [G.aR6]; exact subset_univ _) hmono.directed_le
  have htail := s.finite_toSet.eventually_all.mpr (fun q hq =>
    G.u9i q _
      (hC q hq).2.2.2.2.1 (hC q hq).2.2.2.2.2 tau kB)
  filter_upwards [htail, eventually_ge_atTop j] with k hk hjk
  intro x hx v
  obtain ⟨q, hq, hxC⟩ := mem_iUnion₂.mp (hcover hx)
  have hxC' : x ∈ C q := interior_subset hxC
  have ax7 : x ∈ (extChartAt (𝓡 n) q).source := ((hC q hq).2.2.2.1 hxC').1
  exact G.adP.jBb (g (G.subsequence k)) ax7
    ((G.aRj k ⟨x, hmono hjk (hj hx)⟩).mdifferentiableAt (by simp))
    (hk q hq _ (mem_image_of_mem _ hxC')) v
end PoincareMT.nF.asG
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
universe u
namespace PoincareMT.nF
theorem u8u
    {n : ℕ} {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)]
    [Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    {δ R ρ : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → bS0 (g k) (p k)
      (δ j) (R j) (ρ j) (N j))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j)
    (hstep : ∀ j, 4 * δ (j + 1) ≤ 2 * δ j)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {D : ∀ _i _j : ℕ, C(ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×
      ball (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (x : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×
        ball (0 : EuclideanSpace ℝ (Fin n)) 1) =>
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
            (bcn cover (φ k) i x)))) :
    letI : LocallyCompactSpace (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isOpen_ball.locallyCompactSpace
    let O := adN.a7W (fun l q x y =>
      (hD l q).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
      L he c hc jG
      (fun k i => jBh cover hρ hρR (φ k) i)
      (fun k => hconn (φ k))
    letI := atE (fun _ : ℕ => ball 0 1) (fun _ => isOpen_ball) O
    ConnectedSpace (Quotient O.setoid) ∧
    ∃ E : ℕ → Set (Quotient O.setoid),
      (∀ j, IsOpen (E j)) ∧ (∀ j, IsConnected (E j)) ∧
      (∀ j, O.include 0 ⟨0, by simp⟩ ∈ E j) ∧
      (∀ j, IsCompact (closure (E j))) ∧
      (∀ j, closure (E j) ⊆ E (j + 1)) ∧ (⋃ j, E j) = univ ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ∃ F : ∀ j, Quotient O.setoid → M (φ (σ j)),
      (∀ j, Topology.IsOpenEmbedding (fun x : E j => F j x) ∧
        IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F j) (E j) ∧
        F j (O.include 0 ⟨0, by simp⟩) = p (φ (σ j))) ∧
      (∀ i C, IsCompact C → TendstoUniformlyOn
        (fun j x => dist (F j (O.include i x))
          (bcn cover (φ (σ j)) i x)) (fun _ => 0) atTop C) ∧
      (∀ i m B, IsCompact B → B ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
        TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m
          (adN.azr (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (j := i)
              (fun x => Function.invFun (bcn cover (φ (σ j)) i)
                (F j (O.include i x))))) (iteratedFDeriv ℝ m id) atTop B) ∧
      ∀ j, ∀ᶠ k in atTop, j ≤ k ∧
        aYY (g (φ (σ k))) (p (φ (σ k))) (4 * δ j) ⊆ F k '' E j := by
  classical
  let U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun _ => ball 0 1
  let hU : ∀ i, IsOpen (U i) := fun _ => isOpen_ball
  let : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, LocallyCompactSpace (Piece U i) := fun i => (hU i).locallyCompactSpace
  let : ∀ i, LocallyConnectedSpace (Piece U i) := fun i => (hU i).locallyConnectedSpace
  let : LocallyConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isOpen_ball.locallyConnectedSpace
  let e := fun k i => bcn cover (φ k) i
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
  have hrel : ∀ i j x y, O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0 :=
    fun i j x y => (adN.esU hp c hc jG).symm
  let : PreconnectedSpace (Quotient O.setoid) :=
    u8v cover hρ hρR hstep hφ hD O hrel L he
  let : Nonempty (Quotient O.setoid) := ⟨O.include 0 ⟨0, by simp⟩⟩
  let : ConnectedSpace (Quotient O.setoid) := ⟨⟨O.include 0 ⟨0, by simp⟩⟩⟩
  let : T2Space (Quotient O.setoid) := O.ePa hclosed
  let : LocallyCompactSpace (Quotient O.setoid) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) _
  let : LocallyConnectedSpace (Quotient O.setoid) :=
    adN.oPq O
  let : SecondCountableTopology (Quotient O.setoid) := O.gxI
  let C : Set (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {x | x.val ∈ closedBall 0 (3 / 4)}
  have hC : IsCompact C := by
    apply isOpen_ball.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      (isCompact_closedBall 0 (3 / 4))
    intro x hx
    exact ⟨⟨x, closedBall_subset_ball (by norm_num) hx⟩, rfl⟩
  let K : ℕ → Set (Quotient O.setoid) := fun j =>
    ⋃ l : Fin (N j + 1), O.include (Nat.pair j l) '' C
  have hK (j : ℕ) : IsCompact (K j) := isCompact_iUnion fun l : Fin (N j + 1) =>
    hC.image (O.buM (Nat.pair j l)).continuous
  obtain ⟨E, hE, hEc, hEp, hEK, ctF, a1g, hKE⟩ :=
    u8w
      (O.include 0 ⟨0, by simp⟩) K hK
  have a4k : Monotone E := monotone_nat_of_le_succ fun j =>
    subset_closure.trans (ctF j)
  obtain ⟨σ, hσ, V, hV, F, hF, akM, nQ⟩ :=
    adN.oPr U hU hD L he
      c hc jG hopen (fun k => hconn (φ k)) hsmooth hbound
      (i₀ := 0) ⟨0, by
        change (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1
        exact mem_ball_self zero_lt_one⟩ (fun j => closure (E j)) hEK
  have hFE (j : ℕ) : Topology.IsOpenEmbedding (fun x : E j => F j x) ∧
      IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ (F j) (E j) ∧
      F j (O.include 0 ⟨0, by simp⟩) = p (φ (σ j)) := by
    have hEV : E j ⊆ V j := subset_closure.trans
      (subset_union_left.trans (hV j).2.2)
    refine ⟨(hF j).1.comp (.inclusion hEV ((hE j).preimage continuous_subtype_val)),
      (fun x => (hF j).2.1 ⟨x, hEV x.property⟩), ?_⟩
    simpa only [llJ] using (hF j).2.2
  refine ⟨inferInstance, E, hE, hEc, hEp, hEK, ctF, a1g,
    σ, hσ, F, hFE, akM, nQ, ?_⟩
  intro j
  have lP (l : Fin (N j + 1)) : ∀ᶠ k in atTop,
      bcn cover (φ (σ k)) (Nat.pair j l) ''
        {x : ball (0 : EuclideanSpace ℝ (Fin n)) 1 |
          x.val ∈ closedBall 0 (1 / 4)} ⊆ F k '' E j := by
    apply u8x (i := Nat.pair j l)
      O hO hE a4k a1g F
      (fun k => (hFE k).2.1) (fun k => e (σ k) (Nat.pair j l))
      (fun k => he (σ k) (Nat.pair j l)) (hc (Nat.pair j l))
      (fun k => jG (σ k) (Nat.pair j l))
      (fun k => hopen (σ k) (Nat.pair j l)) (fun k => hconn (φ (σ k)))
      (fun k => hsmooth (σ k) (Nat.pair j l))
      (akM (Nat.pair j l)) (nQ (Nat.pair j l)) j
    rintro _ ⟨x, hx, rfl⟩
    have clC : x.val ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := hx
    have hxC : x ∈ C := by
      change x.val ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4)
      exact closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) clC
    apply hKE j
    exact mem_iUnion.mpr ⟨l, x, hxC, rfl⟩
  have hall := Finset.univ.eventually_all.mpr fun l (_ : l ∈ Finset.univ) => lP l
  filter_upwards [hall, eventually_ge_atTop j] with k hk hjk
  refine ⟨hjk, ?_⟩
  have hidx : j ≤ φ (σ k) := hjk.trans ((hσ.id_le k).trans (hφ.id_le (σ k)))
  intro y hy
  obtain ⟨l, x, hx, hxy⟩ := mem_iUnion.mp
    ((cover (φ (σ k)) j hidx).idL (hρ j) hy)
  apply hk l (Finset.mem_univ _)
  refine ⟨x, mem_closedBall_zero_iff.mpr hx, ?_⟩
  rw [llK cover (φ (σ k)) j hidx l]
  exact hxy
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem vaT (N : d9 g)
    (q : aZ) (s : ℝ)
    (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D : aO h)
    {V : Set (Qa ℝ (Fin 3))} (hV : IsOpen V) (h0 : 0 ∈ V)
    (aa9 : ∀ x ∈ V, ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (heq : ∀ x ∈ V, h.jd x = N.b51 q s x)
    (v w : Qa ℝ (Fin 3)) :
    D.e4 0 v w = N.connection.e4 (N.cO (q, s))
      (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0 v)
      (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0 w) := by
  have hc : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  let Dc := asA g N.connection (N.scale⁻¹ ^ 2) hc
  have hf : Qf (𝓡 3) (𝓡 3) ∞ (N.bCL q s) V :=
    fun x hx => (N.lm7 q s (aa9 x hx)).contMDiffWithinAt
  have hm (x : Qa ℝ (Fin 3)) (hx : x ∈ V)
      (a b : Qk (𝓡 3) x) :
      h.inner x a b = (ac3 g (N.scale⁻¹ ^ 2) hc).inner
        (N.bCL q s x)
        (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) x a)
        (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) x b) := by
    change h.jd x a b = _
    rw [heq x hx, a0l]
    exact N.jB4 q s (aa9 x hx) a b
  have asQ := D.bgB Dc hV hf hm h0 v w
  rw [dj1, N.lm8] at asQ
  exact asQ
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem RiemannianMetric.oQP {n : ℕ}
    (v : Qa ℝ (Fin (n + 1))) :
    ‖v‖ ^ 2 = ‖((alu n).symm v).1‖ ^ 2 +
      ((alu n).symm v).2 ^ 2 := by
  change ‖v‖ ^ 2 = ‖Poincare.EuclideanSpace.aYw v‖ ^ 2 + (v 0) ^ 2
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    Poincare.EuclideanSpace.ieD]
  ring
theorem jB1
    (v : Qa ℝ (Fin 3)) :
    ctH 0 v v =
      2 * ‖((RiemannianMetric.alu 2).symm v).1‖ ^ 2 +
        ((RiemannianMetric.alu 2).symm v).2 ^ 2 := by
  simp only [ctH,
    RiemannianMetric.dkD, ctI,
    map_zero, Prod.fst_zero, norm_zero, real_inner_self_eq_norm_sq]
  norm_num
  ring
theorem oQQ
    (v : Qa ℝ (Fin 3)) :
    ‖v‖ ^ 2 ≤ ctH 0 v v := by
  rw [RiemannianMetric.oQP,
    jB1]
  nlinarith [sq_nonneg ‖((RiemannianMetric.alu 2).symm v).1‖]
namespace d9
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
private theorem vbV (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : n6) :
    N.bmK q (0, s) v w =
      N.azh (q, s)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 v.1, v.2)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 w.1, w.2) := by
  let T : n6 →L[ℝ] aiK (q, s) :=
    ((mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  let P := (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    N.cO (q, s)).comp T
  let : Qn (Qk (𝓡 3) (N.cO (q, s))) := by
    unfold TangentSpace
    infer_instance
  let : Qv ℝ (Qk (𝓡 3) (N.cO (q, s))) := by
    unfold TangentSpace
    infer_instance
  let B := N.scale⁻¹ ^ 2 • (g.inner (N.cO (q, s))).bilinearComp P P
  have hb (i j : Fin 3) :
      N.bmK q (0, s)
          (oK i) (oK j) =
        B (oK i) (oK j) := by
    have h := (N.fgQ q
      (y := (0, s)) hs i j).self_of_nhds.symm
    dsimp only [vh] at h
    erw [a9O] at h
    exact h
  change N.bmK q (0, s) v w = B v w
  rw [fOc v, fOc w]
  simp only [map_add, map_smul, add_apply, smul_apply, hb]
theorem vbk (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0
        (baC 2) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (q, s) (0, 1) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ (baC 2)
  let c : ℝ → e8 := fun t => (q, s + t)
  have w8 : Ja (fun t : ℝ => s + t) (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id 0).const_add s
  have hc : Qm 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c :=
    contMDiff_const.prodMk (contMDiff_const.add contMDiff_id)
  have hJh : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) c 0 1 = (0, 1) := by
    rw [mfderiv_prodMk mdifferentiableAt_const w8.differentiableAt.mdifferentiableAt,
      mfderiv_const, mfderiv_eq_fderiv, w8.fderiv]
    rfl
  have hcomp : N.bCL q s ∘ L = N.cO ∘ c := by
    funext t
    simp [bCL, bym, L, c,
      jB2, oK,
      a9O]
  have hE := (N.lm7 q s (x := 0)
    (by simpa only [map_zero, add_zero] using hs)).mdifferentiableAt (by simp)
  have hN := (N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (q, s) ∈ (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) from
        ⟨mem_univ q, hs⟩))).mdifferentiableAt (by simp)
  have hleft := mfderiv_comp_apply 0
    (show MDifferentiableAt (𝓡 3) (𝓡 3) (N.bCL q s) (L 0) by
      simpa only [map_zero] using hE) L.mdifferentiableAt (1 : ℝ)
  have hright := mfderiv_comp_apply 0
    (show MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (c 0) by
      simpa only [c, add_zero] using hN) (hc.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [hcomp] at hleft
  rw [hJh] at hright
  have h := hleft.symm.trans hright
  let dE : Qa ℝ (Fin 3) → Qa ℝ (Fin 3) →
      Qa ℝ (Fin 3) := fun x v =>
    mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) x v
  let dN : e8 → n6 → Qa ℝ (Fin 3) :=
    fun z v => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v
  change dE (L 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) L 0 1) = dN (c 0) (0, 1) at h
  rw [L.mfderiv_eq] at h
  change dE (L 0) ((1 : ℝ) • baC 2) = dN (c 0) (0, 1) at h
  change dE 0 (baC 2) = dN (q, s) (0, 1)
  simpa only [map_zero, one_smul, c, add_zero] using h
variable [Qz M] [BorelSpace M] [T3Space M]
theorem oQR (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : Qa ℝ (Fin 3)) :
    |N.b51 q s 0 v v -
        ctH 0 v v| ≤
      N.epsilon * ctH 0 v v := by
  let w := (RiemannianMetric.alu 2).symm v
  let u : aiK (q, s) :=
    (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 w.1, w.2)
  have oq : ada 0 (q, s) u u =
      ctH 0 v v := by
    have hinner := cOo q 0 w.1 w.1
    rw [a9O] at hinner
    change 2 * (1 - 0) * (ady 2).inner q
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 w.1)
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm 0 w.1) +
        w.2 * w.2 = _
    erw [hinner]
    simp only [ctH,
      RiemannianMetric.dkD, ctI,
      map_zero, Prod.fst_zero, norm_zero, sub_zero, mul_one]
    norm_num
    rfl
  have h := N.jB3 (z := (q, s)) hs u
  rw [oq] at h
  simpa only [b51,
    RiemannianMetric.dkD, map_zero, add_zero,
    vbV N q hs, w, u] using h
theorem vbW (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0) := by
  obtain ⟨h, _, V, _, h0, aa9, heq⟩ :=
    N.lmh q hs
  have hc : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  apply h.aXJ (ac3 g (N.scale⁻¹ ^ 2) hc) 0
  intro v w
  change _ = h.jd 0 v w
  rw [heq 0 h0, a0l]
  exact (N.jB4 q s (aa9 0 h0) v w).symm
noncomputable def dnC (N : d9 g)
    (q : aZ) (s : ℝ) :
    Qa ℝ (Fin 3) →L[ℝ] Qk (𝓡 3) (N.cO (q, s)) :=
  N.scale⁻¹ • mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0
theorem vbX (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Function.Bijective (N.dnC q s) := by
  let F : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0
  have hF : Function.Bijective F := N.vbW q hs
  change Function.Bijective (fun v : EuclideanSpace ℝ (Fin 3) => N.scale⁻¹ • F v)
  constructor
  · intro v w hvw
    apply hF.1
    have h := congrArg (fun z => N.scale • z) hvw
    simpa only [smul_smul, mul_inv_cancel₀ N.iO.ne', one_smul] using h
  · intro w
    obtain ⟨v, hv⟩ := hF.2 (N.scale • w)
    refine ⟨v, ?_⟩
    simp only [hv, smul_smul, inv_mul_cancel₀ N.iO.ne', one_smul]
omit [Qz M] [BorelSpace M] [T3Space M] in
theorem oQS (N : d9 g)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v w : Qa ℝ (Fin 3)) :
    g.inner (N.cO (q, s))
        (N.dnC q s v) (N.dnC q s w) =
      N.b51 q s 0 v w := by
  let F : Qa ℝ (Fin 3) → Qa ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) 0
  have h := N.jB4 q s
    (x := 0) (by simpa only [map_zero, add_zero] using hs) v w
  change N.b51 q s 0 v w =
    N.scale⁻¹ ^ 2 * g.inner (N.bCL q s 0) (F v) (F w) at h
  rw [N.lm8] at h
  change g.inner (N.cO (q, s)) (N.scale⁻¹ • F v) (N.scale⁻¹ • F w) = _
  simpa only [map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc] using h.symm
end d9
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.nF
theorem u67 {l8 : ℝ}
    (bfI : ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
      ∀ C : ℝ, 0 < C → ∀ A : ℝ, 0 ≤ A →
        (∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)) → False) :
    idA.{u} l8 := by
  by_contra h
  obtain ⟨epsilon, hepsilon, cQ, C, hC, A, hA, ⟨E⟩⟩ :=
    u68 h
  exact bfI epsilon hepsilon cQ C hC A hA E
theorem u69
    (P : kD.{u}) {l8 : ℝ}
    (aIk : 0 < l8) (fgu : l8 ≤ (1 / 200 : ℝ))
    (bfI : ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
      ∀ C : ℝ, 0 < C → ∀ A : ℝ, 0 ≤ A →
        (∀ n : ℕ, amR.{u} epsilon C A
          ((n : ℝ) + 1) ((n : ℝ) + 1)) → False) :
    PoincareMT.gxe.lku.{u} := by
  have aap := u67 bfI
  exact ⟨l8, aIk, fgu, aap, u7a P aap⟩
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.nF
open PoincareMT.Proofs.nF.aUz
private theorem vfX {u : ℝ}
    (hu : u ∈ Icc (-(1 / 2 : ℝ)) 0) {k : ℕ} (hk : k ≤ 2)
    (a : Fin (2 + k) → Fin 3) : (1 / 81 : ℝ) ≤ cAN u a := by
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 (by norm_num)
  have hinv (j : Fin 3) : (1 / 3 : ℝ) ≤ (a6L u j)⁻¹ := by
    have hdiag : a6L u j ≤ 3 := by
      fin_cases j <;> dsimp [a6L] <;> linarith [hu.1]
    simpa only [one_div] using
      one_div_le_one_div_of_le (jCE hu1 j) hdiag
  have hprod : (1 / 3 : ℝ) ^ (2 + k) ≤ cAN u a := by
    have h := Finset.prod_le_prod
      (fun _ (_ : _ ∈ (Finset.univ : Finset (Fin (2 + k)))) =>
        (by norm_num : (0 : ℝ) ≤ 1 / 3))
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin (2 + k)))) => hinv (a i))
    simpa [cAN] using h
  have cQ : (1 / 81 : ℝ) ≤ (1 / 3 : ℝ) ^ (2 + k) := by
    interval_cases k <;> norm_num
  exact cQ.trans hprod
theorem oSw {u : ℝ} (hu : u < 1)
    (q : aZ) {r : ℕ}
    (T : n6 → (Fin r → Fin 3) → ℝ) :
    awk u (chartAt (Qa ℝ (Fin 2)) q) T =
      awk 0 (chartAt (Qa ℝ (Fin 2)) q) T := by
  funext p a
  simp only [awk, ifk hu,
    ifk (by norm_num : (0 : ℝ) < 1)]
theorem jCJ
    {epsilon u : ℝ} (hepsilon : 0 < epsilon)
    (hu : u ∈ Icc (-(1 / 2 : ℝ)) 0) {B : abl}
    (hB : acF epsilon u B)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    {k : ℕ} (hk : k ≤ 2) (horder : k ≤ ⌊epsilon⁻¹⌋₊)
    (a : Fin (2 + k) → Fin 3) :
    |abt u
      (chartAt (Qa ℝ (Fin 2)) z.1) B k (0, z.2) a| ≤ 9 * epsilon := by
  classical
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 (by norm_num)
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let T := abt u c B k (0, z.2)
  obtain ⟨bound, hbound, zQ⟩ := hB.2
  have vfY : akP u c (0, z.2) T < epsilon ^ 2 := by
    have af9 := Finset.single_le_sum
      (f := fun j => akP u c (c z.1, z.2)
        (abt u c B j (c z.1, z.2)))
      (fun j _ => _root_.PoincareMT.Proofs.nF.aUz.cl6 hu1 z _)
      (Finset.mem_range.mpr (by omega : k < ⌊epsilon⁻¹⌋₊ + 1))
    have h := af9.trans_lt ((zQ z hz).trans_lt hbound)
    rw [show c z.1 = 0 from aLa z.1] at h
    exact h
  have aek : cAN u a * T a ^ 2 ≤
      akP u c (0, z.2) T := by
    have h := fOx hu1 z T
    rw [aLa] at h
    rw [h]
    exact Finset.single_le_sum
      (fun b _ => mul_nonneg (ePD hu1 b).le (sq_nonneg _))
      (Finset.mem_univ a)
  have jG := mul_le_mul_of_nonneg_right (vfX hu hk a)
    (sq_nonneg (T a))
  have hsq : |T a| ^ 2 ≤ (9 * epsilon) ^ 2 := by
    rw [sq_abs]
    nlinarith
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
theorem vfZ
    {epsilon u : ℝ} (hepsilon : 0 < epsilon)
    (hu : u ∈ Icc (-(1 / 2 : ℝ)) 0) {B : abl}
    (hB : acF epsilon u B)
    {z : e8} (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (horder : 1 ≤ ⌊epsilon⁻¹⌋₊) (a : Fin 2 → Fin 3) (i : Fin 3) :
    |fderiv ℝ (fun p => abt u
      (chartAt (Qa ℝ (Fin 2)) z.1) B 0 p a)
      (0, z.2) (oK i)| ≤ 9 * epsilon := by
  have h := jCJ hepsilon hu hB hz
    (by omega : 1 ≤ 2) horder (Fin.cons i a)
  change |awk u
      (chartAt (Qa ℝ (Fin 2)) z.1)
      (abt u
        (chartAt (Qa ℝ (Fin 2)) z.1) B 0)
      (0, z.2) (Fin.cons i a)| ≤ 9 * epsilon at h
  rw [oSw (lt_of_le_of_lt hu.2 (by norm_num)),
    ePF] at h
  exact h
theorem vf0 :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (epsilon u : ℝ), 0 < epsilon →
      u ∈ Icc (-(1 / 2 : ℝ)) 0 →
      ∀ B : abl, acF epsilon u B →
      ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      2 ≤ ⌊epsilon⁻¹⌋₊ → ∀ (a : Fin 2 → Fin 3) (i j : Fin 3),
        |fderiv ℝ (fun p => fderiv ℝ (fun y =>
          abt u
            (chartAt (Qa ℝ (Fin 2)) z.1) B 0 y a) p
          (oK i)) (0, z.2) (oK j)| ≤
          L * epsilon := by
  obtain ⟨C, hC, hG⟩ := iG.oSx
  refine ⟨9 + 54 * C, by positivity, ?_⟩
  intro epsilon u hepsilon hu B hB z hz horder a i j
  have hu1 : u < 1 := lt_of_le_of_lt hu.2 (by norm_num)
  let c := chartAt (Qa ℝ (Fin 2)) z.1
  let T := abt u c B 0
  have hp : (0, z.2) ∈ c.target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    rw [← aLa z.1]
    exact c.map_source (mem_chart_source _ z.1)
  have hT (b : Fin 2 → Fin 3) : Qr ℝ ∞ (fun p => T p b) (0, z.2) :=
    (fhe hu1 hB.1 z.1 0 b).contDiffAt
      ((c.open_target.prod isOpen_Ioo).mem_nhds hp)
  have hzero (b : Fin 2 → Fin 3) : |T (0, z.2) b| ≤ 9 * epsilon :=
    jCJ (k := 0) hepsilon hu hB hz
      (by omega) (by omega) b
  have kJ := jCJ hepsilon hu hB hz
    (by omega : 2 ≤ 2) horder (Fin.cons j (Fin.cons i a))
  change |awk u c
      (awk u c T) (0, z.2) (Fin.cons j (Fin.cons i a))| ≤
    9 * epsilon at kJ
  simp only [c, oSw hu1] at kJ
  have c9N (b : Fin 2) (d : Fin 3) :
      |fderiv ℝ (fun p => akc 0 c p d i (a b))
        (0, z.2) (oK j)| ≤ C := by
    calc
      _ = ‖fderiv ℝ (fun p => akc 0 c p d i (a b))
          (0, z.2) (oK j)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fun p => akc 0 c p d i (a b))
          (0, z.2)‖ * ‖oK j‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C := by
        rw [_root_.PoincareMT.Proofs.nF.aUz.jCK, mul_one]
        exact hG 0 (by norm_num) z.1 z.2 d i (a b)
  let P := fun (b : Fin 2) (d : Fin 3) =>
    fderiv ℝ (fun p => akc 0 c p d i (a b))
      (0, z.2) (oK j) * T (0, z.2) (Function.update a b d)
  have hP (b : Fin 2) (d : Fin 3) : ‖P b d‖ ≤ C * (9 * epsilon) := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (c9N b d) (hzero _) (abs_nonneg _) hC
  have hsum : |∑ b : Fin 2, ∑ d : Fin 3, P b d| ≤ 6 * (C * (9 * epsilon)) := by
    calc
      _ = ‖∑ b : Fin 2, ∑ d : Fin 3, P b d‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑ b : Fin 2, ‖∑ d : Fin 3, P b d‖ := norm_sum_le _ _
      _ ≤ ∑ _b : Fin 2, ∑ _d : Fin 3, C * (9 * epsilon) := by
        apply Finset.sum_le_sum
        intro b _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => hP b d))
      _ = _ := by simp; ring
  change |fderiv ℝ (fun p => fderiv ℝ (fun y => T y a) p
    (oK i)) (0, z.2) (oK j)| ≤ _
  rw [oSy z.1 z.2 T hT]
  have h := (abs_add_le
    (awk 0 c (awk 0 c T)
      (0, z.2) (Fin.cons j (Fin.cons i a)))
    (∑ b : Fin 2, ∑ d : Fin 3, P b d)).trans (add_le_add kJ hsum)
  calc
    _ ≤ 9 * epsilon + 6 * (C * (9 * epsilon)) := h
    _ = (9 + 54 * C) * epsilon := by ring
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
universe u
namespace PoincareMT.nF
open iG
private abbrev E := Qa ℝ (Fin 3)
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vgQ (N : d9 g)
    (jg : N.scale = 1) (cQ : N.epsilon ≤ (1 / 200 : ℝ))
    {S : ℝ} (hS : S ≤ N.epsilon⁻¹ / 16) (q : aZ) {s : ℝ}
    (hs : |s| ≤ 2 * S) {x y : E}
    (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) :
    g.edist (aqY N q s x) (aqY N q s y) ≤
      ENNReal.ofReal 4 * edist x y := by
  let : Bundle.RiemannianBundle (Qk (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdomain := loH N cQ hS q hs
  have hsmooth (z : E) (hz : z ∈ Metric.closedBall (0 : E) 1) :
      Qt (𝓡 3) (𝓡 3) 1 (aqY N q s) z :=
    ((dBS N q s).contMDiffAt
      ((bTf N q s).mem_nhds (hdomain hz))).of_le (by simp)
  have hbound (z : E) (hz : z ∈ Metric.closedBall (0 : E) 1) :
      ‖mfderiv (𝓡 3) (𝓡 3) (aqY N q s) z‖ₑ ≤ (4 : ℝ≥0) := by
    rw [← ofReal_norm, ENNReal.ofReal_le_coe]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change g.cV (aqY N q s z)
      (mfderiv (𝓡 3) (𝓡 3) (aqY N q s) z v) ≤ (4 : ℝ) * ‖v‖
    exact (oS0 N jg q s (hdomain hz)
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) v).2
  simpa only [RiemannianMetric.edist, ENNReal.coe_ofNat, ENNReal.ofReal_ofNat] using
    Poincare.dNp
      (convex_closedBall (0 : E) 1) hsmooth hbound hx hy
theorem vgL (N : d9 g)
    (jg : N.scale = 1) (cQ : N.epsilon ≤ (1 / 200 : ℝ))
    {S : ℝ} (hS : S ≤ N.epsilon⁻¹ / 16) (q : aZ) {s : ℝ}
    (hs : |s| ≤ 2 * S) {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1 / 8) :
    aqY N q s '' Metric.ball (0 : E) (δ / 4) ⊆
      g.ball (aqY N q s 0) δ := by
  rintro _ ⟨x, hx, rfl⟩
  have hxnorm : ‖x‖ < δ / 4 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have vgR : x ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hdist := vgQ N jg cQ hS q hs
    (by simp : (0 : E) ∈ Metric.closedBall 0 1) vgR
  apply hdist.trans_lt
  rw [edist_eq_enorm_sub, zero_sub, enorm_neg, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  apply (ENNReal.ofReal_lt_ofReal_iff hδ).mpr
  linarith
theorem vgK
    [Qz M] [BorelSpace M] [T3Space M]
    (N : d9 g) (jg : N.scale = 1)
    (cQ : N.epsilon ≤ (1 / 200 : ℝ)) {S : ℝ}
    (hS : S ≤ N.epsilon⁻¹ / 16) (q : aZ) {s : ℝ}
    (hs : |s| ≤ 2 * S) {U : Set E} (hU : MeasurableSet U)
    (loI : U ⊆ Metric.closedBall 0 1) :
    ENNReal.ofReal (1 / 48 : ℝ) * volume U ≤
        g.e6 (aqY N q s '' U) ∧
      g.e6 (aqY N q s '' U) ≤
        ENNReal.ofReal 384 * volume U := by
  have hdomain := loH N cQ hS q hs
  have hUe : U ⊆ (dnO N q s).source := by
    rw [gyq]
    exact loI.trans hdomain
  have heq := g.cYg
    (dnO N q s) (jCP N q s)
    (loz N q s) hU hUe
  change g.e6 (aqY N q s '' U) =
    ∫⁻ x in U, ENNReal.ofReal (g.zR (aqY N q s) x) at heq
  rw [heq]
  have hdensity (x : E) (hx : x ∈ U) :=
    vgS N jg q s (hdomain (loI hx))
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using loI hx)
  constructor
  · rw [← setLIntegral_const]
    exact setLIntegral_mono' hU (fun x hx => ENNReal.ofReal_le_ofReal (hdensity x hx).1)
  · rw [← setLIntegral_const]
    exact setLIntegral_mono' hU (fun x hx => ENNReal.ofReal_le_ofReal (hdensity x hx).2)
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
open nF
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qz M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem c06 (N : nJ g) : IsPreconnected N.carrier := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have hd : adk g N.carrier x y ≤ aog g N.carrier :=
    le_sSup ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  obtain ⟨γ, h0, h1, hγ, hγN, _⟩ :=
    dRK g (hd.trans_lt N.aPT)
  refine ⟨γ '' Icc (0 : ℝ) 1, ?_, ?_, ?_,
    isPreconnected_Icc.image γ hγ.continuousOn⟩
  · rintro z ⟨t, ht, rfl⟩
    exact hγN ht
  · exact ⟨0, by simp, h0⟩
  · exact ⟨1, by simp, h1⟩
omit [T2Space M] in
theorem lqR (N : nJ g) (D : aO g)
    {B Q : ℝ} (hB : N.aan ≤ B) (hQ : 0 < Q)
    {w : M} (hw : w ∈ N.carrier) (nW : 16 * B * Q ≤ D.aF w) :
    N.carrier ⊆ connectedComponentIn {p : M | 4 * Q < D.aF p} w := by
  have am1 : 0 < B := zero_lt_one.trans (N.ls2.trans_le hB)
  apply N.c06.subset_connectedComponentIn hw
  intro p hp
  have hscalar : 16 * Q < D.aF p := by
    have hcmp : B * (16 * Q) < B * D.aF p := by
      calc
        B * (16 * Q) = 16 * B * Q := by ring
        _ ≤ D.aF w := nW
        _ < B * D.aF p := N.c05 D hB hp hw
    exact (mul_lt_mul_iff_right₀ am1).mp hcmp
  exact lt_trans (by linarith only [hQ]) hscalar
omit [T2Space M] in
theorem vur (N : nJ g) (D : aO g)
    {B Q : ℝ} (hB : N.aan ≤ B) (hQ : 0 < Q)
    {z y w : M} (hw : w ∈ N.carrier)
    (hz : D.aF z ≤ 8 * Q)
    (nW : 16 * B * Q ≤ D.aF w)
    (tW : D.aF w ≤ D.aF y / (2 * B)) :
    z ∉ N.carrier ∧ y ∉ N.carrier := by
  have am1 : 0 < B := zero_lt_one.trans (N.ls2.trans_le hB)
  constructor
  · intro hzN
    have hratio := N.c05 D hB hzN hw
    have bXe := mul_le_mul_of_nonneg_left hz am1.le
    have hBQ : 0 < B * Q := mul_pos am1 hQ
    nlinarith only [hratio, bXe, nW, hBQ]
  · intro hyN
    have hratio := N.c05 D hB hw hyN
    have j4 := (le_div_iff₀ (mul_pos (by norm_num) am1)).mp tW
    have mo : 0 < B * D.aF w :=
      mul_pos am1 (N.jEs D hw)
    nlinarith only [hratio, j4, mo]
theorem vpC (N : nJ g) (D : aO g)
    (hepsilon : N.epsilon ≤ bqP)
    {B Q : ℝ} (hB : N.aan ≤ B) (hQ : 0 < Q)
    {U : Set M} {γ : ℝ → M} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Icc a b))
    (hγU : MapsTo γ (Icc a b) U)
    (hfinite : g.pathELength γ a b ≠ ⊤)
    (hmin : g.pathELength γ a b = adk g U (γ a) (γ b))
    (xO : connectedComponentIn {p : M | 4 * Q < D.aF p} (γ t) ⊆ U)
    (hstart : D.aF (γ a) ≤ 8 * Q)
    (nW : 16 * B * Q ≤ D.aF (γ t))
    (tW : D.aF (γ t) ≤ D.aF (γ b) / (2 * B)) :
    γ t ∉ N.core := by
  intro lP
  have hw := N.d8q lP
  have hNU : N.carrier ⊆ U :=
    (N.lqR D hB hQ hw nW).trans xO
  have bOB := N.vur D hB hQ hw hstart nW tW
  have hclosed : γ t ∈ N.vQ := by
    rw [N.ar6] at lP
    exact interior_subset lP
  rcases N.lqS hepsilon hNU ht hγ hγU hfinite hmin
    hclosed with ha | hb
  · exact bOB.1 ha
  · exact bOB.2 hb
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.iG
open PoincareMT.Proofs.nF.bvM
open PoincareMT.Proofs.nF.aUz
private theorem vtL
    {ι : Type*} {n : ℕ} {f : ι → n6 → ℝ} (s : ι → ℝ)
    (hf : akd n f (fun i => (0, s i)))
    (hc : ∀ i, Qr ℝ ∞ (f i) (0, s i)) :
    akd n (fun i => f i ∘ awU (s i))
      (fun _ => (0 : Qa ℝ (Fin 3))) := by
  let : Qn (Qa ℝ (Fin 3) →L[ℝ] n6) :=
    inferInstanceAs (Qn
      (Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 2) × ℝ))
  let L := avt.toContinuousLinearMap
  have hD (i : ι) : fderiv ℝ (awU (s i)) = fun _ => L := by
    funext x
    exact (ePI (s i) x).fderiv
  have hjD : akd n
      (fun i => fderiv ℝ (awU (s i)))
      (fun _ => (0 : Qa ℝ (Fin 3))) := by
    intro k _
    refine ⟨‖L‖, fun i => ?_⟩
    change ‖iteratedFDeriv ℝ k (fderiv ℝ (awU (s i))) 0‖ ≤ ‖L‖
    rw [hD i]
    cases k with
    | zero => simp only [norm_iteratedFDeriv_zero, le_refl]
    | succ k =>
        rw [iteratedFDeriv_succ_const (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) k L]
        simpa only [Pi.zero_apply, norm_zero] using norm_nonneg L
  apply hjD.jCq
  · simpa only [cAM] using hf
  · exact fun i => (ePJ (s i)).contDiffAt
  · simpa only [cAM] using hc
theorem gym
    {ι : Type*} {M : ι → Type u} [∀ i, Qc (M i)]
    [∀ i, Qe (Qa ℝ (Fin 3)) (M i)]
    [∀ i, Qi (𝓡 3) ∞ (M i)]
    {g : ∀ i, RiemannianMetric 3 (M i)} (N : ∀ i, d9 (g i))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1)
    (heq : ∀ i, (N i).epsilon = epsilon) (m : ℕ) (hm : m ≤ ⌊epsilon⁻¹⌋₊)
    (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    akd m (fun i => bmL (N i) (q i) (s i))
      (fun _ => (0 : Qa ℝ (Fin 3))) := by
  have hsN (i : ι) : s i ∈ Ioo (-(N i).epsilon⁻¹) (N i).epsilon⁻¹ := by
    simpa only [heq i] using hs i
  have hc (i : ι) : Qr ℝ ∞
      (bmL (N i) (q i) (s i)) 0 :=
    (eti (N i) (q i) (s i)).contDiffAt
      ((bTf (N i) (q i) (s i)).mem_nhds
        (cgq (N i) (q i) (hsN i)))
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  apply akd.of_basis b
  · intro a
    apply akd.of_basis b
    · intro c
      let B : ι → abl := fun i z v w =>
        (N i).scale⁻¹ ^ 2 * oP (g i) (N i).cO z v w
      have hB (i : ι) : acF epsilon 0 (B i) := by
        simpa only [heq i] using (N i).aj0.close
      have hj := vfi
        hepsilon cQ m hm q s hs B hB a c
      have z8 (i : ι) : Qr ℝ ∞ (fun p => vh
          (B i) (chartAt (Qa ℝ (Fin 2)) (q i)) p a c) (0, s i) := by
        apply ((hB i).1 (q i) a c).contDiffAt
        apply ((chartAt (Qa ℝ (Fin 2)) (q i)).open_target.prod
          isOpen_Ioo).mem_nhds
        refine ⟨?_, hs i⟩
        rw [← aLa (q i)]
        exact (chartAt (Qa ℝ (Fin 2)) (q i)).map_source
          (mem_chart_source _ (q i))
      apply (vtL s hj z8).congr_germ
      exact fun i => (oWK (N i) (q i) (hsN i) a c).symm
    · exact fun i c => ((hc i).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  · exact fun i a => (hc i).clm_apply contDiffAt_const
end PoincareMT.nF.iG
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ae2
open nF
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qe E₃ M]
  {U : TopologicalSpace.Opens M}
private theorem vtr (T : ae2 (U : Set M)) (x : U) :
    ((T.homeomorph.symm x).2 : ℝ) = (T.inverse x).2 := by
  have jU : T.coordinate
      ((T.homeomorph.symm x).1, ((T.homeomorph.symm x).2 : ℝ)) = x := by
    rw [← T.aLn]
    exact congrArg Subtype.val (T.homeomorph.apply_symm_apply x)
  have h := T.tA
    (show ((T.homeomorph.symm x).1, ((T.homeomorph.symm x).2 : ℝ)) ∈
      univ ×ˢ Ioo (0 : ℝ) 1 from ⟨mem_univ _, (T.homeomorph.symm x).2.property⟩)
  rw [jU] at h
  exact (congrArg Prod.snd h).symm
theorem etw
    (T : ae2 (U : Set M)) {S : Set M}
    (hS : at2 (U : Set M) S T.asu) :
    ∃ (φ : U ≃ₜ (aZ × Ioo (0 : ℝ) 1)) (a b : ℝ),
      0 < a ∧ a < 1 / 2 ∧ 1 / 2 < b ∧ b < 1 ∧
      (∀ x : U, ((φ x).2 : ℝ) = 1 / 2 ↔ (x : M) ∈ S) ∧
      ∀ x : U, (T.inverse x).2 < a ∨ b < (T.inverse x).2 →
        ((φ x).2 : ℝ) = (T.inverse x).2 := by
  obtain ⟨H, hH, sO, hzero, hone⟩ := oVJ hS
  obtain ⟨dnQ, e, hK, hKA, _he, _hes, aeF, hfix⟩ :=
    oWG T hH sO
  have hpres (v : E₃) : v ∈ bhv ↔ e v ∈ bhv := by
    constructor
    · intro hv
      by_contra hnot
      have hvK : e v ∉ dnQ := fun h => hnot (hKA h)
      have heq : e v = v := e.injective (hfix (e v) hvK)
      exact hnot (heq.symm ▸ hv)
    · intro hev
      by_contra hv
      exact hv ((hfix v (fun hk => hv (hKA hk))) ▸ hev)
  let eA : bhv ≃ₜ bhv := e.subtype hpres
  let φ : U ≃ₜ (aZ × Ioo (0 : ℝ) 1) :=
    ((T.etY.trans eA).trans T.etY.symm).trans
      T.homeomorph.symm
  have lsH (x : U) :
      ((φ x).2 : ℝ) = ‖e (T.btB x)‖ - 1 := by
    change ((T.homeomorph.symm
      (T.etY.symm (eA (T.etY x)))).2 : ℝ) = _
    rw [vtr]
    change (T.inverse (T.coordinate
      (etZ (eA (T.etY x))))).2 = _
    rw [T.tA ⟨mem_univ _, jEh _⟩]
    rfl
  let A : M → E₃ := fun x => b6a (T.inverse x)
  let B : E₃ → M := T.cAW
  have hBA (x : M) (hx : x ∈ U) : B (A x) = x := by
    let xU : U := ⟨x, hx⟩
    change T.cAW (T.btB xU) = (xU : M)
    rw [T.et0
      ⟨T.btB xU, T.gzm xU⟩]
    exact T.jEi xU
  have hBU (v : E₃) (hv : v ∈ bhv) : B v ∈ U := by
    change T.cAW v ∈ U
    rw [T.et0 ⟨v, hv⟩]
    exact T.jEj _
  have hAB (v : E₃) (hv : v ∈ bhv) : A (B v) = v := by
    change A (T.cAW v) = v
    rw [T.et0 ⟨v, hv⟩]
    exact T.lsI ⟨v, hv⟩
  have aaW (x : U) : ((φ x).2 : ℝ) = 1 / 2 ↔ (x : M) ∈ S := by
    constructor
    · intro hx
      let y : E₃ := e (A x)
      have hyA : y ∈ bhv :=
        (hpres (A x)).mp (T.gzm x)
      have vts : B y ∈ T.asu := by
        refine ⟨etZ ⟨y, hyA⟩, ⟨mem_univ _, ?_⟩, ?_⟩
        · change ‖y‖ - 1 = 1 / 2
          exact (lsH x).symm.trans hx
        · exact (T.et0 ⟨y, hyA⟩).symm
      obtain ⟨q, hq⟩ := hone.symm ▸ vts
      change H (1, q) = B y at hq
      have hqU : H (0, q) ∈ U := (sO 0).2 (mem_range_self q)
      have hAy : A (H (1, q)) = y := by rw [hq]; exact hAB y hyA
      have hpre : A (H (0, q)) = A x := e.injective ((aeF q).trans hAy)
      have hpoint : H (0, q) = x := by
        calc
          H (0, q) = B (A (H (0, q))) := (hBA _ hqU).symm
          _ = B (A x) := congrArg B hpre
          _ = x := hBA _ x.property
      rw [← hpoint, ← hzero]
      exact mem_range_self q
    · intro hx
      obtain ⟨q, hq⟩ := hzero.symm ▸ hx
      change H (0, q) = (x : M) at hq
      have hqU : H (1, q) ∈ U := (sO 1).2 (mem_range_self q)
      have agG : H (1, q) ∈ T.asu := hone ▸ mem_range_self q
      have hh := (T.ihc hqU).mp agG
      rw [lsH]
      change ‖e (b6a (T.inverse (x : M)))‖ - 1 = 1 / 2
      rw [← hq, aeF, ihd (T.auh _ hqU).2.1]
      linarith
  have hKB : Qu (B '' dnQ) := hK.image_of_continuousOn
    (T.ihh.continuousOn.mono hKA)
  have gzn : B '' dnQ ⊆ U := by
    rintro x ⟨v, hv, rfl⟩
    exact hBU v (hKA hv)
  obtain ⟨a₀, b₀, ha₀, _hab₀, hb₀, w7⟩ :=
    T.jCW hKB gzn
  refine ⟨φ, min a₀ (1 / 4), max b₀ (3 / 4),
    lt_min ha₀ (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),
    (by norm_num : (1 / 2 : ℝ) < 3 / 4).trans_le (le_max_right _ _),
    max_lt hb₀ (by norm_num), aaW, ?_⟩
  intro x hx
  have hxK : A x ∉ dnQ := by
    intro hmem
    have abC := (T.b1o ha₀ hb₀).mp
      (w7 ⟨A x, hmem, hBA x x.property⟩)
    rcases hx with hx | hx
    · exact (not_lt_of_ge abC.2.1) (hx.trans_le (min_le_left _ _))
    · exact (not_lt_of_ge abC.2.2) ((le_max_left _ _).trans_lt hx)
  rw [lsH]
  change ‖e (A x)‖ - 1 = _
  rw [hfix _ hxK]
  change ‖b6a (T.inverse x)‖ - 1 = _
  rw [ihd (T.auh x x.property).2.1]
  ring
end PoincareMT.ae2
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ae2
open nF
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qe E₃ M]
  {U : TopologicalSpace.Opens M}
theorem vtm
    (T : ae2 (U : Set M)) {S : Set M}
    (hS : at2 (U : Set M) S T.asu) :
    ∃ T' : ae2 (U : Set M), T'.asu = S := by
  obtain ⟨H, hH, sO, hzero, hone⟩ := oVJ hS
  obtain ⟨dnQ, e, _hK, hKA, he, hes, aeF, hfix⟩ :=
    oWG T hH sO
  have hpres (v : E₃) : v ∈ bhv ↔ e v ∈ bhv := by
    constructor
    · intro hv
      by_contra hnot
      have hvK : e v ∉ dnQ := fun h => hnot (hKA h)
      have heq : e v = v := e.injective (hfix (e v) hvK)
      exact hnot (heq.symm ▸ hv)
    · intro hev
      by_contra hv
      exact hv ((hfix v (fun hk => hv (hKA hk))) ▸ hev)
  have iho (v : E₃) (hv : v ∈ bhv) :
      e.symm v ∈ bhv :=
    (hpres (e.symm v)).mpr (by simpa only [e.apply_symm_apply] using hv)
  let A : M → E₃ := fun x => b6a (T.inverse x)
  let B : E₃ → M := T.cAW
  have hAU (x : M) (hx : x ∈ U) : A x ∈ bhv :=
    jEk (T.auh x hx).2
  have hBA (x : M) (hx : x ∈ U) : B (A x) = x := by
    let xU : U := ⟨x, hx⟩
    change T.cAW (T.btB xU) = (xU : M)
    rw [T.et0
      ⟨T.btB xU, T.gzm xU⟩]
    exact T.jEi xU
  have hBU (v : E₃) (hv : v ∈ bhv) : B v ∈ U := by
    change T.cAW v ∈ U
    rw [T.et0 ⟨v, hv⟩]
    exact T.jEj _
  have hAB (v : E₃) (hv : v ∈ bhv) : A (B v) = v := by
    change A (T.cAW v) = v
    rw [T.et0 ⟨v, hv⟩]
    exact T.lsI ⟨v, hv⟩
  have hAs : Qf (𝓡 3) (𝓡 3) ∞ A (U : Set M) :=
    lsJ.comp_contMDiffOn T.yF
  let F : M → M := fun x => B (e.symm (A x))
  let G : M → M := fun x => B (e (A x))
  have hFU (x : M) (hx : x ∈ U) : F x ∈ U := hBU _ (iho _ (hAU x hx))
  have hGU (x : M) (hx : x ∈ U) : G x ∈ U := hBU _ ((hpres _).mp (hAU x hx))
  have hFs : Qf (𝓡 3) (𝓡 3) ∞ F (U : Set M) :=
    T.ihh.comp
      (hes.contMDiff.comp_contMDiffOn hAs) (fun x hx => iho _ (hAU x hx))
  have hGs : Qf (𝓡 3) (𝓡 3) ∞ G (U : Set M) :=
    T.ihh.comp
      (he.contMDiff.comp_contMDiffOn hAs) (fun x hx => (hpres _).mp (hAU x hx))
  have hFG (x : M) (hx : x ∈ U) : F (G x) = x := by
    dsimp only [F, G]
    rw [hAB _ ((hpres _).mp (hAU x hx)), e.symm_apply_apply, hBA x hx]
  have hGF (x : M) (hx : x ∈ U) : G (F x) = x := by
    dsimp only [F, G]
    rw [hAB _ (iho _ (hAU x hx)), e.apply_symm_apply, hBA x hx]
  let eA : bhv ≃ₜ bhv := e.subtype hpres
  let eU : U ≃ₜ U :=
    (T.etY.trans eA.symm).trans T.etY.symm
  have heU (x : U) : (eU x : M) = F x := by
    exact (T.et0 (eA.symm (T.etY x))).symm
  let T' : ae2 (U : Set M) := {
    homeomorph := T.homeomorph.trans eU
    coordinate := fun z => F (T.coordinate z)
    aLn := fun z => by
      change (eU (T.homeomorph z) : M) = _
      rw [heU, T.aLn]
    av5 := hFs.comp T.av5
      (fun z hz => T.ePQ hz.2)
    inverse := fun x => T.inverse (G x)
    auh := fun x hx => T.auh _ (hGU x hx)
    tA := by
      intro z hz
      change T.inverse (G (F (T.coordinate z))) = z
      rw [hGF _ (T.ePQ hz.2)]
      exact T.tA hz
    z7 := by
      intro x hx
      change F (T.coordinate (T.inverse (G x))) = x
      rw [T.z7 (hGU x hx)]
      exact hFG x hx
    yF := T.yF.comp hGs hGU }
  have hGH (q : aZ) : G (H (0, q)) = H (1, q) := by
    change B (e (b6a (T.inverse (H (0, q))))) = H (1, q)
    rw [aeF]
    exact hBA _ ((sO 1).2 (mem_range_self q))
  have hFH (q : aZ) : F (H (1, q)) = H (0, q) := by
    rw [← hGH]
    exact hFG _ ((sO 0).2 (mem_range_self q))
  refine ⟨T', ?_⟩
  have agG : T'.asu = F '' T.asu :=
    (image_image F T.coordinate (univ ×ˢ ({1 / 2} : Set ℝ))).symm
  rw [agG, ← hone, ← hzero]
  ext x
  constructor
  · rintro ⟨y, ⟨q, rfl⟩, rfl⟩
    rw [hFH]
    exact mem_range_self q
  · rintro ⟨q, rfl⟩
    exact ⟨H (1, q), mem_range_self q, hFH q⟩
end PoincareMT.ae2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter Metric
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.nF.iG
open PoincareMT.abq PoincareMT.aaI
variable {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M]
private theorem viS
    {B : ModelE → aaT 3} {x : ModelE}
    (hB : Qr ℝ ∞ B x) (u v w z : ModelE) :
    fderiv ℝ (fun y => fderiv ℝ B y v w z) x u =
      fderiv ℝ (fderiv ℝ B) x u v w z := by
  have hD : Qq ℝ (fderiv ℝ B) x :=
    (hB.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply
    ((hD.clm_apply (differentiableAt_const (c := v))).clm_apply
      (differentiableAt_const (c := w))) (differentiableAt_const (c := z)),
    fderiv_clm_apply (hD.clm_apply (differentiableAt_const (c := v)))
      (differentiableAt_const (c := w)),
    fderiv_clm_apply hD (differentiableAt_const (c := v))]
  simp
theorem viT
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {R : ℝ} (hR : 0 < R)
    (e : ModelE → N.model.carrier)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w) :
    fderiv ℝ (N.afY.c7 e) 0 = 0 ∧
      ‖fderiv ℝ (fderiv ℝ (N.afY.c7 e)) 0‖ ≤ 4 := by
  let B := N.afY.c7 e
  let Γ := aaZ B
  have hB (y : ModelE) (hy : y ∈ ball 0 R) : Qr ℝ ∞ B y :=
    N.afY.aii
      (he.contMDiffAt (isOpen_ball.mem_nhds hy))
  have aVs (y : ModelE) (hy : y ∈ ball 0 R) : (B y).IsInvertible :=
    N.afY.aVi (hi y hy).injective
  have hB0 := hB 0 (mem_ball_self hR)
  have jC0 : DifferentiableAt ℝ B 0 := hB0.differentiableAt (by simp)
  have hΓd : Qq ℝ Γ 0 :=
    (aOg hB0 (aVs 0 (mem_ball_self hR))).differentiableAt
      (by simp)
  have hsymm (y v w : ModelE) : B y v w = B y w v :=
    N.afY.symm (e y) _ _
  have bsF : Γ 0 = 0 := by
    exact viq N (by positivity : 0 < R / 2)
      (by linarith : R / 2 < R) e he hi hcenter afr
  have d7 (y : ModelE) (hy : y ∈ ball 0 R) (v w z : ModelE) :
      fderiv ℝ B y v w z = B y (Γ y v w) z + B y w (Γ y v z) := by
    exact djO ((hB y hy).differentiableAt (by simp))
      (aVs y hy) (Eventually.of_forall fun x a b => hsymm x a b) w z v
  have fO : fderiv ℝ B 0 = 0 := by
    ext v w z
    rw [d7 0 (mem_ball_self hR), bsF]
    simp
  refine ⟨fO, ?_⟩
  have aeS (u v w : ModelE) :
      ‖fderiv ℝ Γ 0 u v w‖ ≤ 2 * ‖u‖ * ‖v‖ * ‖w‖ := by
    have hG := oTI N hR e he hi
      hcenter afr u
    exact (ContinuousLinearMap.le_opNorm ((fderiv ℝ Γ 0 u) v) w).trans
      (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm (fderiv ℝ Γ 0 u) v).trans
          (mul_le_mul_of_nonneg_right hG (norm_nonneg v))) (norm_nonneg w))
  have kJ (u v w z : ModelE) :
      fderiv ℝ (fderiv ℝ B) 0 u v w z =
        B 0 (fderiv ℝ Γ 0 u v w) z + B 0 w (fderiv ℝ Γ 0 u v z) := by
    have lV : (fun y => fderiv ℝ B y v w z) =ᶠ[𝓝 (0 : ModelE)]
        (fun y => B y (Γ y v w) z + B y w (Γ y v z)) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with y hy
      exact d7 y hy v w z
    have hleft := ((jC0.hasFDerivAt.clm_apply
      ((hΓd.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)).clm_apply
        (hasFDerivAt_const w 0))).clm_apply (hasFDerivAt_const z 0)).fderiv
    have hright := ((jC0.hasFDerivAt.clm_apply (hasFDerivAt_const w 0)).clm_apply
      ((hΓd.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)).clm_apply
        (hasFDerivAt_const z 0))).fderiv
    have hl : fderiv ℝ (fun y => B y (Γ y v w) z) 0 u =
        B 0 (fderiv ℝ Γ 0 u v w) z := by
      simpa [bsF, fO] using congrArg (fun L => L u) hleft
    have hr : fderiv ℝ (fun y => B y w (Γ y v z)) 0 u =
        B 0 w (fderiv ℝ Γ 0 u v z) := by
      simpa [bsF, fO] using congrArg (fun L => L u) hright
    rw [← viS hB0, lV.fderiv_eq,
      fderiv_fun_add
        ((jC0.clm_apply ((hΓd.clm_apply (differentiableAt_const (c := v))).clm_apply
          (differentiableAt_const (c := w)))).clm_apply
            (differentiableAt_const (c := z)))
        ((jC0.clm_apply (differentiableAt_const (c := w))).clm_apply
          ((hΓd.clm_apply (differentiableAt_const (c := v))).clm_apply
            (differentiableAt_const (c := z)))), add_apply, hl, hr]
  have hpoint (u v w z : ModelE) :
      |fderiv ℝ (fderiv ℝ B) 0 u v w z| ≤
        4 * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ := by
    rw [kJ, hcenter, hcenter]
    calc
      _ ≤ |inner ℝ (fderiv ℝ Γ 0 u v w) z| +
          |inner ℝ w (fderiv ℝ Γ 0 u v z)| := abs_add_le _ _
      _ ≤ ‖fderiv ℝ Γ 0 u v w‖ * ‖z‖ +
          ‖w‖ * ‖fderiv ℝ Γ 0 u v z‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (2 * ‖u‖ * ‖v‖ * ‖w‖) * ‖z‖ +
          ‖w‖ * (2 * ‖u‖ * ‖v‖ * ‖z‖) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (aeS u v w) (norm_nonneg z))
          (mul_le_mul_of_nonneg_left (aeS u v z) (norm_nonneg w))
      _ = 4 * ‖u‖ * ‖v‖ * ‖w‖ * ‖z‖ := by ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  simpa only [Real.norm_eq_abs] using hpoint u v w z
theorem viv
    {g : RiemannianMetric 3 M} {epsilon : ℝ}
    (N : amn g epsilon)
    {R : ℝ} (hR : 0 < R)
    (e : ModelE → N.model.carrier)
    (he : Qf (𝓡 3) (𝓡 3) ∞ e (ball 0 R))
    (hi : ∀ x ∈ ball 0 R,
      (mfderiv (𝓡 3) (𝓡 3) e x).IsInvertible)
    (hcenter : ∀ v w,
      N.afY.c7 e 0 v w = inner ℝ v w)
    (afr : ∀ x ∈ ball 0 R, ∀ w,
      N.afY.c7 e x x w = inner ℝ x w) :
    aax (N.afY.c7 e) 0 ∈ ePT 0 4 := by
  obtain ⟨fO, kJ⟩ := viT N hR e he hi hcenter afr
  refine ⟨?_, ?_, kJ⟩
  · ext v w
    exact hcenter v w
  · change ‖fderiv ℝ (N.afY.c7 e) 0‖ ≤ 0
    rw [fO, norm_zero]
end PoincareMT.nF.iG
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Generalized.asS
theorem u5b
    (jo : kD.{u})
    (j5 : aaM.{u} 3)
    (acC : avd.{u} 3)
    (bPo : cAx.{u} 3)
    (cH9 : b1b.{u} 3) :
    oN8.{u} := by
  intro omega T0 a5f hT0
  obtain ⟨ke, hke, aBW⟩ := u5U 3 (by decide) omega a5f
  obtain ⟨kl, hkl, aIB⟩ := u5V jo j5 acC bPo
    cH9 omega T0 a5f hT0
  refine ⟨{
    omega_pos := a5f
    jAL := hT0
    kappa := min ke kl
    aqS := lt_min hke hkl
    estimate := ?_
  }⟩
  apply u5W
  intro M _ _ _ _ _ _ _ _ _ T F D
  by_cases hl : 1 / (32 * (3 : ℝ) ^ 6) ≤ D.t₀
  · apply le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_right ke kl) (pow_nonneg D.radius_pos.le 3)))
    exact aIB M T F D hl
  · have ht : D.t₀ ∈ Icc 0 (min T (1 / (32 * (3 : ℝ) ^ 6))) :=
      ⟨D.lkS, le_min D.fNB (le_of_lt (lt_of_not_ge hl))⟩
    have hr1 : D.r ≤ 1 := by
      have hdelta : 1 / (32 * (3 : ℝ) ^ 6) ≤ 1 := by norm_num
      have htr : D.t₀ ≤ 1 := (le_of_lt (lt_of_not_ge hl)).trans hdelta
      nlinarith [D.jAN]
    have oC (q : M) : (F.connection 0).iQ q ≤ 1 :=
      (le_abs_self _).trans (D.jAO q)
    apply le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left ke kl) (pow_nonneg D.radius_pos.le 3)))
    exact aBW M T D.T_pos F oC D.jAP D.t₀ ht
      D.p D.r D.radius_pos hr1
end PoincareMT.Generalized.asS
end
section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.k6
variable {E : Type*} [Qn E] [Qv ℝ E] [FiniteDimensional ℝ E]
theorem vEF {a b : ℝ} (hab : a < b) (t₀ : Icc a b)
    {U : Set E} (hU : IsOpen U) (f : ℝ × E → E)
    (hf : Qj ℝ ∞ f (Icc a b ×ˢ U)) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ c d : ℝ, ∃ t₁ : Icc c d,
      c < d ∧ a ≤ c ∧ d ≤ b ∧ t₁.val = t₀.val ∧ Icc c d ∈ 𝓝[Icc a b] t₀.val ∧
      ∃ ρ > (0 : ℝ), ∃ Φ : E → C(Icc c d, E),
        Qj ℝ ∞ Φ (ball x₀ ρ) ∧ ∀ x ∈ ball x₀ ρ,
          Φ x t₁ = x ∧ (∀ s : Icc c d, Φ x s ∈ U) ∧
          Qj ℝ ∞
            (fun s => Φ x (projIcc c d (t₁.property.1.trans t₁.property.2) s)) (Icc c d) ∧
          ∀ s : Icc c d, Qs
            (fun r => Φ x (projIcc c d (t₁.property.1.trans t₁.property.2) r))
            (f (s.val, Φ x s)) (Icc c d) s.val := by
  obtain ⟨R, hR, g, hRU, hg, hgf⟩ := lv9 hU f hf hx₀
  have hD := M08.btF (uniqueDiffOn_Icc hab) isOpen_univ g hg
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ R)).exists_bound_of_continuousOn
    (hD.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
  let η := 1 / (4 * (|K| + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηK : (2 * η) * |K| < 1 := by
    calc
      (2 * η) * |K| = (2 * |K|) / (4 * (|K| + 1)) := by dsimp only [η]; ring
      _ < 1 := (div_lt_iff₀ (by positivity : 0 < 4 * (|K| + 1))).mpr
        (by nlinarith [abs_nonneg K])
  let c₀ := max a (t₀.val - η)
  let d₀ := min b (t₀.val + η)
  have vEY : c₀ < d₀ := max_lt (lt_min hab (by linarith [t₀.property.1]))
    (lt_min (by linarith [t₀.property.2]) (by linarith))
  have ht₀ : t₀.val ∈ Icc c₀ d₀ :=
    ⟨max_le t₀.property.1 (by linarith), le_min t₀.property.2 (by linarith)⟩
  have hsub₀ : Icc c₀ d₀ ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have b5u : ball x₀ R ⊆ U := ball_subset_closedBall.trans hRU
  obtain ⟨δ, hδ, ρ, hρ, hcd, α, hα, adR⟩ := o0l vEY
    isOpen_ball f (hf.mono (prod_mono hsub₀ b5u)) ht₀ (mem_ball_self hR)
  let c := max c₀ (t₀.val - δ)
  let d := min d₀ (t₀.val + δ)
  have ht₁ : c ≤ t₀.val ∧ t₀.val ≤ d :=
    ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  let t₁ : Icc c d := ⟨t₀.val, ht₁⟩
  have lwj : c₀ ≤ c := le_max_left _ _
  have vEZ : d ≤ d₀ := min_le_left _ _
  have hac : a ≤ c := (le_max_left _ _).trans lwj
  have hdb : d ≤ b := vEZ.trans (min_le_left _ _)
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hlen : d - c ≤ 2 * η := by
    have hc : t₀.val - η ≤ c₀ := le_max_right _ _
    have hd : d₀ ≤ t₀.val + η := min_le_right _ _
    linarith
  have iJ : Icc c d ∈ 𝓝[Icc a b] t₀.val := by
    have hε := lt_min hη hδ
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (show t₀.val - min η δ < t₀.val by linarith)
        (show t₀.val < t₀.val + min η δ by linarith))] with t ht htε
    refine ⟨max_le (max_le ht.1 ?_) ?_, le_min (le_min ht.2 ?_) ?_⟩ <;>
      linarith [min_le_left η δ, min_le_right η δ, htε.1, htε.2]
  have acg : Qo (fun z : E × Icc c d => α (z.1, z.2.val))
      (ball x₀ ρ ×ˢ univ) :=
    hα.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun z hz => ⟨ball_subset_closedBall hz.1, z.2.property⟩)
  obtain ⟨Φ, hΦ, fJq⟩ := o0m _ acg
    (ContinuousMap.const (Icc c d) x₀)
  have z4 (x : E) (hx : x ∈ ball x₀ ρ) :
      Φ x t₁ = x ∧ (∀ s : Icc c d, Φ x s ∈ ball x₀ R) ∧
      Qj ℝ ∞
        (fun s => Φ x (projIcc c d (ht₁.1.trans ht₁.2) s)) (Icc c d) ∧
      ∀ s : Icc c d, Qs
        (fun r => Φ x (projIcc c d (ht₁.1.trans ht₁.2) r))
        (f (s.val, Φ x s)) (Icc c d) s.val := by
    obtain ⟨hi, hmap, hsm, hd⟩ := adR x (ball_subset_closedBall hx)
    have heq : EqOn (fun s => Φ x (projIcc c d (ht₁.1.trans ht₁.2) s))
        (fun s => α (x, s)) (Icc c d) := by
      intro s hs
      change Φ x (projIcc c d (ht₁.1.trans ht₁.2) s) = α (x, s)
      rw [projIcc_of_mem (ht₁.1.trans ht₁.2) hs]
      exact fJq x hx ⟨s, hs⟩
    refine ⟨(fJq x hx t₁).trans hi, ?_, hsm.congr heq, ?_⟩
    · intro s
      rw [fJq x hx s]
      exact hmap s.property
    · intro s
      have h := hd s.val s.property
      rw [← fJq x hx s] at h
      exact h.congr_of_mem heq s.property
  have hg' : Qj ℝ ∞ g (Icc c d ×ˢ univ) := hg.mono (prod_mono hsub Subset.rfl)
  refine ⟨c, d, t₁, hcd, hac, hdb, rfl, iJ, ρ, hρ, Φ, ?_, ?_⟩
  · apply isOpen_ball.contDiffOn_iff.mpr
    intro x hx
    have hnorm : ‖b9R (M08.auF (Icc c d) univ g)
        (M08.btF (uniqueDiffOn_Icc hcd) isOpen_univ g hg').continuousOn
          (Φ x)‖ ≤ |K| := by
      apply (ContinuousMap.norm_le _ (abs_nonneg K)).2
      intro s
      change ‖M08.auF (Icc c d) univ g (s.val, Φ x s)‖ ≤ |K|
      rw [lwk isOpen_univ g hg hsub s.property (mem_univ _)]
      exact (hK (s.val, Φ x s) ⟨hsub s.property,
        ball_subset_closedBall ((z4 x hx).2.1 s)⟩).trans (le_abs_self K)
    apply vED hcd t₁ g hg' Φ
      (hΦ.continuousAt (isOpen_ball.mem_nhds hx))
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (z4 y hy).1
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      intro s
      rw [hgf ⟨hsub s.property, ball_subset_closedBall ((z4 y hy).2.1 s)⟩]
      exact (z4 y hy).2.2.2 s
    · exact (mul_le_mul hlen hnorm (norm_nonneg _) (by positivity)).trans_lt hηK
  · intro x hx
    exact ⟨(z4 x hx).1, fun s => b5u ((z4 x hx).2.1 s), (z4 x hx).2.2⟩
end PoincareMT.k6
end
section
open Set
open scoped Topology ContDiff
namespace PoincareMT.k6
variable {P F : Type*} [Qn P] [Qv ℝ P]
  [FiniteDimensional ℝ P] [Qn F] [Qv ℝ F] [Qy F]
  {a b : ℝ}
theorem vE3 (hab : a < b) (t₀ : Icc a b)
    {U : Set P} (hU : IsOpen U) (n : ℕ) (Φ : ℕ → P → C(Icc a b, F))
    (hΦ : ∀ j, Qj ℝ ∞ (Φ j) U)
    (ht : ∀ j, ∀ x ∈ U, ∀ r : Icc a b, Qs
      (fun s => Φ j x (projIcc a b hab.le s)) (Φ (j + 1) x r) (Icc a b) r.val) :
    Qj ℝ n (dbR hab.le (Φ 0)) (U ×ˢ Icc a b) := by
  induction n generalizing Φ with
  | zero =>
    exact contDiffOn_zero.mpr ((vE4 hab.le (hΦ 0).continuousOn).mono
      (prod_mono Subset.rfl (subset_univ _)))
  | succ n ih =>
    let D : P × ℝ → (P × ℝ) →L[ℝ] F := fun z =>
      (((ContinuousMap.evalCLM (R := ℝ) (projIcc a b hab.le z.2)).comp
        (fderiv ℝ (Φ 0) z.1)).coprod
          ((1 : ℝ →L[ℝ] ℝ).smulRight (dbR hab.le (Φ 1) z)))
    have hd (z : P × ℝ) (hz : z ∈ U ×ˢ Icc a b) :
        HasFDerivWithinAt (dbR hab.le (Φ 0)) (D z) (U ×ˢ Icc a b) z := by
      have h := vE5 hab.le
        (((hΦ 0).contDiffAt (hU.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
        ⟨z.2, hz.2⟩ (ht 0 z.1 hz.1 ⟨z.2, hz.2⟩)
      have hπ : projIcc a b hab.le z.2 = ⟨z.2, hz.2⟩ := projIcc_of_mem hab.le hz.2
      dsimp only [D, dbR]
      rw [hπ]
      exact h.mono (prod_mono (subset_univ _) Subset.rfl)
    simp only [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hab))).mpr
    refine ⟨by simp, D, ?_, hd⟩
    apply contDiffOn_clm_apply.mpr
    intro w
    let Ψ : ℕ → P → C(Icc a b, F) := fun j x => fderiv ℝ (Φ j) x w.1
    have hΨ (j : ℕ) : Qj ℝ ∞ (Ψ j) U :=
      ((hΦ j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    have hΨt (j : ℕ) (x : P) (hx : x ∈ U) (r : Icc a b) : Qs
        (fun s => Ψ j x (projIcc a b hab.le s)) (Ψ (j + 1) x r) (Icc a b) r.val :=
      vE2 t₀ hU (Φ j) (Φ (j + 1))
        ((hΦ j).differentiableOn (by simp)) ((hΦ (j + 1)).differentiableOn (by simp))
        (ht j) hx w.1 r
    have u7 := ih Ψ hΨ hΨt
    have htime := ih (fun j => Φ (j + 1)) (fun j => hΦ (j + 1)) (fun j => ht (j + 1))
    exact u7.add (htime.const_smul w.2)
theorem o0i (hab : a < b) (t₀ : Icc a b)
    {U : Set P} (hU : IsOpen U) (Φ : ℕ → P → C(Icc a b, F))
    (hΦ : ∀ j, Qj ℝ ∞ (Φ j) U)
    (ht : ∀ j, ∀ x ∈ U, ∀ r : Icc a b, Qs
      (fun s => Φ j x (projIcc a b hab.le s)) (Φ (j + 1) x r) (Icc a b) r.val) :
    Qj ℝ ∞ (dbR hab.le (Φ 0)) (U ×ˢ Icc a b) :=
  contDiffOn_infty.mpr fun n => vE3 hab t₀ hU n Φ hΦ ht
end PoincareMT.k6
end
