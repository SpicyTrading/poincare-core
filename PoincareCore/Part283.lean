/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import PoincareCore.Part280
import PoincareCore.Part281
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContDiff
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => MDifferentiableAt
local notation:max "Qf" => TangentBundle
local notation:max "Qg" => AddCircle
local notation:max "Qh" => IsManifold
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => TangentSpace
local notation:max "Qk" => HasDerivAt
local notation:max "Ql" => Continuous
local notation:max "Qm" => DifferentiableAt
local notation:max "Qn" => HasCompactSupport
local notation:max "Qo" => ContDiffOn
local notation:max "Qq" => ContDiffAt
local notation:max "Qr" => IsCompact
local notation:max "Qs" => ContMDiffOn
local notation:max "Qt" => ContMDiff
local notation:max "Qu" => ContMDiffAt
local notation:max "Qv" => NormedAddCommGroup
local notation:max "Qw" => IsContinuousRiemannianBundle
local notation:max "Qx" => MetricSpace
local notation:max "Qy" => PseudoEMetricSpace
local notation:max "Qz" => IntervalIntegrable
local notation:max "Ja" => Differentiable
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
theorem cZT (x t : ℝ) :
    Qk (g8 x) (EuclideanSpace.single (1 : Fin 2) 1) t := by
  have heq : g8 x = fun s =>
      g8 x 0 + s • EuclideanSpace.single (1 : Fin 2) 1 := by
    funext s
    ext i
    fin_cases i <;> simp [g8]
  rw [heq]
  simpa only [one_smul, id_eq] using
    ((hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) 1)).const_add
      (g8 x 0)
theorem uso
    {f : aW → ℝ} (hf : Qc ℝ 1 f) (x : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (f (g8 x s) - f (g8 x 0)) ^ 2 ≤
      s * ∫ t in Icc (0 : ℝ) 1,
        (fderiv ℝ f (g8 x t) (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2 := by
  let d : ℝ → ℝ := fun t =>
    fderiv ℝ f (g8 x t) (EuclideanSpace.single (1 : Fin 2) 1)
  have hd : Continuous d := ((hf.continuous_fderiv (by simp)).comp
    (show Continuous (g8 x) by unfold g8; fun_prop)).clm_apply continuous_const
  have hder (t : ℝ) : Qk (fun y => f (g8 x y)) (d t) t :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (cZT x t)
  have avp : f (g8 x s) - f (g8 x 0) = ∫ t in (0 : ℝ)..s, d t := by
    simpa only [Function.comp_apply] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
        (hd.intervalIntegrable 0 s)).symm
  rw [avp]
  apply (amv.fJ8 hs.1
    (hd.intervalIntegrable 0 s) ((hd.pow 2).intervalIntegrable 0 s)).trans
  apply mul_le_mul_of_nonneg_left _ hs.1
  rw [intervalIntegral.integral_of_le hs.1]
  exact setIntegral_mono_set ((hd.pow 2).integrableOn_Icc)
    (Eventually.of_forall fun t => sq_nonneg (d t))
    (Eventually.of_forall fun t ht => ⟨ht.1.le, ht.2.trans hs.2⟩)
theorem usp
    {f : aW → ℝ} (hf : Qc ℝ 1 f) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ x in Icc (0 : ℝ) c9,
      (f (g8 x s) - f (g8 x 0)) ^ 2) ≤
      s * ∫ p in interior pJ,
        (fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2 := by
  let D : aW → ℝ := fun p =>
    (fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) ^ 2
  have hD : Ql D :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have ad7 : Ql (fun q : ℝ × ℝ => D (g8 q.1 q.2)) := by
    apply hD.comp
    unfold g8
    fun_prop
  have hInt : Integrable (fun q : ℝ × ℝ => D (g8 q.1 q.2))
      ((volume.restrict (Icc (0 : ℝ) c9)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact ad7.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hleft : Ql (fun x => (f (g8 x s) - f (g8 x 0)) ^ 2) := by
    apply Continuous.pow
    apply Continuous.sub <;> apply hf.continuous.comp <;> unfold g8 <;> fun_prop
  calc
    _ ≤ ∫ x in Icc (0 : ℝ) c9, s * ∫ t in Icc (0 : ℝ) 1, D (g8 x t) :=
      integral_mono hleft.integrableOn_Icc (hInt.integral_prod_left.const_mul s)
        (fun x => uso hf x hs)
    _ = s * ∫ x in Icc (0 : ℝ) c9, ∫ t in Icc (0 : ℝ) 1, D (g8 x t) :=
      integral_const_mul _ _
    _ = _ := by rw [← gt7 D hD]
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
open Proofs.lT
variable {E : Type*} [Qv E] [NormedSpace ℝ E] [CompleteSpace E]
theorem un3 (f : aW → E) (hf : Ql f) :
    (∫ z in n7, f z) =
      ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • f (p.1 • lO p.2) := by
  have hd : IntegrableOn f n7 volume :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  have hc : Ql (fun p : ℝ × ℝ => p.1 • f (p.1 • lO p.2)) :=
    continuous_fst.smul (hf.comp (continuous_fst.smul
      (aDi.continuous.comp continuous_snd)))
  have hp : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (p.1 • lO p.2))
      (Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      |>.mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  calc
    _ = ∫ z in n7, L (f z) := (L.integral_comp_comm hd).symm
    _ = ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * L (f (p.1 • lO p.2)) := e9F _
    _ = _ := by simpa only [map_smul, smul_eq_mul] using L.integral_comp_comm hp
theorem un2 {f : aW → E} (hf : Qc ℝ 1 f) (i : Fin 2) :
    (∫ z in n7, fderiv ℝ f z (EuclideanSpace.single i 1)) =
      ∫ t in Icc (-Real.pi) Real.pi, lO t i • f (lO t) := by
  let K : Set (ℝ × ℝ) := Icc (0, -Real.pi) (1, Real.pi)
  let D := fun z => fderiv ℝ f z (EuclideanSpace.single i 1)
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨hR, hT⟩ := oyi hf i
  have hc : Ql (fun p : ℝ × ℝ =>
      fderiv ℝ (d6y f i) p (1, 0) +
        fderiv ℝ (dP0 f i) p (0, 1)) :=
    ((hR.continuous_fderiv (by simp)).clm_apply continuous_const).add
      ((hT.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have alh := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (d6y f i) (dP0 f i)
    (fderiv ℝ (d6y f i)) (fderiv ℝ (dP0 f i))
    (0, -Real.pi) (1, Real.pi) ⟨zero_le_one, hpi⟩
    hR.continuous.continuousOn hT.continuous.continuousOn
    (fun p _ => (hR.differentiable (by simp) p).hasFDerivAt)
    (fun p _ => (hT.differentiable (by simp) p).hasFDerivAt)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)
  have rP : (fun r => dP0 f i (r, Real.pi)) =
      (fun r => dP0 f i (r, -Real.pi)) :=
    funext (un4 f i)
  have hzero : (fun t => d6y f i (0, t)) = (fun _ => (0 : E)) := by
    funext t
    simp [d6y]
  have hone : (fun t => d6y f i (1, t)) =
      (fun t => lO t i • f (lO t)) := by
    funext t
    simp only [d6y, one_mul, one_smul]
  simp only [rP, sub_self, zero_add, hzero, hone, intervalIntegral.integral_zero,
    sub_zero] at alh
  have aKF : Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi =ᵐ[volume] K := by
    change Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi =ᵐ[volume.prod volume] K
    simpa only [K, ← Icc_prod_Icc] using
      (Measure.set_prod_ae_eq (μ := volume) (ν := volume)
        (Ioc_ae_eq_Icc : Ioc (0 : ℝ) 1 =ᵐ[volume] Icc 0 1)
        (Ioo_ae_eq_Icc : Ioo (-Real.pi) Real.pi =ᵐ[volume] Icc (-Real.pi) Real.pi))
  calc
    _ = ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • D (p.1 • lO p.2) := un3 D hD
    _ = ∫ p in K, p.1 • D (p.1 • lO p.2) := setIntegral_congr_set aKF
    _ = ∫ p in K, fderiv ℝ (d6y f i) p (1, 0) +
        fderiv ℝ (dP0 f i) p (0, 1) :=
      integral_congr_ae (Eventually.of_forall (fun p => (un5 hf i p).symm))
    _ = ∫ t in -Real.pi..Real.pi, lO t i • f (lO t) := alh
    _ = _ := by rw [intervalIntegral.integral_of_le hpi, integral_Icc_eq_integral_Ioc]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [CompactSpace M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ovp
    (P : oY.ac5 F circumference) :
    ∃ (d : ℕ) (e : P.charts.Point → Qa ℝ (Fin d))
      (R : Qa ℝ (Fin d) →L[ℝ] aW),
      Qt (𝓡 (n + 1)) (𝓡 d) ∞ e ∧ IsClosedEmbedding e ∧
      q6.aKE (n := n + 1) e ∧
      (∀ q, R (e q) = aSK q.2) ∧ ∀ q, ‖R (e q)‖ = 1 := by
  let := P.circle.chartedSpace
  let := P.charts.chartedSpace
  let := P.charts.isManifold
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  have hsnd : Qt (𝓡 (n + 1)) (𝓡 1) ∞
      (Prod.snd : P.charts.Point → P.circle.Point) :=
    contMDiff_snd.comp P.charts.aI7
  have hf : Qt (𝓡 (n + 1)) (𝓡 2) ∞
      (fun q : P.charts.Point => aSK q.2) :=
    (urP P.circle).comp hsnd
  obtain ⟨d, e, R, he, hei, yA, hR⟩ :=
    urH _ hf
  refine ⟨d, e, R, he, hei, yA, ?_, ?_⟩
  · intro q
    exact congrFun hR q
  · intro q
    rw [show R (e q) = aSK q.2 from congrFun hR q]
    exact urO P.circle q.2
end PoincareMT.M64
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Pointwise ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak q6
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem uoh (a b : Plane) {rho : ℝ} (jD : 0 < rho)
    (r : ℝ) :
    (fun z : Plane => a + rho • z) '' ball b r = ball (a + rho • b) (rho * r) := by
  change ((fun z : Plane => a + z) ∘ (fun z => rho • z)) '' ball b r = _
  rw [image_comp]
  change (fun z : Plane => a + z) '' (rho • ball b r) = _
  rw [_root_.smul_ball jD.ne', Real.norm_of_nonneg jD.le]
  exact (IsometryEquiv.addLeft a).image_ball (rho • b) (rho * r)
theorem oxO {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {V : Fin 2 → Plane → Qa ℝ (Fin m)} {a : Plane} {rho K beta : ℝ}
    (jD : 0 < rho)
    (hu : MemLp u 2 (volume.restrict (ball a (rho * 2))))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball a (rho * 2))))
    (hw : ∀ i b, aaK i (fun y => V i y b) (fun y => u y b)
      (ball a (rho * 2))) (hK : 0 ≤ K) (aam : 0 < beta)
    (zQ : ∀ i : Fin 2, ∀ b ∈ closedBall a rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ y in ball b r, ‖V i y‖ ^ 2) ≤ K * r ^ beta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U : Plane → Qa ℝ (Fin m),
      Qi U (closedBall a (rho / 2)) ∧
      U =ᵐ[volume.restrict (ball a (rho / 2))] u ∧
      ∀ x ∈ closedBall a (rho / 2), ∀ y ∈ closedBall a (rho / 2),
        dist (U x) (U y) ≤ C * (dist x y) ^ (beta / 2) := by
  let e := gmR a jD
  let v : Plane → Qa ℝ (Fin m) := fun z => u (a + rho • z)
  let p : Fin 2 → Plane → Qa ℝ (Fin m) :=
    fun i z => rho • V i (a + rho • z)
  have hv : MemLp v 2 (volume.restrict (ball (0 : Plane) 2)) := by
    simpa only [enD a jD] using dxB hu a jD
  have hp (i : Fin 2) : MemLp (p i) 2 (volume.restrict (ball (0 : Plane) 2)) := by
    simpa +instances only [enD a jD, p, Pi.smul_apply] using!
      (dxB (hV i) a jD).const_smul rho
  have aaj (i : Fin 2) (b : Fin m) :
      aaK i (fun z => p i z b) (fun z => v z b) (ball (0 : Plane) 2) := by
    simpa only [enD a jD, p, v, PiLp.smul_apply, smul_eq_mul] using
      e92 (hw i b) a jD
  have hgrowth (i : Fin 2) (b : Plane) (hb : b ∈ closedBall (0 : Plane) 1)
      (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      (∫ z in ball b r, ‖p i z‖ ^ 2) ≤ (K * rho ^ beta) * r ^ beta := by
    have hb' : a + rho • b ∈ closedBall a rho := by
      have hh : a + rho • b ∈ (fun z : Plane => a + rho • z) '' closedBall 0 1 :=
        ⟨b, hb, rfl⟩
      simpa only [jhm a jD, mul_one] using hh
    have hr' : rho * r ∈ Ioc (0 : ℝ) rho :=
      ⟨mul_pos jD hr.1, (mul_le_mul_of_nonneg_left hr.2 jD.le).trans_eq (mul_one rho)⟩
    calc
      (∫ z in ball b r, ‖p i z‖ ^ 2) =
          ∫ z in ball b r, rho ^ 2 * ‖V i (a + rho • z)‖ ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          simp only [p, norm_smul, Real.norm_of_nonneg jD.le, mul_pow]
      _ = ∫ y in ball (a + rho • b) (rho * r), ‖V i y‖ ^ 2 := by
        simpa +instances only [uoh a b jD] using!
          gmD (fun y : Plane => ‖V i y‖ ^ 2) a jD (ball b r)
      _ ≤ K * (rho * r) ^ beta := zQ i _ hb' _ hr'
      _ = (K * rho ^ beta) * r ^ beta := by
        rw [Real.mul_rpow jD.le hr.1.le, mul_assoc]
  obtain ⟨C, hC, W, hW, dxv, aru⟩ := uoc
    hv hp aaj (mul_nonneg hK (Real.rpow_nonneg jD.le _)) aam hgrowth
  let U := W ∘ e.symm
  have himage : e '' closedBall (0 : Plane) (1 / 2) = closedBall a (rho / 2) := by
    change (fun z : Plane => a + rho • z) '' closedBall 0 (1 / 2) = _
    simpa only [mul_one_div] using jhm a jD (1 / 2)
  have hmaps : MapsTo e.symm (closedBall a (rho / 2)) (closedBall (0 : Plane) (1 / 2)) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := himage.symm ▸ hx
    simpa using hz
  have uoi : U =ᵐ[volume.restrict (ball a (rho / 2))] u := by
    have hmap := jhH a jD (ball a (rho * (1 / 2)))
    rw [enD a jD, mul_one_div] at hmap
    have hae : U =ᵐ[(volume.restrict (ball (0 : Plane) (1 / 2))).map e] u := by
      rw [Filter.EventuallyEq, e.measurableEmbedding.ae_map_iff]
      filter_upwards [dxv] with z hz
      change W (e.symm (e z)) = u (e z)
      rw [e.symm_apply_apply]
      change W z = u (a + rho • z)
      exact hz
    change U =ᵐ[(volume.restrict (ball (0 : Plane) (1 / 2))).map
      (fun z : Plane => a + rho • z)] u at hae
    rw [hmap] at hae
    exact (Measure.ae_ennreal_smul_measure_iff
      (by positivity : ENNReal.ofReal ((rho ^ 2)⁻¹) ≠ 0)).mp hae
  refine ⟨C / rho ^ (beta / 2), div_nonneg hC (Real.rpow_nonneg jD.le _), U,
    hW.comp e.symm.continuous.continuousOn hmaps, uoi, ?_⟩
  intro x hx y hy
  have hdist : dist (e.symm x) (e.symm y) = dist x y / rho := by
    apply (eq_div_iff jD.ne').mpr
    calc
      _ = dist (e (e.symm x)) (e (e.symm y)) := by
        change dist (e.symm x) (e.symm y) * rho =
          dist (a + rho • e.symm x) (a + rho • e.symm y)
        rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg jD.le, mul_comm]
      _ = _ := by rw [e.apply_symm_apply, e.apply_symm_apply]
  calc
    _ ≤ C * (dist (e.symm x) (e.symm y)) ^ (beta / 2) :=
      aru _ (hmaps hx) _ (hmaps hy)
    _ = _ := by
      rw [hdist, Real.div_rpow dist_nonneg jD.le]
      ring
theorem uoj {m : ℕ}
    {u : Plane → Qa ℝ (Fin m)}
    {V : Fin 2 → Plane → Qa ℝ (Fin m)} {a : Plane} {rho K beta : ℝ}
    (jD : 0 < rho)
    (hu : MemLp u 2 (volume.restrict (ball a (rho * 2))))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball a (rho * 2))))
    (hw : ∀ i b, aaK i (fun y => V i y b) (fun y => u y b)
      (ball a (rho * 2))) (hK : 0 ≤ K) (aam : 0 < beta)
    (zQ : ∀ i : Fin 2, ∀ b ∈ closedBall a rho, ∀ r ∈ Ioc (0 : ℝ) rho,
      (∫ y in ball b r, ‖V i y‖ ^ 2) ≤ K * r ^ beta) :
    ∃ U : Plane → Qa ℝ (Fin m),
      Qi U (closedBall a (rho / 2)) ∧
      U =ᵐ[volume.restrict (ball a (rho / 2))] u := by
  obtain ⟨_, _, U, hU, bKY, -⟩ := oxO
    jD hu hV hw hK aam zQ
  exact ⟨U, hU, bKY⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M64
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {circumference : ℝ} {C : oY.a37 circumference}
theorem ugM (P : oY.bqh C n M)
    (p : M) (v : ℝ → Qa ℝ (Fin n)) (r : ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hv : Qo ℝ 1 v U) :
    Qs ((𝓘(ℝ, ℝ)).prod (𝓡 (n + 1))) (𝓡 (n + 1)).tangent 1
      (fun z : ℝ × P.Point =>
        (⟨z.2, P.aHO p (v z.1) r z.2⟩ :
          Qf (𝓡 (n + 1)) P.Point))
      (U ×ˢ {q : P.Point | q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source}) := by
  let := P.chartedSpace
  have hfst : Qt (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hsnd : Qt (𝓡 (n + 1)) (𝓡 1) ∞ (Prod.snd : P.Point → C.Point) :=
    contMDiff_snd.comp P.aI7
  have hsplit (q : P.Point) (V : Qj ((𝓡 n).prod (𝓡 1)) q) :
      P.split q (mfderiv (M' := P.Point) ((𝓡 n).prod (𝓡 1)) (𝓡 (n + 1))
        (id : M × C.Point → P.Point) q V) = (V.1, V.2) := by
    apply Prod.ext
    · rw [P.bmo]
      have h := mfderiv_comp_apply (f := (id : M × C.Point → P.Point))
        (g := (Prod.fst : P.Point → M)) q (hfst.mdifferentiableAt (by simp))
        (P.bvg.mdifferentiableAt (by simp)) V
      simpa +instances only [Function.comp_def, id_eq, mfderiv_fst,
        ContinuousLinearMap.coe_fst'] using! h.symm
    · rw [P.cG2]
      have h := mfderiv_comp_apply (f := (id : M × C.Point → P.Point))
        (g := (Prod.snd : P.Point → C.Point)) q (hsnd.mdifferentiableAt (by simp))
        (P.bvg.mdifferentiableAt (by simp)) V
      simpa +instances only [Function.comp_def, id_eq, mfderiv_snd,
        ContinuousLinearMap.coe_snd'] using! h.symm
  intro z hz
  have hX : Qu ((𝓘(ℝ, ℝ)).prod (𝓡 (n + 1))) (𝓡 n).tangent 1
      (fun w : ℝ × P.Point =>
        (⟨w.2.1, aaf p (v w.1) w.2.1⟩ : Qf (𝓡 n) M)) z :=
    ((u9.kY9 p v U hv).contMDiffAt
      ((hU.prod (chartAt (Qa ℝ (Fin n)) p).open_source).mem_nhds
        (show (z.1, z.2.1) ∈ U ×ˢ (chartAt (EuclideanSpace ℝ (Fin n)) p).source from
          ⟨hz.1, hz.2⟩))).comp z
      (contMDiffAt_fst.prodMk ((hfst.of_le (by simp) z.2).comp z contMDiffAt_snd))
  have agL : Qu (𝓡 1) (𝓡 1).tangent 1
      (fun q : C.Point => (⟨q, r • C.frame q⟩ : Qf (𝓡 1) C.Point)) z.2.2 :=
    (((oY.d47 C).jpd.of_le (by simp)) z.2.2).const_smul_section
      (a := r)
  have hprod : Qu ((𝓘(ℝ, ℝ)).prod (𝓡 (n + 1)))
      ((𝓡 n).prod (𝓡 1)).tangent 1
      (fun w : ℝ × P.Point =>
        (⟨w.2, (aaf p (v w.1) w.2.1, r • C.frame w.2.2)⟩ :
          Qf ((𝓡 n).prod (𝓡 1)) (M × C.Point))) z :=
    contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp z
      (hX.prodMk (agL.comp z ((hsnd.of_le (by simp) z.2).comp z contMDiffAt_snd)))
  have azZ := P.bvg.contMDiff_tangentMap (m := 1)
    (by norm_num; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have h := azZ.contMDiffAt.comp z hprod
  apply ContMDiffAt.contMDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [] with w
  dsimp only [Function.comp_apply, id_eq, tangentMap]
  rw [TotalSpace.mk_inj]
  apply (P.split w.2).injective
  erw [hsplit]
  exact P.bor p (v w.1) r w.2
theorem ugz
    (g : RiemannianMetric n M) (D : aO g)
    (P : oY.bqh C n M)
    (G : RiemannianMetric (n + 1) P.Point) (DG : aO G)
    (hG : ∀ (q : P.Point) (V W : Qj (𝓡 (n + 1)) q),
      G.inner q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
    (p : M) {gamma : ℝ → P.Point} {x : ℝ}
    (kN : Qe 𝓘(ℝ, ℝ) (𝓡 (n + 1)) gamma x)
    (hsource : (gamma x).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (v : ℝ → Qa ℝ (Fin n)) (hv : Qo ℝ 1 v U) (r : ℝ) :
    P.split (gamma x) (adf DG gamma
      (fun s => P.aHO p (v s) r (gamma s)) x) =
        (adf D (fun s => (gamma s).1)
          (fun s => aaf p (v s) (gamma s).1) x, 0) := by
  let := P.chartedSpace
  let : RiemannianBundle (Qj (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (Qj (𝓡 1) : C.Point → Type _) :=
    ⟨C.abN.toRiemannianMetric⟩
  let : RiemannianBundle (Qj (𝓡 (n + 1)) : P.Point → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let W := fun s q => P.aHO p (v s) r q
  have hfst : Qt (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hopen : IsOpen {q : P.Point |
      q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source} :=
    (chartAt (Qa ℝ (Fin n)) p).open_source.preimage hfst.continuous
  have hW : Qe ((𝓘(ℝ, ℝ)).prod (𝓡 (n + 1))) (𝓡 (n + 1)).tangent
      (fun z : ℝ × P.Point => (⟨z.2, W z.1 z.2⟩ :
        Qf (𝓡 (n + 1)) P.Point)) (x, gamma x) :=
    ((ugM P p v r hU hv).contMDiffAt
      ((hU.prod hopen).mem_nhds (show (x, gamma x) ∈ U ×ˢ
        {q : P.Point | q.1 ∈ (chartAt (Qa ℝ (Fin n)) p).source} from
          ⟨hx, hsource⟩))).mdifferentiableAt (by simp)
  let L := (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p)
    (gamma x).1).inverse
  have hvx : Qm ℝ v x :=
    ((hv x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have htime : Qk (fun s => W s (gamma x))
      (P.aHO p (deriv v x) 0 (gamma x)) x := by
    have hbase := L.hasFDerivAt.comp_hasDerivAt x hvx.hasDerivAt
    have hp := hbase.prodMk (hasDerivAt_const x (r • C.frame (gamma x).2))
    have h := (P.split (gamma x)).symm.hasFDerivAt.comp_hasDerivAt x hp
    simpa +instances only [W, oY.bqh.aHO, aaf,
      VectorField.mpullback, zero_smul, L, Function.comp_def] using! h
  have heq := (oY.jpe W (gamma x) x hW).unique htime
  have hbase : Qe 𝓘(ℝ, ℝ) (𝓡 n) (fun s => (gamma s).1) x :=
    (hfst.mdifferentiableAt (by simp)).comp x kN
  have aev : (P.split (gamma x) (jV gamma x)).1 =
      jV (fun s => (gamma s).1) x := by
    rw [P.bmo]
    exact (mfderiv_comp_apply (f := gamma) (g := (Prod.fst : P.Point → M)) x
      (hfst.mdifferentiableAt (by simp)) kN 1).symm
  obtain ⟨u, s, hus⟩ := P.dy7 p (gamma x) hsource
    (jV gamma x)
  have hu : aaf p u (gamma x).1 =
      jV (fun s => (gamma s).1) x := by
    rw [← hus, P.bor] at aev
    exact aev
  have hconn := oY.fHI g D C P G DG hG
    p u (v x) s r (gamma x) hsource
  rw [hus, hu] at hconn
  rw [oY.jpf DG kN W hW, heq, map_add,
    P.bor, hconn,
    u9.grL D p hbase hsource hU hx v hv]
  simp only [zero_smul, Prod.mk_add_mk, add_zero]
end PoincareMT.M64
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open aO.Dirichlet
open Poincare.Analysis.Sobolev
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Half" => Set.preimage (fun p : Plane => p 0) (Ioi (0 : ℝ))
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem uk3
    (u : aeI D aaP) {H : Plane → ℝ}
    (hHc : Ql H) (hHs : Qs (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (aXS : H =ᵐ[g.e6.restrict aaP]
      (cfP D aaP bcb
        bqx bs5 u : Plane → ℝ))
    (ayH : ∀ v : aeI D aaP,
      aIA D aaP u v = cQv D aaP
        bcb bqx
        bs5 v)
    (x : closure aaP) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (O : Set Plane)
      (J : Plane → Plane →L[ℝ] ℝ),
      (x : Plane) ∈ e.target ∧ e.symm x ∈ closure O ∧ IsOpen O ∧ Convex ℝ O ∧
      Qr (closure O) ∧ closure O ⊆ e.source ∧
      Qs (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qs (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      (∀ z ∈ e.source, e z ∈ aaP ↔ 0 < z 0) ∧
      (∃ r : ℝ, 0 < r ∧ O = Metric.ball (e.symm (x : Plane)) r ∩ Half) ∧
      Qi J e.source ∧ EqOn (fderiv ℝ (H ∘ e)) J O ∧
      ∀ z ∈ closure O, HasFDerivWithinAt (H ∘ e) (J z) (closure O) z := by
  let q := bcb
  let hq := bqx
  let hqc := bs5
  let W0 : Plane → ℝ := fun y => H y - q y
  have uk4 : W0 =ᵐ[g.e6.restrict aaP]
      (toL2 D aaP u : Plane → ℝ) := by
    filter_upwards [aXS, ae_restrict_of_ae (Lp.coeFn_add
      ((hq.continuous.memLp_of_hasCompactSupport hqc).toLp q)
      (toL2 D aaP u)),
      ae_restrict_of_ae ((hq.continuous.memLp_of_hasCompactSupport hqc).coeFn_toLp)]
      with y hy uk5 hyq
    change H y = ((((hq.continuous.memLp_of_hasCompactSupport hqc).toLp q) +
      toL2 D aaP u : Lp ℝ 2 g.e6) : Plane → ℝ) y at hy
    rw [uk5, Pi.add_apply, hyq] at hy
    change H y - q y = _
    linarith
  let S := Classical.choice owq
  obtain ⟨e, oF, V, hx, hxV, hV, hVc, hVs, he, hei, alb, cyv, eIt,
    dMX, hflat, hreg⟩ := oxa D S x
  have hu3 : Euclidean.ac4 3 2
      (azX e (fun y => oF y * toL2 D aaP u y)) (V ∩ Half) := by
    apply hreg u (d6u D q hq hqc) (D.laplacian q)
      (D.bBM hq)
    · exact ((D.bir hq).memLp_of_hasCompactSupport
        (D.cGg hqc)).coeFn_toLp
    · exact ayH
  obtain ⟨r, hr, hKV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hxV)
  let K := Metric.closedBall (e.symm (x : Plane)) r
  have hKc : Qr K := isCompact_closedBall _ _
  have hKs : K ⊆ e.source := hKV.trans (subset_closure.trans hVs)
  obtain ⟨psi, aad, cOZ, -, hYG, fEK⟩ :=
    aOi.apg.bzR hKc hV hKV
  let w : Plane → ℝ := fun z => psi z *
    azX e (fun y => oF y * toL2 D aaP u y) z
  have hw3 : Euclidean.ac4 3 2 w Half :=
    b9A.cfe 3
      aPG.ayw hV hu3 aad cOZ fEK
  let O := Metric.ball (e.symm (x : Plane)) r ∩ Half
  have hO : IsOpen O := Metric.isOpen_ball.inter aPG.ayw
  have hconv : Convex ℝ O := (convex_ball _ _).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).isLinear 0)
  have hOK : closure O ⊆ K := by
    have h := closure_mono (inter_subset_left (s := Metric.ball (e.symm (x : Plane)) r)
      (t := Half))
    rwa [closure_ball (e.symm (x : Plane)) hr.ne'] at h
  have hOs : closure O ⊆ e.source := hOK.trans hKs
  have uk6 : e.symm (x : Plane) ∈ closure Half := by
    have hxx : (x : Plane) ∈ closure (e.target ∩ aaP) :=
      e.open_target.inter_closure ⟨hx, x.property⟩
    have hec := e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hx)
    apply closure_mono (s := e.symm '' (e.target ∩ aaP)) ?_
      (mem_closure_image hec hxx)
    rintro z ⟨y, hy, rfl⟩
    apply (hflat (e.symm y) (e.map_target hy.1)).mp
    rw [e.right_inv hy.1]
    exact hy.2
  have xQ : e.symm (x : Plane) ∈ closure O :=
    Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hr, uk6⟩
  let W := W0 ∘ e
  have hWc : Qi W (closure O) :=
    (hHc.sub hq.continuous).comp_continuousOn (e.continuousOn.mono hOs)
  have hWs : Qo ℝ ∞ W O := by
    apply contMDiffOn_iff_contDiffOn.mp
    apply (hHs.sub hq.contMDiffOn).comp
      (he.mono (subset_closure.trans hOs))
    intro z hz
    exact (hflat z (hOs (subset_closure hz))).mpr hz.2
  have ahv := (ae_eq_restrict_iff_indicator_ae_eq a5t.measurableSet).mp uk4
  have hcomp := (ae_restrict_iff' hKc.measurableSet).mp
    (g.e9T e he hei hKc hKs ahv)
  have dxv : W =ᵐ[volume.restrict O] w := by
    filter_upwards [ae_restrict_of_ae hcomp, ae_restrict_mem hO.measurableSet] with z hz hzO
    have hzK : z ∈ K := Metric.ball_subset_closedBall hzO.1
    have hzV : z ∈ V := hKV hzK
    have hzA : e z ∈ aaP := (hflat z (hKs hzK)).mpr hzO.2
    have h := hz hzK
    simp only [indicator_of_mem hzA] at h
    simpa only [W, w, Function.comp_apply, hYG z hzK, one_mul,
      b9z e _ (hKs hzK), dMX z hzV] using h
  obtain ⟨J, hJ, hWJ, uk7⟩ := k8b
    cOZ.mul_right hw3 hO hconv inter_subset_right hWs dxv hWc
  let Q := q ∘ e
  have hQs : Qo ℝ ∞ Q e.source :=
    contMDiffOn_iff_contDiffOn.mp (hq.comp_contMDiffOn he)
  let L : Plane → Plane →L[ℝ] ℝ := fun z => J z + fderiv ℝ Q z
  have hLc : Qi L e.source :=
    hJ.continuousOn.add (hQs.continuousOn_fderiv_of_isOpen e.open_source (by simp))
  have hsum : H ∘ e = W + Q := by
    funext z
    simp only [W, W0, Q, Function.comp_apply, Pi.add_apply, sub_add_cancel]
  refine ⟨e, O, L, hx, xQ, hO, hconv,
    hKc.of_isClosed_subset isClosed_closure hOK, hOs, he, hei, hflat,
    ⟨r, hr, rfl⟩, hLc, ?_, ?_⟩
  · intro z hz
    have hQd := (hQs.contDiffAt (e.open_source.mem_nhds
      (hOs (subset_closure hz)))).differentiableAt (by simp)
    rw [hsum, fderiv_add ((hWs.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) hQd,
      hWJ hz]
  · intro z hz
    have hQd := (hQs.contDiffAt (e.open_source.mem_nhds (hOs hz))).differentiableAt (by simp)
    rw [hsum]
    exact (uk7 z).add hQd.hasFDerivAt.hasFDerivWithinAt
theorem uk8 :
    ∃ H : Plane → ℝ,
      Ql H ∧ Qs (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP ∧
      (∀ x ∈ aaP, D.laplacian H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 1 → H x = 0) ∧
      (∀ x : Plane, ‖x‖ = 2 → H x = 1) ∧
      ∀ x : closure aaP,
        ∃ (e : OpenPartialHomeomorph Plane Plane) (O : Set Plane)
          (J : Plane → Plane →L[ℝ] ℝ),
          (x : Plane) ∈ e.target ∧ e.symm x ∈ closure O ∧ IsOpen O ∧ Convex ℝ O ∧
          Qr (closure O) ∧ closure O ⊆ e.source ∧
          Qs (𝓡 2) (𝓡 2) ∞ e e.source ∧
          Qs (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          (∀ z ∈ e.source, e z ∈ aaP ↔ 0 < z 0) ∧
          (∃ r : ℝ, 0 < r ∧ O = Metric.ball (e.symm (x : Plane)) r ∩ Half) ∧
          Qi J e.source ∧ EqOn (fderiv ℝ (H ∘ e)) J O ∧
          ∀ z ∈ closure O, HasFDerivWithinAt (H ∘ e) (J z) (closure O) z := by
  obtain ⟨H, u, hHc, hHs, aXS, ab7, hinner, o9, ayH⟩ :=
    ov7 D
  exact ⟨H, hHc, hHs, ab7, hinner, o9,
    uk3 D u hHc hHs aXS ayH⟩
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open Proofs.lT
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Band" => Set.prod (Ioo (1 : ℝ) 2) (Ioo (-(1 / 2 : ℝ)) (1 / 2))
local notation "PolarBand" => Set.prod (Ioo (1 : ℝ) 2) (Ioo (-Real.pi) Real.pi)
private def dPV : Cover →L[ℝ] Cover :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1, 0; 0, 2 * Real.pi]).toContinuousLinearMap
private theorem h7o (z : Cover) :
    dPV z = (z.1, 2 * Real.pi * z.2) := by
  simp [dPV, Matrix.toLin_finTwoProd_toContinuousLinearMap]
private theorem ow3 : dPV.det = 2 * Real.pi := by
  simp [dPV, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
private theorem ow4 : Function.Injective dPV := by
  intro x y h
  simp only [h7o, Prod.mk.injEq] at h
  exact Prod.ext h.1 (mul_left_cancel₀
    (mul_ne_zero (by norm_num) Real.pi_ne_zero) h.2)
private theorem ow5 : dPV '' Band = PolarBand := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  ext z
  constructor
  · rintro ⟨p, csP, rfl⟩
    rw [h7o]
    refine ⟨csP.1, ?_, ?_⟩
    · have h := mul_lt_mul_of_pos_left csP.2.1 hp
      nlinarith
    · have h := mul_lt_mul_of_pos_left csP.2.2 hp
      nlinarith
  · intro hz
    refine ⟨(z.1, z.2 / (2 * Real.pi)), ⟨hz.1, ?_, ?_⟩, ?_⟩
    · apply (lt_div_iff₀ hp).mpr
      nlinarith [hz.2.1]
    · apply (div_lt_iff₀ hp).mpr
      nlinarith [hz.2.2]
    · rw [h7o]
      simp only [mul_div_cancel₀ _ hp.ne']
theorem ow6 (z : Cover) :
    afM z = z.1 • lO (2 * Real.pi * z.2) := by
  have h := k8f z.1 (2 * Real.pi * z.2)
  have ht : 2 * Real.pi * z.2 / (2 * Real.pi) = z.2 := by field_simp
  simpa only [ht, Prod.mk.eta] using h
theorem ukK (F : Plane → ℝ) :
    (∫ x in aaP, F x) =
      ∫ z in Band, (2 * Real.pi * z.1) * F (afM z) := by
  rw [ujQ]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume (s := Band)
    (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun z _ => (dPV.hasFDerivAt (x := z)).hasFDerivWithinAt)
    ow4.injOn
    (fun p : Cover => p.1 * F (p.1 • lO p.2))
  erw [ow5] at h
  calc
    _ = ∫ z in Band, |dPV.det| •
        ((dPV z).1 * F ((dPV z).1 • lO (dPV z).2)) := h
    _ = _ := by
      apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      intro z _
      dsimp only
      rw [ow3, abs_of_pos (mul_pos (by norm_num) Real.pi_pos),
        h7o, ow6]
      simp only [smul_eq_mul]
      ring
theorem owD {F : Plane → ℝ}
    (hF : IntegrableOn F aaP) :
    IntegrableOn (fun z : Cover => (2 * Real.pi * z.1) * F (afM z)) Band := by
  have hp := ujR hF
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (s := Band)
    (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun z _ => (dPV.hasFDerivAt (x := z)).hasFDerivWithinAt)
    ow4.injOn
    (fun p : Cover => p.1 * F (p.1 • lO p.2))).mp (by
      erw [ow5]
      exact hp)
  apply h.congr_fun ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
  intro z _
  dsimp only
  rw [ow3, abs_of_pos (mul_pos (by norm_num) Real.pi_pos),
    h7o, ow6]
  simp only [smul_eq_mul]
  ring
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
theorem oxU
    {S : Set E} (hS : IsOpen S) {u : E → ℝ}
    (hw : aLN 2 u S) (hc : Qn u) (hs : tsupport u ⊆ S) :
    ∃ H : aLN 2 u univ,
      ∀ x i, H.ak8 x i = S.indicator (fun y => hw.ak8 y i) x := by
  let hw' : aLN (ENNReal.ofReal (2 : ℝ)) u S :=
    { memLp := by simpa using hw.memLp
      ak8 := hw.ak8
      aJC := fun i => by simpa using hw.aJC i
      aWg := hw.aWg }
  have hzero := ji5 hS
    (by norm_num : (1 : ℝ) < 2) hw'.aDZ hc hs
  let H0 := eIX hS (by norm_num : (1 : ℝ) < 2) hzero hw'
  let H : aLN 2 (S.indicator u) univ :=
    { memLp := by simpa using H0.memLp
      ak8 := H0.ak8
      aJC := fun i => by simpa using H0.aJC i
      aWg := H0.aWg }
  have hid : S.indicator u = u := by
    ext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx u
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
  have akj : ∃ H : aLN 2 (S.indicator u) univ,
      ∀ x i, H.ak8 x i = S.indicator (fun y => hw.ak8 y i) x := by
    refine ⟨H, ?_⟩
    intro x i
    rfl
  rw [hid] at akj
  exact akj
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric
open scoped Manifold ContDiff Bundle NNReal ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
theorem otu (A : agw g c0 c1) (theta : ℝ) :
    cQo A.map ((1 / 2 : ℝ) • Proofs.lT.lO theta) = c0 theta ∧
      cQo A.map (Proofs.lT.lO theta) = c1 theta := by
  constructor
  · have h := k6x A.periodic (r := 1 / 2) (by norm_num) theta
    norm_num at h
    exact h.trans (A.bFl theta)
  · have h := k6x A.periodic (r := 1) zero_lt_one theta
    norm_num at h
    exact h.trans (A.bLx theta)
theorem otv [T2Space M] (A : agw g c0 c1) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ n7 ∩ {z : aW | 1 / 2 ≤ ‖z‖},
        ∀ y ∈ n7 ∩ {z : aW | 1 / 2 ≤ ‖z‖},
          g.edist (cQo A.map x) (cQo A.map y) ≤
            ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖ := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qj (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qw (Qa ℝ (Fin n))
      (Qj (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have zO : LipschitzOnWith (NNReal.mk A.axD A.aLK)
      A.map pJ := by
    intro x hx y hy
    change g.edist (A.map x) (A.map y) ≤ _
    simpa only [edist_dist, dist_eq_norm,
      ENNReal.ofReal_eq_coe_nnreal A.aLK] using
      A.dme ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨L, hL⟩ := ucv A.periodic zO
  refine ⟨L, L.property, ?_⟩
  intro x hx y hy
  have hxQ : 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 :=
    ⟨hx.2, mem_closedBall_zero_iff.mp hx.1⟩
  have hyQ : 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 :=
    ⟨hy.2, mem_closedBall_zero_iff.mp hy.1⟩
  have h := hL hxQ hyQ
  change g.edist (cQo A.map x) (cQo A.map y) ≤
    (L : ℝ≥0∞) * edist x y at h
  simpa only [edist_dist, dist_eq_norm, ENNReal.ofReal_coe_nnreal] using h
theorem otw [T2Space M] (A : agw g c0 c1) :
    IntegrableOn (abV g (cQo A.map))
      ((closedBall (0 : aW) (1 / 2))ᶜ ∩ n7) volume := by
  let Q : Set aW := (closedBall (0 : aW) (1 / 2))ᶜ ∩ ball (0 : aW) 1
  have hQ : IsOpen Q := isClosed_closedBall.isOpen_compl.inter isOpen_ball
  have hsub : Q ⊆ n7 ∩ {z : aW | 1 / 2 ≤ ‖z‖} := by
    intro z hz
    have hz0 : 1 / 2 < ‖z‖ := by
      simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hz.1
    exact ⟨ball_subset_closedBall hz.2, hz0.le⟩
  have hfinite : volume Q ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : aW) 1).measure_lt_top.ne
      (measure_mono (fun _ hz => (hsub hz).1))
  obtain ⟨L, hL, zO⟩ := otv A
  obtain ⟨hi, _⟩ := g8m g hQ hfinite hL
    (fun x hx y hy => zO x (hsub hx) y (hsub hy))
  have heq : Q =ᵐ[volume]
      ((closedBall (0 : aW) (1 / 2))ᶜ ∩ n7 : Set aW) := by
    filter_upwards [q6.cYd volume (0 : aW) 1] with z hz
    exact congrArg (fun b : Prop => z ∈ (closedBall (0 : aW) (1 / 2))ᶜ ∧ b) hz
  exact (integrableOn_congr_set_ae heq).mp hi
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT
open Proofs.lT
noncomputable def bx0 (p : aW) : aW :=
  ((1 / 2 : ℝ) * (p 1 + 1)) • lO (p 0)
theorem k6w (p : aW) :
    HasFDerivAt (𝕜 := ℝ) bx0
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).smulRight
          (((1 / 2 : ℝ) * (p 1 + 1)) • aoc (p 0)) +
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).smulRight
          ((1 / 2 : ℝ) • lO (p 0))) p := by
  have h0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p (0 : Fin 2)
  have h1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p (1 : Fin 2)
  have hs := (h1.add_const 1).const_mul (1 / 2 : ℝ)
  have ha := (b4w (p 0)).hasFDerivAt.comp p h0
  convert! hs.smul ha using 1
  ext w i
  change w 0 * (((1 / 2 : ℝ) * (p 1 + 1)) * aoc (p 0) i) +
      w 1 * ((1 / 2 : ℝ) * lO (p 0) i) =
    ((1 / 2 : ℝ) * (p 1 + 1)) * (w 0 * aoc (p 0) i) +
      ((1 / 2 : ℝ) * w 1) * lO (p 0) i
  ring
theorem ucD
    {Y : Type*} {f : aW → Y}
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    {p : aW} (hp : -1 < p 1) :
    cQo f (bx0 p) = f p := by
  have hr : 0 < (1 / 2 : ℝ) * (p 1 + 1) := by linarith
  have h := k6x aDY hr (p 0)
  have harg : 2 * ((1 / 2 : ℝ) * (p 1 + 1)) - 1 = p 1 := by ring
  rw [harg] at h
  have hpoint : g8 (p 0) (p 1) = p := by ext i; fin_cases i <;> rfl
  simpa only [bx0, hpoint] using h
theorem ucq
    {Y : Type*} {f : aW → Y}
    (aDY : ∀ x s : ℝ,
      f (g8 (x + c9) s) = f (g8 x s))
    {p : aW} (hp : -1 < p 1) :
    (cQo f ∘ bx0) =ᶠ[𝓝 p] f := by
  have hopen : IsOpen {q : aW | -1 < q 1} :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
  filter_upwards [hopen.mem_nhds hp] with q hq
  exact ucD aDY hq
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology intervalIntegral
namespace PoincareMT
theorem uH4
    {f : ℝ → ℝ} (hf : Ql f) (hpos : ∀ t, 0 < f t)
    {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : 0 < n) :
    ∃ p : ℕ → ℝ, p 0 = 0 ∧ p n = P ∧
      (∀ k ≤ n, p k ∈ Icc (0 : ℝ) P) ∧
      ∀ k < n, p k < p (k + 1) ∧
        (∫ x in p k..p (k + 1), f x) = (∫ x in (0 : ℝ)..P, f x) / n := by
  let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, f x
  have bxg (t : ℝ) : Qk F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have bzN : Ql F := continuous_iff_continuousAt.mpr
    (fun t => (bxg t).continuousAt)
  have dAP : StrictMono F := strictMono_of_deriv_pos
    (fun t => by rw [(bxg t).deriv]; exact hpos t)
  have avB : F 0 = 0 := intervalIntegral.integral_same
  have hL : 0 < F P := by simpa only [avB] using dAP hP
  have h9X : (0 : ℝ) < n := by exact_mod_cast hn
  have hex (k : ℕ) : ∃ t ∈ Icc (0 : ℝ) P,
      F t = ((min k n : ℕ) : ℝ) / n * F P := by
    apply intermediate_value_Icc hP.le bzN.continuousOn
    constructor
    · rw [avB]
      positivity
    · have hquot : ((min k n : ℕ) : ℝ) / n ≤ 1 :=
        (div_le_one h9X).mpr (by exact_mod_cast Nat.min_le_right k n)
      exact (mul_le_mul_of_nonneg_right hquot hL.le).trans (by simp)
  choose p hp hpF using hex
  have hpk (k : ℕ) (hk : k ≤ n) : F (p k) = (k : ℝ) / n * F P := by
    simpa only [Nat.min_eq_left hk] using hpF k
  have hp0 : p 0 = 0 := dAP.injective (by
    simpa only [Nat.cast_zero, zero_div, zero_mul, avB] using hpk 0 (Nat.zero_le n))
  have hpn : p n = P := dAP.injective (by
    simpa only [div_self h9X.ne', one_mul] using hpk n le_rfl)
  refine ⟨p, hp0, hpn, fun k _ => hp k, ?_⟩
  intro k hk
  have hkn : k ≤ n := hk.le
  have uH5 : k + 1 ≤ n := Nat.add_one_le_iff.mpr hk
  have hdiff : F (p (k + 1)) - F (p k) = F P / n := by
    rw [hpk k hkn, hpk (k + 1) uH5, Nat.cast_add, Nat.cast_one]
    ring
  have uH6 : p k < p (k + 1) := by
    apply dAP.lt_iff_lt.mp
    have hq := div_pos hL h9X
    linarith
  refine ⟨uH6, ?_⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 (p k)) (hf.intervalIntegrable (p k) (p (k + 1)))
  change F (p k) + (∫ x in p k..p (k + 1), f x) = F (p (k + 1)) at hadd
  change (∫ x in p k..p (k + 1), f x) = F P / n
  linarith
theorem uH7
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ∃ p : ℕ → ℝ, p 0 = 0 ∧ p n = acA ∧
      (∀ k ≤ n, p k ∈ Icc (0 : ℝ) acA) ∧
      ∀ k < n, p k < p (k + 1) ∧
        aki N.metric radius (p k) (p (k + 1)) =
          aki N.metric radius 0 acA / n := by
  exact uH4
    (bWE N aao).continuous
    (b5B N aao)
    (show 0 < acA from Real.two_pi_pos) hn
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped ContDiff Matrix
namespace PoincareMT
theorem cs4 (radius : ℝ) :
    Function.Periodic (r9 radius) acA := by
  intro s
  ext i
  fin_cases i
  · change radius * Real.cos (s + 2 * Real.pi) = radius * Real.cos s
    rw [Real.cos_add_two_pi]
  · change radius * Real.sin (s + 2 * Real.pi) = radius * Real.sin s
    rw [Real.sin_add_two_pi]
theorem oDQ
    {x : d6} {radius : ℝ} (hnorm : ‖x‖ = radius) :
    ∃ b ∈ Ico (0 : ℝ) acA, x = r9 radius b := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, z]
    ring
  have u7 : x = r9 radius z.arg := by
    ext i
    fin_cases i
    · change x 0 = radius * Real.cos z.arg
      simpa only [hz, hnorm, z] using (Complex.norm_mul_cos_arg z).symm
    · change x 1 = radius * Real.sin z.arg
      simpa only [hz, hnorm, z] using (Complex.norm_mul_sin_arg z).symm
  by_cases hpos : 0 ≤ z.arg
  · refine ⟨z.arg, ⟨hpos, ?_⟩, u7⟩
    unfold acA
    linarith [Complex.arg_le_pi z, Real.pi_pos]
  · refine ⟨z.arg + acA, ⟨?_, ?_⟩, ?_⟩
    · unfold acA
      linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    · linarith [lt_of_not_ge hpos]
    · rw [(cs4 radius) z.arg]
      exact u7
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem uLb
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    {h : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X) (hh : Qi h X)
    {p : d6} {U V W : Set d6}
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hfV : frontier V = frontier U) (hW : IsOpen W) (hpW : p ∈ W)
    (ah0 : p ∈ frontier U)
    (r7 : ∀ z ∈ W, (L z).1 ∈ X ∧ (z ∈ frontier U ↔ (L z).2 = h (L z).1))
    {K : Set d6} (hK : IsClosed K)
    (bSL : closure (interior K) = K) (hKsub : K ⊆ closure U)
    (hpK : p ∈ K) {N : Set d6} (hN : N ∈ 𝓝 p)
    (aHS : N ∩ frontier K ⊆ frontier U) :
    ∃ O : Set d6, IsOpen O ∧ p ∈ O ∧ O ∩ closure U ⊆ K := by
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
  simpa only [hbase] using uLc hU hV hd
    hfV H hx (by simpa only [hbase] using ah0) w8 hK bSL hKsub
    (by simpa only [hbase] using hpK) (by simpa only [hbase] using hN) aHS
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
theorem iaK
    {γ Y : ℝ → d6} {x : ℝ}
    (hγ : Qq ℝ ∞ γ x) (hY : Qq ℝ ∞ Y x) :
    Qe 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 2))
      (fun s => (⟨γ s, Y s⟩ : Qf (𝓡 2) d6)) x := by
  apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_iff_contDiffAt.mpr hγ, ?_⟩
  simpa only [trivializationAt_model_space_apply] using
    (contMDiffAt_iff_contDiffAt.mpr hY)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
namespace PoincareMT
theorem oFc
    {gamma : ℝ → d6} {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T)) :
    InjOn gamma (Ioc 0 T) := by
  intro x hx y hy hxy
  by_cases hxT : x = T
  · by_cases hyT : y = T
    · exact hxT.trans hyT.symm
    · have hyI : y ∈ Ico 0 T := ⟨hy.1.le, lt_of_le_of_ne hy.2 hyT⟩
      have heq := hinj ⟨le_rfl, hT⟩ hyI (j6.trans (hxT ▸ hxy))
      exact False.elim (hy.1.ne' heq.symm)
  · by_cases hyT : y = T
    · have hxI : x ∈ Ico 0 T := ⟨hx.1.le, lt_of_le_of_ne hx.2 hxT⟩
      have heq := hinj hxI ⟨le_rfl, hT⟩ ((hyT ▸ hxy).trans j6.symm)
      exact False.elim (hx.1.ne' heq)
    · exact hinj ⟨hx.1.le, lt_of_le_of_ne hx.2 hxT⟩
        ⟨hy.1.le, lt_of_le_of_ne hy.2 hyT⟩ hxy
theorem uOW
    {gamma : ℝ → d6} (hg : Ql gamma) {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T)) :
    ∃ (a : ℝ) (W : Set d6),
      0 < a ∧ InjOn gamma (Icc 0 a) ∧
      InjOn (fun s => gamma (T - s)) (Icc 0 a) ∧
      Qr W ∧ gamma 0 ∉ W ∧
      gamma '' Icc 0 T = gamma '' Icc 0 a ∪
        (fun s => gamma (T - s)) '' Icc 0 a ∪ W := by
  let a := T / 4
  have ha : 0 < a := by dsimp only [a]; positivity
  have haT : a < T := by dsimp only [a]; linarith
  have hleft : InjOn gamma (Icc 0 a) := by
    intro s hs t ht heq
    exact hinj ⟨hs.1, hs.2.trans_lt haT⟩ ⟨ht.1, ht.2.trans_lt haT⟩ heq
  have hright : InjOn (fun s => gamma (T - s)) (Icc 0 a) := by
    intro s hs t ht heq
    have h := oFc hT j6 hinj
      (show T - s ∈ Ioc 0 T by constructor <;> linarith [hs.1, hs.2])
      (show T - t ∈ Ioc 0 T by constructor <;> linarith [ht.1, ht.2]) heq
    linarith
  let W := gamma '' Icc a (T - a)
  have hpW : gamma 0 ∉ W := by
    rintro ⟨t, ht, heq⟩
    have h := hinj (show t ∈ Ico 0 T by constructor <;> linarith [ht.1, ht.2])
      ⟨le_rfl, hT⟩ heq
    linarith [ht.1]
  refine ⟨a, W, ha, hleft, hright, isCompact_Icc.image hg, hpW, ?_⟩
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hta : t ≤ a
    · exact Or.inl (Or.inl ⟨t, ⟨ht.1, hta⟩, rfl⟩)
    by_cases hat : T - a ≤ t
    · exact Or.inl (Or.inr ⟨T - t, ⟨by linarith [ht.2], by linarith⟩, by
        change gamma (T - (T - t)) = gamma t
        rw [sub_sub_cancel]⟩)
    · exact Or.inr ⟨t, ⟨(lt_of_not_ge hta).le, (lt_of_not_ge hat).le⟩, rfl⟩
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨t, ⟨ht.1, ht.2.trans haT.le⟩, rfl⟩
    · exact ⟨T - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · exact ⟨t, ⟨ha.le.trans ht.1, by linarith [ht.2]⟩, rfl⟩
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
@[instance_reducible] private def d7d
    (G : RiemannianMetric 2 d6) : Qx d6 := by
  let : Bundle.RiemannianBundle (Qj (𝓡 2) : d6 → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let : Qw (Qa ℝ (Fin 2))
      (Qj (𝓡 2) : d6 → Type _) :=
    ⟨⟨G.inner, G.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace d6 :=
    EMetricSpace.ofRiemannianMetric (𝓡 2) d6
  exact EMetricSpace.toMetricSpace (fun x y => G.edist_ne_top x y)
def a7Q (G : RiemannianMetric 2 d6)
    (γ : ℝ → d6) (a b : ℝ) : ℝ≥0∞ :=
  @eVariationOn ℝ _ d6
    (d7d G).toEMetricSpace.toPseudoEMetricSpace γ (Icc a b)
theorem oEH
    (G : RiemannianMetric 2 d6) (γ : ℝ → d6) (a b : ℝ) :
    a7Q G (fun t => γ (a + (b - a) * t)) 0 1 =
      a7Q G γ (min a b) (max a b) := by
  let : Qx d6 := d7d G
  let : Qy d6 :=
    (d7d G).toEMetricSpace.toPseudoEMetricSpace
  let f := fun t : ℝ => a + (b - a) * t
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hf0 : f 0 = a := by simp [f]
  have hf1 : f 1 = b := by simp [f]
  change eVariationOn (γ ∘ f) (Icc (0 : ℝ) 1) = eVariationOn γ (Icc (min a b) (max a b))
  rcases le_total a b with hab | hba
  · have hmono : MonotoneOn f (Icc 0 1) := by
      intro x _ y _ hxy
      dsimp only [f]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hab))
    rw [eVariationOn.comp_eq_of_monotoneOn γ f hmono,
      hf.continuousOn.image_Icc_of_monotoneOn zero_le_one hmono, hf0, hf1,
      min_eq_left hab, max_eq_right hab]
  · have hanti : AntitoneOn f (Icc 0 1) := by
      intro x _ y _ hxy
      dsimp only [f]
      exact add_le_add le_rfl (mul_le_mul_of_nonpos_left hxy (sub_nonpos.mpr hba))
    rw [eVariationOn.comp_eq_of_antitoneOn γ f hanti,
      hf.continuousOn.image_Icc_of_antitoneOn zero_le_one hanti, hf0, hf1,
      min_eq_right hba, max_eq_left hba]
theorem ldl
    (G : RiemannianMetric 2 d6) {f g : ℝ → d6}
    (hf : Qi f (Icc 0 1)) (hg : Qi g (Icc 0 1))
    (hjoin : f 1 = g 0) :
    ∃ q : ℝ → d6, Qi q (Icc 0 1) ∧ q 0 = f 0 ∧ q 1 = g 1 ∧
      (∀ t ∈ Icc 0 1, q t ∈ f '' Icc 0 1 ∪ g '' Icc 0 1) ∧
      a7Q G q 0 1 =
        a7Q G f 0 1 + a7Q G g 0 1 := by
  let : Qx d6 := d7d G
  let : Qy d6 :=
    (d7d G).toEMetricSpace.toPseudoEMetricSpace
  exact uzZ hf hg hjoin
theorem oF5
    (G : RiemannianMetric 2 d6) {γ : ℝ → d6}
    {a b : ℝ} (hγ : Qs 𝓘(ℝ, ℝ) (𝓡 2) 1 γ (Icc a b)) :
    a7Q G γ a b ≤ G.pathELength γ a b := by
  let : Qx d6 := d7d G
  let : Qy d6 :=
    (d7d G).toEMetricSpace.toPseudoEMetricSpace
  exact G.kTH hγ (fun _ _ _ _ => le_rfl)
theorem gvD
    (G : RiemannianMetric 2 d6) {γ : ℝ → d6}
    {C : ℝ} (hC : 0 ≤ C)
    (hγ : ∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1,
      G.edist (γ s) (γ t) ≤ ENNReal.ofReal (C * |s - t|)) :
    a7Q G γ 0 1 ≤ ENNReal.ofReal C := by
  let : Qx d6 := d7d G
  let : Qy d6 :=
    (d7d G).toEMetricSpace.toPseudoEMetricSpace
  have hlip : LipschitzOnWith ⟨C, hC⟩ γ (Icc 0 1) := by
    intro s hs t ht
    change G.edist (γ s) (γ t) ≤ ENNReal.ofNNReal (NNReal.mk C hC) * edist s t
    have h := hγ s hs t ht
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_eq_coe_nnreal hC] at h
    simpa only [edist_dist, Real.dist_eq] using h
  rw [ENNReal.ofReal_eq_coe_nnreal hC]
  exact Poincare.b9C.jxC hlip
theorem uDH
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qr K) {p q : d6} {σ : ℝ → d6}
    (hc : Qi σ (Icc 0 1)) (h0 : σ 0 = p) (h1 : σ 1 = q)
    (abP : MapsTo σ (Icc 0 1) K) {B : ℝ}
    (hB : a7Q G σ 0 1 ≤ ENNReal.ofReal B) :
    ∃ (γ : ℝ → d6) (L : ℝ), 0 ≤ L ∧ L ≤ max B 0 ∧
      Qi γ (Icc 0 L) ∧ γ 0 = p ∧ γ L = q ∧ MapsTo γ (Icc 0 L) K ∧
      InjOn γ (Icc 0 L) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        G.edist (γ s) (γ t) ≤ ENNReal.ofReal |s - t|) ∧
      (∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
        a7Q G γ a b = ENNReal.ofReal (b - a)) ∧
      (∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b →
        ∀ τ : ℝ → d6, Qi τ (Icc 0 1) →
          τ 0 = γ a → τ 1 = γ b → MapsTo τ (Icc 0 1) K →
          ENNReal.ofReal (b - a) ≤ a7Q G τ 0 1) := by
  let : Qx d6 := d7d G
  let : Qy d6 :=
    (d7d G).toEMetricSpace.toPseudoEMetricSpace
  have hv : BoundedVariationOn σ (Icc 0 1) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB
  obtain ⟨γ, L, hL, hγ0, hγL, gvW, jxD, eNZ, cQW, bgH⟩ :=
    uE7 hK hc h0 h1 abP hv
  have hLB : L ≤ max B 0 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((bgH σ hc h0 h1 abP).trans hB)
    simpa only [ENNReal.toReal_ofReal hL, ENNReal.toReal_ofReal'] using h
  refine ⟨γ, L, hL, hLB, eNZ.continuousOn, hγ0, hγL, gvW, cQW, ?_, ?_, ?_⟩
  · intro s hs t ht
    have h := eNZ hs ht
    change G.edist (γ s) (γ t) ≤ (↑(1 : ℝ≥0) : ℝ≥0∞) * edist s t at h
    simpa only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq] using h
  · intro a ha b hb
    have h := jxD ha hb
    have hi : Icc 0 L ∩ Icc a b = Icc a b :=
      inter_eq_right.mpr (Icc_subset_Icc ha.1 hb.2)
    change eVariationOn γ (Icc a b) = ENNReal.ofReal (b - a)
    simpa only [hi, NNReal.coe_one, one_mul] using h
  · intro a ha b hb hab τ hτc hτa hτb dQr
    apply uJF hL
      eNZ.continuousOn jxD gvW _ ha hb hab hτc hτa hτb dQr
    simpa only [hγ0, hγL] using bgH
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT
theorem uEx
    {gamma : ℝ → d6} {s : ℝ}
    (hg : Qq ℝ ∞ gamma s) (l7 : deriv gamma s ≠ 0) :
    ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ InjOn gamma U := by
  have jU : ∃ i : Fin 2, deriv gamma s i ≠ 0 := by
    by_contra hn
    push Not at hn
    apply l7
    ext i
    exact hn i
  obtain ⟨i, hi⟩ := jU
  let f : ℝ → ℝ := fun t => gamma t i
  have r8 : ContDiff ℝ ∞ (fun z : d6 => z i) := by fun_prop
  have hf : Qq ℝ ∞ f s := r8.contDiffAt.comp s hg
  have hdf : Qk f (deriv gamma s i) s :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (gamma s) i).comp_hasDerivAt s
      (hg.differentiableAt (by simp)).hasDerivAt
  have hstrict := hf.hasStrictDerivAt' hdf (by simp)
  have hinv := hstrict.eventually_left_inverse hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hinv
  refine ⟨ball s r, isOpen_ball, mem_ball_self hr, ?_⟩
  intro x hx y hy heq
  calc
    x = hstrict.localInverse f _ s hi (f x) := (hball hx).symm
    _ = hstrict.localInverse f _ s hi (f y) := by
      rw [show f x = f y from congrArg (fun z => z i) heq]
    _ = y := hball hy
theorem uEy
    {gamma : ℝ → d6} {a b : ℝ}
    (hlocal : ∀ s ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ InjOn gamma U) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      s < t → gamma s = gamma t → epsilon ≤ t - s := by
  choose U hU hsU hi using hlocal
  have hcover : Icc a b ⊆ ⋃ s : Icc a b, U s.val s.property := by
    intro s hs
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hsU s hs⟩
  obtain ⟨epsilon, hepsilon, cQ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun s : Icc a b => hU s.val s.property) hcover
  refine ⟨epsilon, hepsilon, ?_⟩
  intro s hs t _ hst heq
  obtain ⟨p, hp⟩ := cQ s hs
  by_contra hn
  have bxE : t ∈ ball s epsilon := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]
    exact lt_of_not_ge hn
  exact hst.ne ((hi p.val p.property) (hp (mem_ball_self hepsilon)) (hp bxE) heq)
theorem oEj
    {gamma : ℝ → d6} (hg : Ql gamma) {a b : ℝ}
    (hlocal : ∀ s ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ InjOn gamma U)
    (hnot : ¬ InjOn gamma (Icc a b)) :
    ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ gamma s = gamma t ∧ InjOn gamma (Ico a t) := by
  obtain ⟨epsilon, hepsilon, hsep⟩ := uEy hlocal
  let C : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc a b) ∩
    {p | epsilon ≤ p.2 - p.1 ∧ gamma p.1 = gamma p.2}
  have hC : Qr C := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const (continuous_snd.sub continuous_fst)).inter
      (isClosed_eq (hg.comp continuous_fst) (hg.comp continuous_snd)))
  have hpair : ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s < t ∧ gamma s = gamma t := by
    simp only [InjOn] at hnot
    push Not at hnot
    obtain ⟨s, hs, t, ht, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨s, hs, t, ht, hlt, heq⟩
    · exact ⟨t, ht, s, hs, hlt, heq.symm⟩
  obtain ⟨s, hs, t, ht, hst, heq⟩ := hpair
  have aYC : C.Nonempty := ⟨(s, t), ⟨⟨hs, ht⟩, hsep s hs t ht hst heq, heq⟩⟩
  obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn aYC continuous_snd.continuousOn
  have dao : p.1 < p.2 := by linarith [hp.2.1]
  refine ⟨p.1, p.2, hp.1.1.1, dao, hp.1.2.2, hp.2.2, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this (x := y) (y := x) hy hx hxy.symm (Ne.symm hne)
      (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hxI : x ∈ Icc a b := ⟨hx.1, hx.2.le.trans hp.1.2.2⟩
  have hyI : y ∈ Icc a b := ⟨hy.1, hy.2.le.trans hp.1.2.2⟩
  have lcV : (x, y) ∈ C := ⟨⟨hxI, hyI⟩, hsep x hxI y hyI hlt hxy, hxy⟩
  have uj := hmin lcV
  change p.2 ≤ y at uj
  exact not_le_of_gt hy.2 uj
theorem uEz
    {gamma : ℝ → d6} (hg : Ql gamma) {a b : ℝ}
    (hlocal : ∀ s ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ InjOn gamma U)
    (hnot : ¬ InjOn gamma (Icc a b)) :
    ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ gamma s = gamma t ∧ InjOn gamma (Ico s t) := by
  obtain ⟨s, t, has, hst, htb, heq, hinj⟩ :=
    oEj hg hlocal hnot
  exact ⟨s, t, has, hst, htb, heq, hinj.mono (Ico_subset_Ico_left has)⟩
theorem uEA
    {gamma : ℝ → d6} (hg : Qc ℝ ∞ gamma) {a b : ℝ}
    (l7 : ∀ s ∈ Icc a b, deriv gamma s ≠ 0)
    (hnot : ¬ InjOn gamma (Icc a b)) :
    ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ gamma s = gamma t ∧ InjOn gamma (Ico s t) :=
  uEz hg.continuous
    (fun s hs => uEx hg.contDiffAt (l7 s hs)) hnot
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT
theorem uHA
    (N : ajz) {radius a b : ℝ} (aao : radius ≠ 0) (hab : a < b) :
    0 < aki N.metric radius a b := by
  let f := aot N.metric radius
  let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, f x
  have hf : Ql f := (bWE N aao).continuous
  have bxg (t : ℝ) : Qk F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have dAP : StrictMono F := strictMono_of_deriv_pos fun t => by
    rw [(bxg t).deriv]
    exact b5B N aao t
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b)
  change F a + aki N.metric radius a b = F b at hadd
  linarith [dAP hab]
theorem jxg
    (N : ajz) {radius a b c d : ℝ} (aao : radius ≠ 0) :
    aki N.metric radius a b =
      aki N.metric radius a c +
        aki N.metric radius c d +
        aki N.metric radius d b := by
  have hf : Ql (aot N.metric radius) :=
    (bWE N aao).continuous
  have er2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable a c) (hf.intervalIntegrable c d)
  have hadb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable a d) (hf.intervalIntegrable d b)
  unfold aki
  linarith
theorem fLD
    (N : ajz) {radius a b c d : ℝ} (aao : radius ≠ 0)
    (hac : a ≤ c) (_hcd : c ≤ d) (hdb : d ≤ b) :
    aki N.metric radius c d ≤
        aki N.metric radius a b -
          aki N.metric radius a c ∧
      aki N.metric radius c d ≤
        aki N.metric radius a b -
          aki N.metric radius d b := by
  have hsplit :=
    jxg N (radius := radius)
      (a := a) (b := b) (c := c) (d := d) aao
  have hleft := c0d N radius a c hac
  have hright := c0d N radius d b hdb
  constructor <;> linarith
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
theorem uA9 :
    Ql (fun v : ℝ × (Qf (𝓡 n) M × Qf (𝓡 n) M) =>
      (⟨(v.1, v.2.1.proj, v.2.2.proj), (0, v.2.1.2, v.2.2.2)⟩ :
        Qf (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (ℝ × (M × M)))) := by
  have ht : Ql
      (fun v : ℝ × (Qf (𝓡 n) M × Qf (𝓡 n) M) =>
        (⟨v.1, 0⟩ : Qf 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_fst.prodMk continuous_const)
  have hp : Ql
      (fun v : ℝ × (Qf (𝓡 n) M × Qf (𝓡 n) M) =>
        (⟨(v.2.1.proj, v.2.2.proj), (v.2.1.2, v.2.2.2)⟩ :
          Qf ((𝓡 n).prod (𝓡 n)) (M × M))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓡 n) (I' := 𝓡 n)
      (M := M) (M' := M) (n := 0)).continuous.comp continuous_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ))
    (I' := (𝓡 n).prod (𝓡 n)) (M := ℝ) (M' := M × M) (n := 0)).continuous.comp
      (ht.prodMk hp)
theorem uBa [T2Space M]
    (g : RiemannianMetric n M) (hcompact : Qr (univ : Set M))
    (H : ℝ × (M × M) → M) {L : Set (M × M)} (hL : Qr L)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      Qu (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) 1 H x)
    (S : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      ∀ v : Qj (𝓡 n) x.2.1,
        g.cV x.2.1 v ≤ S →
      ∀ w : Qj (𝓡 n) x.2.2,
        g.cV x.2.2 w ≤ S →
        g.cV (H x)
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H x (0, v, w)) ≤
            B := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qj (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qw (Qa ℝ (Fin n))
      (Qj (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let D := mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
  let Q : Set (Qf (𝓡 n) M) :=
    {v | v.proj ∈ (univ : Set M) ∧ ‖v.2‖ ≤ S}
  have hQ : Qr Q := Proofs.lT.kJ4 hcompact S
  let K : Set (ℝ × (Qf (𝓡 n) M × Qf (𝓡 n) M)) :=
    (Icc (0 : ℝ) 1 ×ˢ (Q ×ˢ Q)) ∩ {v | (v.2.1.proj, v.2.2.proj) ∈ L}
  have r8 : Ql
      (fun v : ℝ × (Qf (𝓡 n) M × Qf (𝓡 n) M) =>
        (v.2.1.proj, v.2.2.proj)) :=
    ((FiberBundle.continuous_proj (Qa ℝ (Fin n)) (Qj (𝓡 n))).comp
      continuous_snd.fst).prodMk
        ((FiberBundle.continuous_proj (Qa ℝ (Fin n)) (Qj (𝓡 n))).comp
          continuous_snd.snd)
  have hK : Qr K := (isCompact_Icc.prod (hQ.prod hQ)).inter_right
    (hL.isClosed.preimage r8)
  have hc : Qi
      (fun v : ℝ × (Qf (𝓡 n) M × Qf (𝓡 n) M) =>
        ‖D (v.1, v.2.1.proj, v.2.2.proj) (0, v.2.1.2, v.2.2.2)‖) K := by
    intro v hv
    have hbase : (v.1, v.2.1.proj, v.2.2.proj) ∈ Icc (0 : ℝ) 1 ×ˢ L :=
      ⟨hv.1.1, hv.2⟩
    exact (Proofs.lT.eH1.continuousAt.comp
      ((Proofs.lT.c7z
        (hH _ hbase)).comp
          uA9.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx v hv w hw
  have hmem : (x.1, (⟨x.2.1, v⟩ : Qf (𝓡 n) M),
      (⟨x.2.2, w⟩ : Qf (𝓡 n) M)) ∈ K :=
    ⟨⟨hx.1, ⟨mem_univ _, hv⟩, ⟨mem_univ _, hw⟩⟩, hx.2⟩
  exact (le_abs_self _).trans ((hB _ hmem).trans (le_max_left _ _))
theorem juo [T2Space M]
    (g : RiemannianMetric n M) (hcompact : Qr (univ : Set M))
    {r : ℝ} (hr : 0 < r) (H : ℝ × (M × M) → M)
    (hH : Qs
      (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ
        {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r}))
    (S : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q : M,
      g.edist p q ≤ ENNReal.ofReal (r / 2) →
      ∀ v : Qj (𝓡 n) p, g.cV p v ≤ S →
      ∀ w : Qj (𝓡 n) q, g.cV q w ≤ S →
        g.cV (H (t, p, q))
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) H
            (t, p, q) (0, v, w)) ≤ B := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qj (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qw (Qa ℝ (Fin n))
      (Qj (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let L : Set (M × M) := {pq | g.edist pq.1 pq.2 ≤ ENNReal.ofReal (r / 2)}
  have hdist : Ql (fun pq : M × M => g.edist pq.1 pq.2) :=
    continuous_edist
  have hL : Qr L := (isClosed_le hdist continuous_const).isCompact
  have hU : IsOpen {pq : M × M | g.edist pq.1 pq.2 < ENNReal.ofReal r} :=
    isOpen_lt hdist continuous_const
  have uBb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      Qu (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) 1 H x := by
    intro x hx
    have ht : x.1 ∈ Ioo (-1 : ℝ) 2 := by
      constructor <;> linarith [hx.1.1, hx.1.2]
    have hpq : g.edist x.2.1 x.2.2 < ENNReal.ofReal r :=
      hx.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith))
    exact (hH.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨ht, hpq⟩)).of_le
      (m := 1) (by norm_num)
  obtain ⟨B, hB, hbound⟩ :=
    uBa g hcompact H hL uBb S
  refine ⟨B, hB, ?_⟩
  intro t ht p q hpq v hv w hw
  exact hbound (t, p, q) ⟨ht, hpq⟩ v hv w hw
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT
open Poincare.Geometry.avP.aIX Proofs.M09
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
  {h : RiemannianMetric m (Qa ℝ (Fin m))}
theorem uxD
    (D : aO g) (Dh : aO h)
    {j : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {c W : ℝ → Qa ℝ (Fin m)} {x : ℝ}
    (hj : Qq ℝ ∞ j (c x)) (hc : Qm ℝ c x)
    (hW : Qm ℝ W x) :
    deriv (fun y => fderiv ℝ j (c y) (W y)) x +
        D.ajw (j (c x)) (deriv (j ∘ c) x)
          (fderiv ℝ j (c x) (W x)) =
      ayE D Dh j (c x) (deriv c x) (W x) +
        fderiv ℝ j (c x)
          (deriv W x + Dh.ajw (c x) (deriv c x) (W x)) := by
  have hdj : Qm ℝ (fderiv ℝ j) (c x) :=
    (hj.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hw := ((hdj.hasFDerivAt.comp_hasDerivAt x hc.hasDerivAt).clm_apply
    hW.hasDerivAt).deriv
  simp only [Function.comp_apply] at hw
  have hv := ((hj.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    hc.hasDerivAt).deriv
  rw [hw, hv]
  simp only [ayE, a5a, map_add]
  abel
theorem uxE
    (D : aO g) (Dh : aO h)
    {j : Qa ℝ (Fin m) → Qa ℝ (Fin n)}
    {c W : ℝ → Qa ℝ (Fin m)} {x : ℝ}
    (hj : Qq ℝ ∞ j (c x)) (hc : Qm ℝ c x)
    (hW : Qm ℝ W x)
    (d7 : ∀ᶠ y in 𝓝 (c x), ∀ a b, h.inner y a b =
      g.inner (j y) (fderiv ℝ j y a) (fderiv ℝ j y b)) :
    h.cV (c x)
        (deriv W x + Dh.ajw (c x) (deriv c x) (W x)) ≤
      g.cV (j (c x))
        (deriv (fun y => fderiv ℝ j (c y) (W y)) x +
          D.ajw (j (c x)) (deriv (j ∘ c) x)
            (fderiv ℝ j (c x) (W x))) := by
  let A := deriv W x + Dh.ajw (c x) (deriv c x) (W x)
  let B := ayE D Dh j (c x) (deriv c x) (W x)
  let V := fderiv ℝ j (c x) A
  have horth : g.inner (j (c x)) B V = 0 :=
    c7o D Dh hj d7 (deriv c x) (W x) A
  have cyR : g.inner (j (c x)) V B = 0 := (g.symm _ V B).trans horth
  have hnonneg : 0 ≤ g.inner (j (c x)) B B := by
    by_cases hB : B = 0
    · simp only [hB, map_zero, le_refl]
    · exact (g.pos _ B hB).le
  rw [uxD D Dh hj hc hW]
  change h.cV (c x) A ≤ g.cV (j (c x)) (B + V)
  unfold RiemannianMetric.cV
  apply Real.sqrt_le_sqrt
  simp only [map_add, add_apply, horth, cyR, zero_add, add_zero]
  rw [d7.self_of_nhds]
  exact le_add_of_nonneg_left hnonneg
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem oBQ {g : RiemannianMetric n M}
    (D : aO g) (p : M) {c : ℝ → M} {x : ℝ}
    (hc : Qe 𝓘(ℝ, ℝ) (𝓡 n) c x)
    (hsource : c x ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    {Y : (s : ℝ) → Qj (𝓡 n) (c s)}
    {v : ℝ → Qa ℝ (Fin n)} (hv : Qq ℝ 1 v x)
    (aaL : ∀ᶠ s in 𝓝 x, Y s = aaf p (v s) (c s)) :
    adf D c Y x =
      aaf p
        (deriv v x + ajp
          (g.c7 (chartAt (Qa ℝ (Fin n)) p).symm)
          ((chartAt (Qa ℝ (Fin n)) p) (c x))
          (deriv ((chartAt (Qa ℝ (Fin n)) p) ∘ c) x) (v x)) (c x) := by
  obtain ⟨V, hV, hvV⟩ := hv.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.mp hV
  have abx : aaf p
      (deriv ((chartAt (Qa ℝ (Fin n)) p) ∘ c) x) (c x) =
      jV c x := by
    have hd := bWa p c x hsource hc
    exact bOK p c x _ hsource hc
      hd.differentiableAt.hasDerivAt
  have hconn := u9.gq2 D p
    ((chartAt (Qa ℝ (Fin n)) p) (c x))
    ((chartAt (Qa ℝ (Fin n)) p).map_source hsource)
    (deriv ((chartAt (Qa ℝ (Fin n)) p) ∘ c) x) (v x)
  rw [(chartAt (EuclideanSpace ℝ (Fin n)) p).left_inv hsource, abx] at hconn
  rw [oY.bsN D aaL,
    u9.grL D p hc hsource hU hxU v (hvV.mono hUV),
    ← hconn]
  simp only [aaf, VectorField.mpullback, map_add]
theorem uxF
    (D : aO g) {c W : ℝ → Qa ℝ (Fin n)} {x : ℝ}
    (hc : Qm ℝ c x) (hW : Qq ℝ 1 W x) :
    adf D c W x =
      deriv W x + D.ajw (c x) (deriv c x) (W x) := by
  have aaL (v : Qa ℝ (Fin n)) :
      aaf 0 v = (fun _ : Qa ℝ (Fin n) => v) := by
    simp only [aaf, chartAt_self_eq]
    change VectorField.mpullback (𝓡 n) (𝓡 n) id (fun _ => v) = (fun _ => v)
    exact VectorField.mpullback_id
  have heq := oBQ D 0 hc.mdifferentiableAt (by simp) hW
    (Filter.Eventually.of_forall fun s => by rw [aaL])
  have hcoeff : g.c7 id = g.jd := by
    ext q a b
    simp only [RiemannianMetric.c7, mfderiv_id,
      RiemannianMetric.jd]
    rfl
  simpa only [aaL, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    OpenPartialHomeomorph.refl_symm, Function.id_comp, id_eq, hcoeff,
    D.glv] using heq
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem t58
    (g : RiemannianMetric n M) (p : M) {f : aW → M} {domain : Set aW}
    (hdomain : MeasurableSet domain) (hf : Qi f domain)
    (hmap : MapsTo f domain (chartAt (Qa ℝ (Fin n)) p).source)
    (hdf : ∀ᵐ z ∂volume.restrict domain, Qe (𝓡 2) (𝓡 n) f z) :
    AEStronglyMeasurable (abV g f) (volume.restrict domain) := by
  classical
  let oF := chartAt (Qa ℝ (Fin n)) p
  let U : Set (Qa ℝ (Fin n) × (aW →L[ℝ] Qa ℝ (Fin n))) :=
    Prod.fst ⁻¹' oF.target
  let J := U.piecewise (jtJ g p) (fun _ => 0)
  have hJ : Measurable J := (t54 g p).measurable_piecewise
    continuous_const.continuousOn (oF.open_target.preimage continuous_fst).measurableSet
  have jU : AEMeasurable (oF ∘ f) (volume.restrict domain) :=
    (oF.continuousOn.comp hf hmap).aemeasurable hdomain
  have z4 : AEMeasurable (fun z => (oF (f z), fderiv ℝ (oF ∘ f) z))
      (volume.restrict domain) := jU.prodMk (measurable_fderiv ℝ (oF ∘ f)).aemeasurable
  have hmeas := (hJ.comp_aemeasurable z4).aestronglyMeasurable
  apply hmeas.congr
  filter_upwards [hdf, ae_restrict_mem hdomain] with z hz hzd
  have htarget : (oF (f z), fderiv ℝ (oF ∘ f) z) ∈ U := oF.map_source (hmap hzd)
  dsimp only [J, Function.comp_apply]
  rw [Set.piecewise_eq_of_mem U _ _ htarget]
  exact (t55 g p hz (hmap hzd)).symm
theorem tV5
    (g : RiemannianMetric n M) {f : aW → M} {domain : Set aW}
    (hcompact : Qr domain) (hf : Qi f domain)
    (hdf : ∀ᵐ z ∂volume, z ∈ domain → Qe (𝓡 2) (𝓡 n) f z) :
    AEStronglyMeasurable (abV g f) (volume.restrict domain) := by
  classical
  obtain ⟨centers, hcover⟩ := (hcompact.image_of_continuousOn hf).elim_finite_subcover
    (fun p : M => (chartAt (Qa ℝ (Fin n)) p).source)
    (fun p => (chartAt (Qa ℝ (Fin n)) p).open_source)
    (fun y _ => mem_iUnion.mpr ⟨y, mem_chart_source _ y⟩)
  let pieces : centers → Set aW := fun p => domain ∩
    f ⁻¹' (chartAt (Qa ℝ (Fin n)) p.1).source
  have aiE (p : centers) : MeasurableSet (pieces p) := by
    obtain ⟨U, hU, hEq⟩ := continuousOn_iff'.mp hf _
      (chartAt (Qa ℝ (Fin n)) p.1).open_source
    change MeasurableSet (domain ∩ f ⁻¹' _)
    rw [inter_comm, hEq]
    exact hU.measurableSet.inter hcompact.measurableSet
  have hlocal (p : centers) :
      AEStronglyMeasurable (abV g f) (volume.restrict (pieces p)) := by
    apply t58 g p.1 (aiE p)
      (hf.mono inter_subset_left) (fun _ hz => hz.2)
    filter_upwards [ae_restrict_of_ae hdf, ae_restrict_mem (aiE p)] with z hz hzp
    exact hz hzp.1
  have hEq : domain = ⋃ p : centers, pieces p := by
    ext z
    constructor
    · intro hz
      have h := hcover (mem_image_of_mem f hz)
      simp only [mem_iUnion] at h
      obtain ⟨p, hp, hzp⟩ := h
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hz, hzp⟩
    · intro hz
      obtain ⟨p, hp⟩ := mem_iUnion.mp hz
      exact hp.1
  rw [hEq]
  exact AEStronglyMeasurable.iUnion hlocal
end PoincareMT
end
section
noncomputable section
open MeasureTheory FourierTransform Filter LineDeriv
open scoped Topology SchwartzMap ContDiff ComplexConjugate LineDeriv
namespace Complex
theorem t7h (μ : 𝓢(ℂ, ℂ))
    (hμ : Qn (μ : ℂ → ℂ)) {k : ℝ} (hk : k < 1)
    (hbound : ∀ z, ‖μ z‖ ≤ k) :
    ∃ q : ℂ → ℂ, Qc ℝ ∞ q ∧ Tendsto q (cocompact ℂ) (𝓝 0) ∧
      ∀ z, (fderiv ℝ q z 1 + I * fderiv ℝ q z I) / 2 -
        μ z * ((fderiv ℝ q z 1 - I * fderiv ℝ q z I) / 2) =
          (fderiv ℝ (μ : ℂ → ℂ) z 1 - I * fderiv ℝ (μ : ℂ → ℂ) z I) / 2 := by
  let a : 𝓢(ℂ, ℂ) := (2⁻¹ : ℂ) • (∂_{(1 : ℂ)} μ - I • ∂_{I} μ)
  have hμ1 : Qn ((∂_{(1 : ℂ)} μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) :=
    hμ.fderiv_apply (𝕜 := ℝ) 1
  have hμI : Qn ((∂_{I} μ : 𝓢(ℂ, ℂ)) : ℂ → ℂ) :=
    hμ.fderiv_apply (𝕜 := ℝ) I
  have ha : Qn (a : ℂ → ℂ) :=
    (hμ1.sub hμI.mul_left).mul_left
  obtain ⟨h, _, heq⟩ := t7f μ hμ hk hbound a ha
  refine ⟨bLw h, ong h,
    onh h, fun z => ?_⟩
  rw [k3b, orz]
  change h z - μ z * c9R h z = _
  rw [heq z]
  simp only [a, smul_apply, sub_apply, smul_eq_mul,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  ring
private theorem t7i (q : ℂ → ℂ) (hq : Qc ℝ ∞ q) (z v : ℂ) :
    fderiv ℝ (fun y => exp (q y)) z v = exp (q z) * fderiv ℝ q z v := by
  rw [((hq.differentiable (by norm_num)).differentiableAt.hasFDerivAt.cexp).fderiv]
  rfl
theorem t6Y (μ : 𝓢(ℂ, ℂ))
    (hμ : Qn (μ : ℂ → ℂ)) {k : ℝ} (hk : k < 1)
    (hbound : ∀ z, ‖μ z‖ ≤ k) :
    ∃ w : ℂ → ℂ, Qc ℝ ∞ w ∧ Tendsto w (cocompact ℂ) (𝓝 1) ∧
      (∀ z, w z ≠ 0) ∧ ∀ z,
        fderiv ℝ w z 1 + I * fderiv ℝ w z I =
          fderiv ℝ (fun y => μ y * w y) z 1 -
            I * fderiv ℝ (fun y => μ y * w y) z I := by
  obtain ⟨q, hq, k32, hqeq⟩ := t7h μ hμ hk hbound
  refine ⟨fun z => exp (q z), hq.cexp, ?_, fun z => exp_ne_zero _, fun z => ?_⟩
  · simpa only [exp_zero, Function.comp_def] using! (continuous_exp.tendsto 0).comp k32
  · rw [fderiv_fun_mul μ.differentiableAt
      ((hq.cexp.differentiable (by norm_num)).differentiableAt)]
    simp only [add_apply, smul_apply, smul_eq_mul, t7i q hq]
    have heq := congrArg (fun u : ℂ => 2 * exp (q z) * u) (hqeq z)
    linear_combination heq
end Complex
end
end
section
open Set
open scoped Topology ContDiff Manifold
namespace PoincareMT
private noncomputable def t9R : Circle ≃ₜ q9 where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z,
    by rw [LinearIsometryEquiv.norm_map, z.norm_coe]⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z,
    mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map, z.property])⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply z)
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk
      (fun z => by
        change ‖Complex.orthonormalBasisOneI.repr (z : ℂ)‖ = 1
        rw [LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.property)
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk
      (fun z => mem_sphere_zero_iff_norm.mpr (by
        change ‖Complex.orthonormalBasisOneI.repr.symm (z : aW)‖ = 1
        rw [LinearIsometryEquiv.norm_map, z.property]))
noncomputable def cQg : Real.Angle ≃ₜ q9 :=
  AddCircle.homeomorphCircle'.trans t9R
theorem ep7 (x : ℝ) :
    cQg (x : Real.Angle) =
      ⟨Proofs.lT.lO x, Proofs.lT.amC x⟩ := by
  apply Subtype.ext
  change Complex.orthonormalBasisOneI.repr (Circle.exp x : ℂ) = Proofs.lT.lO x
  ext i
  fin_cases i <;> simp [Proofs.lT.lO, Circle.coe_exp, Complex.exp_mul_I,
    Complex.orthonormalBasisOneI_repr_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
private theorem t9S (phi : ℝ ≃o ℝ)
    (hp : ∀ x, phi (x + c9) = phi x + c9) (x : ℝ) :
    phi.symm (x + c9) = phi.symm x + c9 := by
  apply phi.injective
  rw [phi.apply_symm_apply, hp, phi.apply_symm_apply]
private noncomputable def osB (phi : ℝ ≃o ℝ)
    (hp : ∀ x, phi (x + c9) = phi x + c9) : Real.Angle ≃ₜ Real.Angle := by
  have p8 : Function.Periodic (fun x : ℝ => (phi x : Real.Angle)) (2 * Real.pi) := by
    intro x
    change ((phi (x + c9) : ℝ) : Real.Angle) = _
    rw [hp, Real.Angle.coe_add]
    simp [c9]
  have yQ : Function.Periodic (fun x : ℝ => (phi.symm x : Real.Angle))
      (2 * Real.pi) := by
    intro x
    change ((phi.symm (x + c9) : ℝ) : Real.Angle) = _
    rw [t9S phi hp, Real.Angle.coe_add]
    simp [c9]
  exact {
    toFun := p8.lift
    invFun := yQ.lift
    left_inv := fun x => QuotientAddGroup.induction_on x (fun y => by
      change ((phi.symm (phi y) : ℝ) : Real.Angle) = (y : Real.Angle)
      rw [phi.symm_apply_apply])
    right_inv := fun x => QuotientAddGroup.induction_on x (fun y => by
      change ((phi (phi.symm y) : ℝ) : Real.Angle) = (y : Real.Angle)
      rw [phi.apply_symm_apply])
    continuous_toFun := continuous_coinduced_dom.mpr
      ((AddCircle.continuous_mk' (2 * Real.pi)).comp phi.continuous)
    continuous_invFun := continuous_coinduced_dom.mpr
      ((AddCircle.continuous_mk' (2 * Real.pi)).comp phi.symm.continuous) }
noncomputable def h6y (phi : ℝ ≃o ℝ)
    (hp : ∀ x, phi (x + c9) = phi x + c9) : q9 ≃ₜ q9 :=
  cQg.symm.trans ((osB phi hp).trans cQg)
theorem t9T (phi : ℝ ≃o ℝ)
    (hp : ∀ x, phi (x + c9) = phi x + c9) (x : ℝ) :
    h6y phi hp
        ⟨Proofs.lT.lO x, Proofs.lT.amC x⟩ =
      ⟨Proofs.lT.lO (phi x), Proofs.lT.amC (phi x)⟩ := by
  rw [← ep7 x]
  change cQg ((osB phi hp)
    (cQg.symm (cQg (x : Real.Angle)))) = _
  rw [cQg.symm_apply_apply]
  exact ep7 (phi x)
theorem gtI : Function.Surjective (fun x : ℝ =>
    (⟨Proofs.lT.lO x, Proofs.lT.amC x⟩ : q9)) := by
  have h (y : Real.Angle) : ∃ x : ℝ, cQg y =
      ⟨Proofs.lT.lO x, Proofs.lT.amC x⟩ :=
    QuotientAddGroup.induction_on y (fun x => ⟨x, ep7 x⟩)
  intro z
  obtain ⟨x, hx⟩ := h (cQg.symm z)
  exact ⟨x, hx.symm.trans (cQg.apply_symm_apply z)⟩
theorem jub (x : ℝ) :
    Filter.map (fun y : ℝ =>
      (⟨Proofs.lT.lO y, Proofs.lT.amC y⟩ : q9)) (𝓝 x) =
      𝓝 (⟨Proofs.lT.lO x, Proofs.lT.amC x⟩ : q9) := by
  have heq : (fun y : ℝ =>
      (⟨Proofs.lT.lO y, Proofs.lT.amC y⟩ : q9)) =
      cQg ∘ (fun y : ℝ => (y : Real.Angle)) :=
    funext (fun y => (ep7 y).symm)
  rw [heq]
  rw [← ep7 x]
  exact (cQg.isOpenMap.comp QuotientAddGroup.isOpenMap_coe).map_nhds_eq
    ((cQg.continuous.comp
      (AddCircle.continuous_mk' (2 * Real.pi))).continuousAt)
theorem t9U
    {M : Type*} [Qb M] [Qd lQ M]
    [Qh (𝓡 3) ∞ M] (phi : ℝ ≃o ℝ)
    (hp : ∀ x, phi (x + c9) = phi x + c9)
    (gamma eta : yW (M := M))
    (he : ∀ x, qo eta x = qo gamma (phi x)) :
    ∀ z, eta z = gamma (h6y phi hp z) := by
  intro z
  obtain ⟨x, rfl⟩ := gtI z
  rw [t9T]
  exact (eta.boundary ⟨Proofs.lT.lO x, Proofs.lT.amC x⟩).symm.trans
    ((he x).trans (gamma.boundary
      ⟨Proofs.lT.lO (phi x), Proofs.lT.amC (phi x)⟩))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qh (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {G : bbY F}
  {Gamma : ContinuousMap abk (yW (M := M))}
  {zeta : ℝ}
theorem t93 (C : bmm G Gamma zeta)
    (circumference : ℝ) (h : 0 < circumference) (z : abk) :
    aDk (G.product circumference h).flow
      ((C.solutions circumference h).curve z) a =
      aDk (G.product circumference h).flow
        (fun x _ => aOo (G.product circumference h)
          (qo (C.approximation.family z)) x) a := by
  exact congrArg
    (fun gamma : ℝ → (G.product circumference h).charts.Point =>
      aDk (G.product circumference h).flow (fun x _ => gamma x) a)
    (funext ((C.solutions circumference h).cGZ z))
theorem osD (C : bmm G Gamma zeta)
    (circumference : ℝ) (h : 0 < circumference) (hlt : circumference < 1)
    (z : abk) {s r B : ℝ} (hs : s ∈ Set.Ioo a b)
    (hr : 0 < r) (hr1 : r < 1)
    (ko : s + (C.a93.aeY * C.a93.b9H ^ 2) *
      r ^ 2 < b)
    (uj : r ≤ aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) s)
    (zQ : h6z C circumference h z s ≤ B)
    (jg : r * B ≤
      (C.a93.aeY * C.a93.b9H ^ 2) ^ 2) :
    ∀ t ∈ Set.Ioo s
        (s + (C.a93.aeY * C.a93.b9H ^ 2) * r ^ 2),
      ∀ i x, aiN (G.product circumference h).flow
        ((C.solutions circumference h).curve z) i t x ≤
          C.a93.constant i / (t - s) ^ (i + 1) := by
  have hL : aik (G.product circumference h).flow
      ((C.solutions circumference h).curve z) a ≤ C.dyY :=
    (osG C circumference h z).trans_le
      ((C.kWo circumference h hlt z).trans C.joQ)
  have c9k : aDk (G.product circumference h).flow
      ((C.solutions circumference h).curve z) a ≤ C.dyY :=
    (t93 C circumference h z).trans_le
      ((C.odR circumference h z).trans C.kWn)
  exact C.a93.odK circumference h hlt _
    (b0q ((C.solutions circumference h).shrinking z)) hL c9k
    s r hs.1.le hr hr1 ko uj
    (osd _ _ ((C.solutions circumference h).shrinking z)
      hs hr.le (mul_nonneg C.a93.kWk.le (sq_nonneg _))
      zQ jg)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qh (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {G : bbY F}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem uag (C : bmm G Gamma zeta)
    {ell K : ℝ} (hell : 0 < ell) (hK : 0 ≤ K) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ circumference (h : 0 < circumference),
      circumference < delta → ∀ z : abk, ∀ J : Set ℝ,
      J ⊆ Icc a b →
      (∀ t ∈ J, ell ≤ aik (G.product circumference h).flow
        ((C.solutions circumference h).curve z) t) →
      (∀ t ∈ J, ∀ x, ah2 (G.product circumference h).flow
        ((C.solutions circumference h).curve z) t x ≤ K) →
      ∀ t ∈ J, ∀ x,
        |aoD (G.product circumference h)
          ((C.solutions circumference h).curve z) t x| < epsilon := by
  have hcont : ContinuousAt (fun r : ℝ => (r / ell) ^ 2 + 2 * K * r) 0 := by
    fun_prop
  have cQ : ∀ᶠ r in 𝓝 (0 : ℝ), (r / ell) ^ 2 + 2 * K * r < epsilon ^ 2 := by
    apply hcont.eventually_lt continuousAt_const
    simpa using sq_pos_of_pos hepsilon
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp cQ
  refine ⟨delta, hdelta, ?_⟩
  intro circumference h hlt z J hJ uj kq t ht x
  have hbound : (circumference / ell) ^ 2 + 2 * K * circumference < epsilon ^ 2 :=
    hball (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos h] using hlt)
  obtain ⟨L, hdegree⟩ := (C.solutions circumference h).degree_one z t (hJ ht)
  have aek := uaN (G.product circumference h)
    ((C.solutions circumference h).curve z) ((C.solutions circumference h).shrinking z)
    (hJ ht) hell (uj t ht) hK
    (fun y => ((C.solutions circumference h).ckY z t (hJ ht) y).le)
    (kq t ht) L hdegree x
  exact abs_lt_of_sq_lt_sq (aek.trans_lt hbound) hepsilon.le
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
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
omit [Qh (𝓡 n) ∞ M] in
theorem fJa {gamma : ℝ → M} {phi : ℝ → ℝ} {x d : ℝ}
    (kN : Qe 𝓘(ℝ, ℝ) (𝓡 n) gamma (phi x))
    (jw : Qk phi d x) :
    jV (n := n) (gamma ∘ phi) x =
      d • jV (n := n) gamma (phi x) := by
  have hchain := mfderiv_comp_apply (f := phi) (g := gamma) x
    kN jw.differentiableAt.mdifferentiableAt (1 : ℝ)
  have u7 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) phi x (1 : ℝ) = d := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using! jw.deriv
  change jV (n := n) (gamma ∘ phi) x = _ at hchain
  erw [u7] at hchain
  rw [hchain]
  let L : ℝ →L[ℝ] Qj (𝓡 n) (gamma (phi x)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma (phi x)
  change L d = d • L 1
  simpa only [smul_eq_mul, mul_one] using L.map_smul d (1 : ℝ)
theorem ubC {g : RiemannianMetric n M}
    (D : aO g) {gamma : ℝ → M}
    {Y : ∀ y, Qj (𝓡 n) (gamma y)} {phi : ℝ → ℝ} {x d : ℝ}
    (hY : Qe 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n))
      (fun y => (⟨gamma y, Y y⟩ : Qf (𝓡 n) M)) (phi x))
    (jw : Qk phi d x) :
    adf D (gamma ∘ phi) (fun y => Y (phi y)) x =
      d • adf D gamma Y (phi x) := by
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qj (𝓡 n) : M → Type _) (gamma (phi x))
  let v : ℝ → Qa ℝ (Fin n) := fun y => (e ⟨gamma y, Y y⟩).2
  rw [mdifferentiableAt_totalSpace] at hY
  have hv : Qm ℝ v (phi x) := hY.2.differentiableAt
  have hdv : deriv (v ∘ phi) x = d • deriv v (phi x) :=
    (hv.hasDerivAt.scomp x jw).deriv
  have aev := fJa hY.1 jw
  change e.symmL ℝ (gamma (phi x)) (deriv (v ∘ phi) x) +
    D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (Y (phi x)))
      (gamma (phi x)) (jV (n := n) (gamma ∘ phi) x) =
    d • (e.symmL ℝ (gamma (phi x)) (deriv v (phi x)) +
      D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (Y (phi x)))
        (gamma (phi x)) (jV (n := n) gamma (phi x)))
  rw [hdv, aev, map_smul, map_smul, smul_add]
end PoincareMT
end
section
open Set MeasureTheory Real
open scoped ContDiff Topology intervalIntegral
namespace PoincareMT
theorem tVA
    (X : aW → aW) (d : aW → ℝ)
    (hX : Qi X n7)
    (hXi : ∀ z ∈ Metric.ball (0 : aW) 1, Qq ℝ 1 X z)
    (hd : Qi d n7)
    (hdiv : ∀ z ∈ Metric.ball (0 : aW) 1,
      (∑ i : Fin 2, inner ℝ ((fderiv ℝ X z) (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) = d z) :
    (∫ z in n7, d z) =
      ∫ θ in (-π)..π, inner ℝ (X (Proofs.lT.lO θ))
        (Proofs.lT.lO θ) := by
  let polar : ℝ × ℝ → aW := fun p => p.1 • Proofs.lT.lO p.2
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-π) π
  let O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π
  let P : ℝ × ℝ → ℝ := Function.uncurry (c9t X)
  let Q : ℝ × ℝ → ℝ := Function.uncurry (cHk X)
  have hπ : -π ≤ π := by linarith [pi_pos]
  have aA8 : Qc ℝ 1 polar :=
    contDiff_fst.smul ((Proofs.lT.aDi.of_le (by simp)).comp contDiff_snd)
  have hτ : Qc ℝ 1 Proofs.lT.aoc := by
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
  have hPC : Qi P K :=
    continuousOn_fst.mul ((hX.comp aA8.continuous.continuousOn hmem).inner
      (Proofs.lT.aDi.continuous.comp continuous_snd).continuousOn)
  have hQC : Qi Q K :=
    (hX.comp aA8.continuous.continuousOn hmem).inner
      (hτ.continuous.comp continuous_snd).continuousOn
  have hP (p : ℝ × ℝ) (hp : p ∈ O) : Qq ℝ 1 P p :=
    contDiffAt_fst.mul (((hXi _ (eLY p hp)).comp p aA8.contDiffAt).inner
      ℝ ((Proofs.lT.aDi.of_le (by simp)).comp contDiff_snd).contDiffAt)
  have hQ (p : ℝ × ℝ) (hp : p ∈ O) : Qq ℝ 1 Q p :=
    ((hXi _ (eLY p hp)).comp p aA8.contDiffAt).inner ℝ
      (hτ.comp contDiff_snd).contDiffAt
  have hD (p : ℝ × ℝ) (hp : p ∈ O) :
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
    rw [hPr, hQr, jrV X (hXi _ (eLY p hp)), jrW,
      hdiv _ (eLY p hp)]
  have hK : Qr K := isCompact_Icc.prod isCompact_Icc
  have hWI : IntegrableOn (fun p : ℝ × ℝ => p.1 * d (polar p)) K :=
    (continuousOn_fst.mul (hd.comp aA8.continuous.continuousOn hmem)).integrableOn_compact hK
  have hOK : O =ᵐ[volume] K :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have fdE : ∀ᵐ p ∂volume.restrict K, p ∈ O := by
    rw [← Measure.restrict_congr_set hOK]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have b90 : (fun p : ℝ × ℝ => fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1))
      =ᵐ[volume.restrict K] fun p => p.1 * d (polar p) := by
    filter_upwards [fdE] with p hp
    exact hD p hp
  have hDI : IntegrableOn
      (fun p : ℝ × ℝ => fderiv ℝ P p (1, 0) + fderiv ℝ Q p (0, 1)) K :=
    hWI.congr b90.symm
  have afm := integral2_divergence_prod_of_hasFDerivAt
    P Q (fderiv ℝ P) (fderiv ℝ Q) 0 (-π) 1 π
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
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
noncomputable def gsH (g : RiemannianMetric n M)
    (u : ℝ → aW → M) (t : ℝ) (z : aW) : aW :=
  !₂[d5V g u t 0 z, d5V g u t 1 z]
theorem olE (g : RiemannianMetric n M)
    (u : ℝ → aW → M) {t : ℝ} {z : aW}
    (hu : Qu ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (Function.uncurry u) (t, z))
    (i : Fin 2) : Qq ℝ 1 (d5V g u t i) z := by
  have hf : Qu (𝓡 2) (𝓡 n) ∞ (u t) z :=
    hu.comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have hV := olu u (hu.of_le (by decide))
  have he := (RiemannianMetric.ceO hf
    (EuclideanSpace.basisFun (Fin 2) ℝ i)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)
  have hg := ((g.contMDiff (u t z)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).comp z
    (hf.of_le (by simp))
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hV he
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simp only [Bundle.Trivial.fiberBundle_trivializationAt', EuclideanSpace.basisFun_apply,
    Bundle.Trivial.trivialization_apply] at hh
  convert! contMDiffAt_iff_contDiffAt.mp hh using 1
  funext w
  dsimp only [d5V]
  rw [EuclideanSpace.basisFun_apply]
theorem olh (g : RiemannianMetric n M)
    (u : ℝ → aW → M) {t : ℝ} {z : aW}
    (hu : Qu ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (Function.uncurry u) (t, z)) :
    Qq ℝ 1 (gsH g u t) z := by
  apply contDiffAt_euclidean.mpr
  intro i
  fin_cases i
  · exact olE g u hu 0
  · exact olE g u hu 1
end PoincareMT
end
section
noncomputable section
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ak2
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
def h4E (D : aO g) (x : Qa ℝ (Fin n)) : ℝ :=
  ‖g.jd x‖ *
    (2 * ‖fderiv ℝ (ajw D) x‖ + 2 * ‖ajw D x‖ ^ 2)
theorem tRD (D : aO g) :
    Ql (h4E D) := by
  have hG := (contDiff_iff_contDiffAt.mpr g.afL).continuous
  have hC := (bEz D).continuous
  have hDC := (bEz D).continuous_fderiv (by simp)
  exact hG.norm.mul ((hDC.norm.const_mul 2).add ((hC.norm.pow 2).const_mul 2))
private theorem olR (D : aO g)
    (x u v w : Qa ℝ (Fin n)) :
    fderiv ℝ (D.aeZ v w) x u =
      fderiv ℝ (ajw D) x u v w := by
  have hC := ((bEz D).differentiable (by simp) x).hasFDerivAt
  have hd := (hC.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
  have he := congrArg (fun L => L u) hd.fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at he
  exact he
theorem tRE (D : aO g)
    (x u v : Qa ℝ (Fin n)) :
    |D.jW x u v u v| ≤ h4E D x * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  let C := ajw D x
  let A := fderiv ℝ (ajw D) x
  let G := g.jd x
  have hA (a b d : Qa ℝ (Fin n)) :
      ‖A a b d‖ ≤ ‖A‖ * ‖a‖ * ‖b‖ * ‖d‖ :=
    ((A a b).le_opNorm d).trans (mul_le_mul_of_nonneg_right
      (A.le_opNorm₂ a b) (norm_nonneg d))
  have hC (a b d : Qa ℝ (Fin n)) :
      ‖C a (C b d)‖ ≤ ‖C‖ ^ 2 * ‖a‖ * ‖b‖ * ‖d‖ := by
    calc
      _ ≤ ‖C‖ * ‖a‖ * ‖C b d‖ := C.le_opNorm₂ a (C b d)
      _ ≤ ‖C‖ * ‖a‖ * (‖C‖ * ‖b‖ * ‖d‖) :=
        mul_le_mul_of_nonneg_left (C.le_opNorm₂ b d)
          (mul_nonneg (norm_nonneg C) (norm_nonneg a))
      _ = _ := by ring
  let R : Qa ℝ (Fin n) := D.curvature x u v v
  have hR : ‖R‖ ≤ (2 * ‖A‖ + 2 * ‖C‖ ^ 2) * ‖u‖ * ‖v‖ ^ 2 := by
    dsimp only [R]
    rw [D.bZJ, olR, olR]
    change ‖A u v v + C u (C v v) - (A v u v + C v (C u v))‖ ≤ _
    calc
      _ ≤ (‖A u v v‖ + ‖C u (C v v)‖) + (‖A v u v‖ + ‖C v (C u v)‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (‖A‖ * ‖u‖ * ‖v‖ * ‖v‖ + ‖C‖ ^ 2 * ‖u‖ * ‖v‖ * ‖v‖) +
          (‖A‖ * ‖v‖ * ‖u‖ * ‖v‖ + ‖C‖ ^ 2 * ‖v‖ * ‖u‖ * ‖v‖) :=
        add_le_add (add_le_add (hA u v v) (hC u v v))
          (add_le_add (hA v u v) (hC v u v))
      _ = _ := by ring
  change |G R u| ≤ _
  calc
    _ ≤ ‖G‖ * ‖R‖ * ‖u‖ := by simpa only [Real.norm_eq_abs] using G.le_opNorm₂ R u
    _ ≤ ‖G‖ * ((2 * ‖A‖ + 2 * ‖C‖ ^ 2) * ‖u‖ * ‖v‖ ^ 2) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (norm_nonneg G)) (norm_nonneg u)
    _ = _ := by dsimp only [h4E, A, C, G]; ring
end PoincareMT.ak2
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ak2
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {gE : RiemannianMetric n (Qa ℝ (Fin n))}
theorem k2l
    (D : aO g) (DE : aO gE) (p : M)
    {f : aW → M} {U : Set aW} (hU : IsOpen U)
    (hf : Qs (𝓡 2) (𝓡 n) ∞ f U) {x : aW} (hx : x ∈ U)
    (hsource : f x ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    (d7 : ∀ᶠ y in 𝓝 ((chartAt (Qa ℝ (Fin n)) p) (f x)),
      ∀ a b : Qa ℝ (Fin n),
        gE.inner y a b = g.inner ((chartAt (Qa ℝ (Fin n)) p).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm y a)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm y b))
    (u v : aW) :
    h4q D f x u v =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm
        ((chartAt (Qa ℝ (Fin n)) p) (f x))
        (a5a DE ((chartAt (Qa ℝ (Fin n)) p) ∘ f) x u v) := by
  let c := chartAt (Qa ℝ (Fin n)) p
  let G := c ∘ f
  let W := U ∩ f ⁻¹' c.source
  have hW : IsOpen W := hf.continuousOn.isOpen_inter_preimage hU c.open_source
  have hxW : x ∈ W := ⟨hx, hsource⟩
  have hG : Qo ℝ ∞ G W :=
    (contMDiffOn_chart.comp (hf.mono inter_subset_left) (fun _ hy => hy.2)).contDiffOn
  have hGx : Qq ℝ ∞ G x := (hG x hxW).contDiffAt (hW.mem_nhds hxW)
  have hfx : Qe (𝓡 2) (𝓡 n) f x :=
    ((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  let line : ℝ → aW := fun r => x + r • u
  let Ω := line ⁻¹' W
  let C : aW → Qa ℝ (Fin n) := fun y => fderiv ℝ G y v
  let k : ℝ → Qa ℝ (Fin n) := C ∘ line
  have w8 : Qc ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have cZF : line 0 = x := by simp [line]
  have hΩ : IsOpen Ω := hW.preimage w8.continuous
  have h0 : (0 : ℝ) ∈ Ω := by simpa only [Ω, mem_preimage, cZF] using hxW
  have hC : Qo ℝ ∞ C W :=
    (hG.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  have hk : Qo ℝ ∞ k Ω := hC.comp w8.contDiffOn (fun _ hr => hr)
  have olv : Qk line u 0 := by
    simpa +instances only [line, zero_add, one_smul] using!
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
  have hC0 : Qm ℝ C (line 0) := by
    rw [cZF]
    exact ((hC x hxW).contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)
  have czG : deriv k 0 = fderiv ℝ C x u := by
    simpa +instances only [k, cZF] using! (hC0.hasFDerivAt.comp_hasDerivAt 0 olv).deriv
  have hγ : Qe (𝓘(ℝ, ℝ)) (𝓡 n) (fun r => f (line r)) 0 := by
    have hf0 : Qe (𝓡 2) (𝓡 n) f (line 0) := cZF.symm ▸ hfx
    exact hf0.comp 0 olv.differentiableAt.mdifferentiableAt
  have aKL : (fun r => mfderiv (𝓡 2) (𝓡 n) f (line r) v) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => aaf p (k r) (f (line r))) := by
    filter_upwards [hΩ.mem_nhds h0] with r hr
    exact (h4k p
      (((hf (line r) hr.1).contMDiffAt (hU.mem_nhds hr.1)).mdifferentiableAt (by simp))
      hr.2 v).symm
  have bmh : f (line 0) ∈ c.source := by simpa only [cZF] using hsource
  have hpull := oY.epz D p hγ bmh hΩ h0 k hk
  have hk0 : k 0 = fderiv ℝ G x v := by simp only [k, C, Function.comp_apply, cZF]
  have aev : jV (fun r => f (line r)) 0 = mfderiv (𝓡 2) (𝓡 n) f x u :=
    k2a hfx u
  have a0y : h4q D f x u v = aaf p (deriv k 0) (f x) +
      D.connection (aaf p (fderiv ℝ G x v)) (f x)
        (mfderiv (𝓡 2) (𝓡 n) f x u) := by
    exact (oY.bsN D aKL).trans (by
      rw [cZF, hk0, aev] at hpull
      exact hpull)
  have a6y : (chartAt (Qa ℝ (Fin n)) p).symm
      ((chartAt (Qa ℝ (Fin n)) p) (f x)) = f x := c.left_inv hsource
  have hpush (a : Qa ℝ (Fin n)) : aaf p a (f x) =
      mfderiv (𝓡 n) (𝓡 n) c.symm (G x) a := by
    have ht := aUn p a (c (f x)) (c.map_source hsource)
    rw [a6y] at ht
    exact ht
  have hdf : mfderiv (𝓡 2) (𝓡 n) f x u =
      mfderiv (𝓡 n) (𝓡 n) c.symm (G x) (fderiv ℝ G x u) :=
    (h4k p hfx hsource u).symm.trans (hpush _)
  have hconn : D.connection (aaf p (fderiv ℝ G x v)) (f x)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (G x) (fderiv ℝ G x u)) =
      mfderiv (𝓡 n) (𝓡 n) c.symm (G x)
        (ajw DE (G x) (fderiv ℝ G x u) (fderiv ℝ G x v)) := by
    have ht := olk D DE p (c.map_source hsource) d7
        (fderiv ℝ G x u) (fderiv ℝ G x v)
    rw [a6y] at ht
    exact ht
  rw [a0y, czG, hpush, hdf, hconn]
  have he := congrArg (mfderiv (𝓡 n) (𝓡 n) c.symm (G x))
    (djL DE hGx u v)
  simpa +instances only [awK, map_add, C, c, G] using! he
end PoincareMT.ak2
end
section
open MeasureTheory Set Filter Metric
open scoped Topology SchwartzMap LineDeriv InnerProductSpace ContDiff
namespace PoincareMT.avb
open bOV bIl bFo
  fJC fJD
local notation "E" => EuclideanSpace ℝ (Fin 2)
private theorem t2N (χ : 𝓢(E, ℝ)) (hc : Qn χ)
    (x : E) (α ε : ℝ) (hε : 0 < ε) :
    ∃ η : 𝓢(E, ℝ), Qn η ∧ tsupport η ⊆ tsupport χ ∧
      (∀ z, η z ^ 2 = χ z ^ 2 * (‖z - x‖ ^ 2 + ε ^ 2) ^ (-α / 2)) ∧
      ∀ z (i : Fin 2),
        2 * η z * fderiv ℝ η z (EuclideanSpace.single i 1) =
          2 * χ z * (‖z - x‖ ^ 2 + ε ^ 2) ^ (-α / 2) *
            fderiv ℝ χ z (EuclideanSpace.single i 1) -
          α * χ z ^ 2 * (‖z - x‖ ^ 2 + ε ^ 2) ^ (-α / 2) /
            (‖z - x‖ ^ 2 + ε ^ 2) * (z i - x i) := by
  let q := fun z : E => ‖z - x‖ ^ 2 + ε ^ 2
  have hq (z : E) : 0 < q z := by dsimp only [q]; positivity
  have hqs : Qc ℝ ∞ q :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  let w := fun z : E => q z ^ (-α / 4)
  have hws : Qc ℝ ∞ w := hqs.rpow_const_of_ne (fun z => (hq z).ne')
  have hs : Qn (fun z => χ z * w z) := hc.mul_right
  let η : 𝓢(E, ℝ) := hs.toSchwartzMap ((χ.smooth ⊤).mul hws)
  have jh (z : E) : η z = χ z * w z := rfl
  have hw2 (z : E) : w z * w z = q z ^ (-α / 2) := by
    dsimp only [w]
    rw [← Real.rpow_add (hq z)]
    congr 1
    ring
  refine ⟨η, hs, ?_, ?_, ?_⟩
  · exact tsupport_mul_subset_left
  · intro z
    rw [jh, mul_pow, sq (w z), hw2]
  intro z i
  have hDq : HasFDerivAt q (2 • innerSL ℝ (z - x)) z := by
    have hD := ((hasStrictFDerivAt_norm_sq (z - x)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const x)).add_const (ε ^ 2)
    simpa +instances only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq, q] using! hD
  have hDw := hDq.rpow_const (p := -α / 4) (Or.inl (hq z).ne')
  have hDη := (χ.differentiable z).hasFDerivAt.mul hDw
  change HasFDerivAt (fun z => χ z * w z) _ z at hDη
  have bvi : fderiv ℝ η z (EuclideanSpace.single i 1) =
      w z * fderiv ℝ χ z (EuclideanSpace.single i 1) +
        χ z * ((-α / 4) * q z ^ (-α / 4 - 1) * (2 * (z i - x i))) := by
    change fderiv ℝ (fun z => χ z * w z) z (EuclideanSpace.single i 1) = _
    rw [hDη.fderiv]
    simp only [add_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      one_mul, conj_trivial, PiLp.sub_apply, w, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [jh, bvi, Real.rpow_sub_one (hq z).ne']
  change 2 * (χ z * w z) *
      (w z * fderiv ℝ χ z (EuclideanSpace.single i 1) +
        χ z * ((-α / 4) * (w z / q z) * (2 * (z i - x i)))) = _
  calc
    _ = 2 * χ z * (w z * w z) * fderiv ℝ χ z (EuclideanSpace.single i 1) -
        α * χ z ^ 2 * (w z * w z) / q z * (z i - x i) := by ring
    _ = _ := by rw [hw2]
private theorem opN {N : ℕ} (η : 𝓢(E, ℝ))
    (d : Fin N → Fin 2 → ahl 2) :
    Integrable (fun z => η z ^ 2 * ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) ∧
      (∫ z, η z ^ 2 * ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) =
        ∑ j : Fin N, ∑ i : Fin 2, ‖axn η (d j i)‖ ^ 2 := by
  have af9 (j : Fin N) (i : Fin 2) :
      Integrable (fun z => η z ^ 2 * (d j i z) ^ 2) := by
    apply (Lp.memLp (axn η (d j i))).integrable_sq.congr
    filter_upwards [bqu η (d j i)] with z hz
    rw [hz]
    ring
  constructor
  · simpa only [Finset.mul_sum] using integrable_finsetSum Finset.univ
      (fun j _ => integrable_finsetSum Finset.univ (fun i _ => af9 j i))
  · simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _ =>
      integrable_finsetSum Finset.univ (fun i _ => af9 j i))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun i _ => af9 j i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [fJE]
    apply integral_congr_ae
    filter_upwards [bqu η (d j i)] with z hz
    rw [hz]
    ring
private theorem t2O {N : ℕ} (u : Fin N → ahl 2)
    (d : Fin N → Fin 2 → ahl 2) (f : Fin N → E → ℝ)
    (hf : ∀ j, Integrable (f j)) {U : Set E} (hU : IsOpen U)
    (aaj : ∀ j i (φ : 𝓢(E, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ j (φ : 𝓢(E, ℝ)), Qn φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z))
    {B : ℝ} (hbound : ∀ j, ∀ᵐ z ∂volume, ‖u j z‖ ≤ B)
    (cQ : ∀ᵐ z ∂volume, z ∈ U →
      |∑ j : Fin N, f j z * u j z| ≤ (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) / 2)
    (η : 𝓢(E, ℝ)) (hc : Qn η) (hs : tsupport η ⊆ U) :
    (∑ j : Fin N, ∑ i : Fin 2, ‖axn η (d j i)‖ ^ 2) ≤
      -4 * ∑ j : Fin N, ∑ i : Fin 2,
        ⟪axn η (d j i),
          axn (∂_{EuclideanSpace.single i (1 : ℝ)} η) (u j)⟫_ℝ := by
  have hfinite (j : Fin N) : Integrable (fun z => η z ^ 2 * (f j z * u j z)) := by
    have hb : ∀ᵐ z ∂volume, ‖η z ^ 2 * u j z‖ ≤ (SchwartzMap.seminorm ℝ 0 0 η) ^ 2 * B := by
      filter_upwards [hbound j] with z hz
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (η.norm_le_seminorm ℝ z) 2) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
    have hi := (hf j).mul_bdd ((η.continuous.pow 2).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (u j))) hb
    apply hi.congr
    filter_upwards [] with z
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    ring
  have k4F : Integrable (fun z => η z ^ 2 * (∑ j : Fin N, f j z * u j z)) := by
    simpa only [Finset.mul_sum] using integrable_finsetSum Finset.univ (fun j _ => hfinite j)
  have hi := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ =>
    t2P (u j) (d j) (f j) (hf j) hU
      (aaj j) (heq j) (hbound j) η hc hs)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] at hi
  rw [← integral_finsetSum _ (fun j _ => hfinite j)] at hi
  simp only [← Finset.mul_sum] at hi
  obtain ⟨jsy, cO9⟩ := opN η d
  have boc : -(∫ z, η z ^ 2 * (∑ j : Fin N, f j z * u j z)) ≤
      (∑ j : Fin N, ∑ i : Fin 2, ‖axn η (d j i)‖ ^ 2) / 2 := by
    rw [← integral_neg, ← cO9, ← integral_div]
    apply integral_mono_ae k4F.neg (jsy.div_const 2)
    filter_upwards [cQ] with z hz
    dsimp only [Pi.neg_apply]
    by_cases hzU : z ∈ U
    · have hp := (neg_le_abs (∑ j : Fin N, f j z * u j z)).trans (hz hzU)
      nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (η z))]
    · have hzη : η z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzU (hs h))
      simp only [hzη, zero_pow (by decide : 2 ≠ 0), zero_mul, neg_zero, zero_div, le_refl]
  linarith only [hi, boc]
private theorem t2Q {r ε α β : ℝ} (hr : 0 < r)
    (hα : 0 ≤ α) :
    (r ^ 2 + ε ^ 2) ^ (-α / 2) / (r ^ 2 + ε ^ 2) * r * r ^ β ≤
      r ^ (-(α + 1 - β)) := by
  have hq : 0 < r ^ 2 + ε ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg ε)
  have hpow : (r ^ 2 + ε ^ 2) ^ (-α / 2 - 1) ≤ (r ^ 2) ^ (-α / 2 - 1) :=
    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) (le_add_of_nonneg_right (sq_nonneg ε))
      (by linarith)
  calc
    _ = (r ^ 2 + ε ^ 2) ^ (-α / 2 - 1) * r * r ^ β := by
      rw [Real.rpow_sub_one hq.ne']
    _ ≤ (r ^ 2) ^ (-α / 2 - 1) * r * r ^ β :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hr.le)
        (Real.rpow_nonneg hr.le _)
    _ = r ^ (-(α + 1 - β)) := by
      calc
        _ = r ^ (2 * (-α / 2 - 1)) * r ^ (1 : ℝ) * r ^ β := by
          have hs := Real.rpow_natCast_mul hr.le 2 (-α / 2 - 1)
          norm_num only [Nat.cast_ofNat] at hs
          rw [hs, Real.rpow_one]
        _ = r ^ (2 * (-α / 2 - 1) + 1 + β) := by
          rw [Real.rpow_add hr, Real.rpow_add hr]
        _ = _ := by congr 1; ring
private theorem t2R {r ε α β H ρ c t v d s : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hc : |c| ≤ 1) (hs : |s| ≤ r) (hv : |v| ≤ H * r ^ β)
    (ht : r < ρ → t = 0) :
    -(2 * c * (r ^ 2 + ε ^ 2) ^ (-α / 2) * t -
        α * c ^ 2 * (r ^ 2 + ε ^ 2) ^ (-α / 2) / (r ^ 2 + ε ^ 2) * s) * v * d ≤
      c ^ 2 * (r ^ 2 + ε ^ 2) ^ (-α / 2) * d ^ 2 / 4 +
        4 * ρ ^ (-α) * (t * v) ^ 2 + α * H * r ^ (-(α + 1 - β)) * |d| := by
  let weight := (r ^ 2 + ε ^ 2) ^ (-α / 2)
  let q := r ^ 2 + ε ^ 2
  have hq : 0 < q := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (sq_nonneg ε)
  have aiL : 0 ≤ weight := Real.rpow_nonneg hq.le _
  have hc2 : c ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  have j8 : weight * (t * v) ^ 2 ≤ ρ ^ (-α) * (t * v) ^ 2 := by
    by_cases hrρ : r < ρ
    · simp only [ht hrρ, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    have eqC : ρ ^ 2 ≤ r ^ 2 + ε ^ 2 := by
      have hl := le_of_not_gt hrρ
      nlinarith [sq_nonneg ε]
    have hp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hρ) eqC (by linarith : -α / 2 ≤ 0)
    have jg : (ρ ^ 2) ^ (-α / 2) = ρ ^ (-α) := by
      rw [← Real.rpow_natCast_mul hρ.le 2]
      congr 1
      ring
    rw [jg] at hp
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have aRM : -2 * c * weight * t * v * d ≤
      c ^ 2 * weight * d ^ 2 / 4 + 4 * weight * (t * v) ^ 2 := by
    nlinarith only [mul_nonneg aiL (sq_nonneg (c * d / 2 + 2 * t * v))]
  have hrad : α * c ^ 2 * weight / q * s * v * d ≤
      α * H * r ^ (-(α + 1 - β)) * |d| := by
    calc
      _ ≤ |α * c ^ 2 * weight / q * s * v * d| := le_abs_self _
      _ = α * c ^ 2 * (weight / q) * |s| * |v| * |d| := by
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_mul,
          abs_of_nonneg hα, abs_of_nonneg (sq_nonneg c), abs_of_nonneg aiL, abs_of_pos hq]
        ring
      _ ≤ α * 1 * (weight / q) * r * (H * r ^ β) * |d| := by gcongr
      _ = α * H * (weight / q * r * r ^ β) * |d| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (t2Q hr hα) (mul_nonneg hα hH))
        (abs_nonneg d)
  change -(2 * c * weight * t - α * c ^ 2 * weight / q * s) * v * d ≤ _
  nlinarith only [aRM, j8, hrad]
theorem t2S {N : ℕ} (u : Fin N → ahl 2)
    (d : Fin N → Fin 2 → ahl 2) (f : Fin N → E → ℝ)
    (hf : ∀ j, Integrable (f j)) {U : Set E} (hU : IsOpen U)
    (aaj : ∀ j i (φ : 𝓢(E, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ j (φ : 𝓢(E, ℝ)), Qn φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z))
    {B H α β ρ ε : ℝ} (hbound : ∀ j, ∀ᵐ z ∂volume, ‖u j z‖ ≤ B)
    (cQ : ∀ᵐ z ∂volume, z ∈ U →
      |∑ j : Fin N, f j z * u j z| ≤ (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) / 2)
    (x : E) (hH : 0 ≤ H) (hα : 0 ≤ α) (hρ : 0 < ρ) (hε : 0 < ε)
    (aru : ∀ j, ∀ᵐ z ∂volume, z ∈ U → |u j z| ≤ H * ‖z - x‖ ^ β)
    (χ : 𝓢(E, ℝ)) (hc : Qn χ) (hs : tsupport χ ⊆ U)
    (hχ : ∀ z, |χ z| ≤ 1)
    (hflat : ∀ z, ‖z - x‖ < ρ → ∀ i : Fin 2,
      fderiv ℝ χ z (EuclideanSpace.single i 1) = 0)
    (hJ : Integrable (fun z => ‖z - x‖ ^ (-(α + 1 - β)) *
      (∑ j : Fin N, ∑ i : Fin 2, |d j i z|))) :
    Integrable (fun z => χ z ^ 2 * (‖z - x‖ ^ 2 + ε ^ 2) ^ (-α / 2) *
      (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)) ∧
      (∫ z, χ z ^ 2 * (‖z - x‖ ^ 2 + ε ^ 2) ^ (-α / 2) *
        (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)) ≤
        16 * ρ ^ (-α) * (∑ j : Fin N, ∑ i : Fin 2,
          ‖axn (∂_{EuclideanSpace.single i (1 : ℝ)} χ) (u j)‖ ^ 2) +
          4 * α * H * ∫ z, ‖z - x‖ ^ (-(α + 1 - β)) *
            (∑ j : Fin N, ∑ i : Fin 2, |d j i z|) := by
  obtain ⟨η, hηc, hηs, hη2, hηD⟩ := t2N χ hc x α ε hε
  let Dη (i : Fin 2) := ∂_{EuclideanSpace.single i (1 : ℝ)} η
  let Dχ (i : Fin 2) := ∂_{EuclideanSpace.single i (1 : ℝ)} χ
  let cross (z : E) := ∑ j : Fin N, ∑ i : Fin 2,
    η z * Dη i z * u j z * d j i z
  let err (z : E) := ∑ j : Fin N, ∑ i : Fin 2, (Dχ i z * u j z) ^ 2
  let en (z : E) := η z ^ 2 * ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2
  let J (z : E) := ‖z - x‖ ^ (-(α + 1 - β)) * ∑ j : Fin N, ∑ i : Fin 2, |d j i z|
  have hp (j : Fin N) (i : Fin 2) :
      Integrable (fun z => η z * Dη i z * u j z * d j i z) ∧
        (∫ z, η z * Dη i z * u j z * d j i z) =
          ⟪axn η (d j i), axn (Dη i) (u j)⟫_ℝ := by
    constructor
    · apply ((Lp.memLp (axn η (d j i))).integrable_mul
        (Lp.memLp (axn (Dη i) (u j)))).congr
      filter_upwards [bqu η (d j i),
        bqu (Dη i) (u j)] with z h1 h2
      dsimp only [Pi.mul_apply]
      rw [h1, h2]
      ring
    · rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [bqu η (d j i),
        bqu (Dη i) (u j)] with z h1 h2
      rw [h1, h2]
      simp only [Real.inner_apply]
      ring
  have hdi (j : Fin N) (i : Fin 2) :
      Integrable (fun z => (Dχ i z * u j z) ^ 2) ∧
        (∫ z, (Dχ i z * u j z) ^ 2) = ‖axn (Dχ i) (u j)‖ ^ 2 := by
    constructor
    · apply (Lp.memLp (axn (Dχ i) (u j))).integrable_sq.congr
      filter_upwards [bqu (Dχ i) (u j)] with z hz
      rw [hz]
    · rw [fJE]
      apply integral_congr_ae
      filter_upwards [bqu (Dχ i) (u j)] with z hz
      rw [hz]
  have mD : Integrable cross := integrable_finsetSum Finset.univ
    (fun j _ => integrable_finsetSum Finset.univ (fun i _ => (hp j i).1))
  have zL : Integrable err := integrable_finsetSum Finset.univ
    (fun j _ => integrable_finsetSum Finset.univ (fun i _ => (hdi j i).1))
  have k4H : (∫ z, cross z) = ∑ j : Fin N, ∑ i : Fin 2,
      ⟪axn η (d j i), axn (Dη i) (u j)⟫_ℝ := by
    rw [show cross = _ from rfl, integral_finsetSum _ (fun j _ =>
      integrable_finsetSum Finset.univ (fun i _ => (hp j i).1))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun i _ => (hp j i).1)]
    exact Finset.sum_congr rfl (fun i _ => (hp j i).2)
  have t2T : (∫ z, err z) = ∑ j : Fin N, ∑ i : Fin 2,
      ‖axn (Dχ i) (u j)‖ ^ 2 := by
    rw [show err = _ from rfl, integral_finsetSum _ (fun j _ =>
      integrable_finsetSum Finset.univ (fun i _ => (hdi j i).1))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun i _ => (hdi j i).1)]
    exact Finset.sum_congr rfl (fun i _ => (hdi j i).2)
  obtain ⟨hen, t2U⟩ := opN η d
  have habs := t2O u d f hf hU aaj heq hbound cQ η hηc (hηs.trans hs)
  rw [← t2U, ← k4H] at habs
  have hne : ∀ᵐ z : E ∂volume, z ≠ x := ae_iff.mpr (by simp)
  have hpoint : ∀ᵐ z ∂volume,
      -2 * cross z ≤ en z / 4 + 4 * ρ ^ (-α) * err z + α * H * J z := by
    filter_upwards [hne, ae_all_iff.mpr aru] with z hzx hzH
    have hr : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
    have hterm (j : Fin N) (i : Fin 2) :
        -2 * (η z * Dη i z * u j z * d j i z) ≤ η z ^ 2 * (d j i z) ^ 2 / 4 +
          4 * ρ ^ (-α) * (Dχ i z * u j z) ^ 2 +
            α * H * ‖z - x‖ ^ (-(α + 1 - β)) * |d j i z| := by
      by_cases hzU : z ∈ U
      · have jU : |z i - x i| ≤ ‖z - x‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) i
        have h := t2R (ε := ε) (d := d j i z)
          hr hρ hα hH (hχ z) jU (hzH j hzU)
          (fun hlt => hflat z hlt i)
        rw [← hη2 z, ← hηD z i] at h
        simpa only [Dχ, Dη, SchwartzMap.lineDerivOp_apply_eq_fderiv,
          neg_mul, mul_assoc] using h
      · have hzη : η z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzU (hηs.trans hs h))
        simp only [hzη, zero_mul, mul_zero,
          zero_pow (by decide : 2 ≠ 0), zero_div, zero_add]
        positivity
    have jtl := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm j i))
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
      cross, en, err, J, mul_assoc] using jtl
  have hint := integral_mono_ae (mD.const_mul (-2))
    (((hen.div_const 4).add (zL.const_mul (4 * ρ ^ (-α)))).add (hJ.const_mul (α * H))) hpoint
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (f := fun z => en z / 4 + 4 * ρ ^ (-α) * err z)
    (g := fun z => α * H * J z)
    ((hen.div_const 4).add (zL.const_mul (4 * ρ ^ (-α))))
    (hJ.const_mul (α * H)), integral_add (f := fun z => en z / 4)
      (g := fun z => 4 * ρ ^ (-α) * err z) (hen.div_const 4)
      (zL.const_mul (4 * ρ ^ (-α))),
    integral_const_mul, integral_div, integral_const_mul, integral_const_mul, t2T] at hint
  constructor
  · simpa only [hη2] using hen
  · have akj : (∫ z, en z) ≤
        16 * ρ ^ (-α) * (∑ j : Fin N, ∑ i : Fin 2,
          ‖axn (Dχ i) (u j)‖ ^ 2) + 4 * α * H * ∫ z, J z := by
      linarith only [habs, hint]
    simpa only [en, J, Dχ, hη2] using akj
private theorem t2V (x : E) {α C : ℝ} {F : E → ℝ}
    (hF : AEStronglyMeasurable F volume) (hF0 : ∀ᵐ z ∂volume, 0 ≤ F z)
    (hbound : ∀ ε : ℝ, 0 < ε →
      Integrable (fun z => (‖z - x‖ ^ 2 + ε ^ 2) ^ (-α / 2) * F z) ∧
        (∫ z, (‖z - x‖ ^ 2 + ε ^ 2) ^ (-α / 2) * F z) ≤ C) :
    Integrable (fun z => ‖z - x‖ ^ (-α) * F z) ∧
      (∫ z, ‖z - x‖ ^ (-α) * F z) ≤ C := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  let f (n : ℕ) (z : E) := (‖z - x‖ ^ 2 + ε n ^ 2) ^ (-α / 2) * F z
  let g (z : E) := ‖z - x‖ ^ (-α) * F z
  have hfi (n : ℕ) : Integrable (f n) := (hbound (ε n) (hε n)).1
  have hf0 (n : ℕ) : ∀ᵐ z ∂volume, 0 ≤ f n z := by
    filter_upwards [hF0] with z hz
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) hz
  have hg : AEStronglyMeasurable g volume := by
    exact (by fun_prop : Measurable (fun z : E => ‖z - x‖ ^ (-α))).aestronglyMeasurable.mul hF
  have hg0 : ∀ᵐ z ∂volume, 0 ≤ g z := by
    filter_upwards [hF0] with z hz
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hz
  have t2W (n : ℕ) : (∫ z, ‖f n z‖) = ∫ z, f n z := by
    apply integral_congr_ae
    filter_upwards [hf0 n] with z hz
    exact Real.norm_of_nonneg hz
  have t2X : (∫ z, ‖g z‖) = ∫ z, g z := by
    apply integral_congr_ae
    filter_upwards [hg0] with z hz
    exact Real.norm_of_nonneg hz
  have hC : 0 ≤ C := (integral_nonneg_of_ae (hf0 0)).trans (hbound (ε 0) (hε 0)).2
  have hnorm (n : ℕ) : eLpNorm (f n) 1 volume ≤ ENNReal.ofReal C := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hfi n), t2W]
    exact ENNReal.ofReal_le_ofReal (hbound (ε n) (hε n)).2
  have bEN : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hne : ∀ᵐ z : E ∂volume, z ≠ x := ae_iff.mpr (by simp)
  have hlim : ∀ᵐ z ∂volume, Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
    filter_upwards [hne] with z hz
    have hr : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    have hq : Tendsto (fun n => ‖z - x‖ ^ 2 + ε n ^ 2) atTop (𝓝 (‖z - x‖ ^ 2)) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
        (bEN.pow                2).const_add (‖z - x‖ ^ 2)
    have hp := (hq.rpow_const (p := -α / 2) (Or.inl (sq_pos_of_pos hr).ne')).mul_const (F z)
    have heq : (‖z - x‖ ^ 2) ^ (-α / 2) = ‖z - x‖ ^ (-α) := by
      rw [← Real.rpow_natCast_mul hr.le 2]
      congr 1
      ring
    simpa only [f, g, heq] using hp
  have opO : eLpNorm g 1 volume ≤ ENNReal.ofReal C :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hnorm) (fun n => (hfi n).1) hlim
  have hgi : Integrable g := memLp_one_iff_integrable.mp ⟨hg,
    opO.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hgi, ?_⟩
  have t2Y : ENNReal.ofReal (∫ z, g z) ≤ ENNReal.ofReal C := by
    rwa [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hgi,
      t2X] at opO
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp t2Y
theorem t2Z {N : ℕ} (u : Fin N → ahl 2)
    (d : Fin N → Fin 2 → ahl 2) (f : Fin N → E → ℝ)
    (hf : ∀ j, Integrable (f j)) {U : Set E} (hU : IsOpen U)
    (aaj : ∀ j i (φ : 𝓢(E, ℝ)),
      ⟪d j i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u j z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ j (φ : 𝓢(E, ℝ)), Qn φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d j i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f j z * φ z))
    {B H α β ρ : ℝ} (hbound : ∀ j, ∀ᵐ z ∂volume, ‖u j z‖ ≤ B)
    (cQ : ∀ᵐ z ∂volume, z ∈ U →
      |∑ j : Fin N, f j z * u j z| ≤ (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2) / 2)
    (x : E) (hH : 0 ≤ H) (hα : 0 ≤ α) (hρ : 0 < ρ)
    (aru : ∀ j, ∀ᵐ z ∂volume, z ∈ U → |u j z| ≤ H * ‖z - x‖ ^ β)
    (χ : 𝓢(E, ℝ)) (hc : Qn χ) (hs : tsupport χ ⊆ U)
    (hχ : ∀ z, |χ z| ≤ 1)
    (hflat : ∀ z, ‖z - x‖ < ρ → ∀ i : Fin 2,
      fderiv ℝ χ z (EuclideanSpace.single i 1) = 0)
    (hJ : Integrable (fun z => ‖z - x‖ ^ (-(α + 1 - β)) *
      (∑ j : Fin N, ∑ i : Fin 2, |d j i z|))) :
    Integrable (fun z => χ z ^ 2 * ‖z - x‖ ^ (-α) *
      (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)) ∧
      (∫ z, χ z ^ 2 * ‖z - x‖ ^ (-α) *
        (∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2)) ≤
        16 * ρ ^ (-α) * (∑ j : Fin N, ∑ i : Fin 2,
          ‖axn (∂_{EuclideanSpace.single i (1 : ℝ)} χ) (u j)‖ ^ 2) +
          4 * α * H * ∫ z, ‖z - x‖ ^ (-(α + 1 - β)) *
            (∑ j : Fin N, ∑ i : Fin 2, |d j i z|) := by
  let F := fun z => χ z ^ 2 * ∑ j : Fin N, ∑ i : Fin 2, (d j i z) ^ 2
  have hF : AEStronglyMeasurable F volume := by
    apply (χ.continuous.pow 2).aestronglyMeasurable.mul
    exact Finset.aestronglyMeasurable_fun_sum _ (fun j _ =>
      Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (Lp.aestronglyMeasurable (d j i)).pow 2))
  have hF0 : ∀ᵐ z ∂volume, 0 ≤ F z := ae_of_all _ fun z => by
    dsimp only [F]
    positivity
  have hprod (ε : ℝ) (hε : 0 < ε) :=
    t2S u d f hf hU aaj heq hbound cQ x hH hα hρ hε
      aru χ hc hs hχ hflat hJ
  have akj := t2V (α := α) x hF hF0 (fun ε hε => by
    simpa only [F, mul_left_comm, mul_assoc] using hprod ε hε)
  simpa only [F, mul_left_comm, mul_assoc] using akj
end PoincareMT.avb
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Bundle Matrix.Norms.Elementwise
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem k3F (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) : (xZ g f z).PosSemidef := by
  let : Bundle.RiemannianBundle (Qj (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Matrix.posSemidef_gram ℝ (fun i : Fin 2 =>
    mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i))
private theorem tY8 (g : RiemannianMetric n M) (p : M)
    {f : aW → M} {z : aW} (hf : Qe (𝓡 2) (𝓡 n) f z)
    (hz : f z ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    xZ g f z = fun i j =>
      g.c7 (chartAt (Qa ℝ (Fin n)) p).symm
        ((chartAt (Qa ℝ (Fin n)) p) (f z))
        (fderiv ℝ ((chartAt (Qa ℝ (Fin n)) p) ∘ f) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ ((chartAt (Qa ℝ (Fin n)) p) ∘ f) z
          (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  let oF := chartAt (Qa ℝ (Fin n)) p
  have hc : Qe (𝓡 2) (𝓡 n) (oF ∘ f) z :=
    (mdifferentiableAt_atlas (chart_mem_atlas _ _) hz).comp z hf
  have hi : Qe (𝓡 n) (𝓡 n) oF.symm (oF (f z)) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) (oF.map_source hz)
  have heq : oF.symm ∘ (oF ∘ f) =ᶠ[𝓝 z] f := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (oF.open_source.mem_nhds hz)] with x hx
    exact oF.left_inv hx
  have hd : mfderiv (𝓡 2) (𝓡 n) f z =
      (mfderiv (𝓡 n) (𝓡 n) oF.symm (oF (f z))).comp (fderiv ℝ (oF ∘ f) z) := by
    rw [← heq.mfderiv_eq, mfderiv_comp z hi hc, mfderiv_eq_fderiv]
    rfl
  unfold xZ RiemannianMetric.c7
  dsimp only
  rw [oF.left_inv hz]
  ext i j
  rw [hd]
  rfl
private theorem tY9
    (g : RiemannianMetric n M) (p : M) {f : aW → M} {domain : Set aW}
    (hdomain : MeasurableSet domain) (hf : Qi f domain)
    (hmap : MapsTo f domain (chartAt (Qa ℝ (Fin n)) p).source)
    (hdf : ∀ᵐ z ∂volume.restrict domain, Qe (𝓡 2) (𝓡 n) f z) :
    AEStronglyMeasurable (xZ g f) (volume.restrict domain) := by
  classical
  let oF := chartAt (Qa ℝ (Fin n)) p
  let U : Set (Qa ℝ (Fin n) × (aW →L[ℝ] Qa ℝ (Fin n))) :=
    Prod.fst ⁻¹' oF.target
  let J := fun d : Qa ℝ (Fin n) × (aW →L[ℝ] Qa ℝ (Fin n)) =>
    fun i j : Fin 2 => g.c7 oF.symm d.1
      (d.2 (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (d.2 (EuclideanSpace.basisFun (Fin 2) ℝ j))
  have hcoeff : Qi (g.c7 oF.symm) oF.target := by
    intro x hx
    have hs : Qu (𝓡 n) (𝓡 n) ∞ oF.symm x :=
      (contMDiffOn_chart_symm (I := 𝓡 n)).contMDiffAt (oF.open_target.mem_nhds hx)
    exact (g.aii hs).continuousAt.continuousWithinAt
  have hJ : Qi J U := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact ((hcoeff.comp continuous_fst.continuousOn (fun _ h => h)).clm_apply
      ((continuous_snd.clm_apply continuous_const).continuousOn)).clm_apply
      ((continuous_snd.clm_apply continuous_const).continuousOn)
  let ooI := U.piecewise J (fun _ => 0)
  have tZa : Measurable ooI := hJ.measurable_piecewise
    continuous_const.continuousOn (oF.open_target.preimage continuous_fst).measurableSet
  have jU : AEMeasurable (oF ∘ f) (volume.restrict domain) :=
    (oF.continuousOn.comp hf hmap).aemeasurable hdomain
  have z4 : AEMeasurable (fun z => (oF (f z), fderiv ℝ (oF ∘ f) z))
      (volume.restrict domain) := jU.prodMk (measurable_fderiv ℝ (oF ∘ f)).aemeasurable
  apply (tZa.comp_aemeasurable z4).aestronglyMeasurable.congr
  filter_upwards [hdf, ae_restrict_mem hdomain] with z hz hzd
  dsimp only [ooI, Function.comp_apply]
  rw [Set.piecewise_eq_of_mem U _ _ (oF.map_source (hmap hzd))]
  exact (tY8 g p hz (hmap hzd)).symm
theorem tYR
    (g : RiemannianMetric n M) {f : aW → M} {domain : Set aW}
    (hcompact : Qr domain) (hf : Qi f domain)
    (hdf : ∀ᵐ z ∂volume, z ∈ domain → Qe (𝓡 2) (𝓡 n) f z) :
    AEStronglyMeasurable (xZ g f) (volume.restrict domain) := by
  classical
  obtain ⟨centers, hcover⟩ := (hcompact.image_of_continuousOn hf).elim_finite_subcover
    (fun p : M => (chartAt (Qa ℝ (Fin n)) p).source)
    (fun p => (chartAt (Qa ℝ (Fin n)) p).open_source)
    (fun y _ => mem_iUnion.mpr ⟨y, mem_chart_source _ y⟩)
  let pieces : centers → Set aW := fun p => domain ∩
    f ⁻¹' (chartAt (Qa ℝ (Fin n)) p.1).source
  have aiE (p : centers) : MeasurableSet (pieces p) := by
    obtain ⟨U, hU, hEq⟩ := continuousOn_iff'.mp hf _
      (chartAt (Qa ℝ (Fin n)) p.1).open_source
    change MeasurableSet (domain ∩ f ⁻¹' _)
    rw [inter_comm, hEq]
    exact hU.measurableSet.inter hcompact.measurableSet
  have hlocal (p : centers) :
      AEStronglyMeasurable (xZ g f) (volume.restrict (pieces p)) := by
    apply tY9 g p.1 (aiE p)
      (hf.mono inter_subset_left) (fun _ hz => hz.2)
    filter_upwards [ae_restrict_of_ae hdf, ae_restrict_mem (aiE p)] with z hz hzp
    exact hz hzp.1
  have hEq : domain = ⋃ p : centers, pieces p := by
    ext z
    constructor
    · intro hz
      have h := hcover (mem_image_of_mem f hz)
      simp only [mem_iUnion] at h
      obtain ⟨p, hp, hzp⟩ := h
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, hz, hzp⟩
    · intro hz
      obtain ⟨p, hp⟩ := mem_iUnion.mp hz
      exact hp.1
  rw [hEq]
  exact AEStronglyMeasurable.iUnion hlocal
end PoincareMT
end
section
open Set Metric MeasureTheory
open scoped Topology ContDiff Convolution
namespace PoincareMT.aqW
noncomputable def a7L (u : aW → ℝ) (r : ℝ) (x : aW) : ℝ :=
  ∫ z, u z * a2Q r (x - z)
private theorem k3L (r : ℝ) :
    (∀ s z, s ∈ Ioo 0 (2 * r) → z ∉ closedBall (0 : aW) (2 * r) →
      a2Q s z = 0) ∧
    Qo ℝ ∞ (Function.uncurry a2Q) (Ioo 0 (2 * r) ×ˢ univ) := by
  constructor
  · intro s z hs hz
    by_contra hne
    exact hz (closedBall_subset_closedBall hs.2.le (gs3 hs.1 hne))
  · intro p hp
    exact (ooc hp.1.1.ne').contDiffWithinAt
theorem tXO {u : aW → ℝ} (hu : LocallyIntegrable u volume)
    {r : ℝ} (hr : 0 < r) (x : aW) :
    Integrable (fun z => u z * a2Q r (x - z)) := by
  exact (h5v hr).convolutionExists_right
    (ContinuousLinearMap.mul ℝ ℝ) hu (eqf r).continuous x
theorem on0 {u : aW → ℝ}
    (hu : LocallyIntegrable u volume) {r : ℝ} (hr : 0 < r) (x : aW) :
    Qq ℝ ∞ (fun p : ℝ × aW => a7L u p.1 p.2) (r, x) := by
  obtain ⟨hzero, hsmooth⟩ := k3L r
  have h := contDiffOn_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℝ)
    isOpen_Ioo (isCompact_closedBall (0 : aW) (2 * r)) hzero hu hsmooth
  exact h.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨⟨hr, by linarith⟩, mem_univ x⟩)
theorem tXP {u : aW → ℝ}
    (hu : LocallyIntegrable u volume) {r : ℝ} (hr : 0 < r) (x : aW) :
    HasFDerivAt (fun p : ℝ × aW => a7L u p.1 p.2)
      ((u ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR (ℝ × aW), volume]
        fun z => fderiv ℝ (Function.uncurry a2Q) (r, z)) x) (r, x) := by
  obtain ⟨hzero, hsmooth⟩ := k3L r
  exact hasFDerivAt_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℝ)
    isOpen_Ioo (isCompact_closedBall (0 : aW) (2 * r)) hzero hu
    (hsmooth.of_le (by simp)) (r, x) ⟨hr, by linarith⟩
private theorem tXQ {u : aW → ℝ}
    (hu : LocallyIntegrable u volume) {r : ℝ} (hr : 0 < r) (x : aW) :
    Integrable (fun z => ((ContinuousLinearMap.mul ℝ ℝ).precompR (ℝ × aW))
      (u z) (fderiv ℝ (Function.uncurry a2Q) (r, x - z))) := by
  obtain ⟨hzero, hsmooth⟩ := k3L r
  have hc : Ql (fun z : aW =>
      fderiv ℝ (Function.uncurry a2Q) (r, z)) := by
    apply (hsmooth.continuousOn_fderiv_of_isOpen
      (isOpen_Ioo.prod isOpen_univ) (by simp)).comp_continuous (.prodMk_right _)
    intro z
    exact ⟨⟨hr, by linarith⟩, mem_univ z⟩
  have hs : Qn (fun z : aW =>
      fderiv ℝ (Function.uncurry a2Q) (r, z)) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : aW) (2 * r))
    intro z hz
    apply (hasFDerivAt_zero_of_eventually_const (0 : ℝ) ?_).fderiv
    filter_upwards [((isOpen_Ioo.prod isClosed_closedBall.isOpen_compl).mem_nhds
      (show (r, z) ∈ Ioo 0 (2 * r) ×ˢ (closedBall (0 : aW) (2 * r))ᶜ from
        ⟨⟨hr, by linarith⟩, hz⟩))] with p hp
    exact hzero p.1 p.2 hp.1 hp.2
  exact hs.convolutionExists_right ((ContinuousLinearMap.mul ℝ ℝ).precompR (ℝ × aW))
    hu hc x
theorem tXD {u : aW → ℝ}
    (hu : LocallyIntegrable u volume) {r : ℝ} (hr : 0 < r) (x : aW) :
    Qk (fun s => a7L u s x)
      (∫ z, u z * ∑ i : Fin 2, fderiv ℝ (fun y : aW =>
        ((x i - y i) / r) * a2Q r (x - y)) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i)) r := by
  have aak : Qk (fun s : ℝ => (s, x)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
  apply ((tXP hu hr x).comp_hasDerivAt r aak).congr_deriv
  rw [convolution, ContinuousLinearMap.integral_apply
    (tXQ hu hr x)]
  apply integral_congr_ae
  filter_upwards with z
  change u z * (fderiv ℝ (Function.uncurry a2Q) (r, x - z)) (1, 0) = _
  congr 1
  have hk : Qm ℝ (Function.uncurry a2Q) (r, x - z) :=
    (ooc hr.ne').differentiableAt (by simp)
  have hz : Qk (fun s : ℝ => (s, x - z)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r (x - z))
  have hd := hk.hasFDerivAt.comp_hasDerivAt r hz
  change HasDerivAt (fun s => a2Q s (x - z)) _ r at hd
  exact hd.unique (tXR hr.ne' x z)
end PoincareMT.aqW
end
section
open Set Metric MeasureTheory
open scoped Topology ContDiff Pointwise SchwartzMap InnerProductSpace
namespace PoincareMT.aqW
theorem ol6 (f : aW → ℝ) (x : aW) {R : ℝ} (hR : 0 < R) :
    (∫ z in n7, f (x + R • z)) =
      (R ^ 2)⁻¹ * ∫ z in closedBall x R, f z := by
  have jg := Measure.setIntegral_comp_smul_of_pos volume
    (fun z => f (x + z)) n7 hR
  have hball : R • n7 = closedBall (0 : aW) R := by
    rw [n7, smul_closedBall' hR.ne']
    simp only [smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have adx := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (Homeomorph.addLeft x).measurableEmbedding f (closedBall x R)
  have hpre : (fun z : aW => x + z) ⁻¹' closedBall x R = closedBall 0 R := by
    ext z
    simp only [mem_preimage, mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero]
  rw [hpre] at adx
  simpa only [finrank_euclideanSpace, Fintype.card_fin, hball, smul_eq_mul, adx] using jg
theorem tWI (X : aW → aW) (hX : Qc ℝ 1 X)
    (x : aW) {R : ℝ} (hR : 0 < R) :
    (∫ z in closedBall x R, ∑ i : Fin 2,
      inner ℝ (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      R * ∫ θ in (-Real.pi)..Real.pi,
        inner ℝ (X (ad2 x (R, θ))) (Proofs.lT.lO θ) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let Y (z : aW) := X (x + R • z)
  let D (z : aW) := ∑ i : Fin 2, inner ℝ (fderiv ℝ X z (b i)) (b i)
  have hY : Qc ℝ 1 Y := hX.comp (contDiff_const.add (contDiff_id.const_smul R))
  have hdiv (z : aW) :
      (∑ i : Fin 2, inner ℝ (fderiv ℝ Y z (b i)) (b i)) = R * D (x + R • z) := by
    have hd := ((hX.differentiable one_ne_zero) (x + R • z)).hasFDerivAt.comp z
      ((hasFDerivAt_const x z).add ((hasFDerivAt_id z).const_smul R))
    change HasFDerivAt (fun y => X (x + R • y)) _ z at hd
    change (∑ i : Fin 2, inner ℝ (fderiv ℝ (fun z => X (x + R • z)) z (b i))
      (b i)) = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      zero_add, map_smul, real_inner_smul_left, Finset.mul_sum, D]
  have hunit := k3c Y (fun _ _ => hY.contDiffAt)
  change (∫ z in n7, ∑ i : Fin 2,
    inner ℝ (fderiv ℝ Y z (b i)) (b i)) = _ at hunit
  simp_rw [hdiv] at hunit
  rw [integral_const_mul, ol6 D x hR] at hunit
  change (∫ z in closedBall x R, D z) = _
  calc
    _ = R * (R * ((R ^ 2)⁻¹ * ∫ z in closedBall x R, D z)) := by
      field_simp
    _ = _ := by rw [hunit]; rfl
theorem tWJ (f : aW → ℝ) (hf : Qc ℝ 1 f)
    (test : 𝓢(aW, ℝ)) (i : Fin 2) (x : aW) {R : ℝ} (hR : 0 < R) :
    (∫ z in closedBall x R,
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i) * test z +
        f z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
      R * ∫ θ in (-Real.pi)..Real.pi,
        f (ad2 x (R, θ)) * test (ad2 x (R, θ)) *
          Proofs.lT.lO θ i := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let X (z : aW) := (f z * test z) • b i
  have hX : Qc ℝ 1 X := (hf.mul (test.smooth 1)).smul contDiff_const
  have hdiv (z : aW) :
      (∑ j : Fin 2, inner ℝ (fderiv ℝ X z (b j)) (b j)) =
        fderiv ℝ f z (b i) * test z + f z * fderiv ℝ test z (b i) := by
    have hd := ((hf.differentiable one_ne_zero z).hasFDerivAt.mul
      (test.differentiableAt (x := z)).hasFDerivAt).smul_const (b i)
    change HasFDerivAt (fun y => (f y * test y) • b i) _ z at hd
    change (∑ j : Fin 2, inner ℝ (fderiv ℝ (fun z => (f z * test z) • b i) z
      (b j)) (b j)) = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left]
    rw [Finset.sum_eq_single i]
    · simp only [b.inner_eq_one, mul_one, add_apply, smul_apply, smul_eq_mul]
      ring
    · intro j _ hji
      rw [b.inner_eq_zero hji.symm, mul_zero]
    · simp
  calc
    _ = ∫ z in closedBall x R, ∑ j : Fin 2,
        inner ℝ (fderiv ℝ X z (b j)) (b j) := by
      apply setIntegral_congr_fun isClosed_closedBall.measurableSet
      intro z _
      exact (hdiv z).symm
    _ = R * ∫ θ in (-Real.pi)..Real.pi,
        inner ℝ (X (ad2 x (R, θ))) (Proofs.lT.lO θ) :=
      tWI X hX x hR
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [X, real_inner_smul_left, b, EuclideanSpace.basisFun_inner]
end PoincareMT.aqW
end
section
open Set Metric Filter MeasureTheory
open scoped Topology SchwartzMap LineDeriv Manifold ContDiff
namespace PoincareMT.aLT
private theorem ooh {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U D : Set aW}
    (F : atO e U) (p : 𝓢(aW, ℝ))
    (hc : Qn p) (hpD : tsupport p ⊆ D) (hDU : D ⊆ U)
    (i : Fin 2) (j : Fin N) :
    (∫ z in D, p z * F.derivative i z j +
      fderiv ℝ p z (EuclideanSpace.basisFun (Fin 2) ℝ i) * e (F.value z) j) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ i
  have hpU := hpD.trans hDU
  have hD := (F.eL6 p hc hpU i j).mono_set hDU
  have hV := (F.fJd p hc hpU i j).mono_set hDU
  have hzero (S : Set aW) (hs : tsupport p ⊆ S) (z : aW) (hz : z ∉ S) :
      p z = 0 ∧ fderiv ℝ p z = 0 := by
    have hn : z ∉ tsupport p := fun hm => hz (hs hm)
    exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn⟩
  have hw := F.aUg p hc hpU i j
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    rw [(hzero U hpU z hz).1]; exact zero_mul _)] at hw
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    rw [(hzero U hpU z hz).2]; simp only [zero_apply, zero_mul])] at hw
  rw [integral_add hD hV,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [(hzero D hpD z hz).1]; exact zero_mul _),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [(hzero D hpD z hz).2]; simp only [zero_apply, zero_mul]), hw]
  exact neg_add_cancel _
set_option maxHeartbeats 800000 in
theorem tWE {M : Type*} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U V : Set aW}
    (F : atO e U) (G : atO e V)
    (x : aW) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hDU : closedBall x R ⊆ U) (hDV : closedBall x R ⊆ V)
    (hmatch : ∀ᵐ z ∂volume.restrict (closedBall x R),
      z ∉ closedBall x ρ → e (G.value z) = e (F.value z) ∧
        ∀ i, G.derivative i z = F.derivative i z) :
    ∃ H : atO e U,
      (∀ z ∈ closedBall x R, H.value z = G.value z ∧
        ∀ i, H.derivative i z = G.derivative i z) ∧
      ∀ z ∉ closedBall x R, H.value z = F.value z ∧
        ∀ i, H.derivative i z = F.derivative i z := by
  obtain ⟨θ, hc, hs, hθ⟩ := aqW.eqh
    isOpen_ball x hρ (closedBall_subset_ball hρR)
  have hθD : tsupport θ ⊆ closedBall x R := hs.trans ball_subset_closedBall
  have hq := G.bmw (closedBall x R) (isCompact_closedBall x R) hDV
  have hd := fun i => G.a0B i (closedBall x R) (isCompact_closedBall x R) hDV
  apply F.onX x R hDU G.value G.derivative hq hd
  intro ψ i j
  let b := EuclideanSpace.basisFun (Fin 2) ℝ i
  let p := SchwartzMap.smulLeftCLM ℝ θ ψ
  have hp : (p : aW → ℝ) = fun z => θ z * ψ z :=
    SchwartzMap.smulLeftCLM_apply θ.hasTemperateGrowth ψ
  have hpθ : tsupport p ⊆ tsupport θ :=
    (SchwartzMap.tsupport_smulLeftCLM_subset θ ψ).trans inter_subset_right
  have hpc : Qn p := hc.of_isClosed_subset isClosed_closure hpθ
  have hpD := hpθ.trans hθD
  have h5y (z : aW) :
      fderiv ℝ p z b = θ z * fderiv ℝ ψ z b + fderiv ℝ θ z b * ψ z := by
    rw [hp, fderiv_fun_mul (θ.differentiableAt) (ψ.differentiableAt)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  let green (T : atO e U) (φ : 𝓢(aW, ℝ)) (z : aW) :=
    φ z * T.derivative i z j + fderiv ℝ φ z b * e (T.value z) j
  let gF (φ : 𝓢(aW, ℝ)) (z : aW) := green F φ z
  let gG (φ : 𝓢(aW, ℝ)) (z : aW) :=
    φ z * G.derivative i z j + fderiv ℝ φ z b * e (G.value z) j
  have jsT (φ : 𝓢(aW, ℝ)) : IntegrableOn (gF φ) (closedBall x R) := by
    exact (((φ.memLp 2 volume).restrict _).integrable_mul
      ((F.a0B i _ (isCompact_closedBall x R) hDU).eval_piLp j)).add
        ((((∂_{b} φ).memLp 2 volume).restrict _).integrable_mul
          ((F.bmw _ (isCompact_closedBall x R) hDU).eval_piLp j))
  have ooj (φ : 𝓢(aW, ℝ)) : IntegrableOn (gG φ) (closedBall x R) := by
    exact (((φ.memLp 2 volume).restrict _).integrable_mul ((hd i).eval_piLp j)).add
      ((((∂_{b} φ).memLp 2 volume).restrict _).integrable_mul (hq.eval_piLp j))
  have hdiff : (fun z => gG ψ z - gF ψ z) =ᵐ[volume.restrict (closedBall x R)]
      fun z => gG p z - gF p z := by
    filter_upwards [hmatch] with z hz
    dsimp only [gF, gG, green]
    by_cases hm : z ∈ closedBall x ρ
    · have hv := (hθ z hm).2.1
      have hD := (hθ z hm).2.2
      rw [h5y, congrFun hp z, hv, hD]
      simp only [one_mul, zero_apply, zero_mul, add_zero]
    · obtain ⟨hv, hD⟩ := hz hm
      rw [hv, hD i]
      simp only [sub_self]
  have hzF : (∫ z in closedBall x R, gF p z) = 0 :=
    ooh F p hpc hpD hDU i j
  have hzG : (∫ z in closedBall x R, gG p z) = 0 :=
    ooh G p hpc hpD hDV i j
  have h := integral_congr_ae hdiff
  rw [integral_sub (ooj ψ) (jsT ψ), integral_sub (ooj p) (jsT p), hzG, hzF] at h
  change (∫ z in closedBall x R, gG ψ z) = ∫ z in closedBall x R, gF ψ z
  linarith
end PoincareMT.aLT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric Complex
open scoped Manifold ContDiff Topology ENNReal Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qh (𝓡 3) ∞ M]
private theorem tZY (φ : ℂ → ℂ) (z : aW)
    (hφ : DifferentiableAt ℂ φ (orthonormalBasisOneI.repr.symm z)) :
    let e := orthonormalBasisOneI.repr
    let B := EuclideanSpace.basisFun (Fin 2) ℝ
    let A := fderiv ℝ (fun w : aW => e (φ (e.symm w))) z
    let c := deriv φ (e.symm z)
    A (B 0) = c.re • B 0 + c.im • B 1 ∧
      A (B 1) = -c.im • B 0 + c.re • B 1 := by
  let e := orthonormalBasisOneI.repr
  have hd := e.toContinuousLinearEquiv.hasFDerivAt.comp z
    ((hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z
      e.symm.toContinuousLinearEquiv.hasFDerivAt)
  dsimp only
  erw [hd.fderiv]
  constructor <;> ext i <;> fin_cases i <;>
    simp [e, Complex.orthonormalBasisOneI_repr_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply, EuclideanSpace.basisFun_apply]
private theorem tZZ (g : RiemannianMetric 3 M)
    (f : aW → M) (φ : aW → aW) (z : aW)
    (hf : Qe (𝓡 2) (𝓡 3) f (φ z))
    (hφ : Qm ℝ φ z) (a b : ℝ)
    (h0 : fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      a • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        b • EuclideanSpace.basisFun (Fin 2) ℝ 1)
    (h1 : fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      -b • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        a • EuclideanSpace.basisFun (Fin 2) ℝ 1) :
    agl g (f ∘ φ) z =
      |(fderiv ℝ φ z).det| * agl g f (φ z) := by
  let : Bundle.RiemannianBundle (Qj (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  let D := mfderiv (𝓡 2) (𝓡 3) f (φ z)
  let A := fderiv ℝ φ z
  have hdet : A.det = a ^ 2 + b ^ 2 := by
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix B.toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
    change (A (B 0)) 0 * (A (B 1)) 1 - (A (B 1)) 0 * (A (B 0)) 1 = _
    dsimp only [A, B]
    rw [h0, h1]
    norm_num [EuclideanSpace.basisFun_apply]
    ring
  have he (F : aW → M) (w : aW) :
      agl g F w = (1 / 2 : ℝ) *
        (inner ℝ (mfderiv (𝓡 2) (𝓡 3) F w (B 0))
          (mfderiv (𝓡 2) (𝓡 3) F w (B 0)) +
        inner ℝ (mfderiv (𝓡 2) (𝓡 3) F w (B 1))
          (mfderiv (𝓡 2) (𝓡 3) F w (B 1))) := by
    simp only [agl, Matrix.trace, Fin.sum_univ_two]
    rfl
  rw [he, he, hdet, abs_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  simp only [mfderiv_comp z hf hφ.mdifferentiableAt, mfderiv_eq_fderiv]
  change (1 / 2 : ℝ) * (inner ℝ (D (A (B 0))) (D (A (B 0))) +
    inner ℝ (D (A (B 1))) (D (A (B 1)) )) = _
  simp only [A, B, h0, h1, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring
theorem tZ0 (g : RiemannianMetric 3 M)
    (f : aW → M) (φ : ℂ → ℂ) (z : aW)
    (hφ : DifferentiableAt ℂ φ (orthonormalBasisOneI.repr.symm z))
    (hf : MDifferentiableAt (𝓡 2) (𝓡 3) f
      (orthonormalBasisOneI.repr (φ (orthonormalBasisOneI.repr.symm z)))) :
    let Φ := fun w : aW =>
      orthonormalBasisOneI.repr (φ (orthonormalBasisOneI.repr.symm w))
    agl g (f ∘ Φ) z =
      |(fderiv ℝ Φ z).det| * agl g f (Φ z) := by
  let e := orthonormalBasisOneI.repr
  let Φ := fun w : aW => e (φ (e.symm w))
  have hΦ : DifferentiableAt ℝ Φ z :=
    e.toContinuousLinearEquiv.differentiableAt.comp z
      ((hφ.restrictScalars ℝ).comp z e.symm.toContinuousLinearEquiv.differentiableAt)
  obtain ⟨h0, h1⟩ := tZY φ z hφ
  exact tZZ g f Φ z hf hΦ _ _ h0 h1
theorem tZ1 {g : RiemannianMetric 3 M}
    {γ : yW (M := M)} (D : aok g γ)
    (zQ : IntegrableOn (agl g D.map) n7 volume)
    (φ ψ : ℂ → ℂ)
    (hφ : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℂ ∞ φ z)
    (hψ : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℂ ∞ ψ z)
    (clq : ∀ z, ‖z‖ ≤ 1 → ‖φ z‖ ≤ 1)
    (cQi : ∀ z, ‖z‖ ≤ 1 → ‖ψ z‖ ≤ 1)
    (hleft : ∀ z, ‖z‖ ≤ 1 → ψ (φ z) = z)
    (hright : ∀ z, ‖z‖ ≤ 1 → φ (ψ z) = z) :
    let Φ := fun w : aW =>
      orthonormalBasisOneI.repr (φ (orthonormalBasisOneI.repr.symm w))
    IntegrableOn (agl g (D.map ∘ Φ)) n7 volume ∧
      (∫ z in n7, agl g (D.map ∘ Φ) z) =
        ∫ z in n7, agl g D.map z := by
  let e := orthonormalBasisOneI.repr
  let Φ := fun w : aW => e (φ (e.symm w))
  let Ψ := fun w : aW => e (ψ (e.symm w))
  have he (z : aW) (hz : z ∈ n7) : ‖e.symm z‖ ≤ 1 := by
    rw [e.symm.norm_map]
    exact mem_closedBall_zero_iff.mp hz
  have eMb : MapsTo Φ n7 n7 := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    simpa only [Φ, e.norm_map] using clq (e.symm z) (he z hz)
  have fdL : MapsTo Ψ n7 n7 := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    simpa only [Ψ, e.norm_map] using cQi (e.symm z) (he z hz)
  have dzY (z : aW) (hz : z ∈ n7) : Ψ (Φ z) = z := by
    dsimp only [Φ, Ψ]
    rw [e.symm_apply_apply, hleft _ (he z hz), e.apply_symm_apply]
  have fJr (z : aW) (hz : z ∈ n7) : Φ (Ψ z) = z := by
    dsimp only [Φ, Ψ]
    rw [e.symm_apply_apply, hright _ (he z hz), e.apply_symm_apply]
  have hΦ (z : aW) (hz : z ∈ n7) : DifferentiableAt ℝ Φ z :=
    e.toContinuousLinearEquiv.differentiableAt.comp z
      (((hφ _ (he z hz)).differentiableAt (by simp)).restrictScalars ℝ |>.comp z
        e.symm.toContinuousLinearEquiv.differentiableAt)
  have hΨ (z : aW) (hz : z ∈ n7) : DifferentiableAt ℝ Ψ z :=
    e.toContinuousLinearEquiv.differentiableAt.comp z
      (((hψ _ (he z hz)).differentiableAt (by simp)).restrictScalars ℝ |>.comp z
        e.symm.toContinuousLinearEquiv.differentiableAt)
  have hs : MeasurableSet n7 := isClosed_closedBall.measurableSet
  have hinj : InjOn Φ n7 := by
    intro x hx y hy hxy
    exact (dzY x hx).symm.trans ((congrArg Ψ hxy).trans (dzY y hy))
  have himage : Φ '' n7 = n7 := by
    apply Subset.antisymm eMb.image_subset
    intro z hz
    exact ⟨Ψ z, fdL hz, fJr z hz⟩
  have gs4 : ∀ᵐ z ∂volume, z ∈ n7 →
      MDifferentiableAt (𝓡 2) (𝓡 3) D.map (Φ z) := by
    let N := {y | y ∈ n7 ∧ ¬MDifferentiableAt (𝓡 2) (𝓡 3) D.map y}
    have hN : volume N = 0 := by
      simpa only [Classical.not_imp, N] using ae_iff.mp D.beY
    have aag : volume (Ψ '' N) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun y hy => (hΨ y hy.1).differentiableWithinAt) hN
    apply ae_iff.mpr
    apply measure_mono_null _ aag
    intro z hz
    have hz' : z ∈ n7 ∧ ¬MDifferentiableAt (𝓡 2) (𝓡 3) D.map (Φ z) :=
      Classical.not_imp.mp hz
    exact ⟨Φ z, ⟨eMb hz'.1, hz'.2⟩, dzY z hz'.1⟩
  have hdensity : agl g (D.map ∘ Φ) =ᵐ[volume.restrict n7]
      fun z => |(fderiv ℝ Φ z).det| • agl g D.map (Φ z) := by
    filter_upwards [(ae_restrict_iff' hs).mpr gs4, ae_restrict_mem hs] with z hDz hz
    exact tZ0 g D.map φ z
      ((hφ _ (he z hz)).differentiableAt (by simp)) hDz
  have hderiv : ∀ z ∈ n7,
      HasFDerivWithinAt Φ (fderiv ℝ Φ z) n7 z :=
    fun z hz => (hΦ z hz).hasFDerivAt.hasFDerivWithinAt
  have aqO : IntegrableOn
      (fun z => |(fderiv ℝ Φ z).det| • agl g D.map (Φ z))
      n7 volume := by
    apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hderiv hinj _).mp
    rw [himage]
    exact zQ
  refine ⟨aqO.congr hdensity.symm, ?_⟩
  calc
    _ = ∫ z in n7,
        |(fderiv ℝ Φ z).det| • agl g D.map (Φ z) :=
      integral_congr_ae hdensity
    _ = ∫ z in Φ '' n7, agl g D.map z :=
      (integral_image_eq_integral_abs_det_fderiv_smul volume hs hderiv hinj _).symm
    _ = _ := by rw [himage]
theorem tZ2 {g : RiemannianMetric 3 M}
    {γ : yW (M := M)} (D : aok g γ)
    (zQ : IntegrableOn (agl g D.map) n7 volume)
    (a b c : q9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ D' : aok g γ, D'.area = D.area ∧
      IntegrableOn (agl g D'.map) n7 volume ∧
      (∫ z in n7, agl g D'.map z) =
        (∫ z in n7, agl g D.map z) ∧
      (D'.reparameterization.inverse a).val = orthonormalBasisOneI.repr 1 ∧
      (D'.reparameterization.inverse b).val = orthonormalBasisOneI.repr (-1) ∧
      ((D'.reparameterization.inverse c).val = orthonormalBasisOneI.repr I ∨
        (D'.reparameterization.inverse c).val = orthonormalBasisOneI.repr (-I)) := by
  let e := orthonormalBasisOneI.repr
  let old := fun z : q9 => e.symm (D.reparameterization.inverse z).val
  have hold : Function.Injective old := by
    intro x y hxy
    apply D.reparameterization.z7.injective
    apply Subtype.ext
    exact e.symm.injective hxy
  have hnorm (z : q9) : ‖old z‖ = 1 := by
    dsimp only [old]
    rw [e.symm.norm_map, (D.reparameterization.inverse z).property]
  obtain ⟨φ, ψ, clq, cQi, cHq, c9J, hleft, hright,
      c8G, eqp, ha, hb, hc⟩ :=
    ooV (hnorm a) (hnorm b) (hnorm c)
      (fun h => hab (hold h)) (fun h => hac (hold h)) (fun h => hbc (hold h))
  let φP := fun z : aW => e (φ (e.symm z))
  let ψP := fun z : aW => e (ψ (e.symm z))
  have fdU (z : aW) : ‖e.symm z‖ = ‖z‖ := e.symm.norm_map z
  have tZ3 : MapsTo φP n7 n7 := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    dsimp only [φP]
    rw [e.norm_map]
    exact clq _ ((fdU z).trans_le (mem_closedBall_zero_iff.mp hz))
  have tZ4 : MapsTo ψP n7 n7 := by
    intro z hz
    apply mem_closedBall_zero_iff.mpr
    dsimp only [ψP]
    rw [e.norm_map]
    exact cQi _ ((fdU z).trans_le (mem_closedBall_zero_iff.mp hz))
  have tZ5 (z : aW) (hz : ‖z‖ = 1) : ‖φP z‖ = 1 := by
    dsimp only [φP]
    rw [e.norm_map]
    exact cHq _ ((fdU z).trans hz)
  have oo1 (z : aW) (hz : ‖z‖ = 1) : ‖ψP z‖ = 1 := by
    dsimp only [ψP]
    rw [e.norm_map]
    exact c9J _ ((fdU z).trans hz)
  have dzY (z : aW) (hz : z ∈ n7) : ψP (φP z) = z := by
    dsimp only [φP, ψP]
    rw [e.symm_apply_apply, hleft _ ((fdU z).trans_le (mem_closedBall_zero_iff.mp hz)),
      e.apply_symm_apply]
  have fJr (z : aW) (hz : z ∈ n7) : φP (ψP z) = z := by
    dsimp only [φP, ψP]
    rw [e.symm_apply_apply, hright _ ((fdU z).trans_le (mem_closedBall_zero_iff.mp hz)),
      e.apply_symm_apply]
  have hφP (z : aW) (hz : z ∈ n7) : Qq ℝ 1 φP z := by
    have h : Qq ℝ 1 φ (e.symm z) :=
      ((c8G _ ((fdU z).trans_le (mem_closedBall_zero_iff.mp hz))).restrict_scalars ℝ).of_le
        (by simp)
    exact e.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (h.comp z e.symm.toContinuousLinearEquiv.contDiff.contDiffAt)
  have hψP (z : aW) (hz : z ∈ n7) : Qq ℝ 1 ψP z := by
    have h : Qq ℝ 1 ψ (e.symm z) :=
      ((eqp _ ((fdU z).trans_le (mem_closedBall_zero_iff.mp hz))).restrict_scalars ℝ).of_le
        (by simp)
    exact e.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (h.comp z e.symm.toContinuousLinearEquiv.contDiff.contDiffAt)
  obtain ⟨D', hmap, aeW, fq⟩ := onZ D ψP φP
    hψP hφP tZ4 tZ3 oo1 tZ5 fJr dzY
  obtain ⟨cOK, heq⟩ := tZ1 D zQ ψ φ
    eqp c8G cQi clq hright hleft
  have yQ (z : q9) : (D'.reparameterization.inverse z).val =
      φP (D.reparameterization.inverse z).val := by
    let w := D'.reparameterization.inverse z
    have hpre : (⟨ψP w, oo1 w w.property⟩ : q9) =
        D.reparameterization.inverse z := by
      apply D.reparameterization.tA.injective
      rw [← fq w, D.reparameterization.z7]
      exact D'.reparameterization.z7 z
    calc
      _ = φP (ψP w) := (fJr w (mem_closedBall_zero_iff.mpr w.property.le)).symm
      _ = _ := congrArg φP (congrArg Subtype.val hpre)
  refine ⟨D', aeW, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap]
    exact cOK
  · rw [hmap]
    exact heq
  · rw [yQ]
    exact congrArg e ha
  · rw [yQ]
    exact congrArg e hb
  · rw [yQ]
    exact hc.imp (congrArg e) (congrArg e)
theorem tZ6 {g : RiemannianMetric 3 M}
    {γ : yW (M := M)}
    (mK : ∀ (D : aok g γ) (ε : ℝ), 0 < ε →
      ∃ D' : aok g γ, D'.area = D.area ∧
        IntegrableOn (agl g D'.map) n7 volume ∧
        (∫ z in n7, agl g D'.map z) ≤ D.area + ε)
    (a b c : q9) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (D : aok g γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D' : aok g γ, D'.area = D.area ∧
      IntegrableOn (agl g D'.map) n7 volume ∧
      (∫ z in n7, agl g D'.map z) ≤ D.area + ε ∧
      (D'.reparameterization.inverse a).val = orthonormalBasisOneI.repr 1 ∧
      (D'.reparameterization.inverse b).val = orthonormalBasisOneI.repr (-1) ∧
      ((D'.reparameterization.inverse c).val = orthonormalBasisOneI.repr I ∨
        (D'.reparameterization.inverse c).val = orthonormalBasisOneI.repr (-I)) := by
  obtain ⟨D₁, tZ7, tZ8, hbound⟩ := mK D ε hε
  obtain ⟨D₂, tZ9, t0a, heq, ha, hb, hc⟩ :=
    tZ2 D₁ tZ8 a b c hab hac hbc
  exact ⟨D₂, tZ9.trans tZ7, t0a, heq.trans_le hbound, ha, hb, hc⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology InnerProductSpace SchwartzMap ContDiff LineDeriv
universe u
namespace PoincareMT.aLT
open bFo
private theorem t0Y {M : Type u} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {S : Set aW}
    (F : atO e S) (θ : 𝓢(aW, ℝ))
    (hc : Qn θ) (hs : tsupport θ ⊆ S) :
    ∃ (U : Lp (Qa ℝ (Fin N)) 2 (volume : Measure aW))
      (D : Fin 2 → Lp (Qa ℝ (Fin N)) 2 (volume : Measure aW)),
      (U =ᵐ[volume] fun z => θ z • e (F.value z)) ∧
      (∀ i, D i =ᵐ[volume] fun z => θ z • F.derivative i z +
        fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) • e (F.value z)) ∧
      ∀ i j (φ : 𝓢(aW, ℝ)),
        ⟪(EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLp (D i),
          φ.toLp 2 volume⟫_ℝ =
          -(∫ z, U z j * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  choose u d hu hd hw using fun j => F.fJi j θ hc hs
  let f (z : aW) := θ z • e (F.value z)
  let g (i : Fin 2) (z : aW) := θ z • F.derivative i z +
    fderiv ℝ θ z (EuclideanSpace.basisFun (Fin 2) ℝ i) • e (F.value z)
  have hf : MemLp f 2 volume :=
    MemLp.of_eval_piLp fun j => (Lp.memLp (u j)).ae_eq (hu j)
  have hg (i : Fin 2) : MemLp (g i) 2 volume :=
    MemLp.of_eval_piLp fun j => (Lp.memLp (d j i)).ae_eq (hd j i)
  let U := hf.toLp f
  let D (i : Fin 2) := (hg i).toLp (g i)
  have r8 (i : Fin 2) (j : Fin N) :
      (EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).compLp (D i) = d j i := by
    apply Lp.ext
    filter_upwards [(EuclideanSpace.proj j : Qa ℝ (Fin N) →L[ℝ] ℝ).coeFn_compLp
      (D i), (hg i).coeFn_toLp, hd j i] with z hz hdz hdj
    rw [hz, hdz, hdj]
    rfl
  refine ⟨U, D, hf.coeFn_toLp, fun i => (hg i).coeFn_toLp, ?_⟩
  intro i j φ
  rw [r8, hw j i φ]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hu j] with z hz hj
  rw [hz, hj]
  rfl
private theorem t0Z (φ : 𝓢(aW, ℝ)) (v : aW) :
    (∫ z, fderiv ℝ φ z v) = 0 := by
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : aW => (1 : ℝ)) (g := φ) (v := v)
    (by simpa +instances only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul] using!
      (integrable_zero aW ℝ volume))
    (by simpa only [one_mul] using (∂_{v} φ).integrable)
    (by simpa only [one_mul] using φ.integrable)
    (fun _ _ => differentiableAt_const 1) (fun _ _ => φ.differentiableAt)
  simpa only [one_mul, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_mul,
    integral_zero, neg_zero] using hi
set_option maxHeartbeats 1600000 in
theorem t00 {M : Type u} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {S : Set aW}
    (F : atO e S) (hS : IsOpen S) (x : aW) {R : ℝ}
    (hR : 0 ≤ R) (hRS : closedBall x R ⊆ S)
    (h : Qa ℝ (Fin N) → ℝ) (hh : Qc ℝ 1 h)
    (C : NNReal) (hbound : ∀ y, ‖fderiv ℝ h y‖ ≤ (C : ℝ))
    (φ : 𝓢(aW, ℝ)) (_hc : Qn φ)
    (hs : tsupport φ ⊆ ball x R) (i : Fin 2) :
    (∫ z in ball x R, φ z * fderiv ℝ h (e (F.value z)) (F.derivative i z)) =
      -(∫ z in ball x R,
        fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i) * h (e (F.value z))) := by
  obtain ⟨θ, hcθ, hsθ, hone⟩ := aqW.eqh hS x hR hRS
  obtain ⟨U, D, hU, hD, aaj⟩ := t0Y F θ hcθ hsθ
  let b := EuclideanSpace.basisFun (Fin 2) ℝ i
  let h0 (y : Qa ℝ (Fin N)) := h y - h 0
  have hDh (y : Qa ℝ (Fin N)) : fderiv ℝ h0 y = fderiv ℝ h y := by
    exact fderiv_sub_const (h 0)
  obtain ⟨V, W, hV, hW, hw⟩ := t0J U (D i) b (aaj i) h0
    (hh.sub contDiff_const) (sub_self _) C (fun y => by rw [hDh]; exact hbound y)
  have crm (z : aW) (hz : z ∉ ball x R) : φ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hm => hz (hs hm))
  have oph (z : aW) (hz : z ∉ ball x R) : fderiv ℝ φ z b = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ (fun hm => hz (hs hm)), zero_apply]
  have hleft : (fun z => W z * φ z) =ᵐ[volume]
      fun z => φ z * fderiv ℝ h (e (F.value z)) (F.derivative i z) := by
    filter_upwards [hW, hU, hD i] with z hwz huz hdz
    by_cases hz : z ∈ ball x R
    · rw [hwz, huz, hdz, (hone z (ball_subset_closedBall hz)).2.1,
        (hone z (ball_subset_closedBall hz)).2.2]
      simp only [one_smul, zero_apply, zero_smul, add_zero, hDh, mul_comm]
    · rw [crm z hz, mul_zero, zero_mul]
  have hright : (fun z => V z * fderiv ℝ φ z b) =ᵐ[volume]
      fun z => (h (e (F.value z)) - h 0) * fderiv ℝ φ z b := by
    filter_upwards [hV, hU] with z hvz huz
    by_cases hz : z ∈ ball x R
    · rw [hvz, huz, (hone z (ball_subset_closedBall hz)).2.1, one_smul]
    · rw [oph z hz, mul_zero, mul_zero]
  have t01 : Integrable
      (fun z => (h (e (F.value z)) - h 0) * fderiv ℝ φ z b) volume :=
    ((Lp.memLp V).integrable_mul ((∂_{b} φ).memLp 2 volume)).congr hright
  have k4n : Integrable (fun z => h 0 * fderiv ℝ φ z b) volume :=
    (∂_{b} φ).integrable.const_mul (h 0)
  have b0v : (∫ z, fderiv ℝ φ z b * h (e (F.value z))) =
      ∫ z, (h (e (F.value z)) - h 0) * fderiv ℝ φ z b := by
    calc
      _ = ∫ z, (h (e (F.value z)) - h 0) * fderiv ℝ φ z b +
          h 0 * fderiv ℝ φ z b := integral_congr_ae (ae_of_all _ fun z => by ring)
      _ = _ := by
        rw [integral_add t01 k4n, integral_const_mul, t0Z,
          mul_zero, add_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    rw [crm z hz, zero_mul])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    rw [oph z hz, zero_mul])]
  have hwφ := hw φ
  rw [bLz] at hwφ
  rw [integral_congr_ae hleft, integral_congr_ae hright] at hwφ
  rw [b0v]
  exact hwφ
def gs0 {M : Type u} {N K : ℕ}
    {e : M → Qa ℝ (Fin N)} {S : Set aW}
    (F : atO e S) (hS : IsOpen S) (x : aW) {R : ℝ}
    (hR : 0 ≤ R) (hRS : closedBall x R ⊆ S)
    (h : Qa ℝ (Fin N) → Qa ℝ (Fin K))
    (hh : Qc ℝ 1 h) (C : NNReal)
    (hbound : ∀ y, ‖fderiv ℝ h y‖ ≤ (C : ℝ)) :
    atO (fun y : Qa ℝ (Fin K) => y) (ball x R) where
  value z := h (e (F.value z))
  derivative i z := fderiv ℝ h (e (F.value z)) (F.derivative i z)
  bmw T hT hTS := by
    let : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr hT.measure_lt_top.ne
    have zO : LipschitzWith C h := lipschitzWith_of_nnnorm_fderiv_le
      (hh.differentiable one_ne_zero) (fun y => hbound y)
    have t02 : LipschitzWith C (fun y => h y - h 0) := by
      intro y z
      simpa only [edist_sub_right] using zO y z
    have hf := F.bmw T hT (hTS.trans (ball_subset_closedBall.trans hRS))
    have hh0 := t02.comp_memLp (sub_self _) hf
    exact (hh0.add (memLp_const (h 0))).ae_eq
      (ae_of_all _ fun z => sub_add_cancel (h (e (F.value z))) (h 0))
  a0B i T hT hTS := by
    have hf := F.bmw T hT (hTS.trans (ball_subset_closedBall.trans hRS))
    have hd := F.a0B i T hT (hTS.trans (ball_subset_closedBall.trans hRS))
    exact hd.h5M
      ((hh.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hf.1)
      (ae_of_all _ fun z => hbound _)
  aUg φ hc hs i j := by
    let pr : Qa ℝ (Fin K) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hp : Qc ℝ 1 (fun y => h y j) := pr.contDiff.comp hh
    have hd (y : Qa ℝ (Fin N)) :
        fderiv ℝ (fun y => h y j) y = pr.comp (fderiv ℝ h y) :=
      (pr.hasFDerivAt.comp y (hh.differentiable one_ne_zero y).hasFDerivAt).fderiv
    have hb (y : Qa ℝ (Fin N)) :
        ‖fderiv ℝ (fun y => h y j) y‖ ≤ ((‖pr‖₊ * C : NNReal) : ℝ) := by
      rw [hd, NNReal.coe_mul]
      exact (pr.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _))
    have hw := t00 F hS x hR hRS (fun y => h y j) hp (‖pr‖₊ * C) hb
      φ hc hs i
    simpa only [hd, ContinuousLinearMap.comp_apply, pr, EuclideanSpace.proj, PiLp.proj_apply]
      using hw
end PoincareMT.aLT
end
end
section
open Set MeasureTheory Filter
open scoped Topology SchwartzMap LineDeriv InnerProductSpace ContDiff intervalIntegral
namespace PoincareMT
noncomputable def cHr (test : 𝓢(aW, ℝ)) :
    Lp ℝ 2 (volume.restrict n7) :=
  ((test.memLp 2 volume).restrict n7).toLp test
noncomputable def b5r (test : 𝓢(aW, ℝ)) (i : Fin 2) (θ : ℝ) : ℝ :=
  test (Proofs.lT.lO θ) * Proofs.lT.lO θ i
private theorem opp (test : 𝓢(aW, ℝ)) (i : Fin 2) :
    MemLp (b5r test i) 2
      (volume.restrict (Icc (-Real.pi) Real.pi)) := by
  have hc : Ql (b5r test i) :=
    (test.continuous.comp Proofs.lT.aDi.continuous).mul
      ((contDiff_euclidean.mp Proofs.lT.aDi i).continuous)
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
noncomputable def d6c (test : 𝓢(aW, ℝ)) (i : Fin 2) :
    Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi)) :=
  (opp test i).toLp (b5r test i)
def bvq (u : Lp ℝ 2 (volume.restrict n7))
    (d : Fin 2 → Lp ℝ 2 (volume.restrict n7))
    (b : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))) : Prop :=
  ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2),
    ⟪d i, cHr test⟫_ℝ +
      ⟪u, cHr (∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test)⟫_ℝ =
        ⟪b, d6c test i⟫_ℝ
theorem h5C
    {u : ℕ → Lp ℝ 2 (volume.restrict n7)}
    {u0 : Lp ℝ 2 (volume.restrict n7)}
    {d : ℕ → Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {d0 : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : ℕ → Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))}
    {b0 : Lp ℝ 2 (volume.restrict (Icc (-Real.pi) Real.pi))}
    (htrace : ∀ n, bvq (u n) (d n) (b n))
    (hu : Tendsto u atTop (𝓝 u0))
    (hd : ∀ i v, Tendsto (fun n => ⟪d n i, v⟫_ℝ) atTop (𝓝 ⟪d0 i, v⟫_ℝ))
    (hb : Tendsto b atTop (𝓝 b0)) : bvq u0 d0 b0 := by
  intro test i
  have hleft := (hd i (cHr test)).add
    (hu.inner (tendsto_const_nhds (x :=
      cHr (∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test))))
  have hright : Tendsto (fun n => ⟪b n, d6c test i⟫_ℝ)
      atTop (𝓝 ⟪b0, d6c test i⟫_ℝ) := hb.inner tendsto_const_nhds
  exact tendsto_nhds_unique hleft (hright.congr fun n => (htrace n test i).symm)
private theorem t1J (f : aW → ℝ) (hf : Qc ℝ 1 f)
    (test : 𝓢(aW, ℝ)) (i : Fin 2) :
    (∫ z in n7, fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i) * test z +
      f z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        ∫ θ in (-Real.pi)..Real.pi,
          f (Proofs.lT.lO θ) * b5r test i θ := by
  let B := EuclideanSpace.basisFun (Fin 2) ℝ
  let X := fun z : aW => (f z * test z) • B i
  have hX : Qc ℝ 1 X := (hf.mul (test.smooth 1)).smul contDiff_const
  have hdiv (z : aW) :
      (∑ j : Fin 2, inner ℝ (fderiv ℝ X z (B j)) (B j)) =
        fderiv ℝ f z (B i) * test z + f z * fderiv ℝ test z (B i) := by
    have hd := ((hf.differentiable one_ne_zero z).hasFDerivAt.mul
      (test.differentiableAt (x := z)).hasFDerivAt).smul_const (B i)
    change (∑ j : Fin 2, inner ℝ (fderiv ℝ (fun w => (f w * test w) • B i) z
      (B j)) (B j)) = _
    erw [hd.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, real_inner_smul_left]
    rw [Finset.sum_eq_single i]
    · simp only [B.inner_eq_one, mul_one, add_apply, smul_apply, smul_eq_mul]
      ring
    · intro j _ hji
      rw [B.inner_eq_zero (Ne.symm hji), mul_zero]
    · simp
  calc
    _ = ∫ z in n7, ∑ j : Fin 2,
        inner ℝ (fderiv ℝ X z (B j)) (B j) := by
      apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
      intro z _
      exact (hdiv z).symm
    _ = ∫ θ in (-Real.pi)..Real.pi,
        inner ℝ (X (Proofs.lT.lO θ)) (Proofs.lT.lO θ) :=
      k3c X (fun _ _ => hX.contDiffAt)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [X, real_inner_smul_left, B, EuclideanSpace.basisFun_inner,
        b5r]
      ring
theorem js1 (f : aW → ℝ) (hf : Qc ℝ 1 f)
    (aCX : MemLp f 2 (volume.restrict n7))
    (dPu : ∀ i : Fin 2, MemLp
      (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) 2
        (volume.restrict n7))
    (d59 : MemLp (fun θ => f (Proofs.lT.lO θ)) 2
      (volume.restrict (Icc (-Real.pi) Real.pi))) :
    bvq (aCX.toLp f)
      (fun i => (dPu i).toLp
        (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
      (d59.toLp (fun θ => f (Proofs.lT.lO θ))) := by
  intro test i
  have af3 := (test.memLp 2 volume).restrict n7
  have dzR := ((∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test).memLp 2 volume).restrict
    n7
  have hleft : ⟪(dPu i).toLp
        (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i)),
      cHr test⟫_ℝ =
      ∫ z in n7, fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i) * test z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(dPu i).coeFn_toLp, af3.coeFn_toLp] with z hz ht
    simp only [hz, cHr, ht, Real.inner_apply]
  have hright : ⟪aCX.toLp f,
      cHr (∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test)⟫_ℝ =
      ∫ z in n7, f z * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [aCX.coeFn_toLp, dzR.coeFn_toLp] with z hz ht
    simp only [hz, cHr, ht, Real.inner_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have fq : ⟪d59.toLp (fun θ => f (Proofs.lT.lO θ)),
      d6c test i⟫_ℝ =
      ∫ θ in (-Real.pi)..Real.pi,
        f (Proofs.lT.lO θ) * b5r test i θ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    apply integral_congr_ae
    filter_upwards [d59.coeFn_toLp, (opp test i).coeFn_toLp] with θ hθ ht
    simp only [hθ, d6c, ht, Real.inner_apply]
  have hDI : IntegrableOn (fun z => f z *
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) n7 volume := by
    have h := aCX.integrable_mul dzR
    change Integrable (fun z => f z * (∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test) z)
      (volume.restrict n7) at h
    simpa only [IntegrableOn, SchwartzMap.lineDerivOp_apply_eq_fderiv] using h
  have hLI : IntegrableOn (fun z =>
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i) * test z) n7 volume :=
    (dPu i).integrable_mul af3
  rw [hleft, hright, fq]
  exact (integral_add hLI hDI).symm.trans (t1J f hf test i)
end PoincareMT
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qh (𝓡 3) ∞ M]
  {a b : ℝ} (F : bY 3 M (Set.Icc a b))
noncomputable def cQh (s A t : ℝ) : ℝ :=
  aVD F 0 t +
    Real.exp ((∫ r in a..s, aSJ F r / 2) -
      (∫ r in a..t, aSJ F r / 2)) *
        (A - aVD F 0 s)
@[simp] theorem ae0y (s A : ℝ) :
    cQh F s A s = A := by
  simp [cQh]
theorem k3k (s A B t : ℝ) :
    cQh F s A t - aVD F B t =
      Real.exp ((∫ r in a..s, aSJ F r / 2) -
        (∫ r in a..t, aSJ F r / 2)) *
          (A - aVD F B s) := by
  let P : ℝ → ℝ := fun t => ∫ r in a..t, aSJ F r / 2
  have hs := onD F B 0 s
  have ht := onD F B 0 t
  have hexp : Real.exp (P s - P t) * Real.exp (-P s) = Real.exp (-P t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold cQh
  change aVD F 0 t + Real.exp (P s - P t) *
    (A - aVD F 0 s) - aVD F B t = _
  linear_combination Real.exp (P s - P t) * hs - ht + B * hexp
@[simp] theorem ae0z (A t : ℝ) :
    cQh F a A t = aVD F A t := by
  have h := k3k F a A A t
  rw [ok3, sub_self, mul_zero] at h
  exact sub_eq_zero.mp h
theorem tWt
    (compact : Qr (Set.univ : Set M)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun t => ∫ r in a..t, aSJ F r / 2)
      (aSJ F t / 2) (Set.Icc a b) t := by
  have hq := (k3l F compact).div_const 2
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hq.mono (Set.uIcc_subset_Icc ha ht)).intervalIntegrable)
    (hq.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hq t ht)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
noncomputable def jsr (g : RiemannianMetric n M)
    (f : aW → M) (hf : Qt (𝓡 2) (𝓡 n) 1 f)
    {c0 c1 : ℝ → M}
    (aDY : ∀ x s, f (g8 (x + c9) s) = f (g8 x s))
    (jG : ∀ x, f (g8 x 0) = c0 x)
    (j4 : ∀ x, f (g8 x 1) = c1 x) : agw g c0 c1 := by
  let bound := tWg g hf
    gsY tVQ
  exact {
    map := f
    d54 := hf.continuous.continuousOn
    periodic := aDY
    bFl := jG
    bLx := j4
    axD := Classical.choose bound
    aLK := (Classical.choose_spec bound).1
    dme := (Classical.choose_spec bound).2
    beY := Filter.Eventually.of_forall
      (fun _ _ => hf.mdifferentiableAt one_ne_zero)
    a2y := (tV3 g hf).continuousOn.integrableOn_compact
      gsY
  }
@[simp] theorem ae0x (g : RiemannianMetric n M)
    (f : aW → M) (hf : Qt (𝓡 2) (𝓡 n) 1 f) {c0 c1 : ℝ → M}
    (hp : ∀ x s, f (g8 (x + c9) s) = f (g8 x s))
    (h0 : ∀ x, f (g8 x 0) = c0 x) (h1 : ∀ x, f (g8 x 1) = c1 x) :
    (jsr g f hf hp h0 h1).map = f := rfl
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qh (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
theorem t75 (V : cln F)
    (C : bmm V.flow.geometry Gamma zeta)
    (E : dPD V.flow.geometry C)
    {s eta : ℝ} (jh : 0 < eta) (has : a ≤ s) (hsb : s < b)
    (hgrowth : Real.exp (V.flow.geometry.K2 * (b - s)) < 4 / 3) :
    ∃ mu : ℝ, 0 < mu ∧
      ∀ circumference (h : 0 < circumference), circumference < 1 →
        ∀ z w : abk,
          ∀ A : agw ((V.flow.geometry.product circumference h).flow.metric a)
            (aOo (V.flow.geometry.product circumference h)
              (qo (C.approximation.family z)))
            (aOo (V.flow.geometry.product circumference h)
              (qo (C.approximation.family w))), A.area < mu →
          (∀ t ∈ Set.Icc s b, aik (V.flow.geometry.product circumference h).flow
            ((C.solutions circumference h).curve w) t < eta / 2) →
          ayZ (F.metric b)
            ((C.solutions circumference h).projected ⟨b, ⟨has.trans hsb.le, le_rfl⟩⟩ z) < eta := by
  let G := V.flow.geometry
  let jt5 := (cr1 (F.metric a) Gamma + 1) * Real.exp (G.K2 * (b - a))
  let B := (|jt5| + 1) / (b - s)
  have hB : 0 < B := div_pos (by positivity) (sub_pos.mpr hsb)
  have fdi : B * (b - s) = |jt5| + 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hsb.ne')
  have ko : jt5 / B < b - s := by
    apply (div_lt_iff₀ hB).mpr
    nlinarith [le_abs_self jt5]
  let r := min (eta / 2) (((1 / 400 : ℝ) ^ 2) / B)
  have hr : 0 < r := lt_min (half_pos jh) (div_pos (by norm_num) hB)
  have boA : r ≤ eta / 2 := min_le_left _ _
  have hrB : r * B ≤ (1 / 400 : ℝ) ^ 2 :=
    (le_div_iff₀ hB).mp (min_le_right _ _)
  obtain ⟨epsilon, hepsilon, mK⟩ := V.flow.ckY_comparison (by norm_num) r hr
  let mu := epsilon / (2 * Real.exp (5 * G.K0 * (b - a)))
  have hmu : 0 < mu := div_pos hepsilon (mul_pos (by norm_num) (Real.exp_pos _))
  have ap3 : Real.exp (5 * G.K0 * (b - a)) * mu < epsilon := by
    dsimp [mu]
    field_simp
    linarith
  refine ⟨mu, hmu, ?_⟩
  intro circumference h hlt z w A hA tO
  let S := C.solutions circumference h
  let P := G.product circumference h
  have hb : b ∈ Set.Icc a b := ⟨has.trans hsb.le, le_rfl⟩
  obtain ⟨t, ht, zQ⟩ := M65.t59 has hsb le_rfl
    (or9 C circumference h z)
    (osa C E circumference h z)
    (osb C E circumference h hlt z) hB ko
  have htopen : t ∈ Set.Ioo a b := ⟨has.trans_lt ht.1, ht.2⟩
  have bdF := Set.Ioo_subset_Icc_self htopen
  by_contra t8x
  have yP : eta ≤ aik P.flow (S.curve z) b :=
    (le_of_not_gt t8x).trans (t8y S ⟨b, hb⟩ z)
  have uj : 0 ≤ aik P.flow (S.curve z) t :=
    intervalIntegral.integral_nonneg_of_forall (by unfold c9; positivity)
      (oY.aPJ P.flow (S.curve z) t)
  have hexp : Real.exp (G.K2 * (b - t)) ≤ Real.exp (G.K2 * (b - s)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1.le b) G.nonnegative.2.2
  have yI := (E.fIs circumference h z).joK
    t b bdF hb ht.2.le
  have abo : 3 / 4 * eta ≤ aik P.flow (S.curve z) t := by
    have j4 := yI.trans
      (mul_le_mul_of_nonneg_left (hexp.trans hgrowth.le) uj)
    nlinarith
  have t8z := osd P.flow (S.curve z) (S.shrinking z)
    htopen hr.le (by norm_num : (0 : ℝ) ≤ 1 / 400) zQ hrB
  obtain ⟨At, hAt⟩ := t7Z S V.flow.evolution z w hmu ap3 A hA
    ⟨t, bdF⟩
  have acM := mK circumference h t bdF
    (fun x => S.curve z x t) (fun x => S.curve w x t)
    ((S.shrinking z).periodic t bdF) ((S.shrinking w).periodic t bdF)
    ((S.shrinking z).wA_regular t bdF) ((S.shrinking w).wA_regular t bdF)
    (S.ckY z t bdF) (S.ckY w t bdF)
    (by change r ≤ aik P.flow (S.curve z) t; linarith)
    (fun alpha beta hab aam hlen =>
      (t8z alpha beta hab aam hlen).trans_lt (by norm_num)) At hAt
  have cak := tO t ⟨ht.1.le, ht.2.le⟩
  change 3 / 4 * aik P.flow (S.curve z) t ≤ aik P.flow (S.curve w) t at acM
  nlinarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open PoincareMT.jqJ
open scoped ContDiff Topology
theorem tI7
    {E : Type*} [Qv E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {q R : ℝ → ℝ → E}
    (oD : ∀ t ∈ Icc 0 T, Qc ℝ ∞ (q t))
    (qO : ∀ k : ℕ, Qi
      (fun z : ℝ × ℝ => iteratedDeriv k (q z.1) z.2) (Icc 0 T ×ˢ univ))
    (anz : ∀ t ∈ Icc 0 T, ∀ x,
      q t x = q 0 x + ∫ r in 0..t, R r x)
    (hsource : ∀ m : ℕ, ∃ Φ : (ℝ × (E × (E × E))) → E,
      Qc ℝ m Φ ∧ ∀ t ∈ Icc 0 T, ∀ x,
        R t x = Φ (t, (q t x, (deriv (q t) x, iteratedDeriv 2 (q t) x)))) :
    Qo ℝ ∞ (Function.uncurry q) (Icc 0 T ×ˢ univ) := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ univ
  let Q (k : ℕ) (t x : ℝ) := iteratedDeriv k (q t) x
  let P (t x : ℝ) := (t, (q t x, (deriv (q t) x, iteratedDeriv 2 (q t) x)))
  have hQs (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : Qc ℝ ∞ (Q k t) := by
    induction k with
    | zero => simpa only [Q, iteratedDeriv_zero] using oD t ht
    | succ k ih =>
      change ContDiff ℝ ∞ (iteratedDeriv (k + 1) (q t))
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2
  have hQd (k : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
      Qk (Q k t) (Q (k + 1) t x) x := by
    dsimp only [Q]
    rw [iteratedDeriv_succ]
    exact ((oD t ht).differentiable_iteratedDeriv k
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k) x).hasDerivAt
  have hPs (t : ℝ) (ht : t ∈ Icc 0 T) : Qc ℝ ∞ (P t) := by
    have fO : Qc ℝ ∞ (deriv (q t)) := by
      simpa only [Q, iteratedDeriv_one] using hQs 1 t ht
    exact contDiff_const.prodMk ((oD t ht).prodMk (fO.prodMk (hQs 2 t ht)))
  have hRs (t : ℝ) (ht : t ∈ Icc 0 T) : Qc ℝ ∞ (R t) := by
    apply contDiff_infty.mpr
    intro m
    obtain ⟨Φ, hΦ, heq⟩ := hsource m
    have hP : Qc ℝ m (P t) := (hPs t ht).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
    have he : R t = Φ ∘ P t := funext (heq t ht)
    rw [he]
    exact hΦ.comp hP
  have b0y (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : iteratedDeriv j (P t) =
      fun x => (iteratedDeriv j (fun _ : ℝ => t) x,
        (Q j t x, (Q (j + 1) t x, Q (j + 2) t x))) := by
    induction j with
    | zero =>
      funext x
      simp only [iteratedDeriv_zero, P, Q, zero_add, iteratedDeriv_one]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have hc : Qc ℝ ∞ (fun _ : ℝ => t) := contDiff_const
      have hd := (hc.differentiable_iteratedDeriv j
        (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j) x).hasDerivAt
      have hp := hd.prodMk ((hQd j t ht x).prodMk
        ((hQd (j + 1) t ht x).prodMk (hQd (j + 2) t ht x)))
      simpa only [iteratedDeriv_succ, Nat.add_assoc] using hp.deriv
  have h09 (m : ℕ) (hQ : ∀ j : ℕ, Qo ℝ m
      (fun z : ℝ × ℝ => Q j z.1 z.2) S) (k : ℕ) :
      Qo ℝ m (fun z : ℝ × ℝ => iteratedDeriv k (R z.1) z.2) S := by
    obtain ⟨Φ, hΦ, heq⟩ := hsource (m + k)
    have h1g (j : ℕ) : Qo ℝ m
        (fun z : ℝ × ℝ => iteratedDeriv j (P z.1) z.2) S := by
      have hconst : Qo ℝ m
          (fun z : ℝ × ℝ => iteratedDeriv j (fun _ : ℝ => z.1) z.2) S := by
        by_cases hj : j = 0
        · simpa only [iteratedDeriv_const, hj, if_true] using
            (contDiffOn_fst : Qo ℝ m (Prod.fst : ℝ × ℝ → ℝ) S)
        · simpa only [iteratedDeriv_const, hj, if_false] using
            (contDiffOn_const : Qo ℝ m (fun _ : ℝ × ℝ => (0 : ℝ)) S)
      apply (hconst.prodMk ((hQ j).prodMk ((hQ (j + 1)).prodMk (hQ (j + 2))))).congr
      intro z hz
      exact congrFun (b0y j z.1 hz.1) z.2
    have hcomp := oiN
      (S := S) (f := fun z : ℝ × ℝ => P z.1) (x := Prod.snd)
      isOpen_univ (n := (m : ℕ∞)) (m := ((m + k : ℕ) : ℕ∞)) (k := k)
      (by simp) hΦ.contDiffOn
      (fun z hz => (hPs z.1 hz.1).contDiffAt) (fun _ _ => mem_univ _) h1g
    apply hcomp.congr
    intro z hz
    have he : R z.1 = Φ ∘ P z.1 := funext (heq z.1 hz.1)
    rw [he]
  have hRc (k : ℕ) : Qi
      (fun z : ℝ × ℝ => iteratedDeriv k (R z.1) z.2) S :=
    (h09 0 (fun j => contDiffOn_zero.mpr (qO j)) k).continuousOn
  have hprim := oiO hT.le oD hRs hRc anz
  let Qp (k : ℕ) (x : ℝ) : C(Icc (0 : ℝ) T, E) :=
    ⟨fun t => Q k t x, (qO k).comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun t => ⟨t.2, mem_univ _⟩)⟩
  have tK9 (k : ℕ) : Ql (Qp k) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (qO k).comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
      (fun z => ⟨z.2.2, mem_univ _⟩)
  have tLa (k : ℕ) (x : ℝ) : Qk (Qp k) (Qp (k + 1) x) x :=
    gra isOpen_univ (Qp k) (Qp (k + 1)) (mem_univ x)
      (tK9 (k + 1)).continuousAt (fun y _ t => hQd k t t.2 y)
  have hQt (k : ℕ) (x t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => Qp k x (projIcc 0 T hT.le s))
        (iteratedDeriv k (R t) x) (Icc 0 T) t := by
    let Rp : C(Icc (0 : ℝ) T, E) :=
      ⟨fun r => iteratedDeriv k (R r) x, (hRc k).comp_continuous
        (continuous_subtype_val.prodMk continuous_const) (fun r => ⟨r.2, mem_univ _⟩)⟩
    have hd := (oiP hT.le Rp ht).const_add (Q k 0 x)
    apply hd.congr_of_mem _ ht
    intro s hs
    rw [projIcc_of_mem _ hs, IccExtend_of_mem hT.le _ hs, oiQ]
    change Q k s x = Q k 0 x + ∫ r in 0..s, IccExtend hT.le Rp r
    dsimp only [Q]
    rw [(hprim k).1 s hs x]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs.1] at hr
    rw [IccExtend_of_mem hT.le Rp ⟨hr.1, hr.2.trans hs.2⟩]
    rfl
  let D (k : ℕ) (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.toSpanSingleton ℝ (iteratedDeriv k (R z.1) z.2)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (Q (k + 1) z.1 z.2))
  have hdiff (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ S) :
      HasFDerivWithinAt (fun w : ℝ × ℝ => Q k w.1 w.2) (D k z) S z := by
    have hd := oiR (projIcc 0 T hT.le) continuous_projIcc
      (Qp k) (ContinuousLinearMap.toSpanSingleton ℝ (Qp (k + 1) z.2))
      (iteratedDeriv k (R z.1) z.2) (tLa k z.2).hasFDerivAt (hQt k z.2 z.1 hz.1)
    have hmap : ((ContinuousLinearMap.toSpanSingleton ℝ
        (iteratedDeriv k (R z.1) z.2)).coprod
        ((ContinuousMap.evalCLM ℝ (projIcc 0 T hT.le z.1)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (Qp (k + 1) z.2)))) = D k z := by
      apply ContinuousLinearMap.ext
      intro v
      change v.1 • iteratedDeriv k (R z.1) z.2 +
        v.2 • Q (k + 1) (projIcc 0 T hT.le z.1) z.2 =
          v.1 • iteratedDeriv k (R z.1) z.2 + v.2 • Q (k + 1) z.1 z.2
      rw [projIcc_of_mem _ hz.1]
    rw [hmap] at hd
    have heq : EqOn (fun w : ℝ × ℝ => Q k w.1 w.2)
        (fun w : ℝ × ℝ => Qp k w.2 (projIcc 0 T hT.le w.1)) S := by
      intro w hw
      change Q k w.1 w.2 = Q k (projIcc 0 T hT.le w.1) w.2
      rw [projIcc_of_mem _ hw.1]
    exact hd.congr' heq hz
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hall : ∀ m : ℕ, ∀ k : ℕ,
      Qo ℝ m (fun z : ℝ × ℝ => Q k z.1 z.2) S := by
    intro m
    induction m with
    | zero => exact fun k => contDiffOn_zero.mpr (qO k)
    | succ m ih =>
      intro k
      have hD : Qo ℝ m (D k) S := by
        apply contDiffOn_clm_apply.mpr
        intro v
        change ContDiffOn ℝ m (fun z : ℝ × ℝ =>
          v.1 • iteratedDeriv k (R z.1) z.2 + v.2 • Q (k + 1) z.1 z.2) S
        exact ((h09 m ih k).const_smul v.1).add ((ih (k + 1)).const_smul v.2)
      have hs := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS).mpr
        ⟨by simp, D k, hD, hdiff k⟩
      simpa only [Nat.cast_add, Nat.cast_one] using hs
  apply contDiffOn_infty.mpr
  intro m
  simpa only [Q, iteratedDeriv_zero, Function.uncurry_def, S] using hall m 0
end
section
open Set PoincareMT.u9
open scoped Topology ContDiff intervalIntegral
universe u
variable {E : Type u} [Qv E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {tau s : ℝ}
theorem og9
    (hts : tau < s) {U : Set E} (hU : IsOpen U)
    (A : (ℝ × E) × (E × E) → ℝ) (B : (ℝ × E) × (E × E) → E)
    (hA : Qo ℝ ∞ A ((Icc tau s ×ˢ U) ×ˢ univ))
    (hB : Qo ℝ ∞ B ((Icc tau s ×ˢ U) ×ˢ univ))
    (q : ℝ → ℝ → E) (v : ℝ → ℝ → ℝ) (r : ℕ → ℝ → ℝ → E) (v0 : ℝ)
    (hq : Qi (fun z : ℝ × ℝ => q z.1 z.2) (univ ×ˢ Icc tau s))
    (hr : ∀ i, Qi (fun z : ℝ × ℝ => r i z.1 z.2) (univ ×ˢ Icc tau s))
    (anG : ∀ x, ∀ t ∈ Icc tau s, q x t ∈ U)
    (hv : ∀ x, ∀ t ∈ Icc tau s, v x t = v0 * Real.exp
      (-∫ u in tau..t, A ((u, q x u), (r 0 x u, r 1 x u))))
    (cG7 : ∀ t ∈ Icc tau s, ∀ x,
      Qk (fun y => q y t) (v x t • r 0 x t) x)
    (h1j : ∀ i, ∀ t ∈ Icc tau s, ∀ x, Qk (fun y => r i y t)
      (v x t • (B ((t, q x t), (r 0 x t, r i x t)) + r (i + 1) x t)) x) :
    ∃ (Q : ℝ → C(Icc tau s, E)) (V : ℝ → C(Icc tau s, ℝ))
      (R : ℕ → ℝ → C(Icc tau s, E)),
      (∀ x (t : Icc tau s), Q x t = q x t) ∧
      (∀ x (t : Icc tau s), V x t = v x t) ∧
      (∀ i x (t : Icc tau s), R i x t = r i x t) ∧
      Qc ℝ ∞ Q ∧ Qc ℝ ∞ V ∧ ∀ i, Qc ℝ ∞ (R i) := by
  let C := Icc tau s
  let Q : ℝ → C(C, E) := fun x => ⟨fun t => q x t,
    hq.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun t => ⟨mem_univ _, t.property⟩)⟩
  let R : ℕ → ℝ → C(C, E) := fun i x => ⟨fun t => r i x t,
    (hr i).comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun t => ⟨mem_univ _, t.property⟩)⟩
  have hQc : Ql Q := ContinuousMap.continuous_of_continuous_uncurry Q
    (hq.comp_continuous (f := fun z : ℝ × C => (z.1, z.2.val))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ _, z.2.property⟩))
  have hRc (i : ℕ) : Ql (R i) := ContinuousMap.continuous_of_continuous_uncurry (R i)
    ((hr i).comp_continuous (f := fun z : ℝ × C => (z.1, z.2.val))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ _, z.2.property⟩))
  let O : Set (E × (E × E)) := U ×ˢ univ
  let A' : ℝ × (E × (E × E)) → ℝ := fun z => A ((z.1, z.2.1), z.2.2)
  let B' : ℝ × (E × (E × E)) → E := fun z => B ((z.1, z.2.1), z.2.2)
  have hpair : Qc ℝ ∞
      (fun z : ℝ × (E × (E × E)) => ((z.1, z.2.1), z.2.2)) := by fun_prop
  have hA' : Qo ℝ ∞ A' (C ×ˢ O) :=
    hA.comp hpair.contDiffOn (fun z hz => ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  have hB' : Qo ℝ ∞ B' (C ×ˢ O) :=
    hB.comp hpair.contDiffOn (fun z hz => ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  obtain ⟨tLo, tLp, tLq⟩ := oiS
    (uniqueDiffOn_Icc hts) (hU.prod isOpen_univ) A' hA'
  obtain ⟨tLr, gr6, tLs⟩ := oiS
    (uniqueDiffOn_Icc hts) (hU.prod isOpen_univ) B' hB'
  let Lq : E →L[ℝ] E × (E × E) := ContinuousLinearMap.inl ℝ E (E × E)
  let Lp : E →L[ℝ] E × (E × E) :=
    (ContinuousLinearMap.inr ℝ E (E × E)).comp (ContinuousLinearMap.inl ℝ E E)
  let Lh : E →L[ℝ] E × (E × E) :=
    (ContinuousLinearMap.inr ℝ E (E × E)).comp (ContinuousLinearMap.inr ℝ E E)
  let J : ℕ → ℝ → C(C, E × (E × E)) := fun i x =>
    Lq.compLeftContinuous ℝ C (Q x) + Lp.compLeftContinuous ℝ C (R 0 x) +
      Lh.compLeftContinuous ℝ C (R i x)
  have aPL (i : ℕ) (x : ℝ) (t : C) :
      J i x t = (q x t, (r 0 x t, r i x t)) := by
    change ((q x t, (0, 0)) : E × (E × E)) +
      ((0, (r 0 x t, 0)) : E × (E × E)) +
      ((0, (0, r i x t)) : E × (E × E)) = _
    simp only [Prod.mk_add_mk, zero_add, add_zero]
  have jqP (i : ℕ) (x : ℝ) : range (J i x) ⊆ O := by
    rintro z ⟨t, rfl⟩
    rw [aPL]
    exact ⟨anG x t t.property, mem_univ _⟩
  let gr7 : ℝ → C(C, ℝ) := fun x => tLo (J 1 x)
  let h1m : ℕ → ℝ → C(C, E) := fun i x => tLr (J i x)
  have tLt (x : ℝ) (t : C) :
      gr7 x t = A ((t.val, q x t), (r 0 x t, r 1 x t)) := by
    rw [tLq (J 1 x) (jqP 1 x) t]
    change A ((t.val, (J 1 x t).1), (J 1 x t).2) = _
    rw [aPL]
  have tLu (i : ℕ) (x : ℝ) (t : C) :
      h1m i x t = B ((t.val, q x t), (r 0 x t, r i x t)) := by
    rw [tLs (J i x) (jqP i x) t]
    change B ((t.val, (J i x t).1), (J i x t).2) = _
    rw [aPL]
  let P : C(C, ℝ) →L[ℝ] C(C, ℝ) :=
    PoincareMT.k6.clc ⟨tau, le_rfl, hts.le⟩
  let k0f : C(ℝ, ℝ) := ⟨Real.exp, Real.continuous_exp⟩
  let V : ℝ → C(C, ℝ) := fun x => v0 • k0f.comp (-P (gr7 x))
  have dOH : Qc ℝ ∞ (fun f : C(C, ℝ) => k0f.comp f) :=
    hV6 C k0f Real.contDiff_exp
  have bWd (x : ℝ) (t : C) : V x t = v x t := by
    have hInt : P (gr7 x) t =
        ∫ u in tau..t.val, A ((u, q x u), (r 0 x u, r 1 x u)) := by
      rw [PoincareMT.k6.jqQ]
      apply intervalIntegral.integral_congr
      intro u hu
      have hut : u ∈ Icc tau t.val := by simpa only [uIcc_of_le t.property.1] using hu
      have huC : u ∈ Icc tau s := ⟨hut.1, hut.2.trans t.property.2⟩
      change gr7 x (projIcc tau s hts.le u) = A ((u, q x u), (r 0 x u, r 1 x u))
      rw [projIcc_of_mem _ huC]
      exact tLt x ⟨u, huC⟩
    change v0 * Real.exp (-P (gr7 x) t) = v x t
    rw [hInt, hv x t t.property]
  let oiU : C(ℝ × E, E) :=
    ⟨fun z => z.1 • z.2, continuous_fst.smul continuous_snd⟩
  have tLv : Qc ℝ ∞
      (fun f : C(C, ℝ × E) => oiU.comp f) :=
    hV6 C oiU (contDiff_fst.smul contDiff_snd)
  let SMul : C(C, ℝ) → C(C, E) → C(C, E) := fun f g =>
    ⟨fun t => f t • g t, f.continuous.smul g.continuous⟩
  have hSMul {k : ℕ∞} {f : ℝ → C(C, ℝ)} {g : ℝ → C(C, E)}
      (hf : Qc ℝ k f) (hg : Qc ℝ k g) :
      Qc ℝ k (fun x => SMul (f x) (g x)) := by
    have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : k ≤ ⊤)
    have hp := ((ContinuousLinearMap.inl ℝ ℝ E).compLeftContinuous ℝ C).contDiff.comp hf
    have hq' := ((ContinuousLinearMap.inr ℝ ℝ E).compLeftContinuous ℝ C).contDiff.comp hg
    convert (tLv.of_le hk).comp (hp.add hq') using 1
    funext x
    apply ContinuousMap.ext
    intro t
    change f x t • g x t = ((f x t, (0 : E)) + (0, g x t)).1 •
      ((f x t, (0 : E)) + (0, g x t)).2
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  have l7 (k : ℕ∞) (hQ : Qc ℝ k Q)
      (hR : ∀ i, Qc ℝ k (R i)) :
      Qc ℝ k V ∧ ∀ i, Qc ℝ k (h1m i) := by
    have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : k ≤ ⊤)
    have hJ (i : ℕ) : Qc ℝ k (J i) :=
      (((Lq.compLeftContinuous ℝ C).contDiff.comp hQ).add
        ((Lp.compLeftContinuous ℝ C).contDiff.comp (hR 0))).add
          ((Lh.compLeftContinuous ℝ C).contDiff.comp (hR i))
    have ha : Qc ℝ k gr7 :=
      (tLp.of_le hk).comp_contDiff (hJ 1) (jqP 1)
    have hb (i : ℕ) : Qc ℝ k (h1m i) :=
      (gr6.of_le hk).comp_contDiff (hJ i) (jqP i)
    exact ⟨((dOH.of_le hk).comp ((P.contDiff.comp ha).neg)).const_smul v0, hb⟩
  have upgrade (m : ℕ) {f df : ℝ → C(C, E)} (hdf : Qc ℝ m df)
      (hd : ∀ x, Qk f (df x) x) : Qc ℝ (m + 1) f := by
    refine contDiff_succ_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    have heq : deriv f = df := funext fun x => (hd x).deriv
    rwa [heq]
  have hfinite : ∀ m : ℕ, Qc ℝ m Q ∧ ∀ i, Qc ℝ m (R i) := by
    intro m
    induction m with
    | zero => exact ⟨contDiff_zero.mpr hQc, fun i => contDiff_zero.mpr (hRc i)⟩
    | succ m ih =>
      have hreg := l7 (m : ℕ∞) ih.1 ih.2
      let Dq : ℝ → C(C, E) := fun x => SMul (V x) (R 0 x)
      let Dr : ℕ → ℝ → C(C, E) := fun i x =>
        SMul (V x) (h1m i x + R (i + 1) x)
      have hDq : Qc ℝ m Dq := hSMul hreg.1 (ih.2 0)
      have hDr (i : ℕ) : Qc ℝ m (Dr i) :=
        hSMul hreg.1 ((hreg.2 i).add (ih.2 (i + 1)))
      have hqd (x : ℝ) : Qk Q (Dq x) x := by
        apply gra isOpen_univ Q Dq (mem_univ x) hDq.continuous.continuousAt
        intro y _hy t
        change HasDerivAt (fun z => q z t.val) (V y t • r 0 y t.val) y
        rw [bWd]
        exact cG7 t t.property y
      have hrd (i : ℕ) (x : ℝ) : Qk (R i) (Dr i x) x := by
        apply gra isOpen_univ (R i) (Dr i) (mem_univ x)
          (hDr i).continuous.continuousAt
        intro y _hy t
        change HasDerivAt (fun z => r i z t.val)
          (V y t • (h1m i y t + r (i + 1) y t.val)) y
        rw [bWd, tLu]
        exact h1j i t t.property y
      exact ⟨upgrade m hDq hqd, fun i => upgrade m (hDr i) (hrd i)⟩
  have hQ : Qc ℝ ∞ Q := contDiff_infty.mpr fun m => (hfinite m).1
  have hR (i : ℕ) : Qc ℝ ∞ (R i) := contDiff_infty.mpr fun m => (hfinite m).2 i
  exact ⟨Q, V, R, fun _ _ => rfl, bWd, fun _ _ _ => rfl,
    hQ, (l7 ⊤ hQ hR).1, hR⟩
end
section
open Set Filter MeasureTheory AddCircle
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT.u9
theorem ofo
    {P a b : ℝ} [Fact (0 < P)] (hab : a < b)
    (psi : ℕ → ℝ → ℝ → ℝ) (w : ℕ → ℝ → C(Qg P, ℝ))
    (aad : ∀ j, Qo ℝ 1 (Function.uncurry (psi j)) (Icc a b ×ˢ univ))
    (hshift : ∀ j t, t ∈ Icc a b → ∀ x, psi j t (x + P) = psi j t x + P)
    (hw : ∀ j, Qi (w j) (Ioo a b))
    (htime : ∀ j t, t ∈ Ioo a b → ∀ x,
      Qk (fun r => psi j r x) (w j t (psi j t x : Qg P)) t)
    {ell B : ℝ} (hell : 0 < ell) (hB : 0 ≤ B)
    (hjac : ∀ j t, t ∈ Icc a b → ∀ x, ell ≤ deriv (psi j t) x)
    (dMr : ∀ j t, t ∈ Ioo a b →
      ‖ContinuousMap.toLp 2 haarAddCircle ℝ (w j t)‖ ≤ B) :
    ∃ D V : ℕ → ℝ → C(Qg P, ℝ),
      (∀ j, Qi (D j) (Icc a b)) ∧
      (∀ j t, t ∈ Icc a b → ∀ x : ℝ,
        D j t (x : Qg P) = psi j t x - x) ∧
      (∀ j, Qi (V j) (Ioo a b)) ∧
      (∀ j t, t ∈ Ioo a b → ∀ x : ℝ,
        V j t (x : Qg P) = w j t (psi j t x : Qg P)) ∧
      (∀ j t, t ∈ Ioo a b → Qk (D j) (V j t) t) ∧
      (∀ j t, t ∈ Ioo a b →
        ‖ContinuousMap.toLp 2 haarAddCircle ℝ (V j t)‖ ≤ Real.sqrt ell⁻¹ * B) ∧
      ∀ j s, s ∈ Icc a b → ∀ t, t ∈ Icc a b →
        ‖ContinuousMap.toLp 2 haarAddCircle ℝ (D j t - D j s)‖ ≤
          Real.sqrt ell⁻¹ * B * |t - s| := by
  classical
  have hP : 0 < P := Fact.out
  have descend (J : Set ℝ) (f : ℝ × ℝ → ℝ)
      (hf : Qi f (J ×ˢ univ))
      (hp : ∀ t ∈ J, Function.Periodic (fun x => f (t, x)) P) :
      ∃ g : ℝ → C(Qg P, ℝ), Qi g J ∧
        ∀ t ∈ J, ∀ x : ℝ, g t (x : Qg P) = f (t, x) := by
    let g : ℝ → C(Qg P, ℝ) := fun t => if ht : t ∈ J then
      ⟨(hp t ht).lift,
        (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples P)).continuous_iff.mpr
          (hf.comp_continuous (f := fun x : ℝ => (t, x))
            (continuous_const.prodMk continuous_id) (fun _ => ⟨ht, mem_univ _⟩))⟩ else 0
    have hg (t : ℝ) (ht : t ∈ J) (x : ℝ) : g t (x : Qg P) = f (t, x) := by
      simp only [g, dif_pos ht, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
    refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, hg⟩
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hquot : IsOpenQuotientMap (fun p : J × ℝ => (p.1, (p.2 : Qg P))) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply hquot.continuous_comp_iff.mp
    have hc : Ql (fun p : J × ℝ => f (p.1.1, p.2)) :=
      hf.comp_continuous (f := fun p : J × ℝ => (p.1.1, p.2))
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨p.1.2, mem_univ _⟩)
    exact hc.congr (fun p => (hg p.1.1 p.1.2 p.2).symm)
  have hD (j : ℕ) : ∃ D : ℝ → C(Qg P, ℝ),
      Qi D (Icc a b) ∧
        ∀ t ∈ Icc a b, ∀ x : ℝ, D t (x : Qg P) = psi j t x - x := by
    apply descend (Icc a b) (fun z => psi j z.1 z.2 - z.2)
      ((aad j).continuousOn.sub continuousOn_snd)
    intro t ht x
    change psi j t (x + P) - (x + P) = psi j t x - x
    rw [hshift j t ht x]
    ring
  have hV (j : ℕ) : ∃ V : ℝ → C(Qg P, ℝ),
      Qi V (Ioo a b) ∧ ∀ t ∈ Ioo a b, ∀ x : ℝ,
        V t (x : Qg P) = w j t (psi j t x : Qg P) := by
    have hp : Qi (Function.uncurry (psi j)) (Ioo a b ×ˢ univ) :=
      (aad j).continuousOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hpair : Qi (fun z : ℝ × ℝ =>
        (w j z.1, (psi j z.1 z.2 : Qg P))) (Ioo a b ×ˢ univ) :=
      ((hw j).comp continuousOn_fst (fun _ hz => hz.1)).prodMk
        ((AddCircle.continuous_mk' P).comp_continuousOn hp)
    apply descend (Ioo a b) (fun z => w j z.1 (psi j z.1 z.2 : Qg P))
      (continuous_eval.comp_continuousOn hpair)
    intro t ht x
    change w j t (psi j t (x + P) : AddCircle P) = w j t (psi j t x : AddCircle P)
    rw [hshift j t (Ioo_subset_Icc_self ht), AddCircle.coe_add_period]
  choose D hDc bvi using hD
  choose V hVc bWd using hV
  have jqZ (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) : Qk (D j) (V j t) t := by
    apply gra isOpen_Ioo (D j) (V j) ht
      ((hVc j t ht).continuousAt (isOpen_Ioo.mem_nhds ht))
    intro r hr z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [bWd j r hr x]
    apply ((htime j r hr x).sub_const x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact bvi j s (Ioo_subset_Icc_self hs) x
  let T : C(Qg P, ℝ) →L[ℝ] Lp ℝ 2 (haarAddCircle (T := P)) :=
    ContinuousMap.toLp 2 haarAddCircle ℝ
  have hnorm (f : C(Qg P, ℝ)) :
      ‖T f‖ ^ 2 = ∫ z : Qg P, ‖f z‖ ^ 2 ∂haarAddCircle := by
    rw [Lp.norm_def, eLpNorm_congr_ae
      (ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) f),
      toReal_eLpNorm (f.memLp (p := 2) (μ := haarAddCircle) ℝ).1,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        (f.memLp (p := 2) (μ := haarAddCircle) ℝ).1]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, inv_eq_one_div, ← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have p8 (f : C(Qg P, ℝ)) :
      Function.Periodic (fun x : ℝ => f (x : Qg P)) P := by
    intro x
    change f ((x + P : ℝ) : AddCircle P) = f (x : AddCircle P)
    rw [AddCircle.coe_add_period]
  have bED (f : C(Qg P, ℝ)) :
      (∫ z : Qg P, ‖f z‖ ^ 2 ∂haarAddCircle) =
        P⁻¹ * ∫ x in (0 : ℝ)..P, ‖f (x : Qg P)‖ ^ 2 := by
    rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage P 0]
    simp only [zero_add, smul_eq_mul]
  have tMT (j : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : Qc ℝ 1 (psi j t) :=
    (aad j).comp_contDiff (f := fun x : ℝ => (t, x))
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht, mem_univ _⟩)
  have hsq (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) :
      ‖T (V j t)‖ ^ 2 ≤ ell⁻¹ * ‖T (w j t)‖ ^ 2 := by
    have hsub := (p8 (w j t)).oi9
      ((w j t).continuous.comp (AddCircle.continuous_mk' P)) hP
      (tMT j t (Ioo_subset_Icc_self ht))
      (hshift j t (Ioo_subset_Icc_self ht)) hell (hjac j t (Ioo_subset_Icc_self ht))
    have heq : (∫ x in (0 : ℝ)..P, ‖V j t (x : Qg P)‖ ^ 2) =
        ∫ x in (0 : ℝ)..P, ‖w j t (psi j t x : Qg P)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x _hx
      change ‖V j t (x : AddCircle P)‖ ^ 2 = ‖w j t (psi j t x : AddCircle P)‖ ^ 2
      rw [bWd j t ht x]
    rw [hnorm, hnorm, bED, bED, heq]
    calc
      _ ≤ P⁻¹ * (ell⁻¹ * ∫ x in (0 : ℝ)..P, ‖w j t (x : Qg P)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hP.le)
      _ = _ := by ring
  have hbound (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) :
      ‖T (V j t)‖ ≤ Real.sqrt ell⁻¹ * B := by
    have hcomp : ‖T (V j t)‖ ≤ Real.sqrt ell⁻¹ * ‖T (w j t)‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hell.le)]
      exact hsq j t ht
    exact hcomp.trans (mul_le_mul_of_nonneg_left (dMr j t ht) (Real.sqrt_nonneg _))
  refine ⟨D, V, hDc, bvi, hVc, bWd, jqZ, hbound, ?_⟩
  intro j s hs t ht
  let C : NNReal := ⟨Real.sqrt ell⁻¹ * B, mul_nonneg (Real.sqrt_nonneg _) hB⟩
  have hd (r : ℝ) (hr : r ∈ Ioo a b) :
      Qk (fun u => T (D j u)) (T (V j r)) r :=
    T.hasFDerivAt.comp_hasDerivAt r (jqZ j r hr)
  have hopen : LipschitzOnWith C (fun u => T (D j u)) (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnnorm_deriv_le
      (fun r hr => (hd r hr).differentiableAt) (fun r hr => by
        change ‖deriv (fun u => T (D j u)) r‖ ≤ Real.sqrt ell⁻¹ * B
        rw [(hd r hr).deriv]
        exact hbound j r hr)
  have hclosed : Qi (fun u => T (D j u)) (closure (Ioo a b)) := by
    rw [closure_Ioo hab.ne]
    exact T.continuous.comp_continuousOn (hDc j)
  have hclosure : LipschitzOnWith C (fun u => T (D j u)) (Icc a b) := by
    simpa only [closure_Ioo hab.ne] using LipschitzOnWith.closure hclosed hopen
  change ‖T (D j t - D j s)‖ ≤ (C : ℝ) * |t - s|
  simpa only [map_sub, dist_eq_norm, Real.norm_eq_abs] using hclosure.dist_le_mul t ht s hs
end PoincareMT.u9
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.u9
theorem oig
    {E : Type*} [Qv E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {P : E → E} (hP : Qo ℝ ∞ P U)
    (hPU : MapsTo P U U) (hPP : ∀ x ∈ U, P (P x) = P x)
    {L : ℝ} (hL : 0 < L) {c : ℝ → E} (hc : Qc ℝ 2 c)
    (hp : Function.Periodic c L) (hcU : range c ⊆ U) (hfix : ∀ x, P (c x) = c x)
    {eps : ℝ} (oQ : 0 < eps) :
    ∃ r : ℝ → E, Qc ℝ ∞ r ∧ Function.Periodic r L ∧
      (∀ x, r x ∈ U ∧ P (r x) = r x) ∧
      ∀ x, ‖r x - c x‖ < eps ∧ ‖deriv r x - deriv c x‖ < eps ∧
        ‖deriv (deriv r) x - deriv (deriv c) x‖ < eps := by
  let : Fact (0 < L) := ⟨hL⟩
  have hK : Qr (range c) := hp.compact_of_continuous hL.ne' hc.continuous
  obtain ⟨G, hG, _hGc, O, hO, hKO, hOU, hGP⟩ :=
    k0m 2 hK hU hcU P
      (hP.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  have hDG : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have tMG : Ql (fderiv ℝ (fderiv ℝ G)) :=
    (hG.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  let dQ : C(E × E × E, E × E × E) :=
    ⟨fun z => (G z.1, fderiv ℝ G z.1 z.2.1,
        fderiv ℝ (fderiv ℝ G) z.1 z.2.1 z.2.1 + fderiv ℝ G z.1 z.2.2),
      (G.continuous.comp continuous_fst).prodMk
        (((hDG.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)).prodMk
          ((((tMG.comp continuous_fst).clm_apply
            (continuous_fst.comp continuous_snd)).clm_apply
              (continuous_fst.comp continuous_snd)).add
                ((hDG.comp continuous_fst).clm_apply (continuous_snd.comp continuous_snd))))⟩
  let jet (d : ℝ → E) (hd : Qc ℝ 2 d) (hdp : Function.Periodic d L) :
      C(Qg L, E × E × E) := by
    have hd1 : Qc ℝ 1 (deriv d) := hd.deriv' (n := 1)
    have hp1 := hdp.a2J (hd.differentiable (by norm_num))
    have hp2 := hp1.a2J (hd1.differentiable (by norm_num))
    let J := fun x => (d x, deriv d x, deriv (deriv d) x)
    have hJ : Function.Periodic J L := by
      intro x
      dsimp only [J]
      rw [hdp x, hp1 x, hp2 x]
    exact ⟨hJ.lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
        (hd.continuous.prodMk (hd1.continuous.prodMk hd1.continuous_deriv_one))⟩
  have nQ (d : ℝ → E) (hd : Qc ℝ 2 d) (hdp : Function.Periodic d L) (x : ℝ) :
      jet d hd hdp (x : Qg L) = (d x, deriv d x, deriv (deriv d) x) := rfl
  have aaV (d : ℝ → E) (hd : Qc ℝ 2 d) (hdp : Function.Periodic d L) (x : ℝ) :
      dQ (jet d hd hdp (x : Qg L)) =
        ((G ∘ d) x, deriv (G ∘ d) x, deriv (deriv (G ∘ d)) x) := by
    rw [nQ d hd hdp x]
    have fO := ((hG.differentiable (by norm_num) (d x)).hasFDerivAt.comp_hasDerivAt
      x (hd.differentiable (by norm_num) x).hasDerivAt).deriv
    have kJ : deriv (deriv (G ∘ d)) x =
        fderiv ℝ (fderiv ℝ G) (d x) (deriv d x) (deriv d x) +
          fderiv ℝ G (d x) (deriv (deriv d) x) :=
      oiv G d x hG.contDiffAt hd.contDiffAt
    change (G (d x), fderiv ℝ G (d x) (deriv d x),
      fderiv ℝ (fderiv ℝ G) (d x) (deriv d x) (deriv d x) +
        fderiv ℝ G (d x) (deriv (deriv d) x)) = _
    rw [fO, kJ, Function.comp_apply]
  let Jc := jet c hc hp
  obtain ⟨delta, hdelta, iJ⟩ := (Metric.continuousAt_iff (a := Jc)).mp
    (dQ.continuous_postcomp (X := Qg L)).continuousAt eps oQ
  obtain ⟨eta, jh, hthick⟩ := hK.exists_thickening_subset_open hO hKO
  let tol := min (delta / 2) (eta / 2)
  have bgT : 0 < tol := lt_min (half_pos hdelta) (half_pos jh)
  have tMH : tol < delta := (min_le_left _ _).trans_lt (half_lt_self hdelta)
  have tMI : tol < eta := (min_le_right _ _).trans_lt (half_lt_self jh)
  obtain ⟨h, hh, gse, happ⟩ := oiB hL hc hp bgT
  have hh2 : Qc ℝ 2 h := hh.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hhO (x : ℝ) : h x ∈ O := hthick (Metric.mem_thickening_iff.mpr
    ⟨c x, mem_range_self x, by simpa only [dist_eq_norm] using (happ x).1.trans tMI⟩)
  let Jh := jet h hh2 gse
  have hnorm : ‖Jh - Jc‖ ≤ tol := by
    apply (ContinuousMap.norm_le _ bgT.le).mpr
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    change ‖jet h hh2 gse (y : AddCircle L) - jet c hc hp (y : AddCircle L)‖ ≤ tol
    rw [nQ h hh2 gse y, nQ c hc hp y]
    exact max_le (happ y).1.le (max_le (happ y).2.1.le (happ y).2.2.le)
  have himage : ‖dQ.comp Jh - dQ.comp Jc‖ < eps := by
    have hdist : dist Jh Jc < delta := by
      simpa only [dist_eq_norm] using hnorm.trans_lt tMH
    simpa only [dist_eq_norm] using iJ hdist
  let r := fun x => P (h x)
  have hr : Qc ℝ ∞ r := contDiff_iff_contDiffAt.mpr (fun x =>
    (hP.contDiffAt (hU.mem_nhds (hOU (hhO x)))).comp x hh.contDiffAt)
  have hGc : G ∘ c = c := funext (fun x => (hGP (hKO (mem_range_self x))).trans (hfix x))
  have hGh : G ∘ h = r := funext (fun x => hGP (hhO x))
  refine ⟨r, hr, gse.comp P, fun x => ⟨hPU (hOU (hhO x)), hPP _ (hOU (hhO x))⟩, ?_⟩
  intro x
  have hv := ((dQ.comp Jh - dQ.comp Jc).norm_coe_le_norm
    (x : Qg L)).trans_lt himage
  change ‖dQ (jet h hh2 gse (x : AddCircle L)) -
    dQ (jet c hc hp (x : Qg L))‖ < eps at hv
  rw [aaV h hh2 gse x, aaV c hc hp x, hGh, hGc] at hv
  exact ⟨(norm_fst_le _).trans_lt hv,
    ((norm_fst_le _).trans (norm_snd_le _)).trans_lt hv,
    ((norm_snd_le _).trans (norm_snd_le _)).trans_lt hv⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology ContDiff Bundle
theorem k0b {L : ℝ} (hL : 0 < L)
    {k : ℕ} (hk : 1 ≤ k) (Y : ℝ → ℝ → ℝ)
    (hY : Qc ℝ k (Function.uncurry Y))
    (hper : ∀ t, Function.Periodic (Y t) L) :
    ∃ ε > 0, ∃ A : ℝ → ℝ → ℝ → ℝ,
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x, A s x 0 = x) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x, ∀ u ∈ Ioo (-ε) ε,
        Qk (fun r => A s x r) (Y (s + u) (A s x u)) u) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x, ∀ u ∈ Ioo (-ε) ε,
        A s (x + L) u = A s x u + L) ∧
      Qo ℝ k (fun z : ℝ × ℝ × ℝ => A z.1 z.2.1 z.2.2)
        (Ioo (-1 : ℝ) 1 ×ˢ (univ ×ˢ Ioo (-ε) ε)) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ u ∈ Ioo (-ε) ε, ∀ x,
        0 < deriv (fun y => A s y u) x) ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ u ∈ Ioo (-ε) ε,
        Function.Bijective (fun x => A s x u) := by
  classical
  have hk0 : (k : ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have k0z : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  let K : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-L) (2 * L)
  obtain ⟨U, hU, hKU, ε, hε, f, hf0, hft, hf⟩ :=
    tLT hk0 Y hY
      (show IsCompact K from isCompact_Icc.prod isCompact_Icc)
  have hdom : IsOpen (U ×ˢ Ioo (-ε) ε) := hU.prod isOpen_Ioo
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  let r : ℝ → ℝ := toIcoMod hL 0
  let j : ℝ → ℤ := toIcoDiv hL 0
  have hr (x : ℝ) : r x ∈ Ico 0 L := toIcoMod_mem_Ico' hL x
  have hsplit (x : ℝ) : r x + j x • L = x :=
    toIcoMod_add_toIcoDiv_zsmul hL 0 x
  have hsub (x : ℝ) : x - j x • L = r x := by linarith [hsplit x]
  have oC (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (x : ℝ) : (s, r x) ∈ U :=
    hKU ⟨⟨hs.1.le, hs.2.le⟩, ⟨by linarith [(hr x).1], by linarith [(hr x).2]⟩⟩
  let A : ℝ → ℝ → ℝ → ℝ := fun s x u => f ((s, r x), u) + j x • L
  have hA0 (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (x : ℝ) : A s x 0 = x := by
    dsimp only [A]
    rw [hf0 _ (oC s hs x)]
    exact hsplit x
  have b5g (s y : ℝ) (hp : (s, y) ∈ U) (n : ℤ)
      (u : ℝ) (hu : u ∈ Ioo (-ε) ε) :
      Qk (fun v => f ((s, y), v) + n • L)
        (Y (s + u) (f ((s, y), u) + n • L)) u := by
    rw [(hper (s + u)).zsmul n]
    exact (hft (s, y) hp u hu).add_const (n • L)
  have hAt (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (x u : ℝ)
      (hu : u ∈ Ioo (-ε) ε) :
      Qk (fun v => A s x v) (Y (s + u) (A s x u)) u :=
    b5g s (r x) (oC s hs x) (j x) u hu
  let V : (p : ℝ × ℝ) → Qj 𝓘(ℝ, ℝ × ℝ) p :=
    fun p => (1, Y p.1 p.2)
  have hV : Qt 𝓘(ℝ, ℝ × ℝ)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 1
      (fun p => (⟨p, V p⟩ : Qf 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_const.prodMk (hY.of_le hk1))
  have nT (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (x : ℝ) (n : ℤ)
      (hx : x - n • L ∈ Icc (-L) (2 * L)) (u : ℝ) (hu : u ∈ Ioo (-ε) ε) :
      A s x u = f ((s, x - n • L), u) + n • L := by
    have hp : (s, x - n • L) ∈ U := hKU ⟨⟨hs.1.le, hs.2.le⟩, hx⟩
    have hca : IsMIntegralCurveOn (fun v => (s + v, A s x v)) V (Ioo (-ε) ε) := by
      intro v hv
      have hd := ((hasDerivAt_id v).const_add s).prodMk (hAt s hs x v hv)
      exact hd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have hcb : IsMIntegralCurveOn
        (fun v => (s + v, f ((s, x - n • L), v) + n • L)) V (Ioo (-ε) ε) := by
      intro v hv
      exact (((hasDerivAt_id v).const_add s).prodMk
        (b5g s (x - n • L) hp n v hv)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hzero hV hca hcb
      (by simp only [hA0 s hs x, hf0 _ hp, add_zero, sub_add_cancel])
    exact congrArg Prod.snd (heq hu)
  have b0A : Qo ℝ k (fun z : ℝ × ℝ × ℝ => A z.1 z.2.1 z.2.2)
      (Ioo (-1 : ℝ) 1 ×ˢ (univ ×ˢ Ioo (-ε) ε)) := by
    intro z hz
    let n := j z.2.1
    have hrep : z.2.1 - n • L ∈ Ioo (-L) (2 * L) := by
      rw [show n = j z.2.1 from rfl, hsub]
      exact ⟨by linarith [(hr z.2.1).1], by linarith [(hr z.2.1).2]⟩
    have hp : (z.1, z.2.1 - n • L) ∈ U :=
      hKU ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hrep.1.le, hrep.2.le⟩⟩
    have hG : Qq ℝ k
        (fun w : ℝ × ℝ × ℝ => f ((w.1, w.2.1 - n • L), w.2.2) + n • L) z :=
      ((hf.contDiffAt (hdom.mem_nhds ⟨hp, hz.2.2⟩)).comp z
        ((contDiffAt_fst.prodMk (contDiffAt_snd.fst.sub contDiffAt_const)).prodMk
          contDiffAt_snd.snd)).add contDiffAt_const
    have iJ : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 z,
        w.2.1 - n • L ∈ Ioo (-L) (2 * L) :=
      ((continuous_snd.fst.sub continuous_const).continuousAt)
        (Ioo_mem_nhds hrep.1 hrep.2)
    have hdomain : Ioo (-1 : ℝ) 1 ×ˢ (univ ×ˢ Ioo (-ε) ε) ∈ 𝓝 z :=
      (isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo)).mem_nhds hz
    have heq : (fun w : ℝ × ℝ × ℝ => A w.1 w.2.1 w.2.2) =ᶠ[𝓝 z]
        (fun w => f ((w.1, w.2.1 - n • L), w.2.2) + n • L) := by
      filter_upwards [iJ, hdomain] with w hw hd
      exact nT w.1 hd.1 w.2.1 n ⟨hw.1.le, hw.2.le⟩ w.2.2 hd.2.2
    exact (hG.congr_of_eventuallyEq heq).contDiffWithinAt
  let D : (ℝ × ℝ) × ℝ → ℝ := fun z => fderiv ℝ f z ((0, 1), 0)
  have hDc : Qi D (U ×ˢ Ioo (-ε) ε) :=
    (hf.continuousOn_fderiv_of_isOpen hdom hk1).clm_apply continuousOn_const
  have hD0 (p : ℝ × ℝ) (hp : p ∈ U) : D (p, 0) = 1 := by
    have hdiff : Qm ℝ f (p, 0) :=
      (hf.contDiffAt (hdom.mem_nhds ⟨hp, hzero⟩)).differentiableAt k0z
    have hd := hdiff.hasFDerivAt.comp_hasDerivAt p.2
        (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).prodMk
          (hasDerivAt_const p.2 (0 : ℝ)))
    change HasDerivAt (fun y => f ((p.1, y), 0)) (D (p, 0)) p.2 at hd
    have iJ : ∀ᶠ y : ℝ in 𝓝 p.2, (p.1, y) ∈ U :=
      (continuousAt_const.prodMk continuousAt_id) (hU.mem_nhds hp)
    have heq : (fun y => f ((p.1, y), 0)) =ᶠ[𝓝 p.2] (fun y => y) := by
      filter_upwards [iJ] with y hy
      exact hf0 _ hy
    exact hd.unique ((hasDerivAt_id p.2).congr_of_eventuallyEq heq)
  let K0 : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 L
  have hK0 : Qr K0 := isCompact_Icc.prod isCompact_Icc
  have cHg : K0 ⊆ U := by
    intro p hp
    exact hKU ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have mo : ∀ᶠ u : ℝ in 𝓝 0, ∀ p ∈ K0, (1 / 2 : ℝ) < D (p, u) := by
    apply hK0.eventually_forall_of_forall_eventually
    intro p hp
    have hd : ContinuousAt D (p, 0) :=
      (hDc (p, 0) ⟨cHg hp, hzero⟩).continuousAt (hdom.mem_nhds ⟨cHg hp, hzero⟩)
    have hc : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => D (z.2, z.1)) (0, p) :=
      ContinuousAt.comp (g := D) (f := fun z : ℝ × (ℝ × ℝ) => (z.2, z.1))
        hd (continuousAt_snd.prodMk continuousAt_fst)
    exact hc (Ioi_mem_nhds (show (1 / 2 : ℝ) < D (p, 0) by rw [hD0 p (cHg hp)]; norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp mo
  let η := min ε δ
  have hη : 0 < η := lt_min hε hδ
  have ko : Ioo (-η) η ⊆ Ioo (-ε) ε :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left ε δ)) (min_le_left ε δ)
  have aNG (p : ℝ × ℝ) (hp : p ∈ K0) (u : ℝ) (hu : u ∈ Ioo (-η) η) :
      0 < D (p, u) := by
    have huδ : u ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε δ)) hu.1,
        lt_of_lt_of_le hu.2 (min_le_right ε δ)⟩
    have h := hball huδ p hp
    linarith
  have hAx (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (u : ℝ)
      (hu : u ∈ Ioo (-ε) ε) (x : ℝ) :
      Qk (fun y => A s y u) (D ((s, r x), u)) x := by
    have hp := oC s hs x
    have hdiff : Qm ℝ f ((s, r x), u) :=
      (hf.contDiffAt (hdom.mem_nhds ⟨hp, hu⟩)).differentiableAt k0z
    have hd := hdiff.hasFDerivAt.comp_hasDerivAt x
        (((hasDerivAt_const x s).prodMk ((hasDerivAt_id x).sub_const (j x • L))).prodMk
          (hasDerivAt_const x u))
    have hdf : Qk (fun y => f ((s, y - j x • L), u) + j x • L)
        (D ((s, r x), u)) x := hd.add_const (j x • L)
    have hrep : x - j x • L ∈ Ioo (-L) (2 * L) := by
      rw [hsub]
      exact ⟨by linarith [(hr x).1], by linarith [(hr x).2]⟩
    have iJ : ∀ᶠ y : ℝ in 𝓝 x, y - j x • L ∈ Ioo (-L) (2 * L) :=
      (continuousAt_id.sub continuousAt_const) (Ioo_mem_nhds hrep.1 hrep.2)
    apply hdf.congr_of_eventuallyEq
    filter_upwards [iJ] with y hy
    exact nT s hs y (j x) ⟨hy.1.le, hy.2.le⟩ u hu
  have jfE (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (u : ℝ)
      (hu : u ∈ Ioo (-η) η) (x : ℝ) : 0 < deriv (fun y => A s y u) x := by
    rw [(hAx s hs u (ko hu) x).deriv]
    exact aNG (s, r x) ⟨⟨hs.1.le, hs.2.le⟩, (hr x).1, (hr x).2.le⟩ u hu
  refine ⟨η, hη, A, hA0, fun s hs x u hu => hAt s hs x u (ko hu), ?_,
    b0A.mono (prod_mono Subset.rfl (prod_mono Subset.rfl ko)), jfE, ?_⟩
  · intro s _hs x u _hu
    dsimp only [A, r, j]
    rw [toIcoMod_add_right, toIcoDiv_add_right, add_zsmul, one_zsmul]
    abel
  · intro s hs u hu
    have hd (x : ℝ) := hAx s hs u (ko hu) x
    have hmono : StrictMono (fun x => A s x u) :=
      strictMono_of_hasDerivAt_pos hd (fun x => by rw [← (hd x).deriv]; exact jfE s hs u hu x)
    refine ⟨hmono.injective, ?_⟩
    have aWY : Qi (fun y => f ((s, y), u) - y) (Icc 0 L) := by
      apply ContinuousOn.sub ?_ continuousOn_id
      apply hf.continuousOn.comp
        (continuous_const.prodMk continuous_id |>.prodMk continuous_const).continuousOn
      intro y hy
      exact ⟨cHg ⟨⟨hs.1.le, hs.2.le⟩, hy⟩, ko hu⟩
    obtain ⟨C0, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn aWY
    let C := max C0 0
    have bdI : 0 ≤ C := le_max_right _ _
    have hbound (x : ℝ) : |A s x u - x| ≤ C := by
      have h := (hC (r x) ⟨(hr x).1, (hr x).2.le⟩).trans (le_max_left C0 0)
      have heq : A s x u - x = f ((s, r x), u) - r x := by
        dsimp only [A]
        linarith [hsplit x]
      simpa only [heq, Real.norm_eq_abs] using h
    intro z
    have hl := (abs_le.mp (hbound (z - C - 1))).2
    have hr' := (abs_le.mp (hbound (z + C + 1))).1
    have hc : Ql (fun x => A s x u) := continuous_iff_continuousAt.mpr
      (fun x => (hd x).continuousAt)
    obtain ⟨x, _hx, heq⟩ := intermediate_value_Icc
      (show z - C - 1 ≤ z + C + 1 by linarith) hc.continuousOn
      (show z ∈ Icc (A s (z - C - 1) u) (A s (z + C + 1) u) from
        ⟨by linarith, by linarith⟩)
    exact ⟨x, heq⟩
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.u9
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)} {circumference : ℝ}
theorem jo9 (P : oY.ac5 F circumference)
    {gamma : ℝ → M} (kN : Function.Periodic gamma c9) :
    Function.Periodic (aOo P gamma) c9 := by
  intro x
  apply Prod.ext
  · exact kN x
  · have p8 : c9 ≠ 0 := ne_of_gt Real.two_pi_pos
    have hshift : circumference * (x + c9) / c9 =
        circumference * x / c9 + circumference := by field_simp
    change ((circumference * (x + c9) / c9 : ℝ) : AddCircle circumference) = _
    rw [hshift, AddCircle.coe_add_period]
    rfl
theorem jo7 (P : oY.ac5 F circumference)
    {gamma : ℝ → M} {k : WithTop ℕ∞} (hk : k ≤ ∞)
    (kN : Qt 𝓘(ℝ, ℝ) (𝓡 n) k gamma) :
    Qt 𝓘(ℝ, ℝ) (𝓡 (n + 1)) k (aOo P gamma) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  have jw : Qt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k
      (fun x : ℝ => circumference * x / c9) :=
    contMDiff_iff_contDiff.mpr ((contDiff_const.mul contDiff_id).div_const _)
  exact (P.charts.bvg.of_le hk).comp
    (kN.prodMk ((P.circle.cr3.of_le hk).comp jw))
theorem kWV (P : oY.ac5 F circumference)
    {gamma : ℝ → M} {x : ℝ} (kN : Qe 𝓘(ℝ, ℝ) (𝓡 n) gamma x) :
    P.charts.split (aOo P gamma x) (jV (aOo P gamma) x) =
      (jV gamma x,
        (circumference / c9) • P.circle.frame (aOo P gamma x).2) := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  let phi : ℝ → ℝ := fun y => circumference * y / c9
  have jw : Qk phi (circumference / c9) x := by
    simpa [phi] using ((hasDerivAt_id x).const_mul circumference).div_const c9
  have agL : Qe 𝓘(ℝ, ℝ) (𝓡 1)
      (fun y => P.circle.quotient (phi y)) x :=
    (P.circle.cr3.mdifferentiableAt (by simp)).comp x
      jw.differentiableAt.mdifferentiableAt
  have r7 : Qe 𝓘(ℝ, ℝ) (𝓡 (n + 1))
      (aOo P gamma) x :=
    (P.charts.bvg.mdifferentiableAt (by simp)).comp x
      (kN.prodMk agL)
  apply Prod.ext
  · rw [P.charts.bmo]
    have h := mfderiv_comp_apply (f := aOo P gamma)
      (g := (Prod.fst : P.charts.Point → M)) x
      ((contMDiff_fst.comp P.charts.aI7).mdifferentiableAt (by simp)) r7 1
    exact h.symm
  · rw [P.charts.cG2]
    have h := mfderiv_comp_apply (f := aOo P gamma)
      (g := (Prod.snd : P.charts.Point → P.circle.Point)) x
      ((contMDiff_snd.comp P.charts.aI7).mdifferentiableAt (by simp)) r7 1
    have aev : jV (fun y => P.circle.quotient (phi y)) x =
        (circumference / c9) • P.circle.frame (P.circle.quotient (phi x)) := by
      exact (b47 (gamma := P.circle.quotient)
        (P.circle.cr3.mdifferentiableAt (by simp)) jw).trans
        (congrArg ((circumference / c9) • ·) (P.circle.fcD (phi x)).symm)
    exact h.symm.trans aev
theorem oen (P : oY.ac5 F circumference)
    (gamma : ℝ → M) :
    ∃ L : cPI P (aOo P gamma), L.degree = 1 := by
  have p8 : c9 ≠ 0 := ne_of_gt Real.two_pi_pos
  have hderiv (x : ℝ) : Qk
      (fun y : ℝ => circumference * y / c9) (circumference / c9) x := by
    simpa using ((hasDerivAt_id x).const_mul circumference).div_const c9
  refine ⟨{
    lift := fun x => circumference * x / c9
    regular := (contDiff_const.mul contDiff_id).div_const _
    degree := 1
    joR := Nat.zero_lt_one
    fcu := fun _ => rfl
    bz4 := ?_
    odV := fun x => ?_ }, rfl⟩
  · intro x
    simp only [Nat.cast_one, one_mul]
    field_simp
  · rw [(hderiv x).deriv]
    exact div_pos P.circle.positive Real.two_pi_pos
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.u9
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} {gamma delta : ℝ → M} {x : ℝ}
theorem kWt (F : bY n M (Set.Icc a b)) (t : ℝ)
    (h : gamma =ᶠ[𝓝 x] delta) :
    oc F (fun y _ => gamma y) t x = oc F (fun y _ => delta y) t x := by
  have aev : jV (n := n) gamma x = jV (n := n) delta x := by
    unfold jV
    rw [h.mfderiv_eq]
    rfl
  change (F.metric t).cV (gamma x) (jV gamma x) =
    (F.metric t).cV (delta x) (jV delta x)
  rw [aev, h.eq_of_nhds]
theorem tBZ {g : RiemannianMetric n M} (D : aO g)
    {Y : (s : ℝ) → Qj (𝓡 n) (gamma s)}
    {Z : (s : ℝ) → TangentSpace (𝓡 n) (delta s)}
    (h : (fun s => (⟨gamma s, Y s⟩ : Qf (𝓡 n) M)) =ᶠ[𝓝 x]
      (fun s => (⟨delta s, Z s⟩ : TangentBundle (𝓡 n) M))) :
    (⟨gamma x, adf D gamma Y x⟩ : Qf (𝓡 n) M) =
      (⟨delta x, adf D delta Z x⟩ :
        Qf (𝓡 n) M) := by
  have hbase : gamma =ᶠ[𝓝 x] delta :=
    h.mono (fun _ hs => congrArg (fun z : Qf (𝓡 n) M => z.proj) hs)
  have hpoint : gamma x = delta x := hbase.eq_of_nhds
  have aaL : Y x = Z x :=
    congrArg (fun z : Qf (𝓡 n) M => z.2) h.eq_of_nhds
  have aev : jV (n := n) gamma x = jV (n := n) delta x := by
    unfold jV
    rw [hbase.mfderiv_eq]
    rfl
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (delta x)
  have aae : (fun s => (e ⟨gamma s, Y s⟩).2) =ᶠ[𝓝 x]
      (fun s => (e ⟨delta s, Z s⟩).2) :=
    h.mono (fun _ hs => congrArg (fun z : Qf (𝓡 n) M => (e z).2) hs)
  have hderiv : adf D gamma Y x =
      adf D delta Z x := by
    let K (q : M) (y v w : Qa ℝ (Fin n)) : Qa ℝ (Fin n) :=
      (trivializationAt (Qa ℝ (Fin n)) (Qj (𝓡 n)) q).symmL ℝ q w +
        D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (x := q) y) q v
    change K (gamma x) (Y x) (jV gamma x)
      (deriv (fun s => ((trivializationAt (Qa ℝ (Fin n))
        (Qj (𝓡 n)) (gamma x)) ⟨gamma s, Y s⟩).2) x) =
      K (delta x) (Z x) (jV delta x) (deriv (fun s => (e ⟨delta s, Z s⟩).2) x)
    rw [hpoint, aaL, aev, aae.deriv_eq]
  apply TotalSpace.ext hpoint
  exact heq_of_eq hderiv
theorem tB0 (F : bY n M (Set.Icc a b)) (t : ℝ)
    (h : gamma =ᶠ[𝓝 x] delta) :
    ah2 F (fun y _ => gamma y) t x = ah2 F (fun y _ => delta y) t x := by
  have hunit :
      (fun s => (⟨gamma s, afv F (fun y _ => gamma y) t s⟩ :
        Qf (𝓡 n) M)) =ᶠ[𝓝 x]
      (fun s => (⟨delta s, afv F (fun y _ => delta y) t s⟩ :
        Qf (𝓡 n) M)) := by
    filter_upwards [h.eventuallyEq_nhds] with s hs
    apply TotalSpace.ext hs.eq_of_nhds
    apply heq_of_eq
    have aev : jV (n := n) gamma s = jV (n := n) delta s := by
      unfold jV
      rw [hs.mfderiv_eq]
      rfl
    change (oc F (fun y _ => gamma y) t s)⁻¹ • jV gamma s =
      (oc F (fun y _ => delta y) t s)⁻¹ • jV delta s
    rw [kWt F t hs, aev]
  have hpull := tBZ (F.connection t) hunit
  have hvalue := congrArg (fun z : Qf (𝓡 n) M => z.2) hpull
  change adf (F.connection t) gamma
    (afv F (fun y _ => gamma y) t) x =
      adf (F.connection t) delta
        (afv F (fun y _ => delta y) t) x at hvalue
  unfold ah2 abB adK arh
  dsimp only
  rw [kWt F t h, hvalue, h.eq_of_nhds]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {gamma : ℝ → M} {S : Set ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem og.joT (kN : g.og gamma S)
    (D : aO g) {t : ℝ} (ht : t ∈ S) :
    adf D gamma (fun s => jV gamma s) t = 0 := by
  let p := gamma t
  obtain ⟨U, hU, htU, ckl, _, hmap, _⟩ :=
    kN.kOp kN ht p
      (mem_extChartAt_source p) (mem_extChartAt_source p)
  have he : extChartAt (𝓡 n) p = (chartAt E p).toPartialEquiv := by
    ext x <;> simp
  have hp : MapsTo gamma U (chartAt E p).source := by simpa [he] using hmap
  let q : ℝ → E := fun s => chartAt E p (gamma s)
  let v := deriv q
  have cNW : ∀ s ∈ U, Qk q (v s) s ∧ Qk v
      (-ajp (g.c7 (chartAt E p).symm)
        (q s) (v s) (v s)) s := by
    simpa [q, v, he] using ckl.c73 hU p hmap
  have hq : Qo ℝ ∞ q U :=
    (contMDiffOn_chart.comp ckl.contMDiffOn_infty hp).contDiffOn
  have hv : ContDiffOn ℝ ∞ v U := hq.deriv_of_isOpen hU (by simp)
  have hdiff (s : ℝ) (hs : s ∈ U) : Qe 𝓘(ℝ, ℝ) (𝓡 n) gamma s :=
    (ckl.contMDiffAt_infty hs).mdifferentiableAt (by simp)
  have abx (s : ℝ) (hs : s ∈ U) :
      aaf p (v s) (gamma s) = jV gamma s :=
    bOK p gamma s (v s) (hp hs) (hdiff s hs)
      (cNW s hs).1
  have hconn := u9.gq2 D p (q t)
    ((chartAt E p).map_source (hp htU)) (v t) (v t)
  have hbase : (chartAt E p).symm (q t) = gamma t := (chartAt E p).left_inv (hp htU)
  rw [hbase] at hconn
  calc
    _ = adf D gamma
        (fun s => aaf p (v s) (gamma s)) t := oY.bsN D (by
      filter_upwards [hU.mem_nhds htU] with s hs
      exact (abx s hs).symm)
    _ = aaf p (deriv v t) (gamma t) +
        D.connection (aaf p (v t)) (gamma t) (jV gamma t) :=
      oY.epz D p (hdiff t htU) (hp htU) hU htU v hv
    _ = 0 := by
      rw [(cNW t htU).2.deriv, ← abx t htU, ← hconn]
      simp only [aaf, VectorField.mpullback, map_neg, neg_add_cancel]
end PoincareMT.RiemannianMetric
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {circumference : ℝ} {C : oY.a37 circumference}
theorem tCD
    (g : RiemannianMetric n M) (D : aO g)
    (P : oY.bqh C n M)
    (G : RiemannianMetric (n + 1) P.Point) (DG : aO G)
    (hG : ∀ (q : P.Point) (V W : Qj (𝓡 (n + 1)) q),
      G.inner q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
    {gamma : ℝ → P.Point} {U : Set ℝ} (hU : IsOpen U)
    (kN : Qs 𝓘(ℝ, ℝ) (𝓡 (n + 1)) ∞ gamma U)
    {Y : (s : ℝ) → Qj (𝓡 n) (gamma s).1}
    (hY : Qs 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s => (⟨(gamma s).1, Y s⟩ : Qf (𝓡 n) M)) U) :
    Qs 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent ∞
      (fun s => (⟨gamma s, (P.split (gamma s)).symm (Y s, 0)⟩ :
        Qf (𝓡 (n + 1)) P.Point)) U ∧
    ∀ x ∈ U, P.split (gamma x) (adf DG gamma
      (fun s => (P.split (gamma s)).symm (Y s, 0)) x) =
        (adf D (fun s => (gamma s).1) Y x, 0) := by
  let := P.chartedSpace
  let X := fun s => (P.split (gamma s)).symm (Y s, 0)
  have hfst : Qt (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hbase : Qs 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun s => (gamma s).1) U :=
    hfst.comp_contMDiffOn kN
  have hlocal (x : ℝ) (hx : x ∈ U) :
      Qu 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent ∞
        (fun s => (⟨gamma s, X s⟩ : Qf (𝓡 (n + 1)) P.Point)) x ∧
      P.split (gamma x) (adf DG gamma X x) =
        (adf D (fun s => (gamma s).1) Y x, 0) := by
    let p := (gamma x).1
    let e := chartAt (Qa ℝ (Fin n)) p
    let V := U ∩ (fun s => (gamma s).1) ⁻¹' e.source
    have hV : IsOpen V := hbase.continuousOn.isOpen_inter_preimage hU e.open_source
    have hxV : x ∈ V := ⟨hx, mem_chart_source _ p⟩
    let v : ℝ → Qa ℝ (Fin n) :=
      fun s => mfderiv (𝓡 n) (𝓡 n) e (gamma s).1 (Y s)
    have he : Qs (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
    have ht := he.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      e.open_source.uniqueMDiffOn
    have jU := ht.comp (hY.mono (show V ⊆ U from inter_subset_left))
      (fun s (hs : s ∈ V) => hs.2)
    have hv : Qo ℝ ∞ v V := by
      have h := (contMDiff_snd_tangentBundle_modelSpace
        (Qa ℝ (Fin n)) (𝓡 n)).comp_contMDiffOn jU
      have h' := h.contDiffOn
      change ContDiffOn ℝ ∞
        (fun s => mfderivWithin (𝓡 n) (𝓡 n) e e.source (gamma s).1 (Y s)) V at h'
      apply h'.congr
      intro s hs
      dsimp only [v]
      rw [mfderivWithin_of_isOpen e.open_source hs.2]
    have hrep (s : ℝ) (hs : s ∈ V) : aaf p (v s) (gamma s).1 = Y s := by
      have hi : (mfderiv (𝓡 n) (𝓡 n) e (gamma s).1).IsInvertible :=
        ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hs.2, rfl⟩
      exact hi.inverse_apply_self (Y s)
    have jo4 (s : ℝ) (hs : s ∈ V) : P.aHO p (v s) 0 (gamma s) = X s := by
      change (P.split (gamma s)).symm (aaf p (v s) (gamma s).1,
        (0 : ℝ) • C.frame (gamma s).2) = _
      rw [hrep s hs, zero_smul]
    have r7 : Qs 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ)).prod (𝓡 (n + 1))) ∞
        (fun s => (s, gamma s)) V :=
      contMDiffOn_id.prodMk (kN.mono inter_subset_left)
    have hW := (oej P p v 0 hV hv).comp r7
      (fun s (hs : s ∈ V) => ⟨hs, hs.2⟩)
    have hX : Qu 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent ∞
        (fun s => (⟨gamma s, X s⟩ : Qf (𝓡 (n + 1)) P.Point)) x := by
      apply (hW.contMDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds hxV] with s hs
      exact congrArg (fun w => (⟨gamma s, w⟩ : Qf (𝓡 (n + 1)) P.Point))
        (jo4 s hs).symm
    have oA := tCE g D P G DG hG p
      ((kN.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      hxV.2 hV hxV v hv 0
    have kWO := oY.bsN DG (γ := gamma) (x := x)
      (Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) jo4)
    have fHy := oY.bsN D (γ := fun s => (gamma s).1) (x := x)
      (Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) hrep)
    rw [kWO, fHy] at oA
    exact ⟨hX, oA⟩
  exact ⟨fun x hx => (hlocal x hx).1.contMDiffWithinAt, fun x hx => (hlocal x hx).2⟩
theorem oek {a b : ℝ} {F : bY n M (Icc a b)}
    (P : oY.ac5 F circumference) (t : ℝ)
    {gamma : ℝ → P.charts.Point} {x : ℝ}
    (kN : Qe 𝓘(ℝ, ℝ) (𝓡 (n + 1)) gamma x) :
    adf (P.flow.connection t) gamma
      (fun s => P.charts.aWi (gamma s)) x = 0 := by
  have hP := oY.ck1 P
  rw [oY.dOt (P.flow.connection t) kN P.charts.aWi
    (hP.c8V.mdifferentiableAt (by simp))]
  exact hP.fHz t (gamma x) (jV gamma x)
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
open Proofs.lT
theorem joU
    {M : Type u} [Qb M]
    [Qd lQ M] [Qh (𝓡 3) ∞ M]
    {Z : Type v} [Qb Z]
    (beta : Z → ℝ → M)
    (p8 : ∀ z, Function.Periodic (beta z) c9)
    (hC1 : ∀ z, Qt 𝓘(ℝ, ℝ) (𝓡 3) 1 (beta z))
    (hvalue : Ql (fun p : Z × ℝ => beta p.1 p.2))
    (fO : Ql (fun p : Z × ℝ =>
      bsK (n := 3) (beta p.1) p.2)) :
    ∃ family : C(Z, yW (M := M)),
      ∀ z x, qo (family z) x = beta z x := by
  let w : aW →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2)))
  have hw (q : aW) : w q = (q 0 : ℂ) + (q 1 : ℂ) * Complex.I := by
    simp only [w, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply,
      EuclideanSpace.coe_proj]
  have hw0 {q : aW} (hq : q ≠ 0) : w q ≠ 0 := by
    intro h
    apply hq
    apply PiLp.ext
    intro i
    fin_cases i
    · have hh := congrArg Complex.re h
      simpa [hw] using hh
    · have hh := congrArg Complex.im h
      simpa [hw] using hh
  have hangle (z : Z) {x y : ℝ} (h : (x : Real.Angle) = (y : Real.Angle)) :
      beta z x = beta z y := by
    exact congrArg (p8 z).lift h
  let Ext : Z → aW → M := fun z q => beta z (Complex.arg (w q))
  have biN (z : Z) : Qs (𝓡 2) (𝓡 3) 1 (Ext z) b84 := by
    intro q hq
    have hq0 : q ≠ 0 := by
      intro h
      have hpos := hq.1
      norm_num [h] at hpos
    have hwq : w q ≠ 0 := hw0 hq0
    let ratio : aW → ℂ := fun y => w y / w q
    have hratio : Qc ℝ 1 ratio := w.contDiff.div_const _
    have oev : ratio q = 1 := div_self hwq
    have hlog : Qq ℝ 1 Complex.log (ratio q) :=
      (Complex.contDiffAt_log
        (show ratio q ∈ Complex.slitPlane by
          rw [oev]
          exact Complex.one_mem_slitPlane)).restrict_scalars ℝ
    let A : aW → ℝ := fun y =>
      Complex.arg (w q) + (Complex.log (ratio y)).im
    have hA : Qq ℝ 1 A q :=
      contDiffAt_const.add
        (Complex.imCLM.contDiff.contDiffAt.comp q (hlog.comp q hratio.contDiffAt))
    have hmem : ∀ᶠ y in 𝓝 q, ratio y ∈ Complex.slitPlane :=
      hratio.continuous.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by
          rw [oev]
          exact Complex.one_mem_slitPlane))
    have heq : Ext z =ᶠ[𝓝 q] fun y => beta z (A y) := by
      filter_upwards [hmem] with y hy
      have hwy : w y ≠ 0 := by
        intro h
        apply Complex.slitPlane_ne_zero hy
        simp only [ratio, h, zero_div]
      apply hangle z
      dsimp only [A]
      rw [Complex.log_im, Real.Angle.coe_add]
      change (Complex.arg (w y) : Real.Angle) =
        Complex.arg (w q) + (Complex.arg (w y / w q) : Real.Angle)
      rw [Complex.arg_div_coe_angle hwy hwq]
      abel
    exact (((hC1 z).contMDiffAt.comp q hA.contMDiffAt).congr_of_eventuallyEq
      heq).contMDiffWithinAt
  let f : Z → yW (M := M) := fun z => eIL (Ext z) (biN z)
  have htrace (z : Z) (x : ℝ) : qo (f z) x = beta z x := by
    change beta z (Complex.arg (w (lO x))) = beta z x
    apply hangle z
    simpa only [hw, lO, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Real.Angle.cos_coe, Real.Angle.sin_coe] using
      Complex.arg_cos_add_sin_mul_I_coe_angle (x : Real.Angle)
  let I := Icc (0 : ℝ) acA
  let qI : I → q9 := fun t => ⟨lO t, amC t⟩
  have hqI : Ql qI :=
    (aDi.continuous.comp continuous_subtype_val).subtype_mk _
  have kXl : Function.Surjective qI := by
    intro c
    obtain ⟨t, ht, htc⟩ := cOw c
    exact ⟨⟨t, ht⟩, Subtype.ext htc⟩
  have kZ : IsProperMap (Prod.map (id : Z → Z) qI) :=
    isProperMap_id.prodMap hqI.isProperMap
  have hquot : Topology.IsQuotientMap (Prod.map (id : Z → Z) qI) :=
    kZ.isClosedMap.isQuotientMap kZ.continuous
      (Function.surjective_id.prodMap kXl)
  have tC4 (z : Z) (t : I) : f z (qI t) = beta z t := htrace z t
  have tC5 (z : Z) (t : I) :
      aSw (f z) (qI t) = bsK (n := 3) (beta z) t := by
    change aSw (f z) ⟨lO t, amC t⟩ = _
    rw [← joV (f z) (t : ℝ)]
    rw [show qo (f z) = beta z from funext (htrace z)]
  have ae5 : Ql (fun p : Z × q9 => f p.1 p.2) := by
    apply hquot.continuous_iff.mpr
    change Continuous (fun p : Z × I => f p.1 (qI p.2))
    exact (hvalue.comp
      (continuous_fst.prodMk continuous_snd.subtype_val)).congr
        (fun p => (tC4 p.1 p.2).symm)
  have d5d : Ql (fun p : Z × q9 => aSw (f p.1) p.2) := by
    apply hquot.continuous_iff.mpr
    change Continuous (fun p : Z × I => aSw (f p.1) (qI p.2))
    exact (fO.comp
      (continuous_fst.prodMk continuous_snd.subtype_val)).congr
        (fun p => (tC5 p.1 p.2).symm)
  have hf : Ql f := by
    apply (c7O f).mpr
    exact ⟨ContinuousMap.continuous_of_continuous_uncurry _ ae5,
      ContinuousMap.continuous_of_continuous_uncurry _ d5d⟩
  exact ⟨⟨f, hf⟩, htrace⟩
end PoincareMT.u9
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (d : ℝ → ℝ → M)
  {phi : ℝ → ℝ} {t x : ℝ}
theorem fcZ
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t))
    (jw : Ja ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hS : Qe 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨d y t, afv F d t y⟩ : Qf (𝓡 n) M))
      (phi x)) :
    abB F (fun y s => d (phi y) s) t x =
      abB F d t (phi x) := by
  unfold abB
  rw [dOy F d hd jw hpos hS]
theorem kZm
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t))
    (jw : Ja ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hS : Qe 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨d y t, afv F d t y⟩ : Qf (𝓡 n) M))
      (phi x)) :
    ah2 F (fun y s => d (phi y) s) t x = ah2 F d t (phi x) := by
  unfold ah2
  rw [fcZ F d hd jw hpos hS]
theorem tPN
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t))
    (jw : Ja ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hS : Qe 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨d y t, afv F d t y⟩ : Qf (𝓡 n) M))
      (phi x)) (epsilon : ℝ) :
    ati F (fun y s => d (phi y) s) epsilon t x =
      ati F d epsilon t (phi x) := by
  unfold ati
  rw [fcZ F d hd jw hpos hS]
theorem k0G
    (hd : Qe 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t) (phi x))
    (jw : Qm ℝ phi x) (hpos : 0 < deriv phi x) :
    ajm F (fun y s => d (phi y) s) t x =
      ajm F d t (phi x) := by
  unfold ajm
  rw [hW7 F d hd jw.hasDerivAt hpos]
theorem okQ {f : ℝ → ℝ}
    (hd : Qe 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t) (phi x))
    (jw : Qm ℝ phi x) (hpos : 0 < deriv phi x)
    (hf : Qm ℝ f (phi x)) :
    ab4 F (fun y s => d (phi y) s) t (fun y => f (phi y)) x =
      ab4 F d t f (phi x) := by
  unfold ab4
  have hcomp : deriv (fun y => f (phi y)) x = deriv f (phi x) * deriv phi x :=
    deriv_comp x hf jw
  rw [cr5 F d hd jw.hasDerivAt hpos.le, hcomp]
  rw [mul_inv_rev]
  calc
    (oc F d t (phi x))⁻¹ * (deriv phi x)⁻¹ * (deriv f (phi x) * deriv phi x) =
        (oc F d t (phi x))⁻¹ * deriv f (phi x) *
          ((deriv phi x)⁻¹ * deriv phi x) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hpos.ne', mul_one]
theorem tPL {f : ℝ → ℝ}
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => d y t))
    (jw : Ja ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hf : ∀ y, Qm ℝ f (phi y))
    (hDf : Qm ℝ (ab4 F d t f) (phi x)) :
    am2 F (fun y s => d (phi y) s) t (fun y => f (phi y)) x =
      am2 F d t f (phi x) := by
  have fO : ab4 F (fun y s => d (phi y) s) t (fun y => f (phi y)) =
      fun y => ab4 F d t f (phi y) :=
    funext fun y => okQ F d (hd (phi y)) (jw y) (hpos y) (hf y)
  unfold am2
  rw [fO]
  exact okQ F d (hd (phi x)) (jw x) (hpos x) hDf
section h4b
variable {F' : bY n M (Set.Icc a b)} {circumference : ℝ}
  (P : oY.ac5 F' circumference) (c : ℝ → ℝ → P.charts.Point)
theorem slope_comp
    (hc : Qe 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun y => c y t) (phi x))
    (jw : Qm ℝ phi x) (hpos : 0 < deriv phi x) :
    aoD P (fun y s => c (phi y) s) t x = aoD P c t (phi x) := by
  let := P.charts.chartedSpace
  unfold aoD
  rw [hW7 P.flow c hc jw.hasDerivAt hpos]
end h4b
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
theorem tNW (hc : aeE F c)
    {alpha beta : ℝ} (hab : alpha ≤ beta) (x0 r : ℝ)
    (psi : ℝ → ℝ) (aad : Continuous psi)
    (d5O : ∀ z, 0 ≤ psi z ∧ psi z ≤ 1)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : t ∈ Icc a b) :
    let Iε := ∫ x in alpha..beta, psi (akH F c t x0 x / r) *
      ati F c ε t x * oc F c t x
    let I := ∫ x in alpha..beta, psi (akH F c t x0 x / r) *
      ah2 F c t x * oc F c t x
    0 ≤ Iε - I ∧ Iε - I ≤ ε * akH F c t alpha beta := by
  dsimp only
  let phi := fun x => psi (akH F c t x0 x / r)
  let h := ati F c ε t
  let k := ah2 F c t
  let v := oc F c t
  have hv : Continuous v := (bdE F c hc).comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hh : Continuous h := (jrl F c hc ε).comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  have hk : Continuous k := (dl5 F c hc).comp_continuous
    (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  have oO : Continuous (fun x => akH F c t x0 x) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hv.integral_hasStrictDerivAt x0 x).hasDerivAt.continuousAt
  have jw : Continuous phi := aad.comp (oO.div_const r)
  have hhi : IntervalIntegrable (fun x => phi x * h x * v x) volume alpha beta :=
    ((jw.mul hh).mul hv).intervalIntegrable alpha beta
  have hki : IntervalIntegrable (fun x => phi x * k x * v x) volume alpha beta :=
    ((jw.mul hk).mul hv).intervalIntegrable alpha beta
  change 0 ≤ (∫ x in alpha..beta, phi x * h x * v x) -
      (∫ x in alpha..beta, phi x * k x * v x) ∧
    (∫ x in alpha..beta, phi x * h x * v x) -
      (∫ x in alpha..beta, phi x * k x * v x) ≤ ε * akH F c t alpha beta
  rw [← intervalIntegral.integral_sub hhi hki]
  constructor
  · apply intervalIntegral.integral_nonneg_of_forall hab
    intro x
    have hdiff : 0 ≤ h x - k x := sub_nonneg.mpr (fIA F c ε t x)
    have hp : 0 ≤ phi x := (d5O _).1
    have hv0 : 0 ≤ v x := aPJ F c t x
    nlinarith only [mul_nonneg (mul_nonneg hp hdiff) hv0]
  · calc
      _ ≤ ∫ x in alpha..beta, ε * v x := by
        apply intervalIntegral.integral_mono_on hab (hhi.sub hki)
          ((hv.const_mul ε).intervalIntegrable alpha beta)
        intro x _hx
        have hp : 0 ≤ phi x := (d5O _).1
        have hp1 : phi x ≤ 1 := (d5O _).2
        have hv0 : 0 ≤ v x := aPJ F c t x
        calc
          _ = phi x * (h x - k x) * v x := by ring
          _ ≤ phi x * ε * v x := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (k1j F c hε t x) hp) hv0
          _ ≤ ε * v x := by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp1 hε) hv0
      _ = _ := intervalIntegral.integral_const_mul _ _
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem k1v (hc : aeE F c)
    {t r : ℝ} (ht : t ∈ Set.Icc a b) (hr : 0 < r) (x0 x : ℝ)
    (psi : ℝ → ℝ) (aad : Qc ℝ 2 psi) :
    Qk (fun y => psi (akH F c t x0 y / r))
        ((deriv psi (akH F c t x0 x / r) / r) * oc F c t x) x ∧
      ab4 F c t (fun y => psi (akH F c t x0 y / r)) x =
        deriv psi (akH F c t x0 x / r) / r ∧
      am2 F c t (fun y => psi (akH F c t x0 y / r)) x =
        deriv (deriv psi) (akH F c t x0 x / r) / r ^ 2 := by
  let v := oc F c t
  let z := fun y => akH F c t x0 y / r
  let phi := fun y => psi (z y)
  have hv : Ql v :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  have alA (y : ℝ) : 0 < v y := aDl F c hc ht y
  have hz (y : ℝ) : Qk z (v y / r) y :=
    (hv.integral_hasStrictDerivAt x0 y).hasDerivAt.div_const r
  have hp (y : ℝ) : Qk phi ((deriv psi (z y) / r) * v y) y := by
    apply (((aad.differentiable (by norm_num)) (z y)).hasDerivAt.comp y (hz y)).congr_deriv
    ring
  have fO (y : ℝ) : ab4 F c t phi y = deriv psi (z y) / r := by
    change (v y)⁻¹ * deriv phi y = _
    rw [(hp y).deriv]
    field_simp [(alA y).ne', hr.ne']
  have hfun : ab4 F c t phi = fun y => deriv psi (z y) / r :=
    funext fO
  have kJ : Qk (fun y => deriv psi (z y) / r)
      (deriv (deriv psi) (z x) * v x / r ^ 2) x := by
    apply (((aad.differentiable_deriv_two (z x)).hasDerivAt.comp x (hz x)).div_const r).congr_deriv
    ring
  refine ⟨hp x, fO x, ?_⟩
  change ab4 F c t (ab4 F c t phi) x = _
  rw [hfun]
  change (v x)⁻¹ * deriv (fun y => deriv psi (z y) / r) x =
    deriv (deriv psi) (z x) / r ^ 2
  rw [kJ.deriv]
  field_simp [(alA x).ne', hr.ne']
theorem tN5 (hc : aeE F c)
    {t r : ℝ} (ht : t ∈ Set.Icc a b) (hr : 0 < r) (x0 x : ℝ)
    (psi : ℝ → ℝ) (aad : Qc ℝ 2 psi) {P1 P2 : ℝ}
    (hP1 : |deriv psi (akH F c t x0 x / r)| ≤ P1)
    (hP2 : |deriv (deriv psi) (akH F c t x0 x / r)| ≤ P2) :
    |ab4 F c t (fun y => psi (akH F c t x0 y / r)) x| ≤ P1 / r ∧
      |am2 F c t (fun y => psi (akH F c t x0 y / r)) x| ≤
        P2 / r ^ 2 := by
  obtain ⟨_, fO, kJ⟩ := k1v F c hc ht hr x0 x psi aad
  rw [fO, kJ, abs_div, abs_div, abs_of_pos hr, abs_of_nonneg (sq_nonneg r)]
  exact ⟨div_le_div_of_nonneg_right hP1 hr.le,
    div_le_div_of_nonneg_right hP2 (sq_nonneg r)⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem tOh (hc : aeE F c)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (phi h : ℝ → ℝ)
    (jw : Qc ℝ 2 phi) (hh : Qc ℝ 2 h) (alpha beta : ℝ) :
    (∫ x in alpha..beta,
      (phi x * am2 F c t h x -
        h x * am2 F c t phi x) * oc F c t x) =
      (phi beta * ab4 F c t h beta -
        h beta * ab4 F c t phi beta) -
      (phi alpha * ab4 F c t h alpha -
        h alpha * ab4 F c t phi alpha) := by
  have hv : Qc ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  have hpos (x : ℝ) : 0 < oc F c t x :=
    aDl F c hc (Set.Ioo_subset_Icc_self ht) x
  have fO {f : ℝ → ℝ} (hf : Qc ℝ 2 f) :
      Qc ℝ 1 (ab4 F c t f) :=
    ((hv.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).inv (fun x => (hpos x).ne')).mul
      hf.deriv'
  have kJ {f : ℝ → ℝ} (hf : Qc ℝ 2 f) :
      Ql (am2 F c t f) :=
    (hv.continuous.inv₀ (fun x => (hpos x).ne')).mul
      (fO hf).continuous_deriv_one
  let W := fun x => phi x * ab4 F c t h x -
    h x * ab4 F c t phi x
  have hW (x : ℝ) : Qk W
      ((phi x * am2 F c t h x -
        h x * am2 F c t phi x) * oc F c t x) x := by
    have c9o := ((jw.differentiable (by norm_num)) x).hasDerivAt
    have hh' := ((hh.differentiable (by norm_num)) x).hasDerivAt
    have gsg := (((fO jw).differentiable (by norm_num)) x).hasDerivAt
    have hDh := (((fO hh).differentiable (by norm_num)) x).hasDerivAt
    apply ((c9o.mul hDh).sub (hh'.mul gsg)).congr_deriv
    dsimp only [am2, ab4]
    field_simp [(hpos x).ne']
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x)
    ((((jw.continuous.mul (kJ hh)).sub
      (hh.continuous.mul (kJ jw))).mul hv.continuous).intervalIntegrable alpha beta)
theorem tN4 (hc : aeE F c)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (phi h : ℝ → ℝ)
    (jw : Qc ℝ 2 phi) (hh : Qc ℝ 2 h) (alpha beta : ℝ)
    (k1i : phi alpha = 0) (h3E : phi beta = 0)
    (hDA : ab4 F c t phi alpha = 0)
    (hDB : ab4 F c t phi beta = 0) :
    (∫ x in alpha..beta,
      phi x * am2 F c t h x * oc F c t x) =
      ∫ x in alpha..beta,
        h x * am2 F c t phi x * oc F c t x := by
  have hv : Qc ℝ ∞ (oc F c t) :=
    (bqj F c hc).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  have hpos (x : ℝ) : 0 < oc F c t x :=
    aDl F c hc (Set.Ioo_subset_Icc_self ht) x
  have fO {f : ℝ → ℝ} (hf : Qc ℝ 2 f) :
      Qc ℝ 1 (ab4 F c t f) :=
    ((hv.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).inv (fun x => (hpos x).ne')).mul
      hf.deriv'
  have kJ {f : ℝ → ℝ} (hf : Qc ℝ 2 f) :
      Ql (am2 F c t f) :=
    (hv.continuous.inv₀ (fun x => (hpos x).ne')).mul
      (fO hf).continuous_deriv_one
  have hleft : Qz (fun x =>
      phi x * am2 F c t h x * oc F c t x)
      MeasureTheory.volume alpha beta :=
    ((jw.continuous.mul (kJ hh)).mul hv.continuous).intervalIntegrable alpha beta
  have hright : Qz (fun x =>
      h x * am2 F c t phi x * oc F c t x)
      MeasureTheory.volume alpha beta :=
    ((hh.continuous.mul (kJ jw)).mul hv.continuous).intervalIntegrable alpha beta
  have alh := tOh F c hc ht phi h jw hh alpha beta
  simp only [k1i, h3E, hDA, hDB, zero_mul, mul_zero, sub_zero] at alh
  simp_rw [sub_mul] at alh
  rw [intervalIntegral.integral_sub hleft hright] at alh
  exact sub_eq_zero.mp alh
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem okk (hc : aeE F c)
    {K0 K1 K2 : ℝ} (af6 : awg F K0 K1 K2)
    {alpha beta : ℝ} (hab : alpha ≤ beta)
    {t B : ℝ} (ht : t ∈ Set.Ioo a b)
    (hB : ∀ x ∈ Set.Icc alpha beta, ah2 F c t x ≤ B) :
    |deriv (fun s => akH F c s alpha beta) t| ≤
      K2 * akH F c t alpha beta +
        B * aNF F c t alpha beta := by
  have hclosed := Set.Ioo_subset_Icc_self ht
  have hV : Ql (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, hclosed⟩)
  have hK : Ql (ah2 F c t) :=
    (dl5 F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, hclosed⟩)
  have hKv : Qz
      (fun x => ah2 F c t x * oc F c t x)
      MeasureTheory.volume alpha beta := (hK.mul hV).intervalIntegrable alpha beta
  have csq : Qz (oc F c t) MeasureTheory.volume alpha beta :=
    hV.intervalIntegrable alpha beta
  rw [(gsx F c hc hab ht).deriv, abs_neg]
  calc
    _ ≤ ∫ x in alpha..beta,
        |(abB F c t x + ajm F c t x) *
          oc F c t x| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ x in alpha..beta,
        K2 * oc F c t x +
          B * (ah2 F c t x * oc F c t x) := by
      apply intervalIntegral.integral_mono_on hab
        ((k1J F c hc ht).abs.intervalIntegrable _ _)
        ((csq.const_mul K2).add (hKv.const_mul B))
      intro x hx
      have hunit := (bxQ F c hc hclosed x).le
      have m5 : |ajm F c t x| ≤ K2 :=
        af6.e4 t hclosed (c x t)
          (afv F c t x) (afv F c t x) hunit hunit
      have hq : abB F c t x ≤ B * ah2 F c t x := by
        have h := mul_le_mul_of_nonneg_right (hB x hx) (bIe F c t x)
        simpa only [← pow_two, bLo] using h
      calc
        |(abB F c t x + ajm F c t x) *
            oc F c t x| =
          |abB F c t x + ajm F c t x| *
            oc F c t x := by rw [abs_mul, abs_of_nonneg (aPJ F c t x)]
        _ ≤ (abB F c t x + K2) * oc F c t x := by
          apply mul_le_mul_of_nonneg_right _ (aPJ F c t x)
          calc
            _ ≤ |abB F c t x| + |ajm F c t x| :=
              abs_add_le _ _
            _ ≤ abB F c t x + K2 := by
              rw [abs_of_nonneg (bOJ F c t x)]
              exact add_le_add le_rfl m5
        _ ≤ (B * ah2 F c t x + K2) * oc F c t x :=
          mul_le_mul_of_nonneg_right (add_le_add hq le_rfl) (aPJ F c t x)
        _ = K2 * oc F c t x +
            B * (ah2 F c t x * oc F c t x) := by ring
    _ = K2 * akH F c t alpha beta +
        B * aNF F c t alpha beta := by
      rw [intervalIntegral.integral_add (csq.const_mul K2) (hKv.const_mul B),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl
theorem okD (hc : aeE F c)
    {K0 K1 K2 : ℝ} (af6 : awg F K0 K1 K2)
    (hK2 : 0 ≤ K2) {alpha beta : ℝ} (hab : alpha ≤ beta)
    {s T cfD clg : ℝ} (hs : a ≤ s) (hT : T ≤ b) (hsT : s < T)
    (_hTheta : 0 ≤ clg)
    (hL : ∀ tau ∈ Set.Ioo s T, akH F c tau alpha beta ≤ cfD)
    (jrc : ∀ tau ∈ Set.Ioo s T,
      aNF F c tau alpha beta ≤ clg)
    (bdD : ∀ tau ∈ Set.Ioo s T, ∀ x ∈ Set.Icc alpha beta,
      abB F c tau x ≤ 2 / (tau - s))
    {t : ℝ} (ht : t ∈ Set.Icc s T) :
    akH F c s alpha beta ≤
      akH F c t alpha beta + K2 * cfD * (t - s) +
        2 * Real.sqrt 2 * clg * Real.sqrt (t - s) := by
  let L : ℝ → ℝ := fun tau => akH F c tau alpha beta
  let G : ℝ → ℝ := fun tau => L tau + K2 * cfD * (tau - s) +
    2 * Real.sqrt 2 * clg * Real.sqrt (tau - s)
  have k1K : Qi L (Set.Icc s T) :=
    (k0Y F c hc alpha beta).mono (Set.Icc_subset_Icc hs hT)
  have hG : Qi G (Set.Icc s T) :=
    (k1K.add (by fun_prop)).add (by fun_prop)
  have hd (tau : ℝ) (kB : tau ∈ Set.Ioo s T) :
      Qk G (deriv L tau + K2 * cfD +
        Real.sqrt 2 * clg / Real.sqrt (tau - s)) tau := by
    have htime : tau ∈ Set.Ioo a b := ⟨hs.trans_lt kB.1, kB.2.trans_le hT⟩
    have hroot : Real.sqrt (tau - s) ≠ 0 :=
      (Real.sqrt_pos.mpr (sub_pos.mpr kB.1)).ne'
    have uj : Qk L (deriv L tau) tau :=
      (gsx F c hc hab htime).differentiableAt.hasDerivAt
    have aj7 := ((hasDerivAt_id tau).sub_const s).const_mul (K2 * cfD)
    have yT := (((hasDerivAt_id tau).sub_const s).sqrt
      (sub_pos.mpr kB.1).ne').const_mul (2 * Real.sqrt 2 * clg)
    apply ((uj.add aj7).add yT).congr_deriv
    simp only [id_eq]
    field_simp [hroot]
  have hnonneg (tau : ℝ) (kB : tau ∈ Set.Ioo s T) :
      0 ≤ deriv L tau + K2 * cfD +
        Real.sqrt 2 * clg / Real.sqrt (tau - s) := by
    have htime : tau ∈ Set.Ioo a b := ⟨hs.trans_lt kB.1, kB.2.trans_le hT⟩
    have hcap (x : ℝ) (hx : x ∈ Set.Icc alpha beta) :
        ah2 F c tau x ≤ Real.sqrt 2 / Real.sqrt (tau - s) := by
      exact (Real.sqrt_le_sqrt (bdD tau kB x hx)).trans_eq
        (Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) (tau - s))
    have j4 : |deriv L tau| ≤ K2 * cfD +
        Real.sqrt 2 * clg / Real.sqrt (tau - s) := by
      calc
        _ ≤ K2 * L tau + (Real.sqrt 2 / Real.sqrt (tau - s)) *
            aNF F c tau alpha beta :=
          okk F c hc af6 hab htime hcap
        _ ≤ K2 * cfD + (Real.sqrt 2 / Real.sqrt (tau - s)) * clg :=
          add_le_add (mul_le_mul_of_nonneg_left (hL tau kB) hK2)
            (mul_le_mul_of_nonneg_left (jrc tau kB)
              (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        _ = _ := by ring
    linarith [neg_abs_le (deriv L tau)]
  have hmono : MonotoneOn G (Set.Icc s T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s T) hG
      (fun tau kB => (hd tau (by simpa only [interior_Icc] using kB)).hasDerivWithinAt)
      (fun tau kB => hnonneg tau (by simpa only [interior_Icc] using kB))
  have h := hmono (show s ∈ Set.Icc s T from ⟨le_rfl, hsT.le⟩) ht ht.1
  simpa only [G, L, sub_self, Real.sqrt_zero, mul_zero, add_zero] using h
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem tO9 (hc : aeE F c)
    (alpha beta : ℝ) :
    Qi (fun t => aNF F c t alpha beta) (Set.Icc a b) :=
  ((dl5 F c hc).mul
    (bdE F c hc)).epT alpha beta
theorem okE (hc : aeE F c)
    {alpha beta : ℝ} (hab : alpha ≤ beta)
    (p8 : beta ≤ alpha + c9)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    akH F c t alpha beta ≤ aik F c t := by
  have hV : Ql (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨Set.mem_univ _, ht⟩)
  calc
    _ ≤ ∫ x in alpha..alpha + c9, oc F c t x :=
      intervalIntegral.integral_mono_interval le_rfl hab p8
        (Filter.Eventually.of_forall (aPJ F c t)) (hV.intervalIntegrable _ _)
    _ = aik F c t := by
      simpa only [zero_add, aik] using
        (czl F c hc ht).intervalIntegral_add_eq alpha 0
theorem k1L (hc : aeE F c)
    {alpha beta : ℝ} (hab : alpha ≤ beta)
    (p8 : beta ≤ alpha + c9)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    aNF F c t alpha beta ≤ aDk F c t := by
  have hinter (s : ℝ) (hs : s ∈ Set.Ioo a b) :
      aNF F c s alpha beta ≤ aDk F c s := by
    let d : ℝ → ℝ := fun x => ah2 F c s x * oc F c s x
    have hcont : Ql d :=
      ((dl5 F c hc).mul
        (bdE F c hc)).comp_continuous
          (continuous_id.prodMk continuous_const)
          (fun _ => ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hs⟩)
    have hnonneg (x : ℝ) : 0 ≤ d x :=
      mul_nonneg (bIe F c s x) (aPJ F c s x)
    have hper : Function.Periodic d c9 := by
      intro x
      dsimp only [d, ah2]
      rw [fcY F c hc hs x,
        czl F c hc (Set.Ioo_subset_Icc_self hs) x]
    calc
      _ ≤ ∫ x in alpha..alpha + c9, d x :=
        intervalIntegral.integral_mono_interval le_rfl hab p8
          (Filter.Eventually.of_forall hnonneg) (hcont.intervalIntegrable _ _)
      _ = aDk F c s := by
        simpa only [zero_add, aDk, d] using
          hper.intervalIntegral_add_eq alpha 0
  have htime : a < b := by
    obtain ⟨s, hs, r, hr, hne⟩ := F.nontrivial
    by_contra! h
    exact hne (by linarith [hs.1, hs.2, hr.1, hr.2])
  apply le_on_closure hinter
  · simpa only [closure_Ioo htime.ne] using
      tO9 F c hc alpha beta
  · simpa only [closure_Ioo htime.ne] using fcs F c hc
  · simpa only [closure_Ioo htime.ne] using ht
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem okt
    (F : bY n M (Icc a b)) (hcompact : Qr (univ : Set M)) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ (circumference : ℝ) (P : oY.ac5 F circumference),
      ∀ (m : ℕ) (t : ℝ), t ∈ Icc a b → ∀ q : P.charts.Point,
        (∀ v : Fin (4 + m) → Qj (𝓡 (n + 1)) q,
          (∀ j, (P.flow.metric t).cV q (v j) ≤ 1) →
          |(P.flow.connection t).aaC
            (P.flow.connection t).wX m q v| ≤ K m) ∧
        (∀ v : Fin (2 + m) → Qj (𝓡 (n + 1)) q,
          (∀ j, (P.flow.metric t).cV q (v j) ≤ 1) →
          |(P.flow.connection t).aaC
            (P.flow.connection t).v9 m q v| ≤ K m) := by
  classical
  have hsmooth {k : ℕ} (t : ℝ) (T : r6 n M k)
      (hT : vX T) (m : ℕ) :
      vX ((F.connection t).aaC T m) := by
    induction m with
    | zero => exact hT
    | succ m ih => exact M04.aBA (F.connection t) ih
  have hbounds (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x : M,
      (∀ v : Fin (4 + m) → Qj (𝓡 n) x,
        (∀ j, (F.metric t).cV x (v j) ≤ 1) →
        |(F.connection t).aaC
          (F.connection t).wX m x v| ≤ K) ∧
      (∀ v : Fin (2 + m) → Qj (𝓡 n) x,
        (∀ j, (F.metric t).cV x (v j) ≤ 1) →
        |(F.connection t).aaC
          (F.connection t).v9 m x v| ≤ K) := by
    obtain ⟨KR, hKR, hR⟩ := oY.dlN F hcompact
      (fun t => (F.connection t).aaC
        (F.connection t).wX m)
      (fun t => hsmooth t _ (M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t)) m)
      (fun U hU X hX => M04.dzv F
        (fun t => M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t))
        (fun V hV Y hY => M04.epW F hV Y hY) m hU hX)
    obtain ⟨KC, _hKC, hC⟩ := oY.dlN F hcompact
      (fun t => (F.connection t).aaC
        (F.connection t).v9 m)
      (fun t => hsmooth t _ (M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t)) m)
      (fun U hU X hX => M04.dzv F
        (fun t => M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t))
        (fun V hV Y hY => M04.contMDiffOn_flow_ricciEvaluation F hV hY) m hU hX)
    refine ⟨max KR KC, hKR.trans (le_max_left _ _), ?_⟩
    intro t ht x
    exact ⟨fun v hv => (hR t ht x v hv).trans (le_max_left _ _),
      fun v hv => (hC t ht x v hv).trans (le_max_right _ _)⟩
  choose K hK hbound using hbounds
  refine ⟨K, hK, ?_⟩
  intro circumference P m t ht q
  let := P.charts.chartedSpace
  have hnorm (V : Qj (𝓡 (n + 1)) q) :
      (F.metric t).cV q.1 (P.charts.split q V).1 ≤
        (P.flow.metric t).cV q V := by
    apply Real.sqrt_le_sqrt
    rw [P.ahN]
    have hc : 0 ≤ P.circle.abN.inner q.2
        (P.charts.split q V).2 (P.charts.split q V).2 := by
      by_cases hz : (P.charts.split q V).2 = 0
      · simp only [hz, map_zero, le_refl]
      · exact (P.circle.abN.pos q.2 _ hz).le
    exact le_add_of_nonneg_right hc
  constructor
  · intro v hv
    have aAx := oku
      (F.metric t) (F.connection t) P.circle P.charts
      (P.flow.metric t) (P.flow.connection t) (P.ahN t)
      (F.connection t).wX (P.flow.connection t).wX
      (M04.isSmoothCovariantTensor_riemannEvaluation (F.connection t))
      (M04.isSmoothCovariantTensor_riemannEvaluation (P.flow.connection t))
      (fun y w => oY.h3P
        (F.metric t) (F.connection t) P.circle P.charts
        (P.flow.metric t) (P.flow.connection t) (P.ahN t) y (w 0) (w 1) (w 2) (w 3))
      m q v
    rw [aAx]
    exact (hbound m t ht q.1).1 _ (fun j => (hnorm (v j)).trans (hv j))
  · intro v hv
    have aAx := oku
      (F.metric t) (F.connection t) P.circle P.charts
      (P.flow.metric t) (P.flow.connection t) (P.ahN t)
      (F.connection t).v9 (P.flow.connection t).v9
      (M04.isSmoothCovariantTensor_ricciEvaluation (F.connection t))
      (M04.isSmoothCovariantTensor_ricciEvaluation (P.flow.connection t))
      (fun y w => oY.ep1
        (F.metric t) (F.connection t) P.circle P.charts
        (P.flow.metric t) (P.flow.connection t) (P.ahN t) y (w 0) (w 1))
      m q v
    rw [aAx]
    exact (hbound m t ht q.1).2 _ (fun j => (hnorm (v j)).trans (hv j))
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem tEZ
    {g : RiemannianMetric n M} (D : aO g) (c : ℝ → ℝ → M)
    {Omega : Set (ℝ × ℝ)} (aoV : IsOpen Omega)
    (hc : Qs 𝓘(ℝ, ℝ × ℝ) (𝓡 n) 1
      (fun z : ℝ × ℝ => c z.1 z.2) Omega)
    (hT : Qs 𝓘(ℝ, ℝ × ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun z : ℝ × ℝ => (⟨c z.1 z.2,
        jV (fun s => c z.1 s) z.2⟩ : Qf (𝓡 n) M)) Omega)
    {x t : ℝ} (hxt : (x, t) ∈ Omega) :
    Qe 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n))
      (fun s => (⟨c x s, jV (fun y => c y s) x⟩ :
        Qf (𝓡 n) M)) t ∧
      adf D (fun s => c x s)
          (fun s => jV (fun y => c y s) x) t =
        adf D (fun y => c y t)
          (fun y => jV (fun s => c y s) t) x := by
  let p := c x t
  let e := chartAt E p
  let U := Omega ∩ (fun z : ℝ × ℝ => c z.1 z.2) ⁻¹' e.source
  have hU : IsOpen U := hc.continuousOn.isOpen_inter_preimage aoV e.open_source
  have hbase : c x t ∈ e.source := mem_chart_source E p
  have hz : (x, t) ∈ U := ⟨hxt, hbase⟩
  let q : ℝ × ℝ → E := fun z => e (c z.1 z.2)
  let R : ℝ × ℝ → E := fun z =>
    mfderiv (𝓡 n) (𝓡 n) e (c z.1 z.2) (jV (fun s => c z.1 s) z.2)
  have hq : Qo ℝ 1 q U :=
    (contMDiffOn_chart.comp (hc.mono inter_subset_left) (fun z hz => hz.2)).contDiffOn
  have lC : Qs (𝓡 n) (𝓡 n) 2 e e.source := contMDiffOn_chart
  have hpush := (lC.contMDiffOn_tangentMapWithin (m := 1) (by norm_num)
    e.open_source.uniqueMDiffOn).comp (hT.mono inter_subset_left) (fun z hz => hz.2)
  have hR : Qo ℝ 1 R U := by
    have h := ((contMDiff_snd_tangentBundle_modelSpace (n := 1) E (𝓡 n)).comp_contMDiffOn
      hpush).contDiffOn
    apply h.congr
    intro z hz
    change mfderiv (𝓡 n) (𝓡 n) e (c z.1 z.2)
        (jV (fun s => c z.1 s) z.2) =
      mfderivWithin (𝓡 n) (𝓡 n) e e.source (c z.1 z.2)
        (jV (fun s => c z.1 s) z.2)
    rw [mfderivWithin_of_isOpen e.open_source hz.2]
  have bsL (z : ℝ × ℝ) (hz : z ∈ U) :
      Qe 𝓘(ℝ, ℝ × ℝ) (𝓡 n)
        (fun z : ℝ × ℝ => c z.1 z.2) z :=
    (hc.contMDiffAt (aoV.mem_nhds hz.1)).mdifferentiableAt (by norm_num)
  have hfst (z : ℝ × ℝ) : Qe 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y : ℝ => (y, z.2)) z.1 :=
    (differentiableAt_id.prodMk (differentiableAt_const z.2)).mdifferentiableAt
  have hsnd (z : ℝ × ℝ) : Qe 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun s : ℝ => (z.1, s)) z.2 :=
    ((differentiableAt_const z.1).prodMk differentiableAt_id).mdifferentiableAt
  have htime (z : ℝ × ℝ) (hz : z ∈ U) :
      Qk (fun s => q (z.1, s)) (R z) z.2 :=
    bWa p (fun s => c z.1 s) z.2 hz.2
      (by simpa only [Function.comp_def] using (bsL z hz).comp z.2 (hsnd z))
  have oD (z : ℝ × ℝ) (hz : z ∈ U) :
      Qm ℝ (fun y => q (y, z.2)) z.1 := by
    have hdq : Qm ℝ q z :=
      (hq.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    have w8 : Qm ℝ (fun y : ℝ => (y, z.2)) z.1 :=
      differentiableAt_id.prodMk (differentiableAt_const z.2)
    exact hdq.comp z.1 (g := q) (f := fun y : ℝ => (y, z.2)) w8
  have hX (z : ℝ × ℝ) (hz : z ∈ U) :
      aaf p (deriv (fun y => q (y, z.2)) z.1) (c z.1 z.2) =
        jV (fun y => c y z.2) z.1 :=
    bOK p (fun y => c y z.2) z.1 _ hz.2
      (by simpa only [Function.comp_def] using (bsL z hz).comp z.1 (hfst z))
      (oD z hz).hasDerivAt
  have hY (z : ℝ × ℝ) (hz : z ∈ U) :
      aaf p (R z) (c z.1 z.2) = jV (fun s => c z.1 s) z.2 :=
    bOK p (fun s => c z.1 s) z.2 _ hz.2
      (by simpa only [Function.comp_def] using (bsL z hz).comp z.2 (hsnd z)) (htime z hz)
  let V : Set ℝ := (fun s : ℝ => (x, s)) ⁻¹' U
  let W : Set ℝ := (fun y : ℝ => (y, t)) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have hW : IsOpen W := hU.preimage (continuous_id.prodMk continuous_const)
  let v : ℝ → E := fun s => deriv (fun y => q (y, s)) x
  let w : ℝ → E := fun y => R (y, t)
  have hdv (s : ℝ) (hs : s ∈ V) : Qk v (fderiv ℝ R (x, s) (1, 0)) s :=
    tHU hU hq hR htime hs
  have hv : Qo ℝ 1 v V := by
    apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hV).mpr
    refine ⟨fun s hs => (hdv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply contDiffOn_zero.mpr
    have hRx : Qi (fun z : ℝ × ℝ => fderiv ℝ R z (1, 0)) U :=
      ((hR.fderiv_of_isOpen hU (m := 0) (by norm_num)).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).continuousOn
    have hcont := hRx.comp (s := V) (f := fun s : ℝ => (x, s))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => hs)
    exact hcont.congr (fun s hs => (hdv s hs).deriv)
  have hw : Qo ℝ 1 w W :=
    hR.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => hy)
  have hY4 : Qs 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun s => c x s) V :=
    (hc.mono inter_subset_left).comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (fun _ hs => hs)
  have epH : Qs 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun s => (⟨c x s, jV (fun y => c y s) x⟩ :
        Qf (𝓡 n) M)) V := by
    have h := (kY9 p v V hv).comp
      (contMDiffOn_id.prodMk hY4) (fun s hs => ⟨hs, hs.2⟩)
    apply h.congr
    intro s hs
    exact congrArg (Bundle.TotalSpace.mk' E (c x s)) (hX (x, s) hs).symm
  refine ⟨(epH.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num), ?_⟩
  have hleft : adf D (fun s => c x s)
        (fun s => jV (fun y => c y s) x) t =
      aaf p (deriv v t) (c x t) +
        D.connection (aaf p (v t)) (c x t) (jV (fun s => c x s) t) := by
    calc
      _ = adf D (fun s => c x s)
          (fun s => aaf p (v s) (c x s)) t :=
        oY.bsN D (γ := fun s => c x s)
          (Y := fun s => jV (fun y => c y s) x)
          (Z := fun s => aaf p (v s) (c x s)) (by
          filter_upwards [hV.mem_nhds hz] with s hs
          exact (hX (x, s) hs).symm)
      _ = _ := grL D p (gamma := fun s => c x s) (x := t)
        (by simpa only [Function.comp_def] using (bsL (x, t) hz).comp t (hsnd (x, t)))
        hbase hV hz v hv
  have hright : adf D (fun y => c y t)
        (fun y => jV (fun s => c y s) t) x =
      aaf p (deriv w x) (c x t) +
        D.connection (aaf p (w x)) (c x t) (jV (fun y => c y t) x) := by
    calc
      _ = adf D (fun y => c y t)
          (fun y => aaf p (w y) (c y t)) x :=
        oY.bsN D (γ := fun y => c y t)
          (Y := fun y => jV (fun s => c y s) t)
          (Z := fun y => aaf p (w y) (c y t)) (by
          filter_upwards [hW.mem_nhds hz] with y hy
          exact (hY (y, t) hy).symm)
      _ = _ := grL D p (gamma := fun y => c y t) (x := x)
        (by simpa only [Function.comp_def] using (bsL (x, t) hz).comp x (hfst (x, t)))
        hbase hW hz w hw
  have hdw : Qk w (fderiv ℝ R (x, t) (1, 0)) x := by
    have hdR : Qm ℝ R (x, t) :=
      (hR.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
    exact M08.bkj R hdR
  have aaL (z : E) :=
    ((biP p z).contMDiffAt (e.open_source.mem_nhds hbase)).mdifferentiableAt
      (by simp)
  have bl7 := D.connection.torsion_eq_zero_iff.mp D.aTg
    (aaL (w x)) (aaL (v t))
  rw [cZw p (w x) (v t) (c x t) hbase] at bl7
  have hconn := sub_eq_zero.mp bl7
  rw [hleft, hright, (hdv t hz).deriv, hdw.deriv, ← hY (x, t) hz, ← hX (x, t) hz]
  exact congrArg (_ + ·) hconn
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.u9
open amv cfq
variable {iota : Type*} [Countable iota]
  [MeasurableSpace (State iota)] [BorelSpace (State iota)]
structure csa (lambda : iota → NNReal) (w : State iota) (T : ℝ) where
  toFun : ℝ → State iota → State iota
  measurable : Measurable (Function.uncurry toFun)
  czq : MemLp (fun t => toFun t 0) 2 (aeL T)
  bV9 : NNReal
  aI9 : NNReal
  aOp : NNReal
  mixed : ∀ᵐ t ∂aeL T, ∀ x y,
    ‖toFun t x - toFun t y‖ ≤ (bV9 : ℝ) * ‖x - y‖ +
      (aI9 : ℝ) *
        (max ‖aea lambda x‖ ‖aea lambda y‖ * ‖x - y‖ +
          ‖aea lambda (x - y)‖ * ‖aII lambda w t + y‖) +
      (aOp : ℝ) * ‖aea lambda (x - y)‖
namespace csa
variable {lambda : iota → NNReal} {w : State iota} {T : ℝ}
  (N : csa lambda w T)
omit [BorelSpace (State iota)] in
theorem tIL : ∀ᵐ t ∂aeL T, ∀ x,
    ‖N.toFun t x‖ ≤
      ((N.bV9 : ℝ) + N.aI9 * ‖aea lambda x‖ +
        N.aOp) * ‖x‖ +
      (N.aI9 : ℝ) * ‖aea lambda x‖ *
        ‖aII lambda w t‖ + ‖N.toFun t 0‖ := by
  filter_upwards [N.mixed] with t ht
  intro x
  have h := ht x 0
  simp only [map_zero, norm_zero, max_eq_left (norm_nonneg _), sub_zero, add_zero] at h
  have hJ := mul_le_mul_of_nonneg_left (grN lambda x)
    N.aOp.coe_nonneg
  calc
    _ ≤ ‖N.toFun t x - N.toFun t 0‖ + ‖N.toFun t 0‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by nlinarith
theorem hZh (hT : 0 ≤ T) (F : aiB iota T) :
    MemLp (fun t => N.toFun t (awD hT lambda F t)) 2 (aeL T) := by
  let H := awD hT lambda F
  let K : ℝ := (Real.sqrt T + 1) * ‖F‖
  let C : ℝ := N.bV9 + N.aI9 * K + N.aOp
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmeas : AEMeasurable (fun t => N.toFun t (H t)) (aeL T) :=
    N.measurable.comp_aemeasurable
      (measurable_id.aemeasurable.prodMk (Lp.memLp H).aestronglyMeasurable.aemeasurable)
  have aae (i : iota) :
      AEStronglyMeasurable (fun t => N.toFun t (H t) i) (aeL T) :=
    ((lp.evalCLM ℝ (fun _ : iota => ℝ) 2 i).continuous.measurable.comp_aemeasurable
      hmeas).aestronglyMeasurable
  have hsm := kZy aae
    (Eventually.of_forall (fun t => lp.memℓp (N.toFun t (H t))))
  have heq : (fun t => csh (fun i => N.toFun t (H t) i)) =
      (fun t => N.toFun t (H t)) := by
    funext t
    apply lp.ext
    funext i
    exact eLx (lp.memℓp (N.toFun t (H t))) i
  rw [heq] at hsm
  have arJ : MemLp (fun t => C * ‖H t‖ +
      (N.aI9 : ℝ) * K * ‖aII lambda w t‖ + ‖N.toFun t 0‖)
      2 (aeL T) :=
    (((Lp.memLp H).norm.const_mul C).add
      ((czp lambda w hT).1.norm.const_mul
        ((N.aI9 : ℝ) * K))).add N.czq.norm
  apply arJ.of_le hsm
  filter_upwards [N.tIL, ohL hT lambda F] with t hN ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (hN (H t)).trans
  apply add_le_add _ le_rfl
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ht N.aI9.coe_nonneg)) le_rfl
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht N.aI9.coe_nonneg) (norm_nonneg _)
noncomputable def a8U (hT : 0 ≤ T) (F : aiB iota T) :
    aiB iota T :=
  (N.hZh hT F).toLp (fun t => N.toFun t (awD hT lambda F t))
theorem d5z (hT : 0 ≤ T) (F : aiB iota T) :
    N.a8U hT F =ᵐ[aeL T]
      fun t => N.toFun t (awD hT lambda F t) :=
  (N.hZh hT F).coeFn_toLp
theorem ogI (hT : 0 ≤ T) :
    N.a8U hT 0 = N.czq.toLp (fun t => N.toFun t 0) := by
  apply Lp.ext
  have h := N.d5z hT 0
  simp only [map_zero] at h
  filter_upwards [h, N.czq.coeFn_toLp,
    Lp.coeFn_zero (State iota) 2 (aeL T)] with t ht hzero hz
  simp only [ht, hzero, hz, Pi.zero_apply]
theorem grA (hT : 0 ≤ T) (hT1 : T ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (F G : aiB iota T)
    (hF : ‖F‖ ≤ r) (hG : ‖G‖ ≤ r) :
    let P := (czp lambda w hT).1.toLp (aII lambda w)
    ‖N.a8U hT F - N.a8U hT G‖ ≤
      (2 * N.bV9 + 8 * N.aI9 * r +
        2 * N.aI9 * ‖P‖ + 2 * N.aOp * Real.sqrt T) * ‖F - G‖ := by
  let P := (czp lambda w hT).1.toLp (aII lambda w)
  let H := awD hT lambda
  let J := (aea lambda).compLpL 2 (aeL T)
  have hb (U : aiB iota T) (hU : ‖U‖ ≤ r) :
      ∀ᵐ t ∂aeL T, ‖aea lambda (H U t)‖ ≤ 2 * r :=
    (eLA hT hT1 lambda U).mono
      (fun _ ht => ht.trans (mul_le_mul_of_nonneg_left hU (by norm_num)))
  have hmain : ‖N.a8U hT F - N.a8U hT G‖ ≤
      ((N.bV9 : ℝ) + N.aI9 * (2 * r)) * ‖H (F - G)‖ +
      (N.aI9 : ℝ) * (2 * ‖F - G‖) * ‖P + H G‖ +
      (N.aOp : ℝ) * ‖J (H (F - G))‖ := by
    apply ohM _ _ _ _ (by positivity) (by positivity) N.aOp.coe_nonneg
    filter_upwards [N.d5z hT F, N.d5z hT G,
      Lp.coeFn_sub (N.a8U hT F) (N.a8U hT G),
      Lp.coeFn_sub (H F) (H G), (aea lambda).coeFn_compLpL (H (F - G)),
      hb F hF, hb G hG, eLA hT hT1 lambda (F - G), N.mixed,
      (czp lambda w hT).1.coeFn_toLp, Lp.coeFn_add P (H G)]
      with t hNF hNG cZx faN hJ hFt hGt hdiff hN hP hadd
    have hHt : H (F - G) t = H F t - H G t := by rw [map_sub, faN, Pi.sub_apply]
    have tIM : (P + H G) t = aII lambda w t + H G t := by
      rw [hadd, Pi.add_apply, hP]
    rw [cZx, Pi.sub_apply, hNF, hNG]
    change ‖N.toFun t (H F t) - N.toFun t (H G t)‖ ≤ _
    have h := hN (H F t) (H G t)
    rw [hHt] at hdiff
    have htop := mul_le_mul_of_nonneg_right (max_le hFt hGt) (norm_nonneg (H F t - H G t))
    have mD := mul_le_mul_of_nonneg_right hdiff
      (norm_nonneg (aII lambda w t + H G t))
    apply h.trans
    change _ ≤ _ + (N.aI9 : ℝ) * (2 * ‖F - G‖) * ‖(P + H G) t‖ +
      (N.aOp : ℝ) * ‖J (H (F - G)) t‖
    rw [tIM, hJ, hHt]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add htop mD)
      N.aI9.coe_nonneg]
  have tW : ‖H (F - G)‖ ≤ 2 * ‖F - G‖ :=
    (H.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((jqg hT lambda).trans
        (by linarith)) (norm_nonneg _))
  have hZl : ‖P + H G‖ ≤ ‖P‖ + 2 * r := by
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    exact ((H.le_opNorm G).trans (mul_le_mul_of_nonneg_right
      ((jqg hT lambda).trans (by linarith)) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hG (by norm_num))
  calc
    _ ≤ ((N.bV9 : ℝ) + N.aI9 * (2 * r)) * ‖H (F - G)‖ +
        (N.aI9 : ℝ) * (2 * ‖F - G‖) * ‖P + H G‖ +
        (N.aOp : ℝ) * ‖J (H (F - G))‖ := hmain
    _ ≤ ((N.bV9 : ℝ) + N.aI9 * (2 * r)) *
          (2 * ‖F - G‖) +
        (N.aI9 : ℝ) * (2 * ‖F - G‖) * (‖P‖ + 2 * r) +
        (N.aOp : ℝ) * (2 * Real.sqrt T * ‖F - G‖) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left tW (by positivity))
        (mul_le_mul_of_nonneg_left hZl (by positivity)))
        (mul_le_mul_of_nonneg_left (ohN hT hT1 lambda (F - G))
          N.aOp.coe_nonneg)
    _ = _ := by ring
end csa
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem oiu {g : RiemannianMetric n M}
    (D : aO g) (p : M) {gamma : ℝ → M} {U : Set ℝ}
    (hU : IsOpen U) (kN : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma U)
    (hmap : MapsTo gamma U (chartAt E p).source) {x : ℝ} (hx : x ∈ U) :
    let z : ℝ → E := fun r => chartAt E p (gamma r)
    adf D gamma (fun r => jV gamma r) x =
      aaf p
        (deriv (deriv z) x + ajp
          (g.c7 (chartAt E p).symm) (z x) (deriv z x) (deriv z x))
        (gamma x) := by
  let z : ℝ → E := fun r => chartAt E p (gamma r)
  change _ = aaf p
    (deriv (deriv z) x + ajp
      (g.c7 (chartAt E p).symm) (z x) (deriv z x) (deriv z x)) (gamma x)
  have hz : ContDiffOn ℝ 2 z U := (contMDiffOn_chart.comp kN hmap).contDiffOn
  have hv : ContDiffOn ℝ 1 (deriv z) U := hz.deriv_of_isOpen hU (by norm_num)
  have hdiff (r : ℝ) (hr : r ∈ U) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) gamma r :=
    ((kN r hr).contMDiffAt (hU.mem_nhds hr)).mdifferentiableAt (by norm_num)
  have abx (r : ℝ) (hr : r ∈ U) :
      aaf p (deriv z r) (gamma r) = jV gamma r :=
    bOK p gamma r (deriv z r) (hmap hr) (hdiff r hr)
      (((hz r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have hconn := gq2 D p (z x)
    ((chartAt E p).map_source (hmap hx)) (deriv z x) (deriv z x)
  have hbase : (chartAt E p).symm (z x) = gamma x := (chartAt E p).left_inv (hmap hx)
  rw [hbase] at hconn
  calc
    _ = adf D gamma
        (fun r => aaf p (deriv z r) (gamma r)) x := oY.bsN D (by
      filter_upwards [hU.mem_nhds hx] with r hr
      exact (abx r hr).symm)
    _ = aaf p (deriv (deriv z) x) (gamma x) +
        D.connection (aaf p (deriv z x)) (gamma x) (jV gamma x) :=
      grL D p (hdiff x hx) (hmap hx) hU hx (deriv z) hv
    _ = _ := by
      rw [← abx x hx, ← hconn]
      simp only [aaf, VectorField.mpullback, map_add]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem tDN (F : bY n M (Icc a b)) (p : M) :
    Qo ℝ ∞
      (fun z : (ℝ × E) × E => ajp
        ((F.metric z.1.1).c7 (chartAt E p).symm) z.1.2 z.2 z.2)
      ((Icc a b ×ˢ (chartAt E p).target) ×ˢ univ) := by
  intro z hz
  have hB := (kXD F p z.1 hz.1).comp z
    (s := (Icc a b ×ˢ (chartAt E p).target) ×ˢ (univ : Set E))
    contDiffWithinAt_fst (fun _ hw => hw.1)
  have hD := (tDL F p z.1 hz.1).comp z
    (s := (Icc a b ×ˢ (chartAt E p).target) ×ˢ (univ : Set E))
    contDiffWithinAt_fst (fun _ hw => hw.1)
  have hinv := (F.metric z.1.1).aVi
    (Proofs.M09.epy p z.1.2 hz.1.2).1
  have hi : ContDiffWithinAt ℝ ∞
      (fun w : (ℝ × E) × E =>
        ((F.metric w.1.1).c7 (chartAt E p).symm w.1.2).inverse)
      ((Icc a b ×ˢ (chartAt E p).target) ×ˢ univ) z := by
    convert! hinv.contDiffAt_map_inverse.comp_contDiffWithinAt z hB using 1
  have aCw : Qc ℝ ∞ (fun L : E →L[ℝ] E →L[ℝ] ℝ => L.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).contDiff
  have gn0 : Qc ℝ ∞
      (fun L : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ => L.flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).contDiff
  have hK : ContDiffWithinAt ℝ ∞
      (fun w : (ℝ × E) × E => asL
        (fderiv ℝ ((F.metric w.1.1).c7 (chartAt E p).symm) w.1.2)
        w.2 w.2) ((Icc a b ×ˢ (chartAt E p).target) ×ˢ univ) z := by
    unfold asL
    exact (((hD.clm_apply contDiffWithinAt_snd).clm_apply contDiffWithinAt_snd).add
      ((aCw.comp_contDiffWithinAt (hD.clm_apply contDiffWithinAt_snd)).clm_apply
        contDiffWithinAt_snd) |>.sub
      ((aCw.comp_contDiffWithinAt
        ((gn0.comp_contDiffWithinAt hD).clm_apply contDiffWithinAt_snd)).clm_apply
          contDiffWithinAt_snd)).const_smul _
  exact hi.clm_apply hK
end PoincareMT.u9
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT.u9
open amv
theorem tH4 {iota : Type*} [Countable iota]
    (lambda : iota → NNReal) (w : State iota) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂aeL T,
      Qk (fun s => aKK lambda s.toNNReal (aea lambda w))
        (-bff lambda w t) t := by
  have a7G := (hT9 lambda w hT).1
  have bOM : Qz (bff lambda w) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (a7G.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [bOM.ae_hasDerivAt_integral] with t ht hmem
  have hd := (hasDerivAt_const t (aea lambda w)).sub
    (ht (by simpa only [uIcc_of_le hT] using Ioc_subset_Icc_self hmem) 0 left_mem_uIcc)
  have heq : (fun s => aKK lambda s.toNNReal (aea lambda w)) =ᶠ[𝓝 t]
      (fun s => aea lambda w -
        ∫ v in (0 : ℝ)..s, bff lambda w v) := by
    filter_upwards [Ioi_mem_nhds hmem.1] with s hs
    exact ofc lambda w hs.le
  simpa only [zero_sub] using hd.congr_of_eventuallyEq heq
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ofh
    (F : bY n M (Icc a b)) (hab : a < b)
    (d : ℝ → ℝ → M) (ψ : ℝ → ℝ → ℝ)
    {κ m mu Lambda K R : ℝ}
    (hκ : 0 < κ) (hm : 1 / 2 ≤ m) (hm' : m ≤ 3 / 2)
    (hmu : 0 < mu) (aA9 : 0 < Lambda)
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (af6 : awg F K K K)
    (hd : ∀ t ∈ Icc a b,
      MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun x => d x t))
    (ajq : ∀ t ∈ Icc a b, ∀ x,
      jV (n := n) (fun y => d y t) x ≠ 0)
    (hψ : ∀ t ∈ Icc a b, Differentiable ℝ (ψ t))
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < deriv (ψ t) x)
    (hzero : ∀ x, ψ a x = x)
    (oM : ∀ x, oc F d a x = m)
    (aCM : ∀ t ∈ Icc a b, ∀ x,
      mu ≤ (oc F d t x ^ 2)⁻¹ ∧
        (oc F d t x ^ 2)⁻¹ ≤ Lambda)
    (hc : aeE F (fun x t => d (ψ t (κ * x)) t))
    (kq : ∀ t ∈ Ioo a b, ∀ x,
      abB F (fun y s => d (ψ s (κ * y)) s) t x ≤ R) :
    let ell := (1 / 2) * Real.exp (-(K + R) * (b - a)) * Real.sqrt mu
    let upper := (3 / 2) * Real.exp ((K + R) * (b - a)) * Real.sqrt Lambda
    0 < ell ∧ 0 < upper ∧
      ∀ t ∈ Icc a b, ∀ x, ell ≤ deriv (ψ t) x ∧ deriv (ψ t) x ≤ upper := by
  dsimp only
  let c := fun x t => d (ψ t (κ * x)) t
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hm0 : 0 ≤ m := by linarith only [hm]
  have hKR : 0 ≤ K + R := add_nonneg hK hR
  have hcomp (t : ℝ) (ht : t ∈ Icc a b) (y : ℝ) :
      oc F c t y =
        (κ * deriv (ψ t) (κ * y)) * oc F d t (ψ t (κ * y)) := by
    have hinner : HasDerivAt (fun z : ℝ => ψ t (κ * z))
        (κ * deriv (ψ t) (κ * y)) y := by
      simpa +instances only [Function.comp_def, mul_one, mul_comm] using!
        ((hψ t ht (κ * y)).hasDerivAt.comp y ((hasDerivAt_id y).const_mul κ))
    calc
      _ = oc F (fun z s => d (ψ t (κ * z)) s) t y :=
        d5e F (fun _ => rfl)
      _ = _ := cr5 F d (hd t ht _) hinner (mul_pos hκ (hpos t ht _)).le
  have kJp : ψ a = id := funext hzero
  have z5 (y : ℝ) : oc F c a y = κ * m := by
    simpa only [kJp, deriv_id, id_eq, mul_one, oM] using hcomp a ha y
  have hell : 0 < (1 / 2 : ℝ) * Real.exp (-(K + R) * (b - a)) * Real.sqrt mu := by
    positivity
  have j4 : 0 < (3 / 2 : ℝ) * Real.exp ((K + R) * (b - a)) * Real.sqrt Lambda := by
    positivity
  refine ⟨hell, j4, ?_⟩
  intro t ht x
  have hv : 0 < oc F d t (ψ t x) := by
    exact Real.sqrt_pos.mpr ((F.metric t).pos _ _ (ajq t ht _))
  have yT : Real.sqrt ((oc F d t (ψ t x) ^ 2)⁻¹) =
      (oc F d t (ψ t x))⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hv]
  have hcancel : κ * (x / κ) = x := by field_simp
  have hjac : deriv (ψ t) x = oc F c t (x / κ) / κ *
      Real.sqrt ((oc F d t (ψ t x) ^ 2)⁻¹) := by
    rw [hcomp t ht, hcancel, yT]
    field_simp
  have kZw := dy5 F c hc af6 (x / κ)
    (fun s hs => kq s hs (x / κ)) ha ht ht.1
  rw [z5] at kZw
  have hlo : m * Real.exp (-(K + R) * (t - a)) ≤ oc F c t (x / κ) / κ :=
    (le_div_iff₀ hκ).mpr (by nlinarith only [kZw.1])
  have hhi : oc F c t (x / κ) / κ ≤ m * Real.exp ((K + R) * (t - a)) :=
    (div_le_iff₀ hκ).mpr (by nlinarith only [kZw.2])
  have htime : t - a ≤ b - a := sub_le_sub_right ht.2 a
  have jqf : Real.exp (-(K + R) * (b - a)) ≤ Real.exp (-(K + R) * (t - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htime (neg_nonpos.mpr hKR))
  have tIE : Real.exp ((K + R) * (t - a)) ≤ Real.exp ((K + R) * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime hKR)
  have jG : (1 / 2 : ℝ) * Real.exp (-(K + R) * (b - a)) ≤
      oc F c t (x / κ) / κ :=
    (mul_le_mul hm jqf (Real.exp_nonneg _) hm0).trans hlo
  have bp0 : oc F c t (x / κ) / κ ≤
      (3 / 2 : ℝ) * Real.exp ((K + R) * (b - a)) :=
    hhi.trans (mul_le_mul hm' tIE (Real.exp_nonneg _) (by norm_num))
  obtain ⟨tIF, tIG⟩ := aCM t ht (ψ t x)
  rw [hjac]
  exact ⟨mul_le_mul jG (Real.sqrt_le_sqrt tIF) (Real.sqrt_nonneg _)
      (div_nonneg (oY.aPJ F c t _) hκ.le),
    mul_le_mul bp0 (Real.sqrt_le_sqrt tIG) (Real.sqrt_nonneg _)
      (by positivity)⟩
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M]
theorem oeZ (q : ℝ → ℝ → M) {psi : ℝ → ℝ} {t w : ℝ}
    (hq : Qe ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 n)
      (fun z : ℝ × ℝ => q z.1 z.2) (psi t, t))
    (aad : Qk psi w t) :
    jV (n := n) (fun r => q (psi r) r) t =
      w • jV (n := n) (fun y => q y t) (psi t) +
        jV (n := n) (fun r => q (psi t) r) t := by
  have hmd := aad.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hid : Qe 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r) t :=
    mdifferentiableAt_id
  have hvalue : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) psi t 1 = w := by
    rw [mfderiv_eq_fderiv, aad.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ w
  have hpair : mfderiv 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (fun r => (psi r, r)) t 1 = (w, 1) := by
    rw [mfderiv_prodMk hmd hid]
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) psi t 1,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r) t 1) = (w, 1)
    rw [hvalue]
    congr 1
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (mfderiv_id (I := 𝓘(ℝ, ℝ)))
  have hchain := mfderiv_comp_apply
    (f := fun r => (psi r, r)) (g := fun z : ℝ × ℝ => q z.1 z.2)
    t hq (hmd.prodMk hid) (1 : ℝ)
  rw [hpair] at hchain
  have hsplit := mfderiv_prod_eq_add_apply
    (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 n)
    (v := (w, 1)) hq
  have ag1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => q y t) (psi t) w =
      w • jV (n := n) (fun y => q y t) (psi t) := by
    simpa only [jV, smul_eq_mul, mul_one] using
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => q y t) (psi t)).map_smul w (1 : ℝ)
  exact hchain.trans (hsplit.trans (congrArg
    (fun V => V + jV (n := n) (fun r => q (psi t) r) t) ag1))
variable [Qh (𝓡 n) ∞ M] {a b : ℝ}
theorem oe0
    (F : bY n M (Set.Icc a b)) (q : ℝ → ℝ → M) {t x v' : ℝ}
    (hX : Qe 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n))
      (fun y => (⟨q y t, jV (n := n) (fun z => q z t) y⟩ :
        Qf (𝓡 n) M)) x)
    (hv : Qk (oc F q t) v' x)
    (hne : oc F q t x ≠ 0) :
    adK F q t x =
      (oc F q t x ^ 2)⁻¹ •
          adf (F.connection t) (fun y => q y t)
            (fun y => jV (n := n) (fun z => q z t) y) x -
        (v' / oc F q t x ^ 3) •
          jV (n := n) (fun y => q y t) x := by
  unfold adK arh afv
  rw [oY.dy2 (F.connection t) (hv.fun_inv hne) hX]
  simp only [smul_add, smul_smul]
  have hcoeff : (oc F q t x)⁻¹ * (-v' / oc F q t x ^ 2) =
      -(v' / oc F q t x ^ 3) := by
    field_simp
  have aek : (oc F q t x)⁻¹ * (oc F q t x)⁻¹ =
      (oc F q t x ^ 2)⁻¹ := by
    rw [pow_two, mul_inv]
  rw [hcoeff, aek, neg_smul, sub_eq_add_neg, add_comm]
theorem tDO
    (F : bY n M (Set.Icc a b)) (q : ℝ → ℝ → M) (psi : ℝ → ℝ → ℝ)
    {t x v' : ℝ}
    (hq : Qe ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 n)
      (fun z : ℝ × ℝ => q z.1 z.2) (psi x t, t))
    (oD : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun y => q y t))
    (hS : Qe 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun y => (⟨q y t, afv F q t y⟩ :
        Qf (𝓡 n) M)) (psi x t))
    (ae0 : Ja ℝ (fun y => psi y t))
    (hpos : ∀ y, 0 < deriv (fun z => psi z t) y)
    (hX : Qe 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n))
      (fun y => (⟨q y t, jV (n := n) (fun z => q z t) y⟩ :
        Qf (𝓡 n) M)) (psi x t))
    (hv : Qk (oc F q t) v' (psi x t))
    (hne : oc F q t (psi x t) ≠ 0)
    (hgauge : jV (n := n) (fun r => q (psi x t) r) t =
      (oc F q t (psi x t) ^ 2)⁻¹ •
        adf (F.connection t) (fun y => q y t)
          (fun y => jV (n := n) (fun z => q z t) y) (psi x t))
    (azn : Qk (psi x) (-(v' / oc F q t (psi x t) ^ 3)) t) :
    jV (n := n) (fun r => q (psi x r) r) t =
      adK F (fun y r => q (psi y r) r) t x := by
  have hnormal : jV (n := n) (fun r => q (psi x r) r) t =
      adK F q t (psi x t) := by
    rw [oeZ q hq azn, hgauge,
      oe0 F q hX hv hne,
      neg_smul, sub_eq_add_neg, add_comm]
  have acn := dOy F q oD ae0 hpos hS
  exact hnormal.trans acn.symm
end PoincareMT.u9
end
section
open MeasureTheory Set
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
variable {E : Type*} [Qv E] [NormedSpace ℝ E] [CompleteSpace E]
theorem oic (t : ℝ) (f g : C(Qg L, E))
    (hf : ∀ x : ℝ, Qk (fun y : ℝ => f (y : Qg L)) (g (x : Qg L)) x)
    (x : ℝ) :
    Qk (fun y : ℝ => aJI t f (y : Qg L))
      (aJI t g (x : Qg L)) x := by
  let Q := fun (y s : ℝ) => aKa 1 s •
    f ((y : Qg L) - ((2 * Real.sqrt t * s : ℝ) : Qg L))
  let Q' := fun (y s : ℝ) => aKa 1 s •
    g ((y : Qg L) - ((2 * Real.sqrt t * s : ℝ) : Qg L))
  have hi (h : C(Qg L, E)) (y : ℝ) :
      Integrable (fun s : ℝ => aKa 1 s •
        h ((y : Qg L) - ((2 * Real.sqrt t * s : ℝ) : Qg L))) :=
    (ContinuousMap.evalCLM ℝ (y : Qg L)).integrable_comp
      (d5A t h)
  have hK : Integrable (aKa 1) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hder : ∀ s y : ℝ, Qk (fun z => Q z s) (Q' y s) y := by
    intro s y
    simpa only [Q, Q', Function.comp_def, one_smul, QuotientAddGroup.mk_sub, id_eq] using
      ((hf (y - 2 * Real.sqrt t * s)).scomp y
        ((hasDerivAt_id y).sub_const (2 * Real.sqrt t * s))).fun_const_smul
          (aKa 1 s)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Q) (F' := Q') (x₀ := x) (s := univ)
    (bound := fun s => aKa 1 s * ‖g‖) (Filter.univ_mem)
    (Filter.Eventually.of_forall (fun y => (hi f y).aestronglyMeasurable))
    (hi f x) (hi g x).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s y _ => by
      dsimp only [Q']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (eLF (by norm_num) s)]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g _)
        (eLF (by norm_num) s).le))
    (hK.mul_const _) (Filter.Eventually.of_forall (fun s y _ => hder s y))
  simpa only [Q, Q', ← jqq] using h.2
end PoincareMT.u9
end
section
open MeasureTheory AddCircle
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)]
theorem tJA (t : ℝ) (ht : 0 ≤ t) (c : ℂ) (n : ℤ) :
    aJI t (c • (fourier n : C(Qg L, ℂ))) =
      (c * (Real.exp (-(2 * Real.pi * (n : ℝ) / L) ^ 2 * t) : ℂ)) • fourier n := by
  let a : ℂ := ((Real.sqrt Real.pi)⁻¹ : ℝ)
  have hK (s : ℝ) : (aKa 1 s : ℂ) =
      a * Complex.exp (-(s : ℂ) ^ 2) := by
    simp [aKa, a, Complex.ofReal_exp]
  have hbase : (∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2)) =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    simpa using fourierIntegral_gaussian (b := 1) (by norm_num) (0 : ℂ)
  have al5 : a * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    calc
      _ = ∫ s : ℝ, a * Complex.exp (-(s : ℂ) ^ 2) := by
        rw [integral_const_mul, hbase]
      _ = ∫ s : ℝ, (aKa 1 s : ℂ) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun s => (hK s).symm)
      _ = 1 := by
        rw [integral_complex_ofReal, jqp (by norm_num), Complex.ofReal_one]
  have hchar (v : ℝ) :
      (∫ s : ℝ, (aKa 1 s : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * s)) = (Real.exp (-v ^ 2 / 4) : ℂ) := by
    have aCV := fourierIntegral_gaussian (b := 1) (by norm_num) (v : ℂ)
    simp only [div_one, mul_one, neg_one_mul] at aCV
    calc
      _ = a * ∫ s : ℝ, Complex.exp (Complex.I * (v : ℂ) * s) *
          Complex.exp (-(s : ℂ) ^ 2) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with s
        rw [hK]
        ring
      _ = a * ((Real.pi : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-(v : ℂ) ^ 2 / 4)) := by rw [aCV]
      _ = (Real.exp (-v ^ 2 / 4) : ℂ) := by
        rw [← mul_assoc, al5, one_mul, Complex.ofReal_exp]
        congr 1
        push_cast
        rfl
  let w : ℝ := 2 * Real.pi * (n : ℝ) / L
  have hexp : -(-2 * w * Real.sqrt t) ^ 2 / 4 = -w ^ 2 * t := by
    calc
      _ = -w ^ 2 * (Real.sqrt t) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt ht]
  ext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [jqq]
  have d5y (s : ℝ) :
      aKa 1 s •
        (c • (fourier n : C(Qg L, ℂ)))
          ((x : Qg L) - ((2 * Real.sqrt t * s : ℝ) : Qg L)) =
      (c * fourier n (x : Qg L)) *
        ((aKa 1 s : ℂ) *
          Complex.exp (Complex.I * ((-2 * w * Real.sqrt t : ℝ) : ℂ) * s)) := by
    rw [← QuotientAddGroup.mk_sub]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.real_smul, fourier_coe_apply]
    have he : 2 * (Real.pi : ℂ) * Complex.I * n *
        ((x - 2 * Real.sqrt t * s : ℝ) : ℂ) / L =
        2 * (Real.pi : ℂ) * Complex.I * n * x / L +
          Complex.I * ((-2 * w * Real.sqrt t : ℝ) : ℂ) * s := by
      dsimp only [w]
      push_cast
      ring
    rw [he, Complex.exp_add]
    ring
  calc
    _ = (c * fourier n (x : Qg L)) *
        ∫ s : ℝ, (aKa 1 s : ℂ) *
          Complex.exp (Complex.I * ((-2 * w * Real.sqrt t : ℝ) : ℂ) * s) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall d5y)
    _ = _ := by
      rw [hchar, hexp]
      change (c * fourier n (x : AddCircle L)) * (Real.exp (-w ^ 2 * t) : ℂ) =
        (c * (Real.exp (-w ^ 2 * t) : ℂ)) * fourier n (x : Qg L)
      ring
end PoincareMT.u9
end
section
open AddCircle PoincareMT.amv
open scoped ENNReal
namespace PoincareMT.u9
theorem tId {L : ℝ} [Fact (0 < L)]
    (f : C(Qg L, ℝ)) (hf : Qc ℝ 2 (fun x : ℝ => f (x : Qg L))) :
    ∃ w : State (ℤ × Fin 2),
      (∀ n : ℤ, aDm.symm w n =
        ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
          fourierCoeff (Complex.ofRealCLM.compLeftContinuous ℝ (Qg L) f) n) ∧
      b9N (L := L) 1 0 (by omega) w = f ∧
      b9N (L := L) 0 0 (by omega)
        (aea (aTn L) w) = f := by
  let fc : C(Qg L, ℂ) :=
    Complex.ofRealCLM.compLeftContinuous ℝ (Qg L) f
  have hfc : Qc ℝ 2 (fun x : ℝ => fc (x : Qg L)) :=
    Complex.ofRealCLM.contDiff.comp hf
  let z : lp (fun _ : ℤ => ℂ) 2 :=
    ⟨fun n : ℤ => ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
      fourierCoeff fc n, tJC fc hfc⟩
  have hrec : aAw (L := L) 1 0 (by omega) z = fc := by
    apply oid
    intro n
    change aXX L 1 0 n *
      (((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) * fourierCoeff fc n) = _
    have hpos : 0 < 1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 := by positivity
    have hroot : (Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) : ℂ) ^ 2 =
        ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hpos.le
    have hne : ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    simp only [aXX, pow_zero, show 1 + 1 = (2 : ℕ) by omega, hroot]
    rw [one_div, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hreal : b9N (L := L) 1 0 (by omega) (aDm z) = f := by
    change (Complex.reCLM.compLeftContinuous ℝ (AddCircle L))
      (aAw (L := L) 1 0 (by omega)
        (aDm.symm (aDm z))) = f
    rw [LinearIsometryEquiv.symm_apply_apply, hrec]
    ext x
    rfl
  refine ⟨aDm z, ?_, hreal, ?_⟩
  · intro n
    rw [LinearIsometryEquiv.symm_apply_apply]
  · have hshift : aea (aTn L) =
        aIe (aTn L) 1 := by
      ext u p
      change (1 / Real.sqrt (1 + (aTn L p : ℝ))) * u p =
        (bqk (aTn L) 1 p)⁻¹ * u p
      simp only [bqk, pow_one, one_div]
    rw [hshift, ogW]
    exact hreal
end PoincareMT.u9
end
section
open PoincareMT.amv
namespace PoincareMT.u9
variable {L : ℝ}
noncomputable def d5v (a : ℝ) :
    State (ℤ × Fin 2) →L[ℝ] State (ℤ × Fin 2) :=
  aDm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((bIi (L := L) a).restrictScalars ℝ).comp
      aDm.symm.toContinuousLinearEquiv.toContinuousLinearMap)
theorem fcU (a : ℝ) (u : State (ℤ × Fin 2)) :
    aDm.symm (d5v (L := L) a u) =
      bIi (L := L) a (aDm.symm u) ∧
      ‖d5v (L := L) a u‖ = ‖u‖ := by
  constructor
  · exact aDm.symm_apply_apply _
  · change ‖aDm
      (bIi (L := L) a (aDm.symm u))‖ = ‖u‖
    rw [aDm.norm_map, (kYp a _).2,
      aDm.symm.norm_map]
theorem tGU :
    Ql (fun p : ℝ × State (ℤ × Fin 2) =>
      d5v (L := L) p.1 p.2) := by
  let e := aDm (ι := ℤ)
  have harg : Ql (fun p : ℝ × State (ℤ × Fin 2) => (p.1, e.symm p.2)) :=
    continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)
  have hc := (tGV (L := L)).comp harg
  exact e.continuous.comp hc
theorem tGW (m : ℤ → ℝ)
    (u v : State (ℤ × Fin 2)) (h : ∀ p, v p = m p.1 * u p) (a : ℝ) :
    ∀ p, d5v (L := L) a v p =
      m p.1 * d5v (L := L) a u p := by
  have hc : ∀ n, aDm.symm v n =
      (m n : ℂ) * aDm.symm u n := by
    apply (ogX m (aDm.symm u)
      (aDm.symm v)).mpr
    simpa only [aDm.apply_symm_apply] using h
  change ∀ p, aDm
      (bIi (L := L) a (aDm.symm v)) p =
    m p.1 * aDm
      (bIi (L := L) a (aDm.symm u)) p
  apply (ogX m _ _).mp
  intro n
  change fourier n (-(a : AddCircle L)) * aDm.symm v n =
    (m n : ℂ) * (fourier n (-(a : Qg L)) * aDm.symm u n)
  rw [hc n]
  ring
theorem tGX [Fact (0 < L)]
    (k j : ℕ) (hj : j ≤ k) (u : State (ℤ × Fin 2)) (a : ℝ) :
    b9N (L := L) k j hj (d5v (L := L) a u) =
      aAv a (b9N (L := L) k j hj u) := by
  ext x
  change (aAw (L := L) k j hj
    (aDm.symm (d5v (L := L) a u)) x).re =
      (aAw (L := L) k j hj
        (aDm.symm u) (x - (a : Qg L))).re
  rw [(fcU a u).1,
    fIc]
  rfl
end PoincareMT.u9
end
section
open PoincareMT.amv
namespace PoincareMT.u9
variable {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
noncomputable def akB (k j : ℕ) (hj : j ≤ k) :
    State ((ℤ × Fin 2) × ι) →L[ℝ] C(Qg L, ι → ℝ) := by
  let D := b9N (L := L) k j hj
  let S := aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ
  let A : State ((ℤ × Fin 2) × ι) →ₗ[ℝ] C(Qg L, ι → ℝ) :=
    { toFun := fun u => ⟨fun x i => D (S u i) x,
        continuous_pi (fun i => (D (S u i)).continuous)⟩
      map_add' := by
        intro u v
        ext x i
        change D (S (u + v) i) x = (D (S u i) + D (S v i)) x
        simp only [map_add, Pi.add_apply]
      map_smul' := by
        intro c u
        ext x i
        change D (S (c • u) i) x = (c • D (S u i)) x
        simp only [map_smul, Pi.smul_apply] }
  let d := ‖(⟨(fun n : ℤ => 1 / Real.sqrt (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)),
    csf (Fact.out : 0 < L)⟩ : lp (fun _ : ℤ => ℝ) 2)‖
  apply A.mkContinuous d
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  change ‖D (S u i) x‖ ≤ d * ‖u‖
  exact ((D (S u i)).norm_coe_le_norm x).trans
    ((tGP k j hj (S u i)).trans
      (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (S u) i).trans (kZk ℝ u)) (norm_nonneg _)))
theorem eLg {k j : ℕ} (hj : j < k)
    (u : State ((ℤ × Fin 2) × ι)) (x : ℝ) :
    Qk (fun y : ℝ => akB (L := L) k j hj.le u (y : Qg L))
      (akB (L := L) k (j + 1) hj u (x : Qg L)) x := by
  apply hasDerivAt_pi.mpr
  intro i
  exact tGQ hj (aC4 ℝ u i) x
theorem oe8 (k j l : ℕ) (hj : j ≤ k)
    (u : State ((ℤ × Fin 2) × ι)) :
    akB (L := L) k j hj
      (aIe (fun p : (ℤ × Fin 2) × ι => aTn L p.1) l u) =
      akB (L := L) (k + l) j (hj.trans (Nat.le_add_right k l)) u := by
  have hsplit (i : ι) :
      aC4 ℝ
          (aIe (fun p : (ℤ × Fin 2) × ι => aTn L p.1) l u) i =
        aIe (aTn L) l (aC4 ℝ u i) := by
    apply lp.ext
    funext p
    rfl
  ext x i
  change b9N (L := L) k j hj
    (aC4 ℝ
      (aIe (fun p : (ℤ × Fin 2) × ι => aTn L p.1) l u) i) x = _
  rw [hsplit, ogW]
  rfl
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem ojr {p : ℝ} (C : oY.a37 p)
    {f : ℝ → C.Point} (hf : Qt 𝓘(ℝ, ℝ) (𝓡 1) 2 f)
    {L : ℝ → ℝ} (hL : Ql L) (hquot : ∀ x, C.quotient (L x) = f x) :
    Qc ℝ 2 L := by
  let := C.chartedSpace
  apply contMDiff_iff_contDiff.mp
  intro x
  have hp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ C.quotient (L x) :=
    C.eLM (L x)
  apply hp.jqR (I := 𝓘(ℝ, ℝ)) (m := 2) (by decide) hL.continuousAt
  rw [show C.quotient ∘ L = f from funext hquot]
  exact hf x
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem jo6
    {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) {gamma : ℝ → P.charts.Point}
    (kN : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 (n + 1)) gamma)
    {L : ℝ → ℝ} (hL : Ja ℝ L)
    (hquot : ∀ x, P.circle.quotient (L x) = (gamma x).2) (t x : ℝ) :
    aoD P (fun y _ => gamma y) t x =
      deriv L x / oc P.flow (fun y _ => gamma y) t x := by
  let := P.charts.chartedSpace
  let := P.circle.chartedSpace
  have hsnd : MDifferentiable (𝓡 (n + 1)) (𝓡 1)
      (Prod.snd : P.charts.Point → P.circle.Point) :=
    (contMDiff_snd.comp P.charts.aI7).mdifferentiable (by simp)
  have hpr := mfderiv_comp_apply (f := gamma)
    (g := (Prod.snd : P.charts.Point → P.circle.Point)) x (hsnd (gamma x)) (kN x) 1
  have hval : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) L x 1 = deriv L x := by
    rw [mfderiv_eq_fderiv, (hL x).hasDerivAt.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply_one ℝ _
  have hl := mfderiv_comp_apply (f := L) (g := P.circle.quotient) x
    (P.circle.cr3.mdifferentiableAt (by simp))
    (hL x).hasDerivAt.hasFDerivAt.hasMFDerivAt.mdifferentiableAt 1
  have heq : P.circle.quotient ∘ L = Prod.snd ∘ gamma := funext hquot
  rw [heq, hval] at hl
  have hv : (P.charts.split (gamma x) (jV gamma x)).2 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) P.circle.quotient (L x) (deriv L x) := by
    rw [P.charts.cG2]
    exact hpr.symm.trans hl
  have hpair : (P.flow.metric t).inner (gamma x) (jV gamma x)
      (P.charts.aWi (gamma x)) = deriv L x := by
    rw [P.ahN]
    simp only [oY.bqh.aWi, ContinuousLinearEquiv.apply_symm_apply,
      map_zero, zero_add]
    have hframe : P.circle.frame (P.circle.quotient (L x)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) P.circle.quotient (L x) 1 := P.circle.fcD (L x)
    rw [hv, ← hquot x, hframe]
    simpa +instances only [oY.a37.quotient, oY.a37.abN,
      mul_one] using! P.circle.epV (L x) (deriv L x) 1
  simp only [aoD, afv, map_smul, smul_apply, smul_eq_mul]
  rw [hpair]
  rw [div_eq_mul_inv, mul_comm]
theorem jq0
    {F : bY n M (Set.Icc a b)} {circumference : ℝ}
    (P : oY.ac5 F circumference) (gamma : ℝ → P.charts.Point)
    (hper : Function.Periodic gamma c9)
    (kN : Qt 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 2 gamma)
    {t : ℝ} (a0y : aKM P gamma t) :
    Nonempty (cPI P gamma) := by
  let := P.charts.chartedSpace
  have r8 : Qt 𝓘(ℝ, ℝ) (𝓡 1) 2 (fun x => (gamma x).2) :=
    (contMDiff_snd.comp P.charts.aI7).of_le (by decide) |>.comp kN
  obtain ⟨L, hL, hquot⟩ := AddCircle.tLd r8.continuous
  have l7 := ojr P.circle r8 hL hquot
  have mo (x : ℝ) : 0 < deriv L x := by
    have h := a0y x
    rw [jo6 P (kN.mdifferentiable (by norm_num))
      (l7.differentiable (by norm_num)) hquot] at h
    have hv : 0 ≤ oc P.flow (fun y _ => gamma y) t x := Real.sqrt_nonneg _
    rcases (div_pos_iff.mp h) with h | h
    · exact h.1
    · exact (not_lt_of_ge hv h.2).elim
  have tM2 : Function.Periodic (fun x => (L x : Qg circumference)) c9 := by
    intro x
    change (L (x + c9) : AddCircle circumference) = (L x : AddCircle circumference)
    rw [hquot, hquot, hper x]
  obtain ⟨N, hN, hshift⟩ := AddCircle.tLf P.circle.positive
    (by unfold c9; positivity) hL mo tM2
  exact ⟨⟨L, l7, N, hN, hquot, hshift, mo⟩⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem k0E (F : bY n M (Icc a b))
    (c : ℝ → ℝ → M) (hc : aeE F c) {t : ℝ} (ht : t ∈ Icc a b) :
    Function.Periodic (abB F c t) c9 := by
  have hab : a < b := by
    obtain ⟨s, hs, r, hr, hne⟩ := F.nontrivial
    by_contra! h
    exact hne (by linarith [hs.1, hs.2, hr.1, hr.2])
  have hcont (x : ℝ) : Qi (fun s => abB F c s x) (Icc a b) :=
    (oY.c8X F c hc).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨mem_univ _, hs⟩)
  intro x
  have hEq : EqOn (fun s => abB F c s (x + c9))
      (fun s => abB F c s x) (Ioo a b) :=
    fun s hs => oY.fcY F c hc hs x
  exact hEq.of_subset_closure (hcont (x + c9)) (hcont x)
    Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne]) ht
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing PoincareMT.adN
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M30
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qd (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qh (𝓡 3) ∞ (M k)]
  {tau : ℝ} {F : ∀ k, bY 3 (M k) (Icc (-tau) 0)}
private theorem yMg
    {V : Set (EuclideanSpace ℝ (Fin 3))} {hV : IsOpen V} [Nonempty V]
    {e : ∀ k, V → M k} (L : nF.cge F V hV e)
    (kB : 0 < tau)
    (he : letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e k))
    (aDz : ∀ t ∈ Icc (-tau) 0, ∀ x : V,
      Tendsto (fun k => ((F (L.subsequence k)).connection t).agn
        (e (L.subsequence k) x)) atTop (𝓝 0)) :
    letI := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∀ t ∈ Icc (-tau) 0, ∀ x : V,
      (L.flow.connection t).aaO x := by
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hV.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  intro t ht x
  apply (L.flow.connection t).lol
    (L.flow.connection t).dBG x
  intro v w
  let param (k : ℕ) := aeT (fun _ : Unit => V) (fun _ => hV)
    (i := ()) (e (L.subsequence k))
  let dv (k : ℕ) := mfderiv (𝓡 3) (𝓡 3) (param k) x v
  let dw (k : ℕ) := mfderiv (𝓡 3) (𝓡 3) (param k) x w
  have hz : Tendsto (fun k => ((F (L.subsequence k)).connection t).agn
      (param k x)) atTop (𝓝 0) := by
    simpa only [param, a6H] using aDz t ht x
  have acN : Tendsto
      (fun k => M04.aj1 ((F (L.subsequence k)).metric t) (param k x) (dv k) (dw k))
      atTop (𝓝 (M04.aj1 (L.flow.metric t) x v w)) := by
    simpa only [M04.aj1, RiemannianMetric.c7,
      ContinuousLinearMap.bilinearComp_apply, param, dv, dw] using!
      ((L.fgz kB he t ht x v v).mul
        (L.fgz kB he t ht x w w)).sub
          ((L.fgz kB he t ht x v w).pow 2)
  have hlo : Tendsto
      (fun k => -((F (L.subsequence k)).connection t).agn (param k x) *
        M04.aj1 ((F (L.subsequence k)).metric t) (param k x) (dv k) (dw k))
      atTop (𝓝 (0 : ℝ)) := by simpa only [neg_zero, zero_mul] using hz.neg.mul acN
  have hRm := L.jA5 kB he t ht x v w v w
  apply le_of_tendsto_of_tendsto hlo hRm
  exact Eventually.of_forall fun k =>
    ((F (L.subsequence k)).connection t).oSv
      ((F (L.subsequence k)).connection t).dBG
        (param k x) (dv k) (dw k)
set_option synthInstance.maxHeartbeats 800000 in
set_option maxHeartbeats 2400000 in
theorem p7S
    (kB : 0 < tau) (F : ∀ k, bY 3 (M k) (Icc (-tau) 0))
    (V : ℕ → Set (EuclideanSpace ℝ (Fin 3))) (hV : ∀ i, IsOpen (V i))
    [∀ i, Nonempty (V i)] (hconv : ∀ i, Convex ℝ (V i))
    (e : ∀ i k, V i → M k)
    (he : ∀ i, letI := (hV i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i k))
    (hell : ∀ i, ∃ alpha : ℝ, 0 < alpha ∧ ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ Icc (-tau) 0, ∀ x ∈ V i, ∀ v,
        alpha * ‖v‖ ^ 2 ≤ ((F k).metric t).c7
          (aeT (fun _ : Unit => V i) (fun _ => hV i)
            (i := ()) (e i k)) x v v)
    (hbound : ∀ i K, IsCompact K → K ⊆ Icc (-tau) 0 ×ˢ V i → ∀ m : ℕ,
      ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
        ‖iteratedFDerivWithin ℝ m
          (fun z => ((F k).metric z.1).c7
            (aeT (fun _ : Unit => V i) (fun _ => hV i)
              (i := ()) (e i k)) z.2) (Icc (-tau) 0 ×ˢ V i) z‖ ≤ B)
    (aDz : ∀ eta : ℝ, 0 < eta → ∀ᶠ k : ℕ in atTop,
      ∀ t ∈ Icc (-tau) 0, ∀ x : M k, ((F k).connection t).agn x ≤ eta) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ L : ∀ i, nF.cge F (V i) (hV i) (e i),
        (∀ i, (L i).subsequence = sigma) ∧
        ∀ i, letI := (hV i).isOpenEmbedding_subtypeVal.singletonChartedSpace
          letI := (hV i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
          ∀ t ∈ Icc (-tau) 0, ∀ x : V i,
            ((L i).flow.connection t).aaO x := by
  classical
  let J := Icc (-tau) 0
  let f (i k : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    ((F k).metric z.1).c7
      (aeT (fun _ : Unit => V i) (fun _ => hV i)
        (i := ()) (e i k)) z.2
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith)
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith, le_rfl⟩
  let : LocallyCompactSpace J := isClosed_Icc.locallyCompactSpace
  let : ∀ i, LocallyCompactSpace (V i) := fun i => (hV i).locallyCompactSpace
  let : ∀ i, LocallyCompactSpace (J ×ˢ V i) := fun i =>
    (Homeomorph.Set.prod J (V i)).isOpenEmbedding.locallyCompactSpace
  have hsmooth (i k : ℕ) : ContDiffOn ℝ ∞ (f i k) (J ×ˢ V i) := by
    let := (hV i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    exact (F k).smooth.c0S (hV i)
      (caY (fun _ : Unit => V i) (fun _ => hV i)
        (i := ()) (he i k).contMDiff)
  obtain ⟨sigma, oO, B, hB, qO⟩ :=
    llB
      (fun i => J ×ˢ V i) (fun i => (convex_Icc (-tau) 0).prod (hconv i))
      (fun i => hJ.prod (hV i).uniqueDiffOn) f hsmooth hbound
  have hex (i : ℕ) : ∃ L : nF.cge F (V i) (hV i) (e i),
      L.subsequence = sigma := by
    let := (hV i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    let := (hV i).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    let U : Unit → Set (EuclideanSpace ℝ (Fin 3)) := fun _ => V i
    let hU : ∀ a, IsOpen (U a) := fun _ => hV i
    obtain ⟨alpha, aal, ccn⟩ := hell i
    have hpoint (t : ℝ) (ht : t ∈ J) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ V i) :
        Tendsto (fun k => f i (sigma k) (t, x)) atTop (𝓝 (B i (t, x))) := by
      have nQ := qO i 0 {(t, x)} isCompact_singleton
        (singleton_subset_iff.mpr ⟨ht, hx⟩)
      have hcoeff := (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → ℝ × EuclideanSpace ℝ (Fin 3))).comp_tendstoUniformlyOn nQ
      simpa only [Function.comp_apply, iteratedFDerivWithin_zero_apply] using
        hcoeff.tendsto_at (mem_singleton (t, x))
    have d7 : ∀ t : J, ∃ g : a7w U hU (),
        ∀ (x : V i) v w, g.inner x v w = B i (t, x) v w := by
      intro t
      apply gxE U hU
        (fun k => ((F (sigma k)).metric t).c7
          (aeT U hU (i := ()) (e i (sigma k)))) (fun x => B i (t, x)) ()
      · exact (hB i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun x hx => ⟨t.property, hx⟩)
      · intro k x _ v w
        exact ((F (sigma k)).metric t).symm _ _ _
      · intro x hx v w
        exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
          (((ContinuousLinearMap.apply ℝ (_ →L[ℝ] ℝ) v).continuous.tendsto _).comp
            (hpoint t t.property x hx))
      · intro x hx
        exact ⟨alpha, aal, (oO.tendsto_atTop.eventually ccn).mono
          fun k hk v => hk t t.property x hx v⟩
    choose cRp idN using d7
    let g : ℝ → a7w U hU () := fun t =>
      if ht : t ∈ J then cRp ⟨t, ht⟩ else cRp ⟨0, hzero⟩
    have hcoeff : ∀ t ∈ J, ∀ (x : V i) v w, (g t).inner x v w = B i (t, x) v w := by
      intro t ht x v w
      simpa only [g, dif_pos ht] using idN ⟨t, ht⟩ x v w
    have hg : RiemannianMetric.ahF g J :=
      idO U hU () g (B i) (hB i) hcoeff
    obtain ⟨F0, hF0⟩ := llC U hU hJ
      (fun k => F (sigma k)) () (fun k => e i (sigma k)) (fun k => he i (sigma k))
      g hg (B i) hcoeff (qO i)
    refine ⟨{
      subsequence := sigma
      ahP := oO
      coefficients := B i
      dnu := hB i
      aX1 := qO i
      flow := F0
      dnv := ?_ }, rfl⟩
    simpa only [hF0] using hcoeff
  choose L hL using hex
  refine ⟨sigma, oO, L, hL, ?_⟩
  intro i
  apply yMg (L i) kB (he i)
  intro t ht x
  apply Metric.tendsto_nhds.mpr
  intro eta jh
  filter_upwards [(L i).ahP.tendsto_atTop.eventually
    (aDz (eta / 2) (by positivity))] with k hk
  have hnonneg : 0 ≤ ((F ((L i).subsequence k)).connection t).agn
      (e i ((L i).subsequence k) x) := le_max_right _ _
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using
    (hk t ht (e i ((L i).subsequence k) x)).trans_lt (half_lt_self jh)
end PoincareMT.M30
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem fIs [T2Space M]
    (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {K0 K1 K2 : ℝ}
    (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2) :
    epu F c K0 K1 K2 := by
  have hL := gqO F c hc
  have hT := fcs F c hc
  have hR := fun ε (_ : 0 < ε) => yTm F c hc ε
  have hd := fun ε (hε : 0 < ε) t (ht : t ∈ Set.Ioo a b) =>
    (qau F c hc hε ht).differentiableAt
  have hb := fun ε (hε : 0 < ε) t (ht : t ∈ Set.Ioo a b) =>
    yTt F c hc h0 h1 h2 af6 hε ht
  have he := fun ε (hε : 0 < ε) t (ht : t ∈ Set.Icc a b) =>
    yTn F c hc hε.le ht
  have hi := fun s t (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) =>
    yTo F c h0 h1 h2 hL hT hR hd hb he hs ht hst
  exact
    { epX := fun _ ht x => epX F c hc h0 h1 h2 af6 ht x
      kWg := fun _ hε t _ x => d5I F c hε t x
      dPa := fun _ hε =>
        dPa F c hε (cG9 F c hc)
      k1X := fun _ hε _ ht x => iDN F c hc hε ht x
      hOw := fun _ hε _ ht x => k1z F c hc h0 h1 h2 af6 hε ht x
      fdw := fun _ ht => fdw F c hc ht
      jrF := fun _ ht => jrF F c hc ht
      jrG := fun ε _ _ ht => jrG F c hc ε ht
      gqO := hL
      fcs := hT
      tP2 := hR
      joI := fun _ ht => qas F c hc ht
      hOG := fun _ ht => qat F c hc af6 ht
      tP3 := fun _ ht => yTs F c hc af6 ht
      tP4 := hd
      tP5 := hb
      k1Y := he
      joJ := hi
      tP6 := fun _ ht _ hε =>
        yTq F c hL hT hi ht hε }
theorem qar [T2Space M] [SecondCountableTopology M]
    (F : bY n M (Set.Icc a b)) : Nonempty (k10 F) := by
  obtain ⟨G, hG⟩ := yTO F
  exact ⟨
    { e9 := G
      tP7 := hG
      curves := fun c hc => G.yTP c hc
      estimates := fun _ _ _ h0 h1 h2 hb c hc =>
        ⟨fIs F c hc h0 h1 h2 hb, G.yTQ c hc h0 h1 h2 hb⟩ }⟩
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem u7B (A q : ℝ) (hq : 0 < q) :
    ((A + 1) * Real.sqrt 2) * (2 * q) ^ (-1 / 2 : ℝ) =
      (A + 1) * q ^ (-1 / 2 : ℝ) := by
  rw [Real.rpow_div_two_eq_sqrt _ (by positivity),
    Real.rpow_div_two_eq_sqrt _ hq.le, Real.rpow_neg_one, Real.rpow_neg_one,
    Real.sqrt_mul (by norm_num)]
  have htwo : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp
theorem u7a
    (P : kD.{u}) {l8 : ℝ}
    (aap : idA.{u} l8) :
    jA4.{u} l8 := by
  intro epsilon hepsilon hle C hC A hA
  obtain ⟨D₀, D, hD₀, hD, bound⟩ :=
    aap epsilon hepsilon hle C hC ((A + 1) * Real.sqrt 2) (by positivity)
  refine ⟨D₀ / 2, max 4 (2 * D), by positivity,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro F aLl t ht x hx hdense y hy
  by_contra hnot
  let q := F.scalar ⟨t, x⟩
  have hq : 0 < q := lt_of_lt_of_le (div_pos hD₀ (by norm_num)) hx
  have hbad : max 4 (2 * D) * q < F.scalar ⟨t, y⟩ := lt_of_not_ge hnot
  obtain ⟨γ, hγ0, hγ1, hγ, bxq, _, _⟩ :=
    (F.metric t).oO7 hy
  have hpow : 0 < q ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hq _
  have aby : A * q ^ (-1 / 2 : ℝ) < (A + 1) * q ^ (-1 / 2 : ℝ) := by
    nlinarith
  have uj : (F.metric t).pathELength γ 0 1 <
      ENNReal.ofReal ((A + 1) * q ^ (-1 / 2 : ℝ)) :=
    bxq.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr aby)
  obtain ⟨s, hs, η, hη, hstart, j6, lln, adX⟩ :=
    u7C F P ht x hdense γ hγ
      (idF := 2 * q) (idG := max 4 (2 * D) * q)
      (by rw [hγ0]; change q < 2 * q; linarith)
      (by simpa only [hγ1] using hbad) uj
  have hscalar : Qi (fun v => F.scalar ⟨s, η v⟩) (Icc 0 1) :=
    (F.gxz P s).comp_continuousOn hη.continuousOn
  have tW : 2 * q < F.scalar ⟨s, η 1⟩ := by
    have hm := mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) (2 * D)) hq.le
    nlinarith
  obtain ⟨v, hv, heq, _⟩ :=
    gxA zero_le_one hscalar hstart.le tW
  have ap3 : D₀ ≤ F.scalar ⟨s, η v⟩ := by
    rw [heq]
    change D₀ / 2 ≤ q at hx
    linarith
  have ae8 : cIf F epsilon C
      (4 * F.scalar ⟨s, η v⟩) s := by
    rw [heq]
    apply adX.oO8
    change 4 * q ≤ 4 * (2 * q)
    linarith
  have hball : η 1 ∈ (F.metric s).ball (η v)
      (((A + 1) * Real.sqrt 2) * F.scalar ⟨s, η v⟩ ^ (-1 / 2 : ℝ)) := by
    change (F.metric s).edist (η v) (η 1) < _
    rw [heq, u7B A q hq]
    apply lt_of_le_of_lt _ lln
    let : Bundle.RiemannianBundle (Qj (𝓡 3) : (F.slice s).carrier → Type _) :=
      ⟨(F.metric s).toRiemannianMetric⟩
    exact (Manifold.riemannianEDist_le_pathELength
      (hη.mono (Icc_subset_Icc hv.1 le_rfl)) rfl rfl hv.2).trans
        (Manifold.pathELength_mono hv.1 le_rfl)
  have hbound := bound F aLl s hs (η v) ap3 ae8 (η 1) hball
  rw [heq] at hbound
  have hm := mul_le_mul_of_nonneg_right (le_max_right (4 : ℝ) (2 * D)) hq.le
  nlinarith
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.nF
variable {M N : Type*} [Qb M] [Qb N] [T2Space N]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) N]
  [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ N]
theorem oPt
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞)
    (V : TopologicalSpace.Opens M) (hVs : (V : Set M) ⊆ e.source)
    {K : Set M} (hK : IsCompact K) (hKV : K ⊆ (V : Set M))
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ (V : Set M), ∀ v : TangentSpace (𝓡 3) x,
      g.inner x v v ≤ C ^ 2 * h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x v))
    {x : M} (hx : x ∈ (V : Set M)) {delta : ℝ} (hdelta : 0 < delta)
    (hball : g.ball x (C * delta) ⊆ K) :
    let U : TopologicalSpace.Opens N :=
      ⟨e '' (V : Set M), e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        V.isOpen hVs⟩
    (⟨e x, x, hx, rfl⟩ : U) ∈ baB (ag0 h U) delta := by
  let U : TopologicalSpace.Opens N :=
    ⟨e '' (V : Set M), e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      V.isOpen hVs⟩
  have hU : (U : Set N) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.toPartialEquiv.map_source (hVs hz)
  let p : U := ⟨e x, x, hx, rfl⟩
  have hleft : e.symm (p : N) = x :=
    e.toPartialEquiv.left_inv (hVs hx)
  have hdist (q : U) : g.edist x (e.symm (q : N)) ≤
      ENNReal.ofReal C * (ag0 h U).edist p q := by
    rw [← hleft]
    apply llw g h e U hU hC
    intro y hy v
    have hyV : e.symm y ∈ (V : Set M) := by
      obtain ⟨z, hz, rfl⟩ := hy
      rw [show e.symm (e z) = z from e.toPartialEquiv.left_inv (hVs hz)]
      exact hz
    exact hbound _ hyV v
  have heK : IsCompact (e '' K) := hK.image_of_continuousOn
    (e.contMDiffOn.continuousOn.mono (hKV.trans hVs))
  have u9m : e '' K ⊆ range (Subtype.val : U → N) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨e z, z, hKV hz, rfl⟩, rfl⟩
  have hQ : IsCompact ((Subtype.val : U → N) ⁻¹' (e '' K)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' heK u9m
  change p ∈ baB (ag0 h U) delta
  intro r hr
  have hsub : (ag0 h U).ball p r ⊆
      (Subtype.val : U → N) ⁻¹' (e '' K) := by
    intro q hq
    have hd : g.edist x (e.symm (q : N)) < ENNReal.ofReal (C * delta) := by
      calc
        g.edist x (e.symm (q : N)) ≤
            ENNReal.ofReal C * (ag0 h U).edist p q := hdist q
        _ < ENNReal.ofReal C * ENNReal.ofReal delta :=
          (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hC).ne'
            ENNReal.ofReal_ne_top)
            (hq.trans ((ENNReal.ofReal_lt_ofReal_iff hdelta).mpr hr))
        _ = ENNReal.ofReal (C * delta) := (ENNReal.ofReal_mul hC.le).symm
    exact ⟨e.symm (q : N), hball hd, e.toPartialEquiv.right_inv (hU q.property)⟩
  exact hQ.of_isClosed_subset isClosed_closure
    ((closure_mono hsub).trans hQ.isClosed.closure_subset)
theorem u9h
    (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 N)
    (e : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞)
    (V : TopologicalSpace.Opens M) (hVc : Qr (closure (V : Set M)))
    (hVs : closure (V : Set M) ⊆ e.source)
    {K : Set M} (hK : Qr K) (hKV : K ⊆ (V : Set M))
    (hbound : ∀ x ∈ (V : Set M), ∀ v : Qj (𝓡 3) x,
      g.inner x v v ≤ 4 * h.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x v) (mfderiv (𝓡 3) (𝓡 3) e x v))
    {x : M} (hx : x ∈ (V : Set M)) {delta : ℝ} (hdelta : 0 < delta)
    (hball : g.ball x (2 * delta) ⊆ K) :
    e x ∈ baB h delta := by
  let U : TopologicalSpace.Opens N :=
    ⟨e '' (V : Set M), e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      V.isOpen (subset_closure.trans hVs)⟩
  let p : U := ⟨e x, x, hx, rfl⟩
  have hp : p ∈ baB (ag0 h U) delta :=
    oPt g h e V
      (subset_closure.trans hVs) hK hKV (by norm_num : (0 : ℝ) < 2)
      (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hbound) hx hdelta hball
  have bpR := jBi h U p hp
  have heV : Qr (e '' closure (V : Set M)) :=
    hVc.image_of_continuousOn (e.contMDiffOn.continuousOn.mono hVs)
  intro r hr
  have hsub : h.ball (e x) r ⊆ e '' closure (V : Set M) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := bpR (hy.trans_le (ENNReal.ofReal_le_ofReal hr.le))
    exact ⟨z, subset_closure hz, rfl⟩
  exact heV.of_isClosed_subset isClosed_closure
    ((closure_mono hsub).trans heV.isClosed.closure_subset)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Analysis.Calculus
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT.nF.bS0
variable {n : ℕ} {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {p : M} {δ R ρ : ℝ} {N : ℕ}
local instance : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
theorem fgA
    (C : bS0 g p δ R ρ N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1))
    {x : Qa ℝ (Fin n)} (hx : x ∈ ball 0 1)
    (v w : Qa ℝ (Fin n)) :
    g.c7
        (adN.aeT (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := 0) (C.a6I i)) x v w =
      (ρ / 2) ^ 2 * g.c7 (C.chart i) ((ρ / 2) • x) v w := by
  let L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    (ρ / 2) • ContinuousLinearMap.id ℝ _
  let f := adN.aeT (fun _ : ℕ => ball 0 1)
    (fun _ => isOpen_ball) (i := 0) (C.a6I i)
  have heq : (C.chart i) ∘ L =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    change C.chart i ((ρ / 2) • y) = f (⟨y, hy⟩ : ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    exact (adN.a6H (fun _ : ℕ => ball 0 1)
      (fun _ => isOpen_ball) (i := 0) (C.a6I i) ⟨y, hy⟩).symm
  have ax7 : L x ∈ (C.chart i).source := by
    rw [C.source]
    exact (ball_subset_ball hρR) (axo.b1f hρ ⟨x, hx⟩)
  have he := ((C.chart i).contMDiffOn.contMDiffAt
    ((C.chart i).open_source.mem_nhds ax7)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x he L.differentiableAt.mdifferentiableAt
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv, L.fderiv] at hd
  change g.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)
      (mfderiv (𝓡 n) (𝓡 n) f x w) =
    (ρ / 2) ^ 2 * g.inner (C.chart i (L x))
      (mfderiv (𝓡 n) (𝓡 n) (C.chart i) (L x) v)
      (mfderiv (𝓡 n) (𝓡 n) (C.chart i) (L x) w)
  rw [hd]
  have hpoint := heq.self_of_nhds
  change C.chart i (L x) = f x at hpoint
  rw [← hpoint]
  simp only [ContinuousLinearMap.comp_apply, L, smul_apply, map_smul, smul_eq_mul]
  change (ρ / 2) * ((ρ / 2) * g.inner (C.chart i ((ρ / 2) • x))
    (mfderiv (𝓡 n) (𝓡 n) (C.chart i) ((ρ / 2) • x) v)
    (mfderiv (𝓡 n) (𝓡 n) (C.chart i) ((ρ / 2) • x) w)) =
    (ρ / 2) ^ 2 * g.inner (C.chart i ((ρ / 2) • x))
      (mfderiv (𝓡 n) (𝓡 n) (C.chart i) ((ρ / 2) • x) v)
      (mfderiv (𝓡 n) (𝓡 n) (C.chart i) ((ρ / 2) • x) w)
  ring
theorem jA6
    (C : bS0 g p δ R ρ N)
    (hρ : 0 < ρ) (hρR : ρ / 2 ≤ R) (i : Fin (N + 1))
    {x : Qa ℝ (Fin n)} (hx : x ∈ ball 0 1)
    (v : Qa ℝ (Fin n)) :
    ((1 / 4 : ℝ) * (ρ / 2) ^ 2) * ‖v‖ ^ 2 ≤
      g.c7
        (adN.aeT (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := 0) (C.a6I i)) x v v := by
  rw [fgA C hρ hρR i hx]
  have hx' : (ρ / 2) • x ∈ closedBall 0 (2 * ρ) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      (axo.b1f hρ ⟨x, hx⟩)
  have h := mul_le_mul_of_nonneg_left (C.coefficients i _ hx' v).1 (sq_nonneg (ρ / 2))
  nlinarith only [h]
end PoincareMT.nF.bS0
namespace PoincareMT.nF
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qx (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qh (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    {δ R ρ : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → bS0 (g k) (p k)
      (δ j) (R j) (ρ j) (N j))
local instance : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨0, by simp⟩⟩
theorem u8G
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j) (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ x ∈ ball (0 : Qa ℝ (Fin n)) 1, ∀ v,
        c * ‖v‖ ^ 2 ≤ (g k).c7
          (adN.aeT (fun _ : ℕ => ball 0 1)
            (fun _ => isOpen_ball) (i := i) (bcn cover k i)) x v v := by
  let j := (Nat.unpair i).1
  refine ⟨(1 / 4 : ℝ) * (ρ j / 2) ^ 2,
    mul_pos (by norm_num) (sq_pos_of_pos (half_pos (hρ j))), ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk x hx v
  rw [llY cover k i hk]
  exact (cover k j hk).jA6 (hρ j) (hρR j) _ hx v
theorem u9j
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j)
    (z8 : ∀ j m, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ hjk : j ≤ k,
      ∀ l : Fin (N j + 1), ∀ x ∈ closedBall 0 (ρ j),
        ‖iteratedFDeriv ℝ m ((g k).c7 ((cover k j hjk).chart l)) x‖ ≤ B)
    (i : ℕ) :
    ax4 (ball (0 : Qa ℝ (Fin n)) 1)
      (fun k => (g k).c7
        (adN.aeT (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := i) (bcn cover k i))) := by
  let j := (Nat.unpair i).1
  let L : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    (ρ j / 2) • ContinuousLinearMap.id ℝ _
  let b5Y := fun k j (hjk : j ≤ k) =>
    (g k).c7 ((cover k j hjk).chart
      ⟨(Nat.unpair i).2 % (N j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  let raw := fun k => b5Y k (min j k) (min_le_right _ _)
  have agz (k : ℕ) (hk : j ≤ k) : raw k = b5Y k j hk := by
    funext x
    simp only [raw, min_eq_left hk]
  have heq (k : ℕ) (hk : j ≤ k) : EqOn
      ((g k).c7
        (adN.aeT (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := i) (bcn cover k i)))
      (fun x => (ρ j / 2) ^ 2 • raw k (L x)) (ball 0 1) := by
    intro x hx
    rw [llY cover k i hk, agz k hk]
    ext v w
    exact (cover k j hk).fgA (hρ j) (hρR j) _ hx v w
  have hsmooth (k : ℕ) (hk : j ≤ k) (x : Qa ℝ (Fin n))
      (hx : x ∈ ball 0 1) : Qq ℝ ∞ (raw k) (L x) := by
    rw [agz k hk]
    apply (g k).aii
    apply (cover k j hk).chart _ |>.contMDiffOn.contMDiffAt
    apply (cover k j hk).chart _ |>.open_source.mem_nhds
    rw [(cover k j hk).source]
    exact (ball_subset_ball (hρR j))
      (axo.b1f (hρ j) ⟨x, hx⟩)
  intro K _hK hKU m
  obtain ⟨B, hB⟩ := z8 j m
  refine ⟨‖(ρ j / 2) ^ 2‖ * (B * ∏ _ : Fin m, ‖L‖), ?_⟩
  filter_upwards [hB, eventually_ge_atTop j] with k hkB hk x hx
  rw [baA isOpen_ball (heq k hk) m (hKU hx)]
  have hcomp : Qq ℝ ∞ (raw k ∘ L) x :=
    (hsmooth k hk x (hKU hx)).comp x L.contDiff.contDiffAt
  change ‖iteratedFDeriv ℝ m (fun x => (ρ j / 2) ^ 2 • (raw k ∘ L) x) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (i := m) (a := (ρ j / 2) ^ 2)
    (hcomp.of_le (by exact_mod_cast le_top))]
  let : IsBoundedSMul ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
  apply (ContinuousMultilinearMap.opNorm_smul_le _ _).trans
  rw [dyJ L
    (hsmooth k hk x (hKU hx)) m]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ((iteratedFDeriv ℝ m (raw k) (L x)).norm_compContinuousLinearMap_le
    (fun _ : Fin m => L)).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  rw [agz k hk]
  apply hkB hk
  exact (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (half_le_self (hρ j).le)))
      (axo.b1f (hρ j) ⟨x, hKU hx⟩)
theorem u8E
    (D : ∀ k, aO (g k))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j < R j)
    (kq : ∀ j l, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ x ∈ aYY (g k) (p k) (2 * δ j),
        (D k).aah l x ≤ C) (i : ℕ) :
    ax4 (ball (0 : Qa ℝ (Fin n)) 1)
      (fun k => (g k).c7
        (adN.aeT (fun _ : ℕ => ball 0 1)
          (fun _ => isOpen_ball) (i := i) (bcn cover k i))) := by
  apply u9j cover hρ
    (fun j => (half_le_self (hρ j).le).trans (hρR j).le) ?_ i
  intro j m
  obtain ⟨B, _, hB⟩ := u89
    D (hρ j) (hρR j) (kq j) m
  exact ⟨B, hB.mono fun k hk hjk => hk (cover k j hjk)⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
theorem oPG
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M) (p : U)
    {r : ℝ} (hp : p ∈ baB (ag0 g U) r) :
    (p : M) ∈ baB g r := by
  intro s hsr
  let K := (Subtype.val : U → M) '' closure ((ag0 g U).ball p s)
  have hK : Qr K := (hp s hsr).image continuous_subtype_val
  have hball : g.ball (p : M) s ⊆ K := by
    rw [← jBj g U p
      (gxN (ag0 g U) hsr.le hp)]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_closure hx, rfl⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hball hK.isClosed)
theorem u9o
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens U) (p : V) {r : ℝ}
    (hp : p ∈ baB (ag0 (ag0 g U) V) r) :
    (fun q : V => ((q : U) : M)) ''
        (ag0 (ag0 g U) V).ball p r =
      g.ball ((p : U) : M) r := by
  calc
    _ = (Subtype.val : U → M) ''
        ((Subtype.val : V → U) ''
          (ag0 (ag0 g U) V).ball p r) := by
      rw [Set.image_image]
    _ = (Subtype.val : U → M) '' (ag0 g U).ball (p : U) r := by
      rw [jBj (ag0 g U) V p hp]
    _ = g.ball ((p : U) : M) r :=
      jBj g U (p : U)
        (oPG (ag0 g U) V p hp)
variable [MeasurableSpace M] [BorelSpace M] [T3Space M] [SecondCountableTopology M]
theorem u9p
    (g : RiemannianMetric 3 M) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens U) (p : V) {r : ℝ}
    (hp : p ∈ baB (ag0 (ag0 g U) V) r) :
    (ag0 (ag0 g U) V).e6
        ((ag0 (ag0 g U) V).ball p r) =
      g.e6 (g.ball ((p : U) : M) r) := by
  rw [oPs (ag0 g U) V p hp]
  exact oPs g U (p : U)
    (oPG (ag0 g U) V p hp)
end PoincareMT.nF
end
section
open Set Filter Metric
open scoped Topology NNReal Manifold ContDiff
universe u v
namespace PoincareMT.adN
theorem u8X
    {ι : Type v} {X : ι → Type*} [∀ i, Qx (X i)]
    {n : ℕ} {M : ℕ → Type u} [∀ k, Qx (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qh (𝓡 n) ∞ (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, C(X i × X j, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (p : X i × X j) => dist (e k i p.1) (e k j p.2)) (D i j) atTop)
    (O : Poincare.Gluing.avO X)
    (hrel : ∀ i j (x : X i) (y : X j), O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (g : ∀ k, RiemannianMetric n (M k)) (r : ℕ → ℝ)
    {i₀ : ι} (p : X i₀)
    (hcover : ∀ j, ∃ s : Finset ι, ∃ K : ∀ i, Set (X i),
      (∀ i ∈ s, Qr (K i)) ∧
        ∀ᶠ k in atTop, nF.aYY (g k) (e k i₀ p) (r j) ⊆
          ⋃ i ∈ s, e k i '' K i)
    (l7 : ∀ i (x : X i), ∃ j,
      ∀ᶠ k in atTop, e k i x ∈ nF.aYY (g k) (e k i₀ p) (r j)) :
    PreconnectedSpace (Quotient O.setoid) := by
  classical
  have hpoint := fun i j x y =>
    (hD i j).tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
  have kL : ∀ S : Set (Quotient O.setoid), IsClopen S → O.include i₀ p ∈ S → S = univ := by
    intro S hS hp
    apply eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h q =>
      by_contra hq
      obtain ⟨j, u8Y⟩ := l7 q.1 q.2
      obtain ⟨s, K, hK, hcov⟩ := hcover j
      let A := fun i => K i ∩ O.include i ⁻¹' S
      let B := fun i => K i ∩ O.include i ⁻¹' Sᶜ
      have hA (i) (hi : i ∈ s) : Qr (A i) :=
        (hK i hi).inter_right (hS.isClosed.preimage (O.buM i).continuous)
      have hB (i) (hi : i ∈ s) : Qr (B i) :=
        (hK i hi).inter_right (hS.compl.isClosed.preimage (O.buM i).continuous)
      let a := fun k => ⋃ i ∈ s, e k i '' A i
      let b := fun k => ⋃ i ∈ s, e k i '' B i
      have hdisj : ∀ᶠ k in atTop, Disjoint (a k) (b k) := by
        have hh : ∀ i ∈ s, ∀ᶠ k in atTop, ∀ l ∈ s,
            Disjoint (e k i '' A i) (e k l '' B l) := by
          intro i hi
          apply s.eventually_all.mpr
          intro l hl
          apply oPx hD (hA i hi) (hB l hl)
          intro x hx y hy hzero
          have heq : O.include i x = O.include l y :=
            Quotient.sound ((hrel i l x y).mpr hzero)
          exact hy.2 (heq ▸ hx.2)
        filter_upwards [s.eventually_all.mpr hh] with k hk
        simp only [a, b, disjoint_iUnion_left, disjoint_iUnion_right]
        exact fun l hl i hi => hk i hi l hl
      have hnot (i : ι) (x : X i) (C : ∀ l, Set (X l))
          (hC : ∀ l ∈ s, Qr (C l))
          (hzero : ∀ l ∈ s, ∀ y ∈ C l, D i l (x, y) ≠ 0) :
          ∀ᶠ k in atTop, e k i x ∉ ⋃ l ∈ s, e k l '' C l := by
        apply not_frequently.mp
        intro hf
        simp only [mem_iUnion, exists_prop] at hf
        obtain ⟨l, hl, hfreq⟩ := s.frequently_exists.mp hf
        obtain ⟨y, hy, hz⟩ := llV hpoint L he (hC l hl) hfreq
        exact hzero l hl y hy hz
      have aSL : ∀ᶠ k in atTop, e k i₀ p ∉ b k := by
        apply hnot i₀ p B hB
        intro l _ y hy hz
        have heq : O.include i₀ p = O.include l y :=
          Quotient.sound ((hrel i₀ l p y).mpr hz)
        exact hy.2 (heq ▸ hp)
      have bEZ : ∀ᶠ k in atTop, e k q.1 q.2 ∉ a k := by
        apply hnot q.1 q.2 A hA
        intro l _ y hy hz
        have heq : O.include q.1 q.2 = O.include l y :=
          Quotient.sound ((hrel q.1 l q.2 y).mpr hz)
        apply hq
        change O.include q.1 q.2 ∈ S
        rw [heq]
        exact hy.2
      obtain ⟨k, llW, llX, hpk, hqk, oPy⟩ :=
        (hcov.and (hdisj.and (aSL.and (bEZ.and u8Y)))).exists
      have u8Z : e k i₀ p ∈ nF.aYY (g k) (e k i₀ p) (r j) :=
        nF.oPz (g k)
          (connectedComponentIn_nonempty_iff.mp ⟨e k q.1 q.2, oPy⟩)
      have hab : nF.aYY (g k) (e k i₀ p) (r j) ⊆ a k ∪ b k := by
        intro z hz
        obtain ⟨i, hi, x, hx, rfl⟩ := by
          simpa only [mem_iUnion, exists_prop, mem_image] using llW hz
        by_cases hxS : O.include i x ∈ S
        · exact Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, x, ⟨hx, hxS⟩, rfl⟩⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, x, ⟨hx, hxS⟩, rfl⟩⟩)
      have idU : IsClosed (a k) :=
        (s.finite_toSet.isCompact_biUnion fun i hi =>
          (hA i hi).image (he k i).continuous).isClosed
      have idV : IsClosed (b k) :=
        (s.finite_toSet.isCompact_biUnion fun i hi =>
          (hB i hi).image (he k i).continuous).isClosed
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        (nF.oPA (g k) (e k i₀ p) (r j))
        (a k) (b k) idU idV hab
        (by rw [llX.inter_eq, inter_empty]) with ha | hb
      · exact hqk (ha oPy)
      · exact hpk (hb u8Z)
  apply preconnectedSpace_iff_clopen.mpr
  intro S hS
  by_cases hp : O.include i₀ p ∈ S
  · exact Or.inr (kL S hS hp)
  · left
    have h := congrArg compl (kL Sᶜ hS.compl hp)
    simpa only [compl_compl, compl_univ] using h
end PoincareMT.adN
namespace PoincareMT.nF
theorem u8v
    {n : ℕ} {M : ℕ → Type u} [∀ k, Qx (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qh (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
    {δ R ρ : ℕ → ℝ} {N : ℕ → ℕ}
    (cover : ∀ k j, j ≤ k → bS0 (g k) (p k)
      (δ j) (R j) (ρ j) (N j))
    (hρ : ∀ j, 0 < ρ j) (hρR : ∀ j, ρ j / 2 ≤ R j)
    (hstep : ∀ j, 4 * δ (j + 1) ≤ 2 * δ j)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {D : ∀ _i _j : ℕ, C(ball (0 : Qa ℝ (Fin n)) 1 ×
      ball (0 : Qa ℝ (Fin n)) 1, ℝ)}
    (hD : ∀ i j, TendstoLocallyUniformly
      (fun k (x : ball (0 : Qa ℝ (Fin n)) 1 ×
        ball (0 : Qa ℝ (Fin n)) 1) =>
        dist (bcn cover (φ k) i x.1)
          (bcn cover (φ k) j x.2)) (D i j) atTop)
    (O : Poincare.Gluing.avO
      (fun _ : ℕ => ball (0 : Qa ℝ (Fin n)) 1))
    (hrel : ∀ i j x y, O.Rel ⟨i, x⟩ ⟨j, y⟩ ↔ D i j (x, y) = 0)
    (L : ℕ → ℝ≥0)
    (he : ∀ k i, LipschitzWith (L i) (bcn cover (φ k) i)) :
    PreconnectedSpace (Quotient O.setoid) := by
  apply adN.u8X hD O hrel L he
    (fun k => g (φ k)) (fun j => 4 * δ j) (i₀ := 0) ⟨0, by simp⟩
  · intro j
    obtain ⟨S, K, hK, hcover⟩ := u80 cover hρ j
    refine ⟨S, K, hK, ?_⟩
    simpa only [llJ] using hφ.tendsto_atTop.eventually hcover
  · intro i x
    refine ⟨(Nat.unpair i).1 + 1, ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually
      (u81 cover hρ hρR i)] with k hk
    rw [llJ]
    exact gxL (g (φ k)) (p (φ k)) (hstep _) (hk x)
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.asG
variable {n : ℕ} {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
  [∀ k, Qh (𝓡 n) ∞ (M k)]
  {g : ∀ k, RiemannianMetric n (M k)} {p : ∀ k, M k}
theorem u9i (G : asG g p) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (q : G.f9.carrier) (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → K ⊆ (extChartAt (𝓡 n) q).target →
      ∀ tau : ℝ, 0 < tau → ∀ᶠ k in atTop, ∀ x ∈ K,
        ∀ v : EuclideanSpace ℝ (Fin n),
          (1 + tau)⁻¹ * G.adP.c7
            (extChartAt (𝓡 n) q).symm x v v ≤
            (g (G.subsequence k)).c7
              (G.embedding k ∘ (extChartAt (𝓡 n) q).symm) x v v ∧
          (g (G.subsequence k)).c7
            (G.embedding k ∘ (extChartAt (𝓡 n) q).symm) x v v ≤
            (1 + tau) * G.adP.c7
              (extChartAt (𝓡 n) q).symm x v v := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro q K hK htarget tau kB
  obtain ⟨a, _, _, ha, _, _, hbound⟩ :=
    G.oPE (fun _ : Unit => q) (fun _ => K)
      (fun _ => hK) (fun _ => htarget) 0
  have yJ : 0 < (tau / (1 + tau)) * a := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (G.jBr q K hK htarget) _ yJ] with k hk
  intro x hx v
  apply ContinuousLinearMap.idX _ _ ha kB
    (fun w => ((hbound () x hx).1 w).1) _ v
  simpa only [dist_eq_norm, norm_sub_rev] using (hk x hx).le
end PoincareMT.nF.asG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF.asG
variable {M : ℕ → Type u} [∀ k, Qb (M k)]
  [∀ k, Qd (Qa ℝ (Fin 3)) (M k)]
  [∀ k, Qh (𝓡 3) ∞ (M k)]
  {g : ∀ k, RiemannianMetric 3 (M k)} {p : ∀ k, M k}
theorem fNX
    (G : asG g p) (D : ∀ k, aO (g k)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (D0 : aO G.adP) (K : Set G.f9.carrier),
      IsCompact K → TendstoUniformlyOn
        (fun k x => (D (G.subsequence k)).aF (G.embedding k x))
        D0.aF atTop K := by
  classical
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  let : LocallyCompactSpace G.f9.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) G.f9.carrier
  intro D0 K hK
  obtain ⟨s, C, hC, hcover⟩ :=
    hK.fNT (𝓡 3) isOpen_univ (subset_univ _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro delta hdelta
  have htail : ∀ q ∈ s, ∀ᶠ k in atTop,
      ∀ x ∈ (extChartAt (𝓡 3) q) '' C q,
        dist (D0.aF ((extChartAt (𝓡 3) q).symm x))
          ((D (G.subsequence k)).aF
            (G.embedding k ((extChartAt (𝓡 3) q).symm x))) < delta := by
    intro q hq
    exact Metric.tendstoUniformlyOn_iff.mp
      (G.ll0 D D0 q _
        (hC q hq).2.2.2.2.1 (hC q hq).2.2.2.2.2) delta hdelta
  filter_upwards [s.finite_toSet.eventually_all.mpr htail] with k hk
  intro x hx
  obtain ⟨q, hq, hxC⟩ := mem_iUnion₂.mp (hcover hx)
  have hxC' : x ∈ C q := interior_subset hxC
  have yQ : (extChartAt (𝓡 3) q).symm ((extChartAt (𝓡 3) q) x) = x :=
    (extChartAt (𝓡 3) q).left_inv ((hC q hq).2.2.2.1 hxC').1
  simpa only [yQ] using hk q hq _ (mem_image_of_mem _ hxC')
theorem u9n
    (G : asG g p) (D : ∀ k, aO (g k)) :
    letI := G.f9.topologicalSpace
    letI := G.f9.chartedSpace
    letI := G.f9.isManifold
    ∀ (_D0 : aO G.adP) (K : Set G.f9.carrier), IsCompact K →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ k in atTop, ∀ x ∈ K,
        |(D (G.subsequence k)).aF (G.embedding k x)| ≤ B := by
  let := G.f9.topologicalSpace
  let := G.f9.chartedSpace
  let := G.f9.isManifold
  intro D0 K hK
  simpa only [Real.norm_eq_abs] using
    (G.fNX D D0 K hK).fNW hK
      D0.ayr.continuousOn
end PoincareMT.nF.asG
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.Proofs.nF.aUz
open bvM
theorem vfg (u : ℝ) (q : aZ)
    (k : ℕ) (s : ℝ) (a b : Fin 3) :
    iteratedFDeriv ℝ k (fun p => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) p a b) (0, s) =
    iteratedFDeriv ℝ k (fun p => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) p a b) 0 := by
  have heq : (fun p : n6 => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) ((0, s) + p) a b) =
      (fun p => ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b) := by
    funext p
    simp [fOv]
  have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
    (f := fun p => ab6 u (chartAt (Qa ℝ (Fin 2)) q) p a b)
    k (0, s) 0
  rw [heq, add_zero] at h
  exact h.symm
theorem vfh (u : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : aZ) (s : ℝ), ∀ k ≤ m,
      ∀ a b : Fin 3, ‖iteratedFDeriv ℝ k (fun p => ab6 u
        (chartAt (Qa ℝ (Fin 2)) q) p a b) (0, s)‖ ≤ C := by
  let value : Fin (m + 1) × Fin 3 × Fin 3 → ℝ := fun i =>
    ‖iteratedFDeriv ℝ i.1 (fun p : n6 =>
      (Matrix.diagonal ![2 * (1 - u) * bkL p.1,
        2 * (1 - u) * bkL p.1, 1]) i.2.1 i.2.2) 0‖
  refine ⟨∑ i, value i, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro q s k hk a b
  rw [vfg]
  simp_rw [fOv]
  exact Finset.single_le_sum (f := value) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩, a, b))
theorem vfi
    {ι : Type*} {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1)
    (m : ℕ) (hm : m ≤ ⌊epsilon⁻¹⌋₊)
    (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (B : ι → abl) (hB : ∀ i, acF epsilon 0 (B i))
    (a b : Fin 3) :
    akd m (fun i p => vh (B i)
      (chartAt (Qa ℝ (Fin 2)) (q i)) p a b) (fun i => (0, s i)) := by
  have yJ := vfj
    hepsilon cQ m hm q s hs B hB 0 (by omega) ![a, b]
  simp only [Nat.sub_zero] at yJ
  have acN : akd m (fun i p => ab6 0
      (chartAt (Qa ℝ (Fin 2)) (q i)) p a b) (fun i => (0, s i)) := by
    obtain ⟨C, _, hC⟩ := vfh 0 m
    exact fun k hk => ⟨C, fun i => hC (q i) (s i) k hk a b⟩
  have hc (i : ι) : Qq ℝ ∞ (fun p => vh (B i)
      (chartAt (Qa ℝ (Fin 2)) (q i)) p a b) (0, s i) := by
    apply ((hB i).1 (q i) a b).contDiffAt
    apply ((chartAt (Qa ℝ (Fin 2)) (q i)).open_target.prod isOpen_Ioo).mem_nhds
    refine ⟨?_, hs i⟩
    rw [← aLa (q i)]
    exact (chartAt (Qa ℝ (Fin 2)) (q i)).map_source (mem_chart_source _ (q i))
  have fHS (i : ι) : Qq ℝ ∞ (fun p => abt 0
      (chartAt (Qa ℝ (Fin 2)) (q i)) (B i) 0 p ![a, b]) (0, s i) := by
    exact (hc i).sub (a22 0 (q i) a b).contDiffAt
  have hsum := yJ.add acN fHS
    (fun i => (a22 0 (q i) a b).contDiffAt)
  apply hsum.congr_germ
  intro i
  apply Filter.Eventually.of_forall
  intro p
  simp [abt]
end PoincareMT.Proofs.nF.aUz
end
section
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.Proofs.nF.aUz
open bvM
theorem vfs
    {ι : Type*} (m : ℕ) (epsilon : ι → ℝ)
    (B C : ι → abl) (z : ι → e8)
    (hB : ∀ i, akJ (epsilon i) (B i))
    (hC : ∀ i, akJ (epsilon i) (C i))
    (hz : ∀ i, (z i).2 ∈ Ioo (-(epsilon i)⁻¹) (epsilon i)⁻¹)
    (error : ι → ℝ) (yJ : ∀ i, 0 < error i)
    (z8 : ∀ j ≤ m, ∀ i, ∀ a b : Fin 3,
      ‖iteratedFDeriv ℝ j (fun p =>
        vh (B i)
            (chartAt (Qa ℝ (Fin 2)) (z i).1) p a b -
          vh (C i)
            (chartAt (Qa ℝ (Fin 2)) (z i).1) p a b)
        (0, (z i).2)‖ ≤ error i) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i,
      fOy 0 (B i) (C i) m (z i) ≤ L * error i ^ 2 := by
  classical
  let T := fun i => etj 0 (error i)⁻¹ (B i) (C i)
  have hT : ∀ i, akJ (epsilon i) (T i) :=
    fun i => vfm 0 _ (hB i) (hC i)
  have hp (i : ι) : (0, (z i).2) ∈
      (chartAt (Qa ℝ (Fin 2)) (z i).1).target ×ˢ
        Ioo (-(epsilon i)⁻¹) (epsilon i)⁻¹ := by
    refine ⟨?_, hz i⟩
    rw [← aLa (z i).1]
    exact (chartAt (Qa ℝ (Fin 2)) (z i).1).map_source
      (mem_chart_source _ (z i).1)
  have hzero : ∀ a, akd m
      (fun i p => abt 0
        (chartAt (Qa ℝ (Fin 2)) (z i).1) (T i) 0 p a)
      (fun i => (0, (z i).2)) := by
    intro a j hj
    refine ⟨1, fun i => ?_⟩
    have hbc : Qq ℝ ∞ (fun p =>
        vh (B i)
            (chartAt (Qa ℝ (Fin 2)) (z i).1) p (a 0) (a 1) -
          vh (C i)
            (chartAt (Qa ℝ (Fin 2)) (z i).1) p (a 0) (a 1))
        (0, (z i).2) :=
      ((hB i _ _ _).sub (hC i _ _ _)).contDiffAt
        (((chartAt (Qa ℝ (Fin 2)) (z i).1).open_target.prod
          isOpen_Ioo).mem_nhds (hp i))
    change ‖iteratedFDeriv ℝ j (fun p => abt 0
      (chartAt (Qa ℝ (Fin 2)) (z i).1)
      (etj 0 (error i)⁻¹ (B i) (C i)) 0 p a)
      (0, (z i).2)‖ ≤ 1
    simp_rw [oSo]
    change ‖iteratedFDeriv ℝ j (fun p => (error i)⁻¹ •
      (vh (B i)
          (chartAt (Qa ℝ (Fin 2)) (z i).1) p (a 0) (a 1) -
        vh (C i)
          (chartAt (Qa ℝ (Fin 2)) (z i).1) p (a 0) (a 1)))
      (0, (z i).2)‖ ≤ 1
    rw [iteratedFDeriv_const_smul_apply' (hbc.of_le (by exact_mod_cast le_top)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (yJ i))]
    calc
      _ ≤ (error i)⁻¹ * error i :=
        mul_le_mul_of_nonneg_left (z8 j hj i _ _) (inv_nonneg.mpr (yJ i).le)
      _ = 1 := inv_mul_cancel₀ (yJ i).ne'
  have nQ := vft m epsilon
    (fun _ => 0) (fun _ => by norm_num) (fun i => (z i).1)
    (fun i => (z i).2) hz T hT hzero
  choose c hc0 hc using fun (k : Fin (m + 1)) (a : Fin (2 + k.val) → Fin 3) =>
    (nQ k.val (by omega) a).bp8
  let L : ℝ := ∑ k : Fin (m + 1), ∑ a : Fin (2 + k.val) → Fin 3,
    cAN 0 a * c k a ^ 2
  refine ⟨L, ?_, ?_⟩
  · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (ePD (by norm_num) a).le (sq_nonneg _)
  · intro i
    unfold fOy
    dsimp only
    rw [← Fin.sum_univ_eq_sum_range]
    change (∑ k : Fin (m + 1), _) ≤ L * error i ^ 2
    dsimp only [L]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [fOx (by norm_num), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    have hh := hc k a 0 (Nat.zero_le _) i
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hh
    change |abt 0
      (chartAt (Qa ℝ (Fin 2)) (z i).1)
      (etj 0 (error i)⁻¹ (B i) (C i))
      k.val (0, (z i).2) a| ≤ c k a at hh
    rw [vfn (by norm_num) _ (hB i) (hC i)
      (z i).1 k.val (0, (z i).2) (hp i), abs_mul, abs_inv,
      abs_of_pos (yJ i)] at hh
    have xO := (div_le_iff₀ (yJ i)).mp
      (show |abt 0
          (chartAt (Qa ℝ (Fin 2)) (z i).1) (B i) k.val (0, (z i).2) a -
        abt 0
          (chartAt (Qa ℝ (Fin 2)) (z i).1) (C i) k.val (0, (z i).2) a| /
          error i ≤ c k a by simpa only [div_eq_mul_inv, mul_comm] using hh)
    rw [aLa]
    have aek := pow_le_pow_left₀ (abs_nonneg _) xO 2
    rw [sq_abs, mul_pow] at aek
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left aek
      (ePD (by norm_num) a).le
private structure ePE (m : ℕ) where
  epsilon : ℝ
  B : abl
  C : abl
  z : e8
  error : ℝ
  dk6 : akJ epsilon B
  vfu : akJ epsilon C
  bTh : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹
  vfv : 0 < error
  vfw : ∀ j ≤ m, ∀ a b : Fin 3,
    ‖iteratedFDeriv ℝ j (fun p =>
      vh B
          (chartAt (Qa ℝ (Fin 2)) z.1) p a b -
        vh C
          (chartAt (Qa ℝ (Fin 2)) z.1) p a b)
      (0, z.2)‖ ≤ error
theorem vfx (m : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (epsilon : ℝ) (B C : abl),
      akJ epsilon B →
      akJ epsilon C →
      ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ error : ℝ, 0 < error →
      (∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun p =>
          vh B
              (chartAt (Qa ℝ (Fin 2)) z.1) p a b -
            vh C
              (chartAt (Qa ℝ (Fin 2)) z.1) p a b)
          (0, z.2)‖ ≤ error) →
      fOy 0 B C m z ≤ L * error ^ 2 := by
  obtain ⟨L, hL, hbound⟩ := vfs m
    (ePE.epsilon (m := m)) ePE.B ePE.C ePE.z
    ePE.dk6 ePE.vfu ePE.bTh
    ePE.error ePE.vfv (fun _ hj i => i.vfw _ hj)
  refine ⟨L, hL, ?_⟩
  intro epsilon B C hB hC z hz error yJ z8
  exact hbound ⟨epsilon, B, C, z, error, hB, hC, hz, yJ, z8⟩
theorem jCF (m : ℕ) {delta : ℝ}
    (hdelta : 0 < delta) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ (epsilon : ℝ) (B C : abl),
      akJ epsilon B →
      akJ epsilon C →
      ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      (∀ j ≤ m, ∀ a b : Fin 3,
        ‖iteratedFDeriv ℝ j (fun p =>
          vh B
              (chartAt (Qa ℝ (Fin 2)) z.1) p a b -
            vh C
              (chartAt (Qa ℝ (Fin 2)) z.1) p a b)
          (0, z.2)‖ ≤ rho) →
      fOy 0 B C m z ≤ delta := by
  obtain ⟨L, hL, hbound⟩ := vfx m
  let rho := min 1 (delta / (L + 1))
  have hL1 : 0 < L + 1 := by linarith
  have jD : 0 < rho := lt_min (by norm_num) (div_pos hdelta hL1)
  have bK3 : rho ≤ 1 := min_le_left _ _
  have aed : (L + 1) * rho ≤ delta := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (delta / (L + 1))) hL1.le
    simpa only [mul_div_cancel₀ _ hL1.ne'] using h
  refine ⟨rho, jD, ?_⟩
  intro epsilon B C hB hC z hz z8
  apply (hbound epsilon B C hB hC z hz rho jD z8).trans
  have aek : rho ^ 2 ≤ rho := by nlinarith
  calc
    L * rho ^ 2 ≤ L * rho := mul_le_mul_of_nonneg_left aek hL
    _ ≤ (L + 1) * rho := by nlinarith
    _ ≤ delta := aed
end PoincareMT.Proofs.nF.aUz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Proofs.nF.bFS
open PoincareMT.nF.iG
variable {M : Type u} {X : Type v} [Qb M] [Qb X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X} {eta : ℝ}
theorem cgp.ve6 (V : cgp g eta)
    (N : d9 h) (Q : ℝ) (hQ : 0 < Q)
    (jg : Q * V.scale ^ 2 = N.scale ^ 2)
    (q : aZ) {s : ℝ}
    (hsV : s ∈ Ioo (-eta⁻¹) eta⁻¹)
    (hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : Fin 3) :
    (fun p => vh V.tensor
        (chartAt (Qa ℝ (Fin 2)) q) p a b -
      vh
        (fun z v w => N.scale⁻¹ ^ 2 * oP h N.cO z v w)
        (chartAt (Qa ℝ (Fin 2)) q) p a b) =ᶠ[𝓝 (0, s)]
      (fun p => N.scale⁻¹ ^ 2 *
        (RiemannianMetric.c7 (M13.ado g Q hQ)
            (V.cO ∘ (bfN q ∘ awU s))
            (avt.symm (p - (0, s))) -
          h.c7 (aqY N q s)
            (avt.symm (p - (0, s))))
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) := by
  have hV := jCy (g := g)
    V.acz (V.scale⁻¹ ^ 2) q hsV a b
  have hN := jCy (g := h)
    N.acz (N.scale⁻¹ ^ 2) q hsN a b
  have hnormal : N.scale⁻¹ ^ 2 * Q = V.scale⁻¹ ^ 2 := by
    apply (mul_left_inj' (pow_ne_zero 2 V.iO.ne')).mp
    calc
      (N.scale⁻¹ ^ 2 * Q) * V.scale ^ 2 =
          N.scale⁻¹ ^ 2 * (Q * V.scale ^ 2) := by ring
      _ = 1 := by rw [jg, ← mul_pow, inv_mul_cancel₀ N.iO.ne', one_pow]
      _ = V.scale⁻¹ ^ 2 * V.scale ^ 2 := by
        rw [← mul_pow, inv_mul_cancel₀ V.iO.ne', one_pow]
  filter_upwards [hV, hN] with p hpV hpN
  refine (congrArg₂ (fun x y : ℝ => x - y) hpV hpN).trans ?_
  let x := avt.symm (p - (0, s))
  let v := EuclideanSpace.basisFun (Fin 3) ℝ a
  let w := EuclideanSpace.basisFun (Fin 3) ℝ b
  change V.scale⁻¹ ^ 2 * g.c7
      (V.cO ∘ (bfN q ∘ awU s)) x v w -
    N.scale⁻¹ ^ 2 * h.c7 (aqY N q s) x v w =
      N.scale⁻¹ ^ 2 * (Q * g.c7
        (V.cO ∘ (bfN q ∘ awU s))
          x v w - h.c7 (aqY N q s) x v w)
  rw [mul_sub, ← mul_assoc, hnormal]
theorem cgp.ve7 (V : cgp g eta)
    (N : d9 h) (Q : ℝ) (hQ : 0 < Q)
    (jg : Q * V.scale ^ 2 = N.scale ^ 2)
    (q : aZ) {s : ℝ}
    (hsV : s ∈ Ioo (-eta⁻¹) eta⁻¹)
    (hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : Fin 3) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun p => vh V.tensor
        (chartAt (Qa ℝ (Fin 2)) q) p a b -
      vh
        (fun z v w => N.scale⁻¹ ^ 2 * oP h N.cO z v w)
        (chartAt (Qa ℝ (Fin 2)) q) p a b) (0, s)‖ ≤
      N.scale⁻¹ ^ 2 * ‖avt.symm.toContinuousLinearMap‖ ^ m *
        ‖iteratedFDeriv ℝ m (fun x =>
          RiemannianMetric.c7 (M13.ado g Q hQ)
            (V.cO ∘ (bfN q ∘ awU s)) x -
          h.c7 (aqY N q s) x) 0‖ := by
  let P := fun x => RiemannianMetric.c7 (M13.ado g Q hQ)
    (V.cO ∘ (bfN q ∘ awU s)) x -
      h.c7 (aqY N q s) x
  have hxV : awU s 0 ∈
      (chartAt (Qa ℝ (Fin 2)) q).target ×ˢ Ioo (-eta⁻¹) eta⁻¹ := by
    rw [cAM]
    refine ⟨?_, hsV⟩
    rw [← aUz.aLa q]
    exact (chartAt (Qa ℝ (Fin 2)) q).map_source (mem_chart_source _ q)
  have hVP := RiemannianMetric.aii
    (M13.ado g Q hQ) (lod V.acz q s hxV)
  have hNP := h.aii
    ((dBS N q s).contMDiffAt
      ((bTf N q s).mem_nhds
        (cgq N q hsN)))
  have hP : Qq ℝ ∞ P 0 := hVP.sub hNP
  have heq := V.ve6 N Q hQ jg q hsV hsN a b
  rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds]
  have hbound := avt.symm.oRQ
    (f := P) (0, s) (0, s) m
    (by simpa only [sub_self, map_zero] using
      hP.of_le (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞))
    (N.scale⁻¹ ^ 2) (EuclideanSpace.basisFun (Fin 3) ℝ a)
    (EuclideanSpace.basisFun (Fin 3) ℝ b)
  have ha := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one a
  have hb := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one b
  simpa only [smul_eq_mul, sub_self, map_zero, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (N.scale⁻¹)), ha, hb, mul_one] using hbound
end PoincareMT.Proofs.nF.bFS
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Proofs.nF.bFS
open PoincareMT.nF.iG
variable {M : Type u} {X : Type v} [Qb M] [Qb X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qh (𝓡 3) ∞ M] [Qh (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X} {eta : ℝ}
theorem cgp.oSk
    (V : cgp g eta) (N : d9 h) (Q : ℝ) (hQ : 0 < Q)
    (q : aZ) {s : ℝ}
    (hsV : s ∈ Ioo (-eta⁻¹) eta⁻¹)
    (hsN : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : Fin 3) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun p => vh V.tensor
        (chartAt (Qa ℝ (Fin 2)) q) p a b -
      vh
        (fun z v w => N.scale⁻¹ ^ 2 * oP h N.cO z v w)
        (chartAt (Qa ℝ (Fin 2)) q) p a b) (0, s)‖ ≤
      V.scale⁻¹ ^ 2 * ‖avt.symm.toContinuousLinearMap‖ ^ m *
        (‖iteratedFDeriv ℝ m (fun x => g.c7
            (V.cO ∘ (bfN q ∘ awU s)) x -
          RiemannianMetric.c7 (M13.ado h Q hQ)
            (aqY N q s) x) 0‖ +
          ‖iteratedFDeriv ℝ m (fun x => (Q * N.scale ^ 2 - V.scale ^ 2) •
            bmL N q s x) 0‖) := by
  let : AddMonoid (aaI.aaT 3) :=
    (inferInstance : Qv (aaI.aaT 3)).toAddMonoid
  let Q0 := V.scale ^ 2 / N.scale ^ 2
  have hQ0 : 0 < Q0 := div_pos (sq_pos_of_pos V.iO) (sq_pos_of_pos N.iO)
  have jg : Q0 * N.scale ^ 2 = V.scale ^ 2 :=
    div_mul_cancel₀ _ (pow_ne_zero 2 N.iO.ne')
  let T := g.c7
    (V.cO ∘ (bfN q ∘ awU s))
  let E := fun x => T x - RiemannianMetric.c7
    (M13.ado h Q hQ) (aqY N q s) x
  let S := fun x => (Q * N.scale ^ 2 - V.scale ^ 2) • bmL N q s x
  have heq : (fun x => T x - RiemannianMetric.c7
      (M13.ado h Q0 hQ0) (aqY N q s) x) = E + S := by
    funext x
    change T x - RiemannianMetric.c7
      (M13.ado h Q0 hQ0) (aqY N q s) x =
        (T x - RiemannianMetric.c7
          (M13.ado h Q hQ) (aqY N q s) x) +
            (Q * N.scale ^ 2 - V.scale ^ 2) • bmL N q s x
    rw [ifj,
      ifj, jg]
    ext v w
    change T x v w - V.scale ^ 2 * bmL N q s x v w =
      (T x v w - (Q * N.scale ^ 2) * bmL N q s x v w) +
        (Q * N.scale ^ 2 - V.scale ^ 2) * bmL N q s x v w
    ring
  have hxV : awU s 0 ∈
      (chartAt (Qa ℝ (Fin 2)) q).target ×ˢ Ioo (-eta⁻¹) eta⁻¹ := by
    rw [cAM]
    refine ⟨?_, hsV⟩
    rw [← aUz.aLa q]
    exact (chartAt (Qa ℝ (Fin 2)) q).map_source (mem_chart_source _ q)
  have hT : Qq ℝ ∞ T 0 := g.aii
    (lod V.acz q s hxV)
  have hN := (dBS N q s).contMDiffAt
    ((bTf N q s).mem_nhds
      (cgq N q hsN))
  have hE : Qq ℝ ∞ E 0 := hT.sub
    (RiemannianMetric.aii (M13.ado h Q hQ) hN)
  have hC : Qq ℝ ∞ (bmL N q s) 0 :=
    (eti N q s).contDiffAt
      ((bTf N q s).mem_nhds
        (cgq N q hsN))
  have hS : Qq ℝ ∞ S 0 := hC.const_smul _
  have hnorm : ‖iteratedFDeriv ℝ m (fun x => T x - RiemannianMetric.c7
      (M13.ado h Q0 hQ0) (aqY N q s) x) 0‖ ≤
        ‖iteratedFDeriv ℝ m E 0‖ + ‖iteratedFDeriv ℝ m S 0‖ := by
    rw [heq, iteratedFDeriv_add_apply
      (hE.of_le (by exact_mod_cast le_top)) (hS.of_le (by exact_mod_cast le_top))]
    exact norm_add_le _ _
  exact (V.oSh N Q0 hQ0 jg q hsV hsN a b m).trans
    (mul_le_mul_of_nonneg_left hnorm
      (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)))
end PoincareMT.Proofs.nF.bFS
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
noncomputable def bCL (N : d9 g)
    (q : aZ) (s : ℝ) (x : Qa ℝ (Fin 3)) : M :=
  N.bym q ((0, s) + (RiemannianMetric.alu 2).symm x)
theorem lm7 (N : d9 g)
    (q : aZ) (s : ℝ) {x : Qa ℝ (Fin 3)}
    (hx : ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qu (𝓡 3) (𝓡 3) ∞ (N.bCL q s) x := by
  exact (N.dBM q hx).comp x
    ((contDiff_const.add (RiemannianMetric.alu 2).symm.contDiff).contMDiff x)
theorem lm8 (N : d9 g)
    (q : aZ) (s : ℝ) :
    N.bCL q s 0 = N.cO (q, s) := by
  simp only [bCL, map_zero, add_zero, bym,
    Poincare.Geometry.Riemannian.akh.a9O]
theorem jB4 (N : d9 g)
    (q : aZ) (s : ℝ) {x : Qa ℝ (Fin 3)}
    (hx : ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v w : Qa ℝ (Fin 3)) :
    N.b51 q s x v w =
      N.scale⁻¹ ^ 2 * g.inner (N.bCL q s x)
        (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) x v)
        (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) x w) := by
  let T := (RiemannianMetric.alu 2).symm
  let phi := fun y : Qa ℝ (Fin 3) => (0, s) + T y
  have jw : HasFDerivAt phi T.toContinuousLinearMap x := T.hasFDerivAt.const_add (0, s)
  have hN := (N.dBM q hx).mdifferentiableAt (by simp)
  have hder : mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) x =
      (mfderiv 𝓘(ℝ, n6) (𝓡 3)
        (N.bym q) (phi x)).comp T.toContinuousLinearMap := by
    change mfderiv (𝓡 3) (𝓡 3) (N.bym q ∘ phi) x = _
    rw [mfderiv_comp x hN jw.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, jw.fderiv]
  simp only [b51, RiemannianMetric.dkD,
    bmK, smul_apply, smul_eq_mul,
    RiemannianMetric.cGz, hder]
  rfl
theorem vaO (N : d9 g)
    (q : aZ) (s : ℝ)
    (h : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D : aO h)
    {V : Set (Qa ℝ (Fin 3))} (hV : IsOpen V) (h0 : 0 ∈ V)
    (aa9 : ∀ x ∈ V, ((0, s) + (RiemannianMetric.alu 2).symm x).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (heq : ∀ x ∈ V, h.jd x = N.b51 q s x) :
    D.aF 0 =
      N.scale ^ 2 * N.connection.aF (N.cO (q, s)) := by
  have hc : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  let Dc := asA g N.connection (N.scale⁻¹ ^ 2) hc
  have hf : Qs (𝓡 3) (𝓡 3) ∞ (N.bCL q s) V :=
    fun x hx => (N.lm7 q s (aa9 x hx)).contMDiffWithinAt
  have hm (x : Qa ℝ (Fin 3)) (hx : x ∈ V)
      (v w : Qj (𝓡 3) x) :
      h.inner x v w = (ac3 g (N.scale⁻¹ ^ 2) hc).inner
        (N.bCL q s x)
        (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) x v)
        (mfderiv (𝓡 3) (𝓡 3) (N.bCL q s) x w) := by
    change h.jd x v w = _
    rw [heq x hx, a0l]
    exact N.jB4 q s (aa9 x hx) v w
  have hscalar := D.av9 Dc hV hf hm h0
  rw [bnW, N.lm8] at hscalar
  simpa only [inv_pow, inv_inv] using hscalar
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff
namespace PoincareMT
theorem oQA :
    let := RiemannianMetric.aAN (n := 2) (M := aZ)
    let := RiemannianMetric.aKB (n := 2) (M := aZ)
    ∀ (D : aO aHr) (z : e8),
      D.aF z = 1 := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  dsimp only
  intro D z
  let gS := ady 2
  let DS := gS.abj
  let g2 := ac3 gS 2 (by norm_num)
  let D2 := asA gS DS 2 (by norm_num)
  have hS : DS.aF z.1 = 2 := by
    have h := DS.e9d z.1 1
      (fun u v huv => kIg DS z.1 u v huv)
    norm_num at h ⊢
    exact h
  have h2 : D2.aF z.1 = 1 := by
    rw [bnW, hS]
    norm_num
  have d7 (p : aZ × ℝ)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) p) :
      aHr.inner (aLm p)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm p v)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) aLm p w) =
        g2.inner p.1 v.1 w.1 + v.2 * w.2 := by
    rw [d73]
    change 2 * (1 - 0) * gS.inner p.1 v.1 w.1 + v.2 * w.2 =
      2 * gS.inner p.1 v.1 w.1 + v.2 * w.2
    ring
  exact (RiemannianMetric.d34 g2
    aHr D2 D aLm d7 z).trans h2
noncomputable def fgL (q : aZ)
    (x : Qa ℝ (Fin 3)) : e8 :=
  aLm
    ((chartAt (Qa ℝ (Fin 2)) q).symm
      ((RiemannianMetric.alu 2).symm x).1,
      ((RiemannianMetric.alu 2).symm x).2)
theorem lmE (q : aZ) :
    let := RiemannianMetric.aAN (n := 2) (M := aZ)
    ContMDiff (𝓡 3) (𝓡 3) ∞ (fgL q) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  exact aLm.contMDiff.comp
    ((byl q).comp
      (RiemannianMetric.alu 2).symm.contDiff.contMDiff)
theorem lmF (q : aZ) :
    let := RiemannianMetric.aAN (n := 2) (M := aZ)
    let := RiemannianMetric.aKB (n := 2) (M := aZ)
    ∀ (x v w : EuclideanSpace ℝ (Fin 3)),
      jBJ.inner x v w =
        aHr.inner (fgL q x)
          (mfderiv (𝓡 3) (𝓡 3) (fgL q) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fgL q) x w) := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  dsimp only
  let T := (RiemannianMetric.alu 2).symm
  let f := fun y : n6 => aLm
    ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm y.1, y.2)
  have aeV : (fun z v w => 1 * oP aHr
      aLm z v w) = ada 0 := by
    funext z v w
    rw [one_mul]
    exact d73 z v w
  have hcoef (y : n6) :
      aHr.aiY f y = bFQ y := by
    simpa only [one_smul] using jB9
      aHr aLm.contMDiff 1 aeV q y
  have u7 := RiemannianMetric.gor
    aHr T f
  intro x v w
  have hx := congrArg (fun A => A x v w) u7
  dsimp only at hx
  rw [hcoef] at hx
  exact hx.symm
theorem vaP
    (x : Qa ℝ (Fin 3)) :
    dRm.aF x = 1 := by
  let := RiemannianMetric.aAN (n := 2) (M := aZ)
  let := RiemannianMetric.aKB (n := 2) (M := aZ)
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := (0 : Qa ℝ (Fin 3)))
    (r := (1 : ℝ))).mpr zero_le_one
  let q : aZ := ⟨p, hp⟩
  have h := dRm.av9
    aHr.abj isOpen_univ
    (lmE q).contMDiffOn
    (fun y _ v w => lmF q y v w)
    (mem_univ x)
  exact h.trans (oQA _ _)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
theorem oSV
    (axL : bvE.{u})
    {epsilon K : ℝ} (hepsilon : 0 < epsilon) (hK : 0 < K) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (M : Type u) [Qb M] [T2Space M] [SecondCountableTopology M]
        [Qd (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        (F : bY 3 M (Icc (-(1 / 2 : ℝ)) 0))
        (N : d9 (F.metric 0)),
        N.scale = 1 → N.epsilon = epsilon →
        (∀ t ∈ Icc (-(1 / 2 : ℝ)) 0, ∀ x : M,
          (F.connection t).iQ x ≤ K) →
        ∀ s ∈ Icc (-(1 / 4 : ℝ)) 0,
          ∀ q ∈ (F.metric 0).ball N.center (epsilon⁻¹ / 16),
            (F.connection s).aah m q ≤ B := by
  let L : ℝ := Real.exp (3 * K / 2)
  let r : ℝ := (epsilon⁻¹ / 32) / L
  have hL : 0 < L := Real.exp_pos _
  have bdi : 0 < epsilon⁻¹ := inv_pos.mpr hepsilon
  have hr : 0 < r := div_pos (by positivity) hL
  obtain ⟨C, hC, hbound⟩ := axL 3 m K K r hK hK hr
  refine ⟨C / (1 / 4 : ℝ) ^ ((m : ℝ) / 2), by positivity, ?_⟩
  intro M _ _ _ _ _ F N jg oQ hRm s hs q hq
  have hnorm (x : M) (v : Qj (𝓡 3) x) :
      (F.metric 0).cV x v ≤ L * (F.metric (-(1 / 2 : ℝ))).cV x v := by
    have h := (M04.tangentNorm_comparison_at_of_curvature_bound F
      (by norm_num : (-(1 / 2 : ℝ)) ∈ Icc (-(1 / 2 : ℝ)) 0)
      (by norm_num : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) 0)
      (by norm_num) hK.le x (fun t ht => hRm t ht x) v).2
    convert h using 1
    congr 2
    norm_num [L]
    ring
  have hLr : L * r = epsilon⁻¹ / 32 := by
    dsimp only [r]
    field_simp
  have cQ : (F.metric (-(1 / 2 : ℝ))).ball q r ⊆
      (F.metric 0).ball q (epsilon⁻¹ / 32) := by
    rw [← hLr]
    exact RiemannianMetric.dxi
      (F.metric (-(1 / 2 : ℝ))) (F.metric 0) q r L hL
        (fun x _ v => hnorm x v)
  have o9 : (F.metric (-(1 / 2 : ℝ))).ball q r ⊆
      (F.metric 0).ball N.center (epsilon⁻¹ / 8) := by
    intro x hx
    let : Bundle.RiemannianBundle (Qj (𝓡 3) : M → Type _) :=
      ⟨(F.metric 0).toRiemannianMetric⟩
    change (F.metric 0).edist N.center x < ENNReal.ofReal (epsilon⁻¹ / 8)
    calc
      (F.metric 0).edist N.center x ≤
          (F.metric 0).edist N.center q + (F.metric 0).edist q x :=
        Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal (epsilon⁻¹ / 16) + ENNReal.ofReal (epsilon⁻¹ / 32) :=
        ENNReal.add_lt_add hq (cQ hx)
      _ = ENNReal.ofReal (epsilon⁻¹ / 16 + epsilon⁻¹ / 32) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (epsilon⁻¹ / 8) :=
        ENNReal.ofReal_le_ofReal (by linarith)
  have hcompact : Qr (closure ((F.metric (-(1 / 2 : ℝ))).ball q r)) := by
    have htop : Qr (closure ((F.metric 0).ball N.center (epsilon⁻¹ / 8))) := by
      simpa only [jg, oQ, one_mul] using
        (N.gyr N.aay).1
    exact htop.of_isClosed_subset isClosed_closure (closure_mono o9)
  have hshift : (fun s : ℝ => s + (-(1 / 2 : ℝ))) '' Icc 0 (1 / 2 : ℝ) ⊆
      Icc (-(1 / 2 : ℝ)) 0 := by
    rintro _ ⟨s, hs, rfl⟩
    constructor <;> linarith [hs.1, hs.2]
  let G := F.translate (-(1 / 2 : ℝ)) hshift ordConnected_Icc
    ⟨0, by norm_num, 1 / 2, by norm_num, by norm_num⟩
  have d7 : G.metric 0 = F.metric (-(1 / 2 : ℝ)) := by
    change F.metric (0 + -(1 / 2 : ℝ)) = _
    rw [zero_add]
  have kq : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ x ∈ (G.metric 0).ball q r,
      (G.connection t).iQ x ≤ K := by
    intro t ht x _
    exact hRm (t + -(1 / 2 : ℝ)) (hshift ⟨t, ht, rfl⟩) x
  have b8V : q ∈ (G.metric 0).ball q (r / 2) := by
    let : Bundle.RiemannianBundle (Qj (𝓡 3) : M → Type _) :=
      ⟨(G.metric 0).toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) q q < ENNReal.ofReal (r / 2)
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr (half_pos hr)
  have htime : s + 1 / 2 ∈ Ioc (0 : ℝ) (1 / 2) := by
    constructor <;> linarith [hs.1, hs.2]
  have hd := hbound M (1 / 2) (by norm_num)
    (by rw [div_self hK.ne']; norm_num) G q (d7.symm ▸ hcompact) kq
    (s + 1 / 2) htime q b8V
  change (F.connection (s + 1 / 2 + -(1 / 2 : ℝ))).aah m q ≤
    C / (s + 1 / 2) ^ ((m : ℝ) / 2) at hd
  rw [show s + 1 / 2 + -(1 / 2 : ℝ) = s by ring] at hd
  refine hd.trans (div_le_div_of_nonneg_left hC.le (by positivity) ?_)
  exact Real.rpow_le_rpow (by norm_num) (by linarith [hs.1]) (by positivity)
theorem vgl
    (axL : bvE.{u})
    {epsilon K : ℝ} (hepsilon : 0 < epsilon) (hK : 0 < K) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (M : Type u) [Qb M] [T2Space M] [SecondCountableTopology M]
        [Qd (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        (F : bY 3 M (Icc (-(1 / 2 : ℝ)) 0))
        (N : d9 (F.metric 0)),
        N.scale = 1 → N.epsilon = epsilon →
        (∀ t ∈ Icc (-(1 / 2 : ℝ)) 0, ∀ x : M,
          (F.connection t).iQ x ≤ K) →
        ∀ q ∈ (F.metric 0).ball N.center (epsilon⁻¹ / 16),
          (F.connection 0).aah m q ≤ B := by
  obtain ⟨B, hB, hbound⟩ :=
    oSV axL hepsilon hK m
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ _ F N jg oQ hRm q hq
  exact hbound M F N jg oQ hRm 0 (by norm_num) q hq
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
open iG
private abbrev E := Qa ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem vgJ (N : d9 g)
    (jg : N.scale = 1) (o7 : N.carrier = univ)
    {S : ℝ} (hS : 0 < S) {x : M} (hx : x ∈ g.ball N.center S) :
    |(N.dD x).2| < 2 * S := by
  let : Bundle.RiemannianBundle (Qj (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, uj⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hx
  have hγN : MapsTo γ (Icc (0 : ℝ) 1) N.carrier := by
    rw [o7]
    exact mapsTo_univ _ _
  have hcenter : (N.dD N.center).2 = 0 :=
    (N.bqW
      (N.abQ N.aay)).mp
        N.aay
  have hbound := fhi N zero_le_one hγ hγN
  rw [h0, h1, jg, hcenter, sub_zero] at hbound
  have hreal : (1 / 2 : ℝ) * |(N.dD x).2| < S :=
    (ENNReal.ofReal_lt_ofReal_iff hS).mp (hbound.trans_lt uj)
  linarith
theorem loH (N : d9 g)
    (cQ : N.epsilon ≤ (1 / 200 : ℝ)) {S : ℝ}
    (hS : S ≤ N.epsilon⁻¹ / 16) (q : aZ) {s : ℝ}
    (hs : |s| ≤ 2 * S) :
    Metric.closedBall (0 : E) 1 ⊆ bTg N q s := by
  have hinv : (200 : ℝ) ≤ N.epsilon⁻¹ := by
    have h := one_div_le_one_div_of_le N.epsilon_pos cQ
    norm_num at h
    exact h
  intro x hx
  have hxnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hlast : |x (2 : Fin 3)| ≤ 1 := by
    apply le_trans _ hxnorm
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (2 : Fin 3)
  have hsource : x ∈ (c04 q s).source := by
    rw [jCO]
    exact mem_univ _
  change x ∈ (univ : Set E) ∧
    (awU s x).1 ∈
      (chartAt (Qa ℝ (Fin 2)) q).target ∧
    (awU s x).2 ∈ (univ : Set ℝ) at hsource
  change (awU s x).1 ∈
      (chartAt (Qa ℝ (Fin 2)) q).target ∧
    -N.epsilon⁻¹ < (awU s x).2 ∧
    (awU s x).2 < N.epsilon⁻¹
  refine ⟨hsource.2.1, ?_, ?_⟩
  · change -N.epsilon⁻¹ < x (2 : Fin 3) + s
    linarith [(abs_le.mp hs).1, (abs_le.mp hlast).1]
  · change x (2 : Fin 3) + s < N.epsilon⁻¹
    linarith [(abs_le.mp hs).2, (abs_le.mp hlast).2]
end PoincareMT.nF
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ae2
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] {U : Set M}
theorem vtJ (T : ae2 U) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ T' : ae2 U,
      T'.coordinate = (fun z => T.coordinate (z.1, Poincare.cAL a z.2)) ∧
      T'.inverse = (fun x => ((T.inverse x).1,
        Poincare.cAL (1 - a) (T.inverse x).2)) ∧
      ∀ x ∈ U, (1 / 2 : ℝ) < (T'.inverse x).2 ↔ a < (T.inverse x).2 := by
  obtain ⟨hf, hfI, hgf, _hmid, kF⟩ := Poincare.lnN ha
  have hb : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, by linarith [ha.1]⟩
  obtain ⟨hg, hgI, hfg, _hmid', _hhalf'⟩ := Poincare.lnN hb
  have heq : 1 - (1 - a) = a := by ring
  rw [heq] at hfg
  obtain ⟨T', hc, hv⟩ := T.lsS subset_rfl
    (V := U) (fun x => ⟨fun hx => ⟨hx, (T.auh x hx).2⟩, fun hx => hx.1⟩)
    (Poincare.cAL a) (Poincare.cAL (1 - a))
    hf hg hfI hgI hgf hfg
  refine ⟨T', hc, hv, ?_⟩
  intro x hx
  rw [hv]
  exact kF _ (T.auh x hx).2
end PoincareMT.ae2
end
section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.k6
variable {E : Type*} [Qv E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a b : ℝ}
theorem vED (hab : a < b) (t₀ : Icc a b)
    (f : ℝ × E → E) (hf : Qo ℝ ∞ f (Icc a b ×ˢ univ))
    (α : E → C(Icc a b, E)) {x₀ : E} (hα : ContinuousAt α x₀)
    (hi : ∀ᶠ x in 𝓝 x₀, α x t₀ = x)
    (azn : ∀ᶠ x in 𝓝 x₀, ∀ r : Icc a b, HasDerivWithinAt
      (fun s => α x (projIcc a b (t₀.property.1.trans t₀.property.2) s))
      (f (r.val, α x r)) (Icc a b) r.val)
    (cQ : (b - a) * ‖b9R (M08.auF (Icc a b) univ f)
      (M08.btF (uniqueDiffOn_Icc hab) isOpen_univ f hf).continuousOn
        (α x₀)‖ < 1) :
    Qq ℝ ∞ α x₀ := by
  have heq : ∀ᶠ x in 𝓝 x₀, α x = ContinuousMap.const _ x +
      clc t₀ (b9R f hf.continuousOn (α x)) := by
    filter_upwards [hi, azn] with x hx hd
    have h := o0f t₀ f hf.continuousOn (α x) hd
    rwa [hx] at h
  obtain ⟨σ, U, W, hU, hxU, hW, hxW, _, hσ, _, huniq⟩ :=
    vEE hab t₀ f hf x₀ (α x₀) heq.self_of_nhds cQ
  have r7 : Tendsto (fun x => (x, α x)) (𝓝 x₀) (𝓝 (x₀, α x₀)) :=
    (continuousAt_id.prodMk hα).tendsto
  have aap : α =ᶠ[𝓝 x₀] σ := by
    filter_upwards [heq, r7.eventually (hW.mem_nhds hxW)] with x hx hxW
    exact ((huniq (x, α x) hxW).mp hx).symm
  exact (hσ.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq aap
end PoincareMT.k6
end
