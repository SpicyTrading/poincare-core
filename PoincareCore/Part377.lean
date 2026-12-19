/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas
import PoincareCore.Part374
import PoincareCore.Part375
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContDiffOn
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => IsManifold
local notation:max "Qh" => TendstoUniformlyOn
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => ContDiff
local notation:max "Qk" => Continuous
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => OpenPartialHomeomorph
local notation:max "Qn" => HasDerivAt
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => NormedAddCommGroup
local notation:max "Qq" => ContMDiffAt
local notation:max "Qr" => ContMDiff
local notation:max "Qs" => HasFDerivAt
local notation:max "Qt" => ConnectedSpace
local notation:max "Qu" => DifferentiableAt
local notation:max "Qv" => PartialDiffeomorph
local notation:max "Qw" => IsContinuousRiemannianBundle
local notation:max "Qx" => NormedSpace
local notation:max "Qy" => MeasurableSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Filter Metric InnerProductSpace
open scoped Topology
namespace PoincareMT
theorem uvo
    {f : ℂ → ℝ} {z : ℂ} (hf : HarmonicAt f z) (hmin : IsLocalMin f z) :
    f =ᶠ[𝓝 z] fun _ => f z := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually
  obtain ⟨H, hH, hre⟩ :=
    HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (show HarmonicOnNhd f (ball z r) from hball)
  let G := fun w => Complex.exp (-H w)
  have hnorm : (fun w => ‖G w‖) =ᶠ[𝓝 z] fun w => Real.exp (-f w) := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    simp only [G, Complex.norm_exp, Complex.neg_re, hre hw]
  have hdiff : ∀ᶠ w in 𝓝 z, Qu ℂ G w := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact ((hH w hw).differentiableAt.neg).cexp
  have hmax : IsLocalMax (norm ∘ G) z := by
    change ∀ᶠ w in 𝓝 z, ‖G w‖ ≤ ‖G z‖
    filter_upwards [hmin, hnorm] with w hw hn
    rw [hn, hnorm.eq_of_nhds]
    exact Real.exp_le_exp.mpr (neg_le_neg hw)
  have hconstant := Complex.norm_eventually_eq_of_isLocalMax hdiff hmax
  filter_upwards [hconstant, hnorm] with w hw hn
  have he : Real.exp (-f w) = Real.exp (-f z) := hn.symm.trans (hw.trans hnorm.eq_of_nhds)
  exact neg_injective (Real.exp_injective he)
theorem uel
    {f : aW → ℝ} {p : aW} (hf : HarmonicAt f p) (hmin : IsLocalMin f p) :
    f =ᶠ[𝓝 p] fun _ => f p := by
  let e := Complex.orthonormalBasisOneI.repr
  let z := e.symm p
  have hez : e z = p := e.apply_symm_apply p
  have hh : HarmonicAt (f ∘ e) z :=
    agK.owd (hez.symm ▸ hf)
  have hm : IsLocalMin (f ∘ e) z := by
    have h := (e.continuous.continuousAt.tendsto).eventually (hez.symm ▸ hmin)
    exact h
  have hlocal := uvo hh hm
  have wL := (e.symm.continuous.continuousAt.tendsto).eventually hlocal
  change ∀ᶠ x in 𝓝 p, f x = f p
  simpa only [Function.comp_apply, hez, e.apply_symm_apply] using wL
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem usN
    (u : aW → ℝ) (V : Fin 2 → aW → ℝ) (b : ℝ → ℝ) (D : ℝ)
    (hV : ∀ i, MemLp (V i) 2 mu) (hb : Monotone b)
    (dj3 : ∀ x, b (x + c9) = b x + D)
    (ajN : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1, phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * V 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s))
    (csY : ∀ phi : aW → ℝ, Qj ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x))
    {R : ℝ} (hR : 0 < R) (hRP : 2 * R < c9) (hR1 : R < 1)
    {N : ℕ} (hN : 0 < N) :
    (b (bAg R N / 2) -
      b (-(bAg R N / 2))) ^ 2 ≤
      (8 * ((∫ p, (fderiv ℝ (bg6 0 1) p e0) ^ 2) +
        ∫ p, (fderiv ℝ (bg6 0 1) p e1) ^ 2) *
        ((∫ p in S, (V 0 p) ^ 2) + ∫ p in S, (V 1 p) ^ 2)) / N := by
  let eta := cfQ R N
  let q : ℝ → ℝ := fun t => eta (g8 t 0)
  have jh : Qj ℝ ∞ eta := ozC R N
  have hpoint : (fun t : ℝ => g8 t 0) = (fun t : ℝ => t • e0) := by
    ext t i
    fin_cases i <;> simp [g8]
  have hq : ContDiff ℝ 1 q := (jh.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞)).comp
    (by rw [hpoint]; exact contDiff_id.smul contDiff_const)
  have h8b (t : ℝ) : Qn (fun t : ℝ => g8 t 0) e0 t := by
    rw [hpoint]
    simpa using (hasDerivAt_id t).smul_const e0
  have cG7 (t : ℝ) : deriv q t = fderiv ℝ eta (g8 t 0) e0 :=
    ((jh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (h8b t)).deriv
  obtain ⟨hq0, hqP, jvO, hf0, hfP, hql, hqr⟩ :=
    urZ hR hRP hN
  have hP : 0 < c9 := by unfold c9; positivity
  have hmono := usO b q hb hq
    (half_pos hP) (half_lt_self hP) (half_pos (dmF hR N))
    hq0 hqP jvO (fun t => urY hR hRP hN _) hf0 hfP hql hqr
    (by simpa only [neg_add_eq_sub] using dj3 (-(bAg R N / 2)))
  simp only [cG7] at hmono
  have aqc := usP u V b D hV ajN csY eta jh
    (fun s _ => ur1 hR (by linarith) N s)
    (fun t => by rw [ur0 hR hR1]; rfl)
    hqP (ozE hR hR1 N c9)
  have zQ (i : Fin 2) := ur2 hR hN i
  have eLK : 0 ≤ (∫ p in S, (V 0 p) ^ 2) + ∫ p in S, (V 1 p) ^ 2 :=
    add_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _))
  exact (hmono.trans aqc).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (zQ 0) (zQ 1)) (by norm_num))
      eLK).trans_eq (by ring))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem ueK {n m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M]
    (e : M → EuclideanSpace ℝ (Fin m))
    (he : ContMDiff (𝓡 n) (𝓡 m) 1 e)
    (A : EuclideanSpace ℝ (Fin n) → M)
    (H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    {rho K : ℝ} (jD : 0 < rho) (hK : 0 < K)
    (hA : ContMDiffOn (𝓡 n) (𝓡 n) 1 A (ball 0 (2 * rho)))
    (hH : ContDiff ℝ 1 H)
    (hinv : ∀ y ∈ ball 0 (2 * rho), H (e (A y)) = y)
    (hDH : ∀ y, ‖fderiv ℝ H y‖ ≤ K)
    (hDA : ∀ y ∈ closedBall 0 rho, ‖fderiv ℝ (e ∘ A) y‖ ≤ K)
    (B : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (hB : Continuous B) {bound : ℝ} (hbound : ∀ q, ‖B q‖ ≤ bound)
    (hsymm : ∀ q v w, B q v w = B q w v) (hpos : ∀ q v, 0 ≤ B q v v)
    {C : ℝ} (hC : 0 ≤ C)
    (atg : ∀ (q : M) (v : EuclideanSpace ℝ (Fin m)),
      v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) → ‖v‖ ^ 2 ≤ C * B q v v) :
    let G := fei (e ∘ A) (B ∘ A)
    ∃ lower upper : ℝ, 0 < lower ∧ 0 ≤ upper ∧
      ContinuousOn G (closedBall 0 rho) ∧
      ∀ y ∈ closedBall 0 rho,
        (∀ v w, G y v w = G y w v) ∧
        (∀ v, lower * ‖v‖ ^ 2 ≤ G y v v) ∧ ∀ v, G y v v ≤ upper * ‖v‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hsub : closedBall (0 : E) rho ⊆ ball 0 (2 * rho) :=
    closedBall_subset_ball (by linarith)
  have hJ : ContDiffOn ℝ 1 (e ∘ A) (ball (0 : E) (2 * rho)) := by
    intro y hy
    exact (contMDiffAt_iff_contDiffAt.mp (he.contMDiffAt.comp y
      (hA.contMDiffAt (isOpen_ball.mem_nhds hy)))).contDiffWithinAt
  have hQ : ContinuousOn (B ∘ A) (closedBall (0 : E) rho) :=
    hB.comp_continuousOn (hA.continuousOn.mono hsub)
  have ueT (y : E) (hy : y ∈ closedBall 0 rho) (v : E) :
      ‖fderiv ℝ (e ∘ A) y v‖ ^ 2 ≤
        C * B (A y) (fderiv ℝ (e ∘ A) y v) (fderiv ℝ (e ∘ A) y v) := by
    apply atg
    have hd := congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin m) => L v)
      (mfderiv_comp y (he.mdifferentiable (by simp) _)
        ((hA.contMDiffAt (isOpen_ball.mem_nhds (hsub hy))).mdifferentiableAt (by simp)))
    rw [mfderiv_eq_fderiv] at hd
    exact ⟨mfderiv (𝓡 n) (𝓡 n) A y v, hd.symm⟩
  obtain ⟨jG, j4, d7⟩ := ueU
    isOpen_ball hJ hH hsub (show EqOn (H ∘ (e ∘ A)) id (ball 0 (2 * rho)) from hinv)
    hC hK hK.le (le_max_right bound 0)
    (fun y _ => hDH (e (A y))) hDA
    (fun y _ => (hbound (A y)).trans (le_max_left bound 0))
    (fun y _ => hsymm (A y)) (fun y _ => hpos (A y)) ueT
  exact ⟨1 / (K ^ 2 * (C + 1)), max bound 0 * K ^ 2, jG, j4,
    ueV isOpen_ball hJ hsub hQ, d7⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT
open Proofs.lT Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
theorem ovX
    {Y : Type*} [UniformSpace Y] {f : ℕ → ℝ → Y} {u : ℝ → Y}
    (hf : ∀ j, Function.Periodic (f j) c9) (hu : Function.Periodic u c9)
    (hlim : Qh f u atTop (Icc (0 : ℝ) c9)) :
    TendstoUniformly f u atTop := by
  have hP : 0 < c9 := by unfold c9; positivity
  intro V hV
  filter_upwards [hlim V hV] with j hj
  intro x
  let y := toIcoMod hP 0 x
  have hy : y ∈ Icc (0 : ℝ) c9 :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico' hP x)
  have hfy : f j y = f j x := by
    simpa only [y, toIcoMod, neg_smul, sub_eq_add_neg] using
      ((hf j).zsmul (-toIcoDiv hP 0 x)) x
  have huy : u y = u x := by
    simpa only [y, toIcoMod, neg_smul, sub_eq_add_neg] using
      (hu.zsmul (-toIcoDiv hP 0 x)) x
  rw [← hfy, ← huy]
  exact hj y hy
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => ball (0 : aW) 1
local notation "mu" => volume.restrict S
local notation "circleMu" => volume.restrict (Icc (0 : ℝ) c9)
structure cfO (e : M → E) (gamma : ℝ → M) where
  map : aW → M
  continuous : Qk map
  boundary : ∀ x, map (lO x) = gamma x
  inner : ∀ z : aW, ‖z‖ ≤ 1 / 2 → map z = gamma 0
  a5r : MemLp (e ∘ map) 2 mu
  column : Fin 2 → Lp E 2 mu
  tangent : ∀ i, ∀ᵐ p ∂mu, column i p ∈ range (mfderiv (𝓡 n) (𝓡 m) e (map p))
  bIp : ∀ i a, aaK i
    (fun p => column i p a) (fun p => e (map p) a) S
  green : ∀ (phi : aW → ℝ), Qj ℝ 1 phi → ∀ i : Fin 2,
    (∫ p in S, phi p • column i p) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (map p)) =
        ∫ t in Icc (-Real.pi) Real.pi,
          lO t i • (phi (lO t) • e (gamma t))
  approximation : ∃ f : ℕ → aW → E, (∀ j, Qj ℝ 1 (f j)) ∧
    TendstoUniformly (fun j t => f j (lO t)) (e ∘ gamma) atTop ∧
    ∃ (hu : ∀ j, MemLp (f j) 2 mu)
      (hD : ∀ j i, MemLp (fun p => fderiv ℝ (f j) p (EuclideanSpace.single i 1)) 2 mu),
      Tendsto (fun j => (hu j).toLp (f j)) atTop (𝓝 (a5r.toLp (e ∘ map))) ∧
      ∀ i, aLL
        (fun j => (hD j i).toLp (fun p => fderiv ℝ (f j) p (EuclideanSpace.single i 1)))
        (column i)
namespace cfO
variable {e : M → Qa ℝ (Fin m)} {gamma : ℝ → M}
def energy (B : M → E →L[ℝ] E →L[ℝ] ℝ) (A : cfO (n := n) e gamma) : ℝ :=
  ∫ p in S, (B (A.map p) (A.column 0 p) (A.column 0 p) +
    B (A.map p) (A.column 1 p) (A.column 1 p)) / 2
theorem czS
    (A : cfO (n := n) e gamma)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qk B)
    {K : ℝ} (hb : ∀ q, ‖B q‖ ≤ K) (i : Fin 2) :
    IntegrableOn (fun p => B (A.map p) (A.column i p) (A.column i p)) S volume := by
  have hcoef := (hB.comp A.continuous).aestronglyMeasurable (μ := mu)
  have hc : Qk (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  have hm := hc.comp_aestronglyMeasurable (hcoef.prodMk (Lp.aestronglyMeasurable (A.column i)))
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (A.column i))).mp (Lp.memLp (A.column i))
  apply (hi.const_mul K).mono' hm
  filter_upwards [] with p
  change ‖B (A.map p) (A.column i p) (A.column i p)‖ ≤ K * ‖A.column i p‖ ^ 2
  have hop := (B (A.map p)).le_opNorm₂ (A.column i p) (A.column i p)
  have hmul := mul_le_mul_of_nonneg_right (hb (A.map p)) (sq_nonneg ‖A.column i p‖)
  nlinarith
theorem uic
    (A : cfO (n := n) e gamma)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ) (hB : Qk B)
    {K C : ℝ} (hK : 0 ≤ K) (hb : ∀ q, ‖B q‖ ≤ K)
    (hC : ∀ i, ‖A.column i‖ ^ 2 ≤ C) : A.energy B ≤ K * C := by
  have hi (i : Fin 2) : IntegrableOn (fun p => ‖A.column i p‖ ^ 2) S volume :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (A.column i))).mp (Lp.memLp (A.column i))
  have ovY (i : Fin 2) :
      (∫ p in S, B (A.map p) (A.column i p) (A.column i p)) ≤ K * C := by
    calc
      _ ≤ ∫ p in S, K * ‖A.column i p‖ ^ 2 := by
        apply integral_mono (A.czS B hB hb i) ((hi i).const_mul K)
        intro p
        have hop := (B (A.map p)).le_opNorm₂ (A.column i p) (A.column i p)
        have hmul := mul_le_mul_of_nonneg_right (hb (A.map p)) (sq_nonneg ‖A.column i p‖)
        rw [Real.norm_eq_abs] at hop
        nlinarith [le_abs_self (B (A.map p) (A.column i p) (A.column i p))]
      _ = K * ‖A.column i‖ ^ 2 := by
        rw [integral_const_mul, ← caw.eqZ]
      _ ≤ K * C := mul_le_mul_of_nonneg_left (hC i) hK
  rw [energy, integral_div,
    integral_add (A.czS B hB hb 0)
      (A.czS B hB hb 1)]
  linarith [ovY 0, ovY 1]
end cfO
variable [Qg (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
theorem uh9
    (g : RiemannianMetric n M) (e : M → E) (he : Qr (𝓡 n) (𝓡 m) 1 e)
    (yA : q6.aKE (n := n) e) (p : M) :
    ∃ (U : Set M) (C : ℝ), IsOpen U ∧ p ∈ U ∧ 0 ≤ C ∧
      ∀ (gamma : ℝ → M), Qk gamma → Function.Periodic gamma c9 →
        (∀ x, gamma x ∈ U) → ∀ (w : ℕ → ℝ → E),
          (∀ j, Qj ℝ 1 (w j)) → (∀ j, Function.Periodic (w j) c9) →
          Qh w (e ∘ gamma) atTop (Icc (0 : ℝ) c9) →
          ∀ v : ℝ → E, MemLp v 2 circleMu →
            Tendsto (fun j => ∫ x in Icc (0 : ℝ) c9,
              ‖deriv (w j) x - v x‖ ^ 2) atTop (𝓝 0) →
            ∃ A : cfO (n := n) e gamma,
              ∀ i, ‖A.column i‖ ^ 2 ≤ C * ∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2 := by
  obtain ⟨U, C, hU, hp, hC, hcone⟩ :=
    uhK g isCompact_univ e he yA p
  obtain ⟨Q, hQ, hextract⟩ := uik g e he yA
  refine ⟨U, Q * C, hU, hp, mul_nonneg hQ hC, ?_⟩
  intro gamma kN cQu ckl w hw hwP hlim v hv hder
  obtain ⟨k0, F, f, hF, fq, hinner, hf, hpoint, htrace, zQ⟩ :=
    hcone gamma kN cQu ckl w hw hwP hlim v hv
  let E0 := ∫ x in Icc (0 : ℝ) c9, ‖v x‖ ^ 2
  let b := fun j => C * ((∫ x in Icc (0 : ℝ) c9,
    ‖deriv (w (j + k0)) x - v x‖ ^ 2) + E0)
  have hb : Tendsto b atTop (𝓝 (C * E0)) := by
    simpa only [b, zero_add, Function.comp_def] using
      (((hder.comp (tendsto_add_atTop_nat k0)).add_const E0).const_mul C)
  obtain ⟨hu, gnK, hD, k, W, hk, awx, aaj, azZ, hpartial, hnorm⟩ :=
    hextract f hf F hF hpoint b (C * E0) hb zQ
  have hangle : Function.Periodic lO c9 := by
    intro x
    ext i
    fin_cases i <;> simp [lO, c9]
  have uil := ovX
    (fun j x => congrArg (fun z => e (f j z)) (hangle x))
    (fun x => congrArg e (cQu x)) htrace
  have ovZ : TendstoUniformly (fun j x => e (f (k j) (lO x)))
      (e ∘ gamma) atTop := fun V hV => hk.tendsto_atTop.eventually (uil V hV)
  let A : cfO (n := n) e gamma := {
    map := F
    continuous := hF
    boundary := fq
    inner := hinner
    a5r := gnK
    column := W
    tangent := azZ
    bIp := hpartial
    green := by
      intro phi jw i
      have alh := uim (0 : aW) (by norm_num : 0 < (1 : ℝ))
        (fun j => e ∘ f (k j)) (fun j => contMDiff_iff_contDiff.mp (he.comp (hf (k j))))
        (fun j => (hu (k j)).toLp (e ∘ f (k j)))
        (fun j => (hD (k j) i).toLp
          (fun p => fderiv ℝ (e ∘ f (k j)) p (EuclideanSpace.single i 1)))
        (gnK.toLp (e ∘ F)) (W i)
        (fun L => (L.continuous.tendsto _).comp awx) (aaj i) i
        (fun j => (hu (k j)).coeFn_toLp) (fun j => (hD (k j) i).coeFn_toLp)
        (e ∘ gamma) (by
          simpa +instances only [one_smul, zero_add, Function.comp_def] using!
            ovZ.tendstoUniformlyOn)
        phi jw
      have hrep : (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) •
          gnK.toLp (e ∘ F) p) =
          ∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) • e (F p) :=
        integral_congr_ae (gnK.coeFn_toLp.mono fun p hp => congrArg
          (fun z : E => fderiv ℝ phi p (EuclideanSpace.single i 1) • z) hp)
      simpa only [hrep, one_smul, zero_add, Function.comp_apply] using alh
    approximation := ⟨fun j => e ∘ f (k j),
      fun j => contMDiff_iff_contDiff.mp (he.comp (hf (k j))), ovZ,
      fun j => hu (k j), fun j i => hD (k j) i, awx, aaj⟩ }
  refine ⟨A, fun i => ?_⟩
  exact (hnorm i).trans_eq (by dsimp only [E0]; ring)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric
namespace PoincareMT
theorem jvr (a : aW) (s : ℝ) (hs : s ≠ 0)
    {kappa : ℝ} (hk : 0 ≤ kappa)
    (hD : ‖(aIg s hs).toContinuousLinearMap‖ ≤ kappa)
    (b : aW) (r : ℝ) :
    MapsTo (aOu a s hs) (closedBall b r)
      (closedBall (aOu a s hs b) (kappa * r)) := by
  intro p hp
  apply mem_closedBall.mpr
  exact (oyg a s hs p b).trans
    ((mul_le_mul_of_nonneg_right hD (dist_nonneg)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hp) hk))
theorem oyb (a : aW) (s : ℝ) (hs : s ≠ 0)
    {kappa R rho : ℝ} (hk : 0 ≤ kappa)
    (hD : ‖(aIg s hs).toContinuousLinearMap‖ ≤ kappa)
    (cQ : kappa * R < rho) :
    MapsTo (aOu a s hs) (closedBall 0 R) (ball a rho) := by
  have hzero : aOu a s hs 0 = a := by
    change a + aIg s hs 0 = a
    rw [map_zero, add_zero]
  intro p hp
  have h := jvr a s hs hk hD 0 R hp
  rw [hzero] at h
  exact mem_ball.mpr ((mem_closedBall.mp h).trans_lt cQ)
theorem unZ {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (a : aW) (s : ℝ) (hs : s ≠ 0) {u : aW → E} {H : E → F}
    {kappa C beta R rho : ℝ} {L : NNReal}
    (hk : 0 ≤ kappa) (hC : 0 ≤ C) (aam : 0 ≤ beta)
    (hD : ‖(aIg s hs).toContinuousLinearMap‖ ≤ kappa)
    (cQ : kappa * R ≤ rho) (zO : LipschitzWith L H)
    (aru : ∀ x ∈ closedBall a rho, ∀ y ∈ closedBall a rho,
      dist (u x) (u y) ≤ C * dist x y ^ beta) :
    ∀ x ∈ closedBall (0 : aW) R, ∀ y ∈ closedBall (0 : aW) R,
      dist (H (u (aOu a s hs x))) (H (u (aOu a s hs y))) ≤
        (L * C * kappa ^ beta) * dist x y ^ beta := by
  have hzero : aOu a s hs 0 = a := by
    change a + aIg s hs 0 = a
    rw [map_zero, add_zero]
  have hmaps : MapsTo (aOu a s hs) (closedBall 0 R) (closedBall a rho) := by
    intro z hz
    have h := jvr a s hs hk hD 0 R hz
    rw [hzero] at h
    exact closedBall_subset_closedBall cQ h
  intro x hx y hy
  have hd : dist (aOu a s hs x) (aOu a s hs y) ≤
      kappa * dist x y := (oyg a s hs x y).trans
    (mul_le_mul_of_nonneg_right hD dist_nonneg)
  calc
    _ ≤ L * dist (u (aOu a s hs x)) (u (aOu a s hs y)) :=
      zO.dist_le_mul _ _
    _ ≤ L * (C * dist (aOu a s hs x) (aOu a s hs y) ^ beta) :=
      mul_le_mul_of_nonneg_left (aru _ (hmaps hx) _ (hmaps hy)) L.coe_nonneg
    _ ≤ L * (C * (kappa * dist x y) ^ beta) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd aam) hC) L.coe_nonneg
    _ = _ := by rw [Real.mul_rpow hk dist_nonneg]; ring
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem owS {H : Plane → ℝ}
    (hHs : Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    {p : Plane} (hp : p ∈ aaP) :
    (∀ᶠ y in 𝓝 p, fderiv ℝ H y = 0) ∨
      ∀ᶠ y in 𝓝[≠] p, fderiv ℝ H y ≠ 0 := by
  obtain ⟨e, a, lambda, ha, hap, he, hei, -, aaY, d7⟩ :=
    k70 g p
  let L := Complex.orthonormalBasisOneI.repr
  let q : Qm ℂ Plane := L.toHomeomorph.toOpenPartialHomeomorph.trans e
  let z : ℂ := L.symm a
  have hz : z ∈ q.source := by
    refine ⟨mem_univ _, ?_⟩
    change L (L.symm a) ∈ e.source
    rwa [L.apply_symm_apply]
  have hqz : q z = p := by
    change e (L (L.symm a)) = p
    rw [L.apply_symm_apply, hap]
  have dAu := ukd D e he hei aaY d7
    a5t hHs ab7 a ⟨ha, by change e a ∈ aaP; rwa [hap]⟩
  have uke : InnerProductSpace.HarmonicAt (H ∘ q) z := by
    have h := owd (z := z) (u := H ∘ e)
      (by simpa only [z, L, LinearIsometryEquiv.apply_symm_apply] using dAu)
    exact h
  let S := q.source ∩ q ⁻¹' aaP
  have hS : IsOpen S :=
    q.continuousOn.isOpen_inter_preimage q.open_source a5t
  have hzS : z ∈ S := ⟨hz, by change q z ∈ aaP; rwa [hqz]⟩
  have hD : e.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hzero (y : ℂ) (hy : y ∈ S) :
      fderiv ℝ (H ∘ q) y = 0 ↔ fderiv ℝ H (q y) = 0 := by
    have hys : L y ∈ e.source := hy.1.2
    have heD := (contMDiffOn_iff_contDiffOn.mp he).contDiffAt
      (e.open_source.mem_nhds hys) |>.differentiableAt (by simp)
    have hqD : Qu ℝ (q : ℂ → Plane) y := heD.comp y L.differentiableAt
    have hH := (contMDiffOn_iff_contDiffOn.mp hHs).contDiffAt
      (a5t.mem_nhds hy.2) |>.differentiableAt (by simp)
    have hsurj : Function.Surjective (fderiv ℝ q y) := by
      change Function.Surjective (fderiv ℝ ((e : Plane → Plane) ∘ L) y)
      rw [fderiv_comp y heD L.differentiableAt, L.hasFDerivAt.fderiv]
      have hes : Function.Surjective (fderiv ℝ e (L y)) := by
        simpa only [mfderiv_eq_fderiv, TangentSpace] using hD.mfderiv_surjective hys
      exact hes.comp L.surjective
    rw [fderiv_comp y hH hqD]
    constructor
    · intro h
      ext v
      obtain ⟨w, rfl⟩ := hsurj v
      exact congrArg (fun A : ℂ →L[ℝ] ℝ => A w) h
    · intro h
      simp [h]
  rcases uiX uke with ukf | c9w
  · left
    rw [← hqz, q.eventually_nhds _ hz]
    filter_upwards [ukf, hS.mem_nhds hzS] with y hy hyS
    exact (hzero y hyS).mp hy
  · right
    have hne : ∀ᶠ y in 𝓝[≠] z, fderiv ℝ H (q y) ≠ 0 := by
      filter_upwards [c9w, eventually_nhdsWithin_of_eventually_nhds (hS.mem_nhds hzS)]
        with y hy hyS
      exact fun h => hy ((hzero y hyS).mpr h)
    rw [eventually_nhdsWithin_iff] at hne
    rw [← hqz, eventually_nhdsWithin_iff]
    filter_upwards [(q.tendsto_symm hz).eventually hne, q.eventually_right_inverse' hz]
      with y hy hright hneq
    have hsymm : q.symm y ≠ z := by
      intro heq
      exact hneq (hright.symm.trans (congrArg q heq))
    simpa only [hright] using hy hsymm
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff NNReal ENNReal Bundle
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ} {M : Type*} [MetricSpace M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem ukq
    (g : RiemannianMetric n M) {f : Plane → M} {O : Set Plane}
    (hlocal : ∀ p ∈ O, ∃ L : ℝ≥0, ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
      g.edist (f x) (f y) ≤ (L : ℝ≥0∞) * edist x y) :
    dAs (n := n) f O := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qw E (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  intro p hp
  obtain ⟨L, V, hV, hL⟩ := hlocal p hp
  have zO : LipschitzOnWith L f V := hL
  have he : Qq (𝓡 n) (𝓡 n) 1 (chartAt E (f p)) (f p) :=
    contMDiffOn_chart.contMDiffAt
      ((chartAt E (f p)).open_source.mem_nhds (mem_chart_source E (f p)))
  obtain ⟨B, -, W, hW, lC⟩ := M40.fEk he
  have hpre : f ⁻¹' W ∈ 𝓝 p :=
    (zO.continuousOn.continuousAt hV).preimage_mem_nhds hW
  exact ⟨B * L, V ∩ f ⁻¹' W, inter_mem hV hpre,
    lC.comp (zO.mono inter_subset_left) (fun _ hx => hx.2)⟩
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {n : ℕ} {M : Type*} [MetricSpace M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem ujk
    (g : RiemannianMetric n M) (e : Qm M E)
    (he : Qi (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qi (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (f : Plane → M) {O K : Set Plane} (hO : IsOpen O)
    (hf : Ql f O) (hlocal : dAs (n := n) f O)
    {rho : Plane → ℝ} (jD : Qj ℝ ∞ rho)
    (hcompact : HasCompactSupport rho) (hrange : ∀ x, rho x ∈ Icc 0 1)
    (hsupp : tsupport rho ⊆ O) (lC : MapsTo f (tsupport rho) e.source)
    (hK : MeasurableSet K) (hCK : tsupport rho ⊆ K)
    (aeW : IntegrableOn (abV g f) K) {eps : ℝ} (oQ : 0 < eps) :
    ∃ F : Plane → M,
      Ql F O ∧ dAs (n := n) F O ∧
      (∀ x, x ∉ tsupport rho → F =ᶠ[𝓝 x] f) ∧
      (∀ x, Qq (𝓡 2) (𝓡 n) 1 f x → Qq (𝓡 2) (𝓡 n) 1 F x) ∧
      (∀ x, rho =ᶠ[𝓝 x] 1 → Qq (𝓡 2) (𝓡 n) 1 F x) ∧
      (∀ x, dist (F x) (f x) < eps) ∧
      IntegrableOn (abV g F) K ∧
      (∫ x in K, abV g F x) < (∫ x in K, abV g f x) + eps := by
  obtain ⟨L, V, hV, hCV, -, hfV, jU⟩ :=
    hlocal.ukg hf hO hcompact hsupp e he lC
  obtain ⟨F, B, hFc, hFL, hFm, hFa, hFp, hFs, guj, hFI, hFA⟩ :=
    ukh g e he hei f hO hV hf hfV jU
      jD hcompact hrange hCV hK hCK aeW oQ
  exact ⟨F, hFc, hlocal.uki hV hCV e hei hFm hFL hFa,
    hFa, hFp, hFs, guj, hFI, hFA⟩
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
private theorem oFG
    {gamma : ℝ → d6} {p : ℝ}
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hf : frontier U = frontier V)
    (H : Qm (ℝ × ℝ) d6)
    (hps : (p, (0 : ℝ)) ∈ H.source) (hmap : ∀ q, H q = bkz gamma q)
    (w8 : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • ajJ (deriv gamma p) ∈ U) :
    ∀ᶠ q in 𝓝 (p, (0 : ℝ)), H q ∈ closure U ↔ 0 ≤ q.2 := by
  have cW : H (p, 0) ∈ frontier U := (w8 _ hps).mpr rfl
  have h9L : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), H q ∈ frontier U ↔ q.2 = 0 := by
    filter_upwards [H.open_source.mem_nhds hps] with q hq using w8 q hq
  rcases fK0 hU hV hdisj hf H hps cW h9L
      with hpos | hneg
  · exact hpos
  · have abf : Tendsto (fun r : ℝ => (p, r)) (𝓝 0) (𝓝 (p, (0 : ℝ))) :=
      continuous_const.prodMk continuous_id |>.tendsto 0
    have cev : ∀ᶠ r in 𝓝[>] (0 : ℝ), H (p, r) ∈ closure U ↔ r ≤ 0 :=
      (abf.eventually hneg).filter_mono nhdsWithin_le_nhds
    have hfalse : ∀ᶠ r in 𝓝[>] (0 : ℝ), False := by
      filter_upwards [acX, cev, self_mem_nhdsWithin] with r hrU cQQ hrpos
      have hcl : H (p, r) ∈ closure U := by
        simpa only [hmap, bkz] using subset_closure hrU
      exact (show 0 < r from hrpos).not_ge (cQQ.mp hcl)
    obtain ⟨_, h⟩ := hfalse.exists
    exact False.elim h
theorem leK
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {A B p : ℝ}
    (hinj : InjOn gamma (Icc A B)) (hp : p ∈ Ioo A B)
    (l7 : ∀ t ∈ Ioo A B, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : Qf K) (hpK : gamma p ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc A B ∪ K) (hfV : frontier V = frontier U)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • ajJ (deriv gamma p) ∈ U)
    {w : d6} (hw : inner ℝ (ajJ (deriv gamma p)) w ≠ 0)
    (erK : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • w ∈ closure U) :
    0 < inner ℝ (ajJ (deriv gamma p)) w := by
  obtain ⟨delta, hdelta, H, hsource, hmap, _, _, fq⟩ :=
    jxr hg hinj le_rfl hp.1 hp.2 l7 hK
      (fun t ht => by have he : t = p := le_antisymm ht.2 ht.1; simpa only [he] using hpK)
  have w8 : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0 := by
    simpa only [hfU] using fq
  have hps : (p, (0 : ℝ)) ∈ H.source := hsource ⟨by simp, ⟨by linarith, hdelta⟩⟩
  have hbase : H (p, 0) = gamma p := by rw [hmap, dQd]
  have hpt : gamma p ∈ H.target := hbase ▸ H.map_source hps
  have yQ : H.symm (gamma p) = (p, 0) := by rw [← hbase, H.left_inv hps]
  have kH := oFG hU hV hdisj hfV.symm H hps hmap w8 acX
  obtain ⟨L, hL, hd⟩ := gvi hg (l7 p hp)
  have fK1 : (H : (ℝ × ℝ) → d6) = bkz gamma := funext hmap
  have hHd : Qs H (L : (ℝ × ℝ) →L[ℝ] d6) (p, 0) := by
    rw [fK1]
    exact hd.hasFDerivAt
  have hdi : Qs H.symm (L.symm : d6 →L[ℝ] (ℝ × ℝ))
      (gamma p) := H.hasFDerivAt_symm hpt (yQ ▸ hHd)
  have d6N : Qn (fun r : ℝ => gamma p + r • w) w 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (gamma p)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const w) using 1
    simp
  have dAk : Qs H.symm (L.symm : d6 →L[ℝ] (ℝ × ℝ))
      (gamma p + (0 : ℝ) • w) := by simpa only [zero_smul, add_zero] using hdi
  have abf : Qn (fun r : ℝ => H.symm (gamma p + r • w)) (L.symm w) 0 := by
    convert! dAk.comp_hasDerivAt 0 d6N using 1
  have fK2 : Qn (fun r : ℝ => (H.symm (gamma p + r • w)).2)
      (L.symm w).2 0 := by
    convert! hasFDerivAt_snd.comp_hasDerivAt 0 abf using 1
  have hlim : Tendsto (fun r : ℝ => H.symm (gamma p + r • w)) (𝓝 0) (𝓝 (p, 0)) := by
    simpa only [zero_smul, add_zero, yQ] using abf.continuousAt.tendsto
  have htarget : ∀ᶠ r in 𝓝 (0 : ℝ), gamma p + r • w ∈ H.target :=
    d6N.continuousAt.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using H.open_target.mem_nhds hpt)
  have ldJ : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ (H.symm (gamma p + r • w)).2 := by
    filter_upwards [erK, (hlim.eventually kH).filter_mono nhdsWithin_le_nhds,
      htarget.filter_mono nhdsWithin_le_nhds] with r hr cQQ eNt
    apply cQQ.mp
    rwa [H.right_inv eNt]
  have hnonneg : 0 ≤ (L.symm w).2 := by
    apply ge_of_tendsto fK2.tendsto_slope_zero_right
    filter_upwards [ldJ, self_mem_nhdsWithin] with r hr hrpos
    have cz9 : 0 < r := hrpos
    simpa only [zero_add, zero_smul, add_zero, yQ, sub_zero, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr cz9.le) hr
  have horth : inner ℝ (ajJ (deriv gamma p)) (deriv gamma p) = 0 := by
    rw [real_inner_comm]
    exact cZ9 _
  have heq := congrArg (fun z => inner ℝ (ajJ (deriv gamma p)) z) (hL (L.symm w))
  rw [L.apply_symm_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    horth, mul_zero, zero_add] at heq
  have guT : 0 ≤ inner ℝ (ajJ (deriv gamma p)) w := by
    rw [heq]
    exact mul_nonneg hnonneg real_inner_self_nonneg
  exact lt_of_le_of_ne guT (Ne.symm hw)
theorem oFE
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {A B p : ℝ}
    (hinj : InjOn gamma (Icc A B)) (hp : p ∈ Ioo A B)
    (l7 : ∀ t ∈ Ioo A B, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : Qf K) (hpK : gamma p ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc A B ∪ K) (hfV : frontier V = frontier U)
    (acX : ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • ajJ (deriv gamma p) ∈ U)
    {w : d6} (hw : 0 < inner ℝ (ajJ (deriv gamma p)) w) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), gamma p + r • w ∈ U := by
  obtain ⟨delta, hdelta, H, hsource, hmap, _, _, fq⟩ :=
    jxr hg hinj le_rfl hp.1 hp.2 l7 hK
      (fun t ht => by have he : t = p := le_antisymm ht.2 ht.1; simpa only [he] using hpK)
  have w8 : ∀ q ∈ H.source, H q ∈ frontier U ↔ q.2 = 0 := by
    simpa only [hfU] using fq
  have hps : (p, (0 : ℝ)) ∈ H.source := hsource ⟨by simp, ⟨by linarith, hdelta⟩⟩
  have hbase : H (p, 0) = gamma p := by rw [hmap, dQd]
  have hpt : gamma p ∈ H.target := hbase ▸ H.map_source hps
  have yQ : H.symm (gamma p) = (p, 0) := by rw [← hbase, H.left_inv hps]
  have kH := oFG hU hV hdisj hfV.symm H hps hmap w8 acX
  obtain ⟨L, hL, hd⟩ := gvi hg (l7 p hp)
  have fK1 : (H : (ℝ × ℝ) → d6) = bkz gamma := funext hmap
  have hHd : Qs H (L : (ℝ × ℝ) →L[ℝ] d6) (p, 0) := by
    rw [fK1]
    exact hd.hasFDerivAt
  have hdi : Qs H.symm (L.symm : d6 →L[ℝ] (ℝ × ℝ))
      (gamma p) := H.hasFDerivAt_symm hpt (yQ ▸ hHd)
  have d6N : Qn (fun r : ℝ => gamma p + r • w) w 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (gamma p)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const w) using 1
    simp
  have dAk : Qs H.symm (L.symm : d6 →L[ℝ] (ℝ × ℝ))
      (gamma p + (0 : ℝ) • w) := by simpa only [zero_smul, add_zero] using hdi
  have abf : Qn (fun r : ℝ => H.symm (gamma p + r • w)) (L.symm w) 0 := by
    convert! dAk.comp_hasDerivAt 0 d6N using 1
  have hnormal : ajJ (deriv gamma p) ≠ 0 := by
    intro hn
    simp only [hn, inner_zero_left] at hw
    exact (lt_irrefl 0) hw
  have ju : 0 < (L.symm w).2 := by
    have horth : inner ℝ (ajJ (deriv gamma p)) (deriv gamma p) = 0 := by
      rw [real_inner_comm]
      exact cZ9 _
    have heq := congrArg (fun z => inner ℝ (ajJ (deriv gamma p)) z)
      (hL (L.symm w))
    rw [L.apply_symm_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, horth, mul_zero, zero_add] at heq
    exact (mul_pos_iff_of_pos_right (real_inner_self_pos.mpr hnormal)).mp (heq ▸ hw)
  have fK2 : Qn (fun r : ℝ => (H.symm (gamma p + r • w)).2)
      (L.symm w).2 0 := by
    convert! hasFDerivAt_snd.comp_hasDerivAt 0 abf using 1
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < (H.symm (gamma p + r • w)).2 := by
    have hs := fK2.tendsto_slope_zero_right.eventually_const_lt ju
    filter_upwards [hs, self_mem_nhdsWithin] with r hr hrpos
    have cz9 : 0 < r := hrpos
    simp only [zero_add, zero_smul, add_zero, yQ, sub_zero, smul_eq_mul] at hr
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr cz9)).mp hr
  have hlim : Tendsto (fun r : ℝ => H.symm (gamma p + r • w)) (𝓝 0) (𝓝 (p, 0)) := by
    simpa only [zero_smul, add_zero, yQ] using abf.continuousAt.tendsto
  have htarget : ∀ᶠ r in 𝓝 (0 : ℝ), gamma p + r • w ∈ H.target :=
    d6N.continuousAt.preimage_mem_nhds (by
      simpa only [zero_smul, add_zero] using H.open_target.mem_nhds hpt)
  filter_upwards [hpos, (hlim.eventually kH).filter_mono nhdsWithin_le_nhds,
    htarget.filter_mono nhdsWithin_le_nhds] with r hrpos cQQ eNt
  have hcl : gamma p + r • w ∈ closure U := by
    have h := cQQ.mpr hrpos.le
    rwa [H.right_inv eNt] at h
  by_contra hn
  have cW : gamma p + r • w ∈ frontier U :=
    ⟨hcl, by simpa only [hU.interior_eq] using hn⟩
  have hzero := (w8 _ (H.map_target eNt)).mp
    (by simpa only [H.right_inv eNt] using cW)
  exact hrpos.ne' hzero
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal Manifold ContDiff Bundle Matrix
namespace PoincareMT
theorem uMC
    {a b d A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hbound : ∀ x y : ℝ, A * x ^ 2 + D * y ^ 2 ≤
      a * x ^ 2 + 2 * b * x * y + d * y ^ 2) :
    A * D ≤ a * d - b ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a - A, b; b, d - D]
  have hM : M.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose_apply]
    · intro z
      have h := hbound (z 0) (z 1)
      simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      nlinarith only [h]
  have hdet := hM.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  change 0 ≤ (a - A) * (d - D) - b * b at hdet
  have ha : A ≤ a := by simpa using hbound 1 0
  have hd : D ≤ d := by simpa using hbound 0 1
  nlinarith [mul_nonneg hA (sub_nonneg.mpr hd), mul_nonneg hD (sub_nonneg.mpr ha)]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oHn
    (G : RiemannianMetric 2 d6)
    (e : d6 → d6) (x : d6)
    {c speed : ℝ}
    (hbound : ∀ v : d6,
      c ^ 2 * (speed ^ 2 * (v 0) ^ 2 + (v 1) ^ 2) ≤
        G.inner (e x) (mfderiv (𝓡 2) (𝓡 2) e x v) (mfderiv (𝓡 2) (𝓡 2) e x v)) :
    c ^ 2 * speed ≤ G.zR e x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let L := mfderiv (𝓡 2) (𝓡 2) e x
  let a := G.inner (e x) (L (b 0)) (L (b 0))
  let d := G.inner (e x) (L (b 1)) (L (b 1))
  let k := G.inner (e x) (L (b 0)) (L (b 1))
  have hsymm : G.inner (e x) (L (b 1)) (L (b 0)) = k := G.symm _ _ _
  have afR (s t : ℝ) : c ^ 2 * speed ^ 2 * s ^ 2 + c ^ 2 * t ^ 2 ≤
      a * s ^ 2 + 2 * k * s * t + d * t ^ 2 := by
    have h := hbound (s • b 0 + t • b 1)
    have hz0 : (s • b 0 + t • b 1) 0 = s := by simp [b]
    have hz1 : (s • b 0 + t • b 1) 1 = t := by simp [b]
    rw [hz0, hz1] at h
    change c ^ 2 * (speed ^ 2 * s ^ 2 + t ^ 2) ≤
      G.inner (e x) (L (s • b 0 + t • b 1)) (L (s • b 0 + t • b 1)) at h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm] at h
    change c ^ 2 * (speed ^ 2 * s ^ 2 + t ^ 2) ≤
      s * (s * a + t * k) + t * (s * k + t * d) at h
    nlinarith only [h]
  have hdet := uMC
    (mul_nonneg (sq_nonneg c) (sq_nonneg speed)) (sq_nonneg c) afR
  unfold RiemannianMetric.zR
  apply Real.le_sqrt_of_sq_le
  rw [Matrix.det_fin_two]
  change (c ^ 2 * speed) ^ 2 ≤ a * d - k * G.inner (e x) (L (b 1)) (L (b 0))
  rw [hsymm]
  nlinarith only [hdet]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uPy
    (L : (ℝ × ℝ) ≃L[ℝ] d6)
    {f : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ} (hab : a < b)
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      f a b ua wa ub wb ra rb)
    (right : Bool) (ell : d6 →L[ℝ] ℝ)
    (j8 : ell (if right then L (ub, wb) else L (ua, wa)) = 0)
    (hpos : 0 < ell (L (1, deriv f (if right then b else a)))) :
    let p := L (if right then b else a, f (if right then b else a))
    ∃ W : Set d6, IsOpen W ∧ p ∈ W ∧
      ∀ z ∈ B.carrier ∩ W, (if right then ell else -ell) (z - p) ≤ 0 := by
  intro p
  let S := B.cuts.aIh L B.acq B.ajT
  let t : ℝ := if right then 1 else 0
  have ht : t ∈ Icc (0 : ℝ) 1 := by cases right <;> simp [t]
  have aM4 (q : d6) : B.coordinates q = S (m8 q) := by
    change L (m8 (m8.symm
      (B.cuts.coordinates B.acq B.ajT (m8 q)))) = _
    rw [m8.apply_symm_apply]
    rfl
  have hsource (q : d6) (hq : q ∈ B.rE) : m8 q ∈ S.source :=
    ⟨(B.a2C hq).1.1.2, mem_univ _⟩
  have mJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, (0 : ℝ)) ∈ S.source :=
    B.cuts.d6L L B.acq B.ajT
      hab B.adn ht
  have hbase : S (t, 0) = p := by
    rw [B.cuts.dAE]
    cases right <;> simp [t, p]
  have hS : ContDiffAt ℝ 1 S (t, 0) :=
    (((B.cuts.gvv L B.acq B.ajT) _ (mJ t ht)).contDiffAt
      (S.open_source.mem_nhds (mJ t ht))).of_le (by simp)
  have hd : 0 < ell (fderiv ℝ S (t, 0) (1, 0)) := by
    rw [B.cuts.lgY L B.acq B.ajT
      hab B.adn ht, map_smul, smul_eq_mul]
    apply mul_pos (sub_pos.mpr hab)
    cases right <;> simpa [t] using hpos
  have hzero : ∀ᶠ z in 𝓝 (0 : ℝ), ell (S (t, z) - S (t, 0)) = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-B.cuts.radius) B.cuts.radius from
      ⟨neg_lt_zero.mpr B.cuts.radius_pos, B.cuts.radius_pos⟩)] with z hz
    rw [hbase]
    cases right
    · change ell (S (0, z) - L (a, f a)) = 0
      change ell (L (ua, wa)) = 0 at j8
      rw [B.cuts.fLm L B.acq B.ajT hz,
        add_sub_cancel_left, map_smul, j8, smul_zero]
    · change ell (S (1, z) - L (b, f b)) = 0
      change ell (L (ub, wb)) = 0 at j8
      rw [B.cuts.gvu L B.acq B.ajT hz,
        add_sub_cancel_left, map_smul, j8, smul_zero]
  obtain ⟨W, hW, hpW, _, hsign⟩ := uNX
    S (mJ t ht) hS ell hd hzero
  refine ⟨W, hW, hbase ▸ hpW, ?_⟩
  intro z hz
  obtain ⟨q, hq, rfl⟩ := B.bOw ▸ hz.1
  have hi : (S.symm (B.coordinates q)).1 ∈ Icc (0 : ℝ) 1 := by
    rw [aM4, S.left_inv (hsource q hq)]
    exact (B.a7A ▸ hq).1
  cases right
  · have hle := (hsign _ hz.2).2.2.mpr hi.1
    simpa only [hbase, Bool.false_eq_true, ↓reduceIte, neg_apply,
      neg_nonpos] using hle
  · have hle : ell (B.coordinates q - S (t, 0)) ≤ 0 :=
      le_of_not_gt (fun h => (not_lt_of_ge hi.2) ((hsign _ hz.2).1.mp h))
    simpa only [hbase, ↓reduceIte] using hle
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
namespace PoincareMT
private theorem uPv {u w : d6}
    (hind : LinearIndependent ℝ (![u, w] : Fin 2 → d6)) :
    inner ℝ (ajJ u) w ≠ 0 := by
  let B := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  have horth : inner ℝ (ajJ u) u = 0 := by
    rw [real_inner_comm]
    exact cZ9 _
  intro hw
  have hzero : (innerSL ℝ (ajJ u)).toLinearMap = 0 := by
    apply B.ext
    intro i
    fin_cases i <;>
      simp [B, coe_basisOfLinearIndependentOfCardEqFinrank, horth, hw]
  have hself : inner ℝ (ajJ u) (ajJ u) = 0 :=
    congrArg (fun f : d6 →ₗ[ℝ] ℝ => f (ajJ u)) hzero
  have hu : u = 0 := ajJ.injective (by simpa only [map_zero] using
    (inner_self_eq_zero.mp              hself))
  exact (hind.ne_zero (0 : Fin 2)) (by simpa using hu)
theorem oDW
    {gamma : ℝ → d6} (hg : Qj ℝ ∞ gamma) {T r : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U)
    (hr : 0 < r) (hrT : r < T)
    (F : Qm (ℝ × ℝ) d6)
    (hsource : {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ F.source)
    (hF : Qc ℝ ∞ F F.source) (hFi : Qc ℝ ∞ F.symm F.target)
    (ahd : ∀ t : ℝ, F ((1 - t) * r, t * r) =
      (1 - t) • F (r, 0) + t • F (0, r))
    (hsub : F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ closure U)
    (terminal vertical : Bool)
    (mJ : ∀ s ∈ Icc (0 : ℝ) r,
      F (if vertical then (0, s) else (s, 0)) = gamma (if terminal then T - s else s)) :
    0 < inner ℝ (ajJ (deriv gamma (if terminal then T - r else r)))
      (if vertical then F (r, 0) - F (0, r) else F (0, r) - F (r, 0)) := by
  let b : ℝ → d6 := fun s => F (if vertical then (0, s) else (s, 0))
  let beta : ℝ → d6 := fun s => gamma (if terminal then T - s else s)
  let p := if terminal then T - r else r
  let d := if vertical then F (r, 0) - F (0, r) else F (0, r) - F (r, 0)
  have hp : p ∈ Ioo (0 : ℝ) T := by
    cases terminal
    · exact ⟨hr, hrT⟩
    · exact ⟨sub_pos.mpr hrT, sub_lt_self T hr⟩
  have hrI : r ∈ Icc (0 : ℝ) r := ⟨hr.le, le_rfl⟩
  have hbs : (if vertical then ((0 : ℝ), r) else (r, 0)) ∈ F.source := by
    apply hsource
    cases vertical <;> simp [hr.le]
  have hb : Qu ℝ b r := by
    have hdF := (hF.contDiffAt (F.open_source.mem_nhds hbs)).differentiableAt (by simp)
    cases vertical
    · exact hdF.comp r (differentiableAt_id.prodMk (differentiableAt_const (0 : ℝ)))
    · exact hdF.comp r ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
  have aam : Qj ℝ ∞ beta := by
    cases terminal
    · exact hg
    · exact hg.comp (contDiff_const.sub contDiff_id)
  have hderiv : deriv b r = deriv beta r := by
    rw [← hb.derivWithin (uniqueDiffOn_Icc hr r hrI),
      ← ((aam.differentiable (by simp)) r).derivWithin (uniqueDiffOn_Icc hr r hrI)]
    exact derivWithin_congr mJ (mJ r hrI)
  have hind : LinearIndependent ℝ (![deriv b r, d] : Fin 2 → d6) := by
    obtain ⟨hl, hr', _⟩ := jxv F hF hFi hr hsource (fun t _ => ahd t)
    cases vertical
    · exact hl
    · exact hr'
  have hnonzero : inner ℝ (ajJ (deriv gamma p)) d ≠ 0 := by
    have h := uPv hind
    rw [hderiv] at h
    cases terminal
    · exact h
    · simpa only [beta, p, Bool.true_eq, ite_true, deriv_comp_const_sub,
        map_neg, inner_neg_left, neg_ne_zero] using h
  have hbase : (if vertical then F (0, r) else F (r, 0)) = gamma p := by
    cases vertical <;> exact mJ r hrI
  have erK : ∀ᶠ t in 𝓝[>] (0 : ℝ), gamma p + t • d ∈ closure U := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    cases vertical
    · apply hsub
      refine ⟨((1 - t) * r, t * r),
        ⟨mul_nonneg (sub_nonneg.mpr ht.2.le) hr.le,
          mul_nonneg ht.1.le hr.le, by dsimp; nlinarith⟩, ?_⟩
      rw [ahd, ← hbase]
      dsimp [d]
      module
    · apply hsub
      refine ⟨((1 - (1 - t)) * r, (1 - t) * r),
        ⟨by nlinarith [mul_nonneg ht.1.le hr.le],
          mul_nonneg (sub_nonneg.mpr ht.2.le) hr.le, by dsimp; nlinarith⟩, ?_⟩
      rw [ahd, ← hbase]
      dsimp [d]
      module
  exact uGS hg j6 hinj hp (l7 p hp)
    hU hV hdisj hfU hfV (acX p hp) hnonzero erK
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT
open RiemannianMetric
theorem uEB
    (G : RiemannianMetric 2 d6) {c : ℝ} (hc : 0 < c)
    (jG : ∀ p v : d6, c * ‖v‖ ≤ G.cV p v)
    (x y : d6) :
    EDist.edist x y ≤ ENNReal.ofReal c⁻¹ * G.edist x y := by
  have hbound (p v : d6) :
      (aFI 2).cV p v ≤ c⁻¹ * G.cV p v := by
    rw [RiemannianMetric.dMG]
    have h := mul_le_mul_of_nonneg_left (jG p v) (inv_pos.mpr hc).le
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  let r := (G.edist x y).toReal + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  rw [← RiemannianMetric.epf]
  apply RiemannianMetric.fDc G
    (aFI 2) x r c⁻¹ hr (inv_pos.mpr hc) (fun p _ v => hbound p v)
  · change G.edist x x < ENNReal.ofReal r
    have hself : G.edist x x = 0 := by
      let : Bundle.RiemannianBundle (Qd (𝓡 2) : d6 → Type _) :=
        ⟨G.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_self
    rw [hself]
    exact ENNReal.ofReal_pos.mpr hr
  · change G.edist x y < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal (G.edist_ne_top x y)]
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mpr
    dsimp only [r]
    linarith
theorem oEk
    (G : RiemannianMetric 2 d6) {c : ℝ} (hc : 0 < c)
    (jG : ∀ p v : d6, c * ‖v‖ ≤ G.cV p v)
    (x : d6) {R : ℝ} (hR : 0 < R) :
    Qf (closure (G.ball x R)) := by
  have hsub : G.ball x R ⊆ Metric.closedBall x (c⁻¹ * R) := by
    intro y hy
    have hmul : ENNReal.ofReal c⁻¹ * G.edist x y ≤
        ENNReal.ofReal c⁻¹ * ENNReal.ofReal R := by
      gcongr
      exact hy.le
    have hd := (uEB G hc jG x y).trans
      hmul
    rw [edist_dist, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le] at hd
    rw [Metric.mem_closedBall, dist_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_pos (inv_pos.mpr hc) hR).le).mp hd
  exact (isCompact_closedBall x (c⁻¹ * R)).of_isClosed_subset isClosed_closure
    (closure_minimal hsub Metric.isClosed_closedBall)
theorem uEC (N : ajz) :
    ∃ G : RiemannianMetric 2 d6,
      (∀ p ∈ ap4,
        G.jd =ᶠ[𝓝 p] N.metric.jd) ∧
      ∀ p v : d6, ∃ epsilon : ℝ, 0 < epsilon ∧
        ∃ gamma : ℝ → d6,
          G.og gamma (Ioo (-epsilon) (1 + epsilon)) ∧
          gamma 0 = p ∧ Qn gamma v 0 := by
  obtain ⟨G, c, hc, heq, jG, _⟩ := oEl N
  refine ⟨G, heq, ?_⟩
  intro p v
  let speed := Real.sqrt (G.c7 (extChartAt (𝓡 2) p).symm
    (extChartAt (𝓡 2) p p) v v)
  have hR : 0 < speed + 1 := by dsimp only [speed]; positivity
  obtain ⟨epsilon, hepsilon, gamma, ow, hzero, hderiv, _⟩ :=
    G.hg6 p hR
      (oEk G hc jG p hR)
      v (show speed < speed + 1 by linarith)
  refine ⟨epsilon, hepsilon, gamma, ow, hzero, ?_⟩
  simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using hderiv
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT
theorem uDX
    {q : ℝ → d6} {R b d : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hbR : b ≤ R) (hdR : d ≤ R)
    (uI9 : ∀ t ∈ Ioo (0 : ℝ) b, 1 < ‖q t‖ ∧ ‖q t‖ < 2)
    (uJa : ∀ t ∈ Ioo (0 : ℝ) d, 1 < ‖q t‖ ∧ ‖q t‖ < 2)
    (uJb : b = R ∨ ‖q b‖ = 1 ∨ ‖q b‖ = 2)
    (iae : d = R ∨ ‖q d‖ = 1 ∨ ‖q d‖ = 2) : b = d := by
  rcases lt_trichotomy b d with hlt | heq | hlt
  · have h := uJa b ⟨hb, hlt⟩
    rcases uJb with hR | h1 | h2
    · linarith
    · linarith [h.1]
    · linarith [h.2]
  · exact heq
  · have h := uI9 d ⟨hd, hlt⟩
    rcases iae with hR | h1 | h2
    · linarith
    · linarith [h.1]
    · linarith [h.2]
theorem uJc
    {u : ℝ × ℝ → d6} (hu : Qk u) (a b : ℝ) :
    IsClosed {s : ℝ | ∃ t ∈ Icc a b, ‖u (s, t)‖ ≤ 1 ∨ 2 ≤ ‖u (s, t)‖} := by
  let T := Icc a b
  let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
  have hmap : Qk (fun p : ℝ × T => u (p.1, p.2.val)) :=
    hu.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hC : IsClosed {p : ℝ × T | ‖u (p.1, p.2.val)‖ ≤ 1 ∨ 2 ≤ ‖u (p.1, p.2.val)‖} :=
    (isClosed_le hmap.norm continuous_const).union (isClosed_le continuous_const hmap.norm)
  have aAx := isClosedMap_fst_of_compactSpace _ hC
  convert aAx using 1
  ext s
  constructor
  · rintro ⟨t, ht, hbad⟩
    exact ⟨(s, ⟨t, ht⟩), hbad, rfl⟩
  · rintro ⟨⟨s, t⟩, hbad, rfl⟩
    exact ⟨t.val, t.property, hbad⟩
theorem uJd
    {u : ℝ × ℝ → d6} (hu : Qk u)
    {height : ℝ → ℝ} {R : ℝ}
    (ju : ∀ s : ℝ, 0 < height s ∧ height s ≤ R ∧
      (∀ t ∈ Ioo (0 : ℝ) (height s), 1 < ‖u (s, t)‖ ∧ ‖u (s, t)‖ < 2) ∧
      (height s = R ∨ ‖u (s, height s)‖ = 1 ∨ ‖u (s, height s)‖ = 2)) :
    Measurable height := by
  apply measurable_of_Iic
  intro r
  by_cases hRr : R ≤ r
  · have heq : height ⁻¹' Iic r = univ := by
      ext s
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (ju s).2.1.trans hRr
    rw [heq]
    exact MeasurableSet.univ
  · have hrR : r < R := lt_of_not_ge hRr
    have heq : height ⁻¹' Iic r = ⋃ n : ℕ,
        {s : ℝ | ∃ t ∈ Icc (1 / (n + 1 : ℝ)) r, ‖u (s, t)‖ ≤ 1 ∨ 2 ≤ ‖u (s, t)‖} := by
      ext s
      constructor
      · intro hs
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ju s).1
        refine mem_iUnion.mpr ⟨n, height s, ⟨hn.le, hs⟩, ?_⟩
        rcases (ju s).2.2.2 with heq | h1 | h2
        · exact False.elim ((not_lt_of_ge hs) (heq ▸ hrR))
        · exact Or.inl h1.le
        · exact Or.inr h2.ge
      · intro hs
        obtain ⟨n, t, ht, hbad⟩ := mem_iUnion.mp hs
        by_contra hn
        have hrt : r < height s := lt_of_not_ge hn
        have hpos : 0 < t := lt_of_lt_of_le (by positivity : 0 < 1 / (n + 1 : ℝ)) ht.1
        have lU := (ju s).2.2.1 t ⟨hpos, ht.2.trans_lt hrt⟩
        rcases hbad with hbad | hbad
        · exact not_lt_of_ge hbad lU.1
        · exact not_lt_of_ge hbad lU.2
    rw [heq]
    exact MeasurableSet.iUnion (fun n => (uJc hu
      (1 / (n + 1 : ℝ)) r).measurableSet)
theorem uJe
    {u : ℝ × ℝ → d6} (hu : Qk u) {R : ℝ} (hR : 0 < R)
    (c99 : ∀ s : ℝ, ∃ eta : ℝ, 0 < eta ∧
      ∀ t ∈ Ioo (0 : ℝ) eta, 1 < ‖u (s, t)‖ ∧ ‖u (s, t)‖ < 2) :
    ∃ height : ℝ → ℝ, Measurable height ∧ ∀ s : ℝ,
      0 < height s ∧ height s ≤ R ∧
      (∀ t ∈ Ioo (0 : ℝ) (height s), 1 < ‖u (s, t)‖ ∧ ‖u (s, t)‖ < 2) ∧
      u (s, height s) ∈ ap4 ∧
      (height s = R ∨ ‖u (s, height s)‖ = 1 ∨ ‖u (s, height s)‖ = 2) := by
  have hexists (s : ℝ) : ∃ b : ℝ, 0 < b ∧ b ≤ R ∧
      (∀ t ∈ Ioo (0 : ℝ) b, 1 < ‖u (s, t)‖ ∧ ‖u (s, t)‖ < 2) ∧
      u (s, b) ∈ ap4 ∧
      (b = R ∨ ‖u (s, b)‖ = 1 ∨ ‖u (s, b)‖ = 2) := by
    obtain ⟨eta, jh, lU⟩ := c99 s
    exact uJf
      (hu.comp (continuous_const.prodMk continuous_id)) hR jh lU
  choose height ju using hexists
  refine ⟨height, uJd hu (R := R) ?_, ju⟩
  intro s
  exact ⟨(ju s).1, (ju s).2.1, (ju s).2.2.1, (ju s).2.2.2.2⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
namespace PoincareMT
theorem feX
    {U : Set d6} (hU : IsOpen U)
    (hsub : closure U ⊆ ap4) :
    ∀ x ∈ U, 1 < ‖x‖ ∧ ‖x‖ < 2 := by
  have aYz : ap4 =
      (Metric.ball (0 : d6) 1)ᶜ ∩
        Metric.closedBall (0 : d6) 2 := by
    ext x
    simp only [ap4, mem_ofPred_eq, mem_inter_iff, mem_compl_iff,
      Metric.mem_ball, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      exact ⟨not_lt_of_ge hx.1, hx.2⟩
    · intro hx
      exact ⟨le_of_not_gt hx.1, hx.2⟩
  have uPX : U ⊆ interior ap4 :=
    interior_maximal (fun _ hx => hsub (subset_closure hx)) hU
  intro x hx
  have jyv := uPX hx
  rw [aYz, interior_inter, interior_compl,
    closure_ball (0 : d6) (by norm_num : (1 : ℝ) ≠ 0),
    interior_closedBall (0 : d6) (by norm_num : (2 : ℝ) ≠ 0)] at jyv
  simpa only [mem_inter_iff, mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right, not_le] using jyv
theorem uPY
    {U : Set d6} (hU : IsOpen U)
    (hsub : closure U ⊆ ap4)
    {q : ℝ → d6} {R b d : ℝ} (hbR : b ≤ R) (hd : 0 < d)
    (aeP : ∀ t ∈ Ioo (0 : ℝ) b, q t ∈ U)
    (kS : d = R ∨ ‖q d‖ = 1 ∨ ‖q d‖ = 2) : b ≤ d := by
  by_contra hbd
  have hdb : d < b := lt_of_not_ge hbd
  have c0t :=
    feX hU hsub (q d) (aeP d ⟨hd, hdb⟩)
  rcases kS with hcap | hinner | o9
  · exact (not_lt_of_ge hbR) (hcap ▸ hdb)
  · linarith [c0t.1]
  · linarith [c0t.2]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem oHU
    {alpha beta : ℝ → d6}
    (ha : Qj ℝ ∞ alpha) (hb : Qj ℝ ∞ beta)
    {a A B b c : ℝ} (haA : a < A) (hBb : B < b) (hc : 0 < c)
    (hai : InjOn alpha (Icc a A)) (hbi : InjOn beta (Icc B b))
    (j6 : alpha A = beta B) (hreg : deriv alpha A ≠ 0)
    (aks : deriv beta B = c • deriv alpha A)
    {K : Set d6} (hK : Qf K) (hpK : alpha A ∉ K) :
    ∃ (L : d6 ≃L[ℝ] (ℝ × ℝ)) (h : ℝ → ℝ)
      (X : Set ℝ) (W : Set d6),
      (∀ z, L z = (inner ℝ (deriv alpha A) z,
        inner ℝ (ajJ (deriv alpha A)) z)) ∧
      IsOpen X ∧ Ql h X ∧ Qn h 0 (L (alpha A)).1 ∧
      IsOpen W ∧ alpha A ∈ W ∧
      ∀ z ∈ W, (L z).1 ∈ X ∧
        (z ∈ (alpha '' Icc a A ∪ beta '' Icc B b) ∪ K ↔ (L z).2 = h (L z).1) := by
  obtain ⟨epsilon, hepsilon, gwb, L, X, h, hL, hX, hh, hpX, hd, r7⟩ :=
    uNY ha hb
      (lt_min (sub_pos.mpr haA) (sub_pos.mpr hBb)) hc j6 hreg aks
  have hea : epsilon < A - a := gwb.trans_le (min_le_left _ _)
  have heb : epsilon < b - B := gwb.trans_le (min_le_right _ _)
  let C := alpha '' Icc a (A - epsilon)
  let D := beta '' Icc (B + epsilon) b
  have hC : Qf C := isCompact_Icc.image ha.continuous
  have hD : Qf D := isCompact_Icc.image hb.continuous
  have hpC : alpha A ∉ C := by
    rintro ⟨t, ht, hpoint⟩
    have htA := hai ⟨ht.1, by linarith [ht.2]⟩ (right_mem_Icc.mpr haA.le) hpoint
    linarith [ht.2]
  have hpD : alpha A ∉ D := by
    rintro ⟨t, ht, hpoint⟩
    have htB := hbi ⟨by linarith [ht.1], ht.2⟩ (left_mem_Icc.mpr hBb.le)
      (hpoint.trans j6)
    linarith [ht.1]
  let W := (fun z : d6 => (L z).1) ⁻¹' X ∩ (C ∪ D ∪ K)ᶜ
  have hW : IsOpen W := (hX.preimage L.continuous.fst).inter
    ((hC.union hD).union hK).isClosed.isOpen_compl
  have hpW : alpha A ∈ W := ⟨hpX, by
    rintro ((h | h) | h)
    · exact hpC h
    · exact hpD h
    · exact hpK h⟩
  refine ⟨L, h, X, W, hL, hX, hh, hd, hW, hpW, ?_⟩
  intro z hz
  refine ⟨hz.1, ?_⟩
  constructor
  · intro htrace
    apply (r7 z hz.1).mp
    rcases htrace with (⟨t, ht, htz⟩ | ⟨t, ht, htz⟩) | hzK
    · have bya : A - epsilon ≤ t := by
        by_contra hn
        exact hz.2 (Or.inl (Or.inl ⟨t, ⟨ht.1, (lt_of_not_ge hn).le⟩, htz⟩))
      exact Or.inl ⟨t, ⟨bya, ht.2⟩, htz⟩
    · have bPg : t ≤ B + epsilon := by
        by_contra hn
        exact hz.2 (Or.inl (Or.inr ⟨t, ⟨(lt_of_not_ge hn).le, ht.2⟩, htz⟩))
      exact Or.inr ⟨t, ⟨ht.1, bPg⟩, htz⟩
    · exact False.elim (hz.2 (Or.inr hzK))
  · intro htrace
    rcases (r7 z hz.1).mpr htrace with ⟨t, ht, htz⟩ | ⟨t, ht, htz⟩
    · exact Or.inl (Or.inl ⟨t, ⟨by linarith [ht.1], ht.2⟩, htz⟩)
    · exact Or.inl (Or.inr ⟨t, ⟨ht.1, by linarith [ht.2]⟩, htz⟩)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PoincareMT.M64.aES
variable {n : ℕ}
local notation "Target" => EuclideanSpace ℝ (Fin (n + 1))
theorem uzv {R : ℝ} {H : ℂ → Target}
    (hH : Qc ℝ 1 H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    {c : ℝ → Target} {I : Set ℝ} (hI : IsOpen I)
    (hc : Qc ℝ ∞ c I) {sigma : ℝ → ℝ} (oO : Qj ℝ 1 sigma)
    (htrace : ∀ s : ℝ, |s| ≤ R → H (s : ℂ) = c (sigma s))
    {s : ℝ} (hs : |s| < R) (hsI : sigma s ∈ I) :
    fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) (s : ℂ) 1 =
      deriv sigma s • deriv c (sigma s) := by
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  have hreal (t : ℝ) (ht : |t| ≤ R) : (t : ℂ) ∈ K := by
    exact ⟨by simpa only [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      using ht, by simp⟩
  have iJ : ∀ᶠ t : ℝ in 𝓝 s, (t : ℂ) ∈ K := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with t ht
    exact hreal t (abs_lt.mpr ht).le
  have hHd := (hH (s : ℂ) (hreal s hs.le)).differentiableWithinAt (by norm_num)
  have hd := hHd.hasFDerivWithinAt.comp_hasDerivAt s Complex.ofRealCLM.hasDerivAt iJ
  have hcd := (hc.contDiffAt (hI.mem_nhds hsI)).differentiableAt (by simp)
  have hdc := hcd.hasDerivAt.scomp s (oO.differentiable (by norm_num) s).hasDerivAt
  have heq : (fun t : ℝ => H (t : ℂ)) =ᶠ[𝓝 s] (fun t => c (sigma t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with t ht
    exact htrace t (abs_lt.mpr ht).le
  have hd' : Qn (fun t : ℝ => H (t : ℂ))
      (fderivWithin ℝ H K (s : ℂ) 1) s := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one] using hd
  exact hd'.unique (hdc.congr_of_eventuallyEq heq)
theorem uzw
    (B : Target →L[ℝ] Target →L[ℝ] ℝ) (L : Target →L[ℝ] Target)
    (tau v : Target) {a : ℝ} (ha : a ≠ 0) (hpos : 0 < B tau tau)
    (azZ : L (EuclideanSpace.single 0 1) = tau)
    (hnormal : ∀ w : Target, w 0 = 0 → B tau (L w) = 0)
    (abP : B (a • tau) (L v) = 0) : v 0 = 0 := by
  let w := v - v 0 • EuclideanSpace.single 0 1
  have hw : w 0 = 0 := by simp [w]
  have hv : v = v 0 • EuclideanSpace.single 0 1 + w := by
    dsimp only [w]
    abel
  have hsplit : B tau (L v) = v 0 * B tau tau := by
    calc
      B tau (L v) = B tau (L (v 0 • EuclideanSpace.single 0 1 + w)) :=
        congrArg (fun z => B tau (L z)) hv
      _ = v 0 * B tau tau := by
        simp only [map_add, map_smul, azZ, hnormal w hw, smul_eq_mul, add_zero]
  have hzero : a * (v 0 * B tau tau) = 0 := by
    simpa only [map_smul, smul_apply, smul_eq_mul, hsplit] using abP
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ha)).resolve_right hpos.ne'
theorem uy4 {R : ℝ} (hR : 0 < R)
    {H : ℂ → Target}
    (hH : Qc ℝ 1 H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}))
    (hHs : Qc ℝ ∞ H (ball (0 : ℂ) R ∩ {z | 0 < z.im}))
    {c : ℝ → Target} {I : Set ℝ} (hI : IsOpen I)
    (hc : Qc ℝ ∞ c I) {sigma : ℝ → ℝ} (oO : Qj ℝ 1 sigma)
    (bb1 : sigma 0 ∈ I)
    {U : Set Target} (hU : IsOpen U)
    (G : Target → Target →L[ℝ] Target →L[ℝ] ℝ)
    (hG : Qc ℝ ∞ G U) (hcU : MapsTo c I U)
    (hpos : ∀ t ∈ I, 0 < G (c t) (deriv c t) (deriv c t))
    (htrace : ∀ s : ℝ, |s| ≤ R → H (s : ℂ) = c (sigma s))
    (ajq : ∀ s : ℝ, |s| ≤ R → Function.Injective
      (fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) (s : ℂ)))
    (abP : ∀ s : ℝ, |s| ≤ R →
      G (H (s : ℂ))
        (fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) (s : ℂ) 1)
        (fderivWithin ℝ H (closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}) (s : ℂ) Complex.I) = 0) :
    ∃ (dQ : Qm Target Target) (d : ℝ),
      0 < d ∧ d < R ∧ dQ.target ⊆ U ∧
      Qc ℝ ∞ dQ dQ.source ∧ Qc ℝ ∞ dQ.symm dQ.target ∧
      MapsTo H (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) dQ.target ∧
      Qc ℝ 1 (dQ.symm ∘ H) (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) ∧
      Qc ℝ ∞ (dQ.symm ∘ H) (ball (0 : ℂ) d ∩ {z | 0 < z.im}) ∧
      ∀ s : ℝ, |s| ≤ d →
        (∀ j : Fin (n + 1), j ≠ 0 → (dQ.symm (H (s : ℂ))) j = 0) ∧
        (fderivWithin ℝ (dQ.symm ∘ H)
          (closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}) (s : ℂ) Complex.I) 0 = 0 := by
  let J : Set ℝ := (fun t => sigma 0 + t) ⁻¹' I
  let c0 : ℝ → Target := fun t => c (sigma 0 + t)
  have hJ : IsOpen J := hI.preimage (continuous_const.add continuous_id)
  have h0J : 0 ∈ J := by simpa only [J, mem_preimage, add_zero] using bb1
  have hc0 : Qc ℝ ∞ c0 J :=
    hc.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ ht => ht)
  have oCy (t : ℝ) (ht : t ∈ J) : deriv c0 t = deriv c (sigma 0 + t) := by
    have hcd := (hc.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
    have hd := hcd.hasDerivAt.scomp t ((hasDerivAt_id t).const_add (sigma 0))
    simpa only [c0, Function.comp_def, one_smul] using hd.deriv
  have gpL (t : ℝ) (ht : t ∈ J) : 0 < G (c0 t) (deriv c0 t) (deriv c0 t) := by
    rw [oCy t ht]
    exact hpos _ ht
  obtain ⟨dQ, bi2, uzx, uzy, aaV, dmJ, _haxis,
      azZ, hnormal, k4O⟩ :=
    utn hJ h0J hc0 hU G hG
      (fun _ ht => hcU ht) gpL
  let K := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
  have cla : (0 : ℂ) ∈ K := ⟨mem_closedBall_self hR.le, by simp⟩
  have hH0 : H 0 = c0 0 := by
    simpa only [Complex.ofReal_zero, c0, add_zero] using htrace 0 (by simpa using hR.le)
  have uzz : H 0 ∈ dQ.target := by
    rw [hH0, ← uzy]
    exact dQ.map_source bi2
  obtain ⟨rho, jD, uzA⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hH.continuousOn 0 cla).preimage_mem_nhdsWithin
      (dQ.open_target.mem_nhds uzz))
  have af9 (t : ℝ) : (EuclideanSpace.single 0 t : Target) =
      t • EuclideanSpace.single 0 1 := by
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  have uzB : Qk (fun s => (EuclideanSpace.single 0 (sigma s - sigma 0) : Target)) :=
    ((oO.continuous.sub continuous_const).smul continuous_const).congr
      (fun s => (af9 (sigma s - sigma 0)).symm)
  have lbh : (EuclideanSpace.single 0 (sigma 0 - sigma 0) : Target) = 0 := by
    rw [af9, sub_self, zero_smul]
  have h6P : ∀ᶠ s : ℝ in 𝓝 0,
      (EuclideanSpace.single 0 (sigma s - sigma 0) : Target) ∈ dQ.source :=
    uzB.continuousAt.preimage_mem_nhds
      (by simpa only [lbh] using dQ.open_source.mem_nhds bi2)
  have uzC : ∀ᶠ s : ℝ in 𝓝 0, sigma s ∈ I :=
    oO.continuous.continuousAt.preimage_mem_nhds (hI.mem_nhds bb1)
  obtain ⟨eta, jh, uzD⟩ := Metric.mem_nhds_iff.mp (h6P.and uzC)
  let d := min R (min rho eta) / 2
  have hd : 0 < d := half_pos (lt_min hR (lt_min jD jh))
  have hdR : d < R := by
    have h := min_le_left R (min rho eta)
    dsimp only [d] at *
    linarith
  have feM : d < rho := by
    have h := (min_le_right R (min rho eta)).trans (min_le_left rho eta)
    dsimp only [d] at *
    linarith
  have bHO : d < eta := by
    have h := (min_le_right R (min rho eta)).trans (min_le_right rho eta)
    dsimp only [d] at *
    linarith
  let Kd := closedBall (0 : ℂ) d ∩ {z | 0 ≤ z.im}
  let Wd := ball (0 : ℂ) d ∩ {z | 0 < z.im}
  have hsub : Kd ⊆ K := fun z hz =>
    ⟨closedBall_subset_closedBall hdR.le hz.1, hz.2⟩
  have hWsub : Wd ⊆ ball (0 : ℂ) R ∩ {z | 0 < z.im} := fun z hz =>
    ⟨ball_subset_ball hdR.le hz.1, hz.2⟩
  have hWK : Wd ⊆ Kd := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  have hmap : MapsTo H Kd dQ.target := by
    intro z hz
    apply uzA
    refine ⟨?_, hsub hz⟩
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans_lt feM)
  have agN (s : ℝ) (hs : |s| ≤ d) :
      (EuclideanSpace.single 0 (sigma s - sigma 0) : Target) ∈ dQ.source ∧ sigma s ∈ I := by
    apply uzD
    simpa only [mem_ball_zero_iff, Real.norm_eq_abs] using hs.trans_lt bHO
  let u := dQ.symm ∘ H
  have hu : Qc ℝ 1 u Kd :=
    (dmJ.of_le (by simp)).comp (hH.mono hsub) hmap
  have hus : Qc ℝ ∞ u Wd :=
    dmJ.comp (hHs.mono hWsub) (fun z hz => hmap (hWK hz))
  have gva (s : ℝ) (hs : |s| ≤ d) :
      u (s : ℂ) = EuclideanSpace.single 0 (sigma s - sigma 0) := by
    change dQ.symm (H (s : ℂ)) = _
    rw [htrace s (hs.trans hdR.le)]
    have heq : c0 (sigma s - sigma 0) = c (sigma s) := by
      dsimp only [c0]
      congr 1
      ring
    rw [← heq]
    exact k4O _ (agN s hs).1
  refine ⟨dQ, d, hd, hdR, uzx, aaV, dmJ, hmap, hu, hus, ?_⟩
  intro s hs
  have hsK : (s : ℂ) ∈ Kd := by
    exact ⟨by simpa only [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      using hs, by simp⟩
  have hsR : |s| < R := hs.trans_lt hdR
  have fO := uzv hH hI hc oO htrace hsR (agN s hs).2
  have uzE : deriv sigma s ≠ 0 := by
    intro hz
    have hcol : fderivWithin ℝ H K (s : ℂ) 1 = 0 := by
      rw [fO, hz, zero_smul]
    have hone := ajq s hsR.le (hcol.trans (map_zero _).symm)
    exact one_ne_zero hone
  constructor
  · intro j hj
    change u (s : ℂ) j = 0
    rw [gva s hs]
    simp [hj]
  · have huniq := (atB.bsY hd).2.2.1
    have hdu := (hu (s : ℂ) hsK).differentiableWithinAt (by norm_num)
    have gu7 := aaV.contDiffAt (dQ.open_source.mem_nhds (dQ.map_target (hmap hsK)))
    have uzF := (gu7.differentiableAt (by simp)).hasFDerivAt
    have hchain := uzF.comp_hasFDerivWithinAt (s : ℂ) hdu.hasFDerivWithinAt
    have heq : EqOn H (dQ ∘ u) Kd := fun z hz => (dQ.right_inv (hmap hz)).symm
    have oCz := (hchain.congr' heq hsK).fderivWithin (huniq _ hsK)
    have arT := fderivWithin_subset hsub (huniq _ hsK)
      ((hH (s : ℂ) (hsub hsK)).differentiableWithinAt (by norm_num))
    rw [arT] at oCz
    have lbi := congrArg (fun D : ℂ →L[ℝ] Target => D Complex.I) oCz
    change fderivWithin ℝ H K (s : ℂ) Complex.I =
      fderiv ℝ dQ (u (s : ℂ)) (fderivWithin ℝ u Kd (s : ℂ) Complex.I) at lbi
    rw [gva s hs] at lbi
    have htJ : sigma s - sigma 0 ∈ J := by
      change sigma 0 + (sigma s - sigma 0) ∈ I
      convert (agN s hs).2 using 1
      ring
    have aak : c0 (sigma s - sigma 0) = c (sigma s) := by
      dsimp only [c0]
      congr 1
      ring
    have hO8 : deriv c0 (sigma s - sigma 0) = deriv c (sigma s) := by
      rw [oCy _ htJ]
      congr 1
      ring
    apply uzw (G (c0 (sigma s - sigma 0)))
      (fderiv ℝ dQ (EuclideanSpace.single 0 (sigma s - sigma 0)))
      (deriv c0 (sigma s - sigma 0))
      (fderivWithin ℝ u Kd (s : ℂ) Complex.I) uzE (gpL _ htJ)
      (azZ _ htJ) (hnormal _ htJ)
    have mD := abP s hsR.le
    rw [htrace s hsR.le, fO, lbi] at mD
    simpa only [aak, hO8] using mD
end PoincareMT.M64.aES
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
namespace PoincareMT.M64.aES
open Poincare.Analysis.Sobolev
open Weak Euclidean aPG aOi
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
def fKN : apg 2 univ where
  a := fun _ => 1
  c := fun _ => 0
  symm := by intro _ i j; simp only [Matrix.one_apply, eq_comm]
  bxB := fun _ _ => contDiff_const
  d3A := contDiff_const
  lam := 1
  jht := 1
  cOD := by norm_num
  kLh := le_rfl
  coercive := by
    intro x hx v
    have hm : bEH (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v := by
      apply PiLp.ext
      intro i
      simp [bEH]
    rw [hm, real_inner_self_eq_norm_sq, one_mul]
theorem uyJ
    (k : ℕ) {O : Set Plane} (hO : IsOpen O)
    {u f : Plane → ℝ} (hu : ac4 2 2 u O) (hf : ac4 k 2 f O)
    (hn : ac4 (k + 1) 2 (afg 2 0 u O) O)
    (heq : ∀ phi : Plane → ℝ, Qj ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ O →
      (∫ z in O, ∑ i, afg 2 i u O z *
        fderiv ℝ phi z (EuclideanSpace.single i 1)) = ∫ z in O, f z * phi z) :
    ac4 (k + 2) 2 u O := by
  let p (i : Fin 2) : Plane → ℝ := afg 2 i u O
  let q (i : Fin 2) : Plane → ℝ := afg 2 i (p 0) O
  have hp (i : Fin 2) : awB 2 (p i) O := (hu.bO8 i).aDZ
  have hpu (i : Fin 2) : aaK i (p i) u O :=
    aMo hu.aDZ i
  have hq (i : Fin 2) : ac4 k 2 (q i) O := hn.bO8 i
  have hqw (i : Fin 2) : aaK i (q i) (p 0) O :=
    aMo (hp 0) i
  have uyK : aaK 0 (q 1) (p 1) O :=
    ern 0 1 (hpu 0) (hpu 1) (hqw 1)
  have heq0 : afg 2 0 (p 1) O =ᵐ[volume.restrict O] q 1 :=
    aaK.ae_eq hO
      (aMo (hp 1) 0) uyK
      ((aXW (hp 1) 0).locallyIntegrable (by norm_num))
      ((hq 1).memLp.locallyIntegrable (by norm_num))
  let r : Plane → ℝ := fun z => -f z - q 0 z
  have hr : ac4 k 2 r O :=
    ac4.sub (by norm_num) hO (ac4.neg (by norm_num) hO hf) (hq 0)
  have hrw : aaK 1 r (p 1) O := by
    intro phi jw hc hs
    have cYv : MemLp phi 2 (volume.restrict O) :=
      (jw.continuous.memLp_of_hasCompactSupport hc).restrict O
    have fKO (i : Fin 2) : MemLp
        (fun z => fderiv ℝ phi z (EuclideanSpace.single i 1)) 2 (volume.restrict O) :=
      (((jw.continuous_fderiv (by simp)).clm_apply continuous_const
        ).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)).restrict O
    have hpI (i : Fin 2) : Integrable
        (fun z => p i z * fderiv ℝ phi z (EuclideanSpace.single i 1))
        (volume.restrict O) := (hp i).1.integrable_mul (fKO i)
    have hfI : Integrable (fun z => f z * phi z) (volume.restrict O) :=
      hf.memLp.integrable_mul cYv
    have hqI : Integrable (fun z => q 0 z * phi z) (volume.restrict O) :=
      (hq 0).memLp.integrable_mul cYv
    have hmain := heq phi jw hc hs
    simp only [Fin.sum_univ_two] at hmain
    change (∫ z in O, p 0 z * fderiv ℝ phi z (EuclideanSpace.single 0 1) +
      p 1 z * fderiv ℝ phi z (EuclideanSpace.single 1 1)) = _ at hmain
    rw [integral_add (hpI 0) (hpI 1)] at hmain
    have hnormal := hqw 0 phi jw hc hs
    have hsource : (∫ z in O, r z * phi z) =
        -(∫ z in O, f z * phi z) - ∫ z in O, q 0 z * phi z := by
      simp only [r, sub_mul, neg_mul]
      simpa only [Pi.neg_apply, integral_neg] using integral_sub hfI.neg hqI
    rw [hsource]
    linarith
  have heq1 : afg 2 1 (p 1) O =ᵐ[volume.restrict O] r :=
    aaK.ae_eq hO
      (aMo (hp 1) 1) hrw
      ((aXW (hp 1) 1).locallyIntegrable (by norm_num))
      (hr.memLp.locallyIntegrable (by norm_num))
  have hp1 : ac4 (k + 1) 2 (p 1) O := by
    refine ⟨hp 1, fun i => ?_⟩
    fin_cases i
    · exact (bu0 (by norm_num) hO heq0).mpr (hq 1)
    · exact (bu0 (by norm_num) hO heq1).mpr hr
  refine ⟨hu.aDZ, fun i => ?_⟩
  fin_cases i
  · exact hn
  · exact hp1
end PoincareMT.M64.aES
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace Matrix
def cfJ (K H : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (K⁻¹ * H).trace * Real.sqrt K.det
theorem onY
    (K B H : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.PosDef) {c : ℝ} (hc : 0 < c)
    (hiso : B.transpose * K * B = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    (1 / 2 : ℝ) * (B.transpose * H * B).trace =
      |B.det| * cfJ K H := by
  have hdet := congrArg Matrix.det hiso
  simp only [det_mul, det_transpose, det_smul, det_one, Fintype.card_fin, mul_one] at hdet
  have hB : B.det ≠ 0 := by
    intro hz
    rw [hz, zero_mul, mul_zero] at hdet
    nlinarith [sq_pos_of_pos hc]
  have huB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have orl : IsUnit B.transpose.det := by simpa only [det_transpose] using huB
  have huK : IsUnit K.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  have cHw : |B.det| * Real.sqrt K.det = c := by
    have hsq := Real.sq_sqrt hK.det_pos.le
    have hnorm : |B.det| ^ 2 = B.det ^ 2 := sq_abs _
    have hprod : (|B.det| * Real.sqrt K.det) ^ 2 = c ^ 2 := by
      rw [mul_pow, hnorm, hsq]
      nlinarith only [hdet]
    nlinarith [mul_nonneg (abs_nonneg B.det) (Real.sqrt_nonneg K.det)]
  have hKB : K * B = c • B.transpose⁻¹ := by
    calc
      _ = B.transpose⁻¹ * (B.transpose * K * B) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
          nonsing_inv_mul _ orl, one_mul]
      _ = c • B.transpose⁻¹ := by rw [hiso, Matrix.mul_smul, Matrix.mul_one]
  have h6i : K * (B * B.transpose) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← Matrix.mul_assoc, hKB, smul_mul_assoc, nonsing_inv_mul _ orl]
  have hBB : B * B.transpose = c • K⁻¹ := by
    calc
      _ = K⁻¹ * (K * (B * B.transpose)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ huK, one_mul]
      _ = c • K⁻¹ := by rw [h6i, Matrix.mul_smul, Matrix.mul_one]
  have htrace : (B.transpose * H * B).trace = c * (K⁻¹ * H).trace := by
    rw [trace_mul_cycle, hBB, smul_mul_assoc, trace_smul, smul_eq_mul]
  rw [htrace, cfJ, ← cHw]
  ring
theorem jtO (H : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : H.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (H + δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hH (Matrix.PosDef.one.smul hδ)
theorem t6z
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    cfJ (H + δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) H ≤
      Real.sqrt (H + δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  let K := H + δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hK : K.PosDef := jtO H hH hδ
  have hrep : H = K - δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp only [K]
    abel
  have htrace : (K⁻¹ * H).trace = 2 - δ * K⁻¹.trace := by
    rw [hrep, mul_sub, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hK.det_pos.ne'),
      Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul]
    norm_num
  have hbound : (1 / 2 : ℝ) * (K⁻¹ * H).trace ≤ 1 := by
    rw [htrace]
    have hp := hK.inv.posSemidef.trace_nonneg
    nlinarith [mul_nonneg hδ.le hp]
  change (1 / 2 : ℝ) * (K⁻¹ * H).trace * Real.sqrt K.det ≤ Real.sqrt K.det
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg K.det)
end Matrix
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
omit [Qg (𝓡 n) ∞ M] in
theorem uaA [T2Space M] {C : Set M} (hC : Qf C) :
    ∃ (m : ℕ) (p : Fin m → M) (K : Fin m → Set M),
      (∀ i, Qf (K i)) ∧
      (∀ i, K i ⊆ (chartAt (Qa ℝ (Fin n)) (p i)).source) ∧
      ∀ y ∈ C, ∃ i, y ∈ interior (K i) := by
  classical
  let := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  have hlocal (y : C) : ∃ K : Set M, Qf K ∧ (y : M) ∈ interior K ∧
      K ⊆ (chartAt (Qa ℝ (Fin n)) (y : M)).source :=
    exists_compact_subset (chartAt (Qa ℝ (Fin n)) (y : M)).open_source
      (mem_chart_source _ (y : M))
  choose K₀ hK₀ k6j aw5 using hlocal
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun y : C => interior (K₀ y))
    (fun _ => isOpen_interior) (by
      intro y hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, k6j ⟨y, hy⟩⟩)
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun i => ((e i).1 : M), fun i => K₀ (e i).1,
    fun i => hK₀ (e i).1, fun i => aw5 (e i).1, ?_⟩
  intro y hy
  obtain ⟨z, hzs, hz⟩ := mem_iUnion₂.mp (hs hy)
  refine ⟨e.symm ⟨z, hzs⟩, ?_⟩
  simpa only [Equiv.apply_symm_apply] using hz
theorem ubl (p : M)
    {K : Set (ℝ × Qa ℝ (Fin n))} (hK : Qf K)
    (cZN : K ⊆ Ioo a b ×ˢ (chartAt (Qa ℝ (Fin n)) p).target) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ z ∈ K, ∀ w : Qa ℝ (Fin n),
      ‖w‖ ≤ L * Real.sqrt (bAd F p z w w) := by
  let E := Qa ℝ (Fin n)
  let S := K ×ˢ Metric.sphere (0 : E) 1
  have hS : Qf S := hK.prod (isCompact_sphere 0 1)
  have hG : Ql (fun z : (ℝ × E) × E => bAd F p z.1) S :=
    (gtQ F p).continuousOn.comp continuousOn_fst
      (fun _ hz => cZN hz.1)
  have hf : Ql (fun z : (ℝ × E) × E =>
      Real.sqrt (bAd F p z.1 z.2 z.2)) S :=
    ((hG.clm_apply continuousOn_snd).clm_apply continuousOn_snd).sqrt
  have hpos (z : (ℝ × E) × E) (hz : z ∈ S) :
      0 < Real.sqrt (bAd F p z.1 z.2 z.2) := by
    apply Real.sqrt_pos.mpr
    apply M04.jt2 (F.metric z.1.1)
      contMDiffOn_chart contMDiffOn_chart_symm (cZN hz.1).2
    have hn : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2
    intro he
    rw [he, norm_zero] at hn
    norm_num at hn
  obtain ⟨δ, hδ, cO8⟩ := hS.exists_forall_le' hf hpos
  refine ⟨max 1 (1 / δ), le_max_left _ _, ?_⟩
  intro z hz v
  by_cases hv : v = 0
  · simp [hv]
  let w : E := (‖v‖⁻¹ : ℝ) • v
  have hw : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hrep : ‖v‖ • w = v := by
    simp only [w, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have hδw := cO8 (z, w) ⟨hz, mem_sphere_zero_iff_norm.mpr hw⟩
  have hdiag : bAd F p z v v =
      ‖v‖ ^ 2 * bAd F p z w w := by
    calc
      _ = bAd F p z (‖v‖ • w) (‖v‖ • w) := by rw [hrep]
      _ = _ := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
  have hroot : Real.sqrt (bAd F p z v v) =
      ‖v‖ * Real.sqrt (bAd F p z w w) := by
    rw [hdiag, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hnorm : ‖v‖ ≤ Real.sqrt (bAd F p z v v) / δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [hroot]
    nlinarith [mul_le_mul_of_nonneg_left hδw (norm_nonneg v)]
  calc
    ‖v‖ ≤ Real.sqrt (bAd F p z v v) / δ := hnorm
    _ = (1 / δ) * Real.sqrt (bAd F p z v v) := by ring
    _ ≤ max 1 (1 / δ) * Real.sqrt (bAd F p z v v) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
theorem ubm {circumference : ℝ}
    (P : oY.ac5 F circumference) (t : ℝ) (q : P.charts.Point)
    (V : Qd (𝓡 (n + 1)) q) :
    |(P.flow.metric t).inner q V (P.charts.aWi q)| ≤
      (P.flow.metric t).cV q V := by
  have hh : 0 ≤ (F.metric t).inner q.1
      (P.charts.split q V).1 (P.charts.split q V).1 :=
    ((F.metric t).toRiemannianMetric.toCore q.1).re_inner_nonneg _
  rw [juh P t q V] at hh
  unfold RiemannianMetric.cV
  rw [← Real.sqrt_sq_eq_abs ((P.flow.metric t).inner q V (P.charts.aWi q))]
  exact Real.sqrt_le_sqrt (sub_nonneg.mp hh)
theorem osW [T2Space M] {κ : Type*}
    {circumference : κ → ℝ} (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point) (p : M) {r s : ℝ}
    (hsub : Icc r s ⊆ Ioo a b) {K : Set M} (hK : Qf K)
    (hKs : K ⊆ (chartAt (Qa ℝ (Fin n)) p).source)
    (hbound : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s →
      ((P k).flow.metric t).cV (c k x t)
        (cao (P k).flow (c k) j t x) ≤ B) :
    ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ k t x, t ∈ Icc r s → (c k x t).1 ∈ K →
      ‖dAa (P k) (c k) p j t x‖ ≤ B := by
  let e := chartAt (Qa ℝ (Fin n)) p
  have hH : Qf (e '' K) :=
    hK.image_of_continuousOn (e.continuousOn.mono hKs)
  have hHt : e '' K ⊆ e.target := by
    rintro y ⟨q, hq, rfl⟩
    exact e.map_source (hKs hq)
  have hD : Qf (Icc r s ×ˢ (e '' K)) := isCompact_Icc.prod hH
  obtain ⟨L, hL, biT⟩ := ubl (F := F) p hD
    (fun _ hz => ⟨hsub hz.1, hHt hz.2⟩)
  intro j
  cases j with
  | zero =>
    have hswap : Qk (fun z : ℝ × Qa ℝ (Fin n) => (z.2, z.1)) :=
      continuous_snd.prodMk continuous_fst
    obtain ⟨B, hB⟩ := (hD.image hswap).isBounded.exists_norm_le
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro k t x ht hx
    exact (hB _ ⟨(t, e (c k x t).1), ⟨ht, ⟨_, hx, rfl⟩⟩, rfl⟩).trans
      (le_max_right _ _)
  | succ j =>
    obtain ⟨B, hB, hb⟩ := hbound j
    refine ⟨L * B, mul_nonneg (zero_le_one.trans hL) hB, ?_⟩
    intro k t x ht hx
    change max ‖bWr (P k) (c k) p j t x‖
      ‖((P k).flow.metric t).inner (c k x t)
        (cao (P k).flow (c k) j t x)
        ((P k).charts.aWi (c k x t))‖ ≤ L * B
    apply max_le
    · have h := biT (t, e (c k x t).1) ⟨ht, ⟨_, hx, rfl⟩⟩
        (bWr (P k) (c k) p j t x)
      rw [bWr,
        gtN F p t (hKs hx)] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        ((jud (P k) t _ _).trans (hb k t x ht))
        (zero_le_one.trans hL))
    · change ‖((P k).flow.metric t).inner (c k x t)
          (cao (P k).flow (c k) j t x)
          ((P k).charts.aWi (c k x t))‖ ≤ L * B
      rw [Real.norm_eq_abs]
      exact ((ubm (P k) t _ _).trans (hb k t x ht)).trans
        (le_mul_of_one_le_left hB hL)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 3
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT
private theorem ubn {V : Type*} [Qp V]
    [Qx ℝ V] {f : ℝ × ℝ → V} {t x : ℝ}
    (hf : Qu ℝ f (t, x)) :
    deriv (fun y => f (t, y)) x = fderiv ℝ f (t, x) (0, 1) := by
  exact (hf.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).hasDerivAt.deriv
private theorem ubo {V : Type*} [Qp V]
    [Qx ℝ V] {f : ℝ × ℝ → V} {t x : ℝ}
    (hf : Qu ℝ f (t, x)) :
    deriv (fun r => f (r, x)) t = fderiv ℝ f (t, x) (1, 0) := by
  exact (hf.hasFDerivAt.comp t
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const x t))).hasDerivAt.deriv
private theorem ubp {V : Type*} [Qp V]
    [Qx ℝ V] {f : ℝ × ℝ → V} {t x : ℝ}
    (hf : Qo ℝ ∞ f (t, x)) :
    deriv (deriv (fun y => f (t, y))) x =
      iteratedFDeriv ℝ 2 f (t, x) (fun _ => (0, 1)) := by
  have fO : deriv (fun y : ℝ => (t, y)) = fun _ => (0, 1) := by
    funext y
    exact ((hasDerivAt_const y t).prodMk (hasDerivAt_id y)).deriv
  have hs : ContDiffAt ℝ 2 (fun y : ℝ => (t, y)) x := by fun_prop
  have h := iteratedDeriv_vcomp_two
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hs
  simpa only [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_zero,
    fO, deriv_const, map_zero, add_zero] using h
noncomputable def dmn {n : ℕ}
    (Y : ℝ × ℝ → csE n) (z : ℝ × ℝ) :
    dmm n :=
  (Y z, fderiv ℝ Y z (0, 1), iteratedFDeriv ℝ 2 Y z (fun _ => (0, 1)))
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)}
omit [T2Space M] in
theorem ubq {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) (p : M) {t x : ℝ} (ht : t ∈ Ioo a b)
    (hx : (c x t).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    dmn (bft P c p) (t, x) =
      eMF P c p (t, x) := by
  have hs := fd8 P c hc p ht hx
  simp only [dmn, eMF,
    ubn (hs.differentiableAt (by simp)), ubp hs]
private theorem juk {V : Type*} [Qp V]
    [Qx ℝ V] {f : ℕ → ℝ × ℝ → V} {Y : ℝ × ℝ → V}
    {Ω : Set (ℝ × ℝ)}
    (nQ : ∀ m K, Qf K → K ⊆ Ω → Qh
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m Y) atTop K)
    {z : ℝ × ℝ} (hz : z ∈ Ω) (m : ℕ) (v : Fin m → ℝ × ℝ) :
    Tendsto (fun k => iteratedFDeriv ℝ m (f k) z v) atTop
      (𝓝 (iteratedFDeriv ℝ m Y z v)) := by
  have h := (nQ m {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
    (mem_singleton z)
  exact ((continuous_eval_const v).tendsto _).comp h
private theorem oti {V : Type*} [Qp V]
    [Qx ℝ V] {f : ℕ → ℝ × ℝ → V} {Y : ℝ × ℝ → V}
    {Ω : Set (ℝ × ℝ)}
    (nQ : ∀ m K, Qf K → K ⊆ Ω → Qh
      (fun k => iteratedFDeriv ℝ m (f k)) (iteratedFDeriv ℝ m Y) atTop K)
    {z : ℝ × ℝ} (hz : z ∈ Ω) :
    Tendsto (fun k => f k z) atTop (𝓝 (Y z)) := by
  simpa only [iteratedFDeriv_zero_apply] using
    juk nQ hz 0 (fun _ => (0, 0))
theorem ubr
    {circumference : ℕ → ℝ} (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k)) (p : M)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (fJZ : ∀ z ∈ Ω, z.1 ∈ Ioo a b)
    (lC : ∀ k z, z ∈ Ω →
      (c k z.2 z.1).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    {Y : ℝ × ℝ → csE n} (hY : Qc ℝ ∞ Y Ω)
    (nQ : ∀ m K, Qf K → K ⊆ Ω → Qh
      (fun k => iteratedFDeriv ℝ m (bft (P k) (c k) p))
      (iteratedFDeriv ℝ m Y) atTop K)
    (hrange : ∀ z ∈ Ω, dmn Y z ∈
      eMD (a := a) (b := b) p) :
    ∀ z ∈ Ω, Qn (fun t => Y (t, z.2))
      (d6m F p (dmn Y z)) z.1 := by
  intro z hz
  have hzero := oti nQ hz
  have oD := juk nQ hz 1 (fun _ => (0, 1))
  have kJ := juk nQ hz 2 (fun _ => (0, 1))
  have htime := juk nQ hz 1 (fun _ => (1, 0))
  simp only [iteratedFDeriv_one_apply] at oD htime
  have hfinite : Tendsto (fun k =>
      dmn (bft (P k) (c k) p) z) atTop
      (𝓝 (dmn Y z)) := hzero.prodMk_nhds (oD.prodMk_nhds kJ)
  have hop := ((osR F p).continuousOn.continuousAt
    ((jue p).mem_nhds (hrange z hz))).tendsto.comp hfinite
  have heq (k : ℕ) :
      fderiv ℝ (bft (P k) (c k) p) z (1, 0) =
        d6m F p
          (dmn (bft (P k) (c k) p) z) := by
    rw [ubq (P k) (c k) (hc k) p (fJZ z hz) (lC k z hz)]
    rw [← ubo ((fd8 (P k) (c k) (hc k) p
      (fJZ z hz) (lC k z hz)).differentiableAt (by simp))]
    exact (osS (P k) (c k) (hc k) p
      (fJZ z hz) (lC k z hz)).deriv
  have hlim : fderiv ℝ Y z (1, 0) =
      d6m F p (dmn Y z) :=
    tendsto_nhds_unique htime (hop.congr (fun k => (heq k).symm))
  have hs := (hY.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have h := (hs.hasFDerivAt.comp z.1
    ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))).hasDerivAt
  exact h.congr_deriv hlim
theorem uar
    {circumference : ℕ → ℝ} (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k)) (p : M)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (fJZ : ∀ z ∈ Ω, z.1 ∈ Ioo a b)
    (lC : ∀ k z, z ∈ Ω →
      (c k z.2 z.1).1 ∈ (chartAt (Qa ℝ (Fin n)) p).source)
    {Kq : Set (Qa ℝ (Fin n))} (hKq : Qf Kq)
    (aWm : Kq ⊆ (chartAt (Qa ℝ (Fin n)) p).target)
    (hq : ∀ k z, z ∈ Ω →
      (chartAt (Qa ℝ (Fin n)) p) (c k z.2 z.1).1 ∈ Kq)
    {bCw : ℝ} (b0I : 0 < bCw)
    (hv : ∀ k z, z ∈ Ω → bCw ≤ oc (P k).flow (c k) z.1 z.2)
    (hu : ∀ z ∈ Ω, Tendsto (fun k => aoD (P k) (c k) z.1 z.2) atTop (𝓝 0))
    (hbound : ∀ K, Qf K → K ⊆ Ω → ∀ m : ℕ, ∃ B : ℝ,
      ∀ᶠ k in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (bft (P k) (c k) p) z‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Y : ℝ × ℝ → csE n,
      Qc ℝ ∞ Y Ω ∧
      (∀ m K, Qf K → K ⊆ Ω → Qh
        (fun k => iteratedFDeriv ℝ m (bft (P (σ k)) (c (σ k)) p))
        (iteratedFDeriv ℝ m Y) atTop K) ∧
      (∀ z ∈ Ω, (Y z).1 = z.1 ∧ (Y z).2.1 ∈ Kq ∧
        bCw ≤ (Y z).2.2.1 ∧ (Y z).2.2.2 = 0) ∧
      ∀ z ∈ Ω, Qn (fun t => Y (t, z.2))
        (d6m F p (dmn Y z)) z.1 := by
  have hs (k : ℕ) : Qc ℝ ∞ (bft (P k) (c k) p) Ω :=
    fun z hz => (fd8 (P k) (c k) (hc k) p
      (fJZ z hz) (lC k z hz)).contDiffWithinAt
  obtain ⟨σ, hσ, Y, hY, nQ⟩ :=
    Poincare.Analysis.Calculus.dPG
      (E := fun _ => ℝ × ℝ) (F := fun _ => csE n)
      (Ω := fun _ => Ω) (fun _ => hΩ)
      (fun _ k => bft (P k) (c k) p)
      (fun _ => hs) (fun _ => hbound)
  have ae5 (z : ℝ × ℝ) (hz : z ∈ Ω) :
      (Y 0 z).1 = z.1 ∧ (Y 0 z).2.1 ∈ Kq ∧
        bCw ≤ (Y 0 z).2.2.1 ∧ (Y 0 z).2.2.2 = 0 := by
    have h0 := oti (nQ 0) hz
    have htend := h0.fst_nhds
    change Tendsto (fun _ : ℕ => z.1) atTop (𝓝 (Y 0 z).1) at htend
    have fJL : Tendsto (fun k => (chartAt (Qa ℝ (Fin n)) p)
        (c (σ k) z.2 z.1).1) atTop (𝓝 (Y 0 z).2.1) := h0.snd_nhds.fst_nhds
    have ubt : Tendsto (fun k => oc (P (σ k)).flow (c (σ k)) z.1 z.2)
        atTop (𝓝 (Y 0 z).2.2.1) := h0.snd_nhds.snd_nhds.fst_nhds
    have k6l : Tendsto (fun k => aoD (P (σ k)) (c (σ k)) z.1 z.2)
        atTop (𝓝 (Y 0 z).2.2.2) := h0.snd_nhds.snd_nhds.snd_nhds
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact tendsto_nhds_unique htend tendsto_const_nhds
    · exact hKq.isClosed.mem_of_tendsto fJL
        (Eventually.of_forall (fun k => hq (σ k) z hz))
    · exact ge_of_tendsto ubt (Eventually.of_forall (fun k => hv (σ k) z hz))
    · exact tendsto_nhds_unique k6l ((hu z hz).comp hσ.tendsto_atTop)
  refine ⟨σ, hσ, Y 0, hY 0, nQ 0, ae5, ?_⟩
  apply ubr (fun k => P (σ k)) (fun k => c (σ k))
    (fun k => hc (σ k)) p hΩ fJZ (fun k => lC (σ k)) (hY 0) (nQ 0)
  intro z hz
  have hval := ae5 z hz
  exact ⟨by simpa only [dmn, hval.1] using fJZ z hz,
    aWm hval.2.1, b0I.trans_le hval.2.2.1⟩
private theorem ubu {D N : Type*} [PseudoMetricSpace D]
    [SigmaCompactSpace D] [LocallyCompactSpace D] [EMetricSpace N] [CompactSpace N]
    (f : ℕ → C(D, N)) (L : ℝ≥0) (hL : ∀ k, LipschitzWith L (f k : D → N)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : C(D, N),
      Tendsto (f ∘ σ) atTop (𝓝 g) := by
  let A : Set C(D, N) := {g | LipschitzWith L (g : D → N)}
  have himage : ContinuousMap.toFun '' A = {g : D → N | LipschitzWith L g} := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact hh
    · intro hg
      exact ⟨⟨g, hg.continuous⟩, hg, rfl⟩
  have ubv : Qf (ContinuousMap.toFun '' A) := by
    rw [himage]
    exact (isClosed_setOfPred_lipschitzWith L).isCompact
  have heq : Equicontinuous ((↑) : A → D → N) :=
    (LipschitzWith.uniformEquicontinuous ((↑) : A → D → N) L (fun g => g.property)).equicontinuous
  have hA := ArzelaAscoli.isCompact_of_equicontinuous A ubv heq
  have : Filter.IsCountablyGenerated (uniformity C(D, N)) := inferInstance
  have : FirstCountableTopology C(D, N) := UniformSpace.firstCountableTopology C(D, N)
  obtain ⟨g, _hg, σ, hσ, hlim⟩ := hA.tendsto_subseq hL
  exact ⟨σ, hσ, g, hlim⟩
omit [T2Space M] in
private theorem ubw {r s C : ℝ} (hrs : r ≤ s)
    (hsub : Icc r s ⊆ Icc a b) (hC : 0 ≤ C)
    (hRm : ∀ t ∈ Icc r s, ∀ q : M, (F.connection t).iQ q ≤ C)
    {t : ℝ} (ht : t ∈ Icc r s) (q : M) (V : Qd (𝓡 n) q) :
    (F.metric s).cV q V ≤
      Real.exp ((n : ℝ) * C * (s - r)) * (F.metric t).cV q V := by
  have h := (M04.tangentNorm_comparison_at_of_curvature_bound F (hsub ht)
    (hsub (right_mem_Icc.mpr hrs)) ht.2 hC q
    (fun τ hτ => hRm τ ⟨ht.1.trans hτ.1, hτ.2⟩ q) V).2
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 s) (by positivity)
omit [T2Space M] in
private theorem otj (g : RiemannianMetric n M) {γ : ℝ → M}
    {l r B : ℝ} (hlr : l ≤ r) (hB : 0 ≤ B)
    (hγ : Qi 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc l r))
    (hv : ∀ t ∈ Icc l r, g.cV (γ t) (jV (n := n) γ t) ≤ B) :
    g.edist (γ l) (γ r) ≤ ENNReal.ofReal (B * (r - l)) := by
  let : RiemannianBundle (Qd (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist (𝓡 n) (γ l) (γ r) ≤ _
  apply (Manifold.riemannianEDist_le_pathELength hγ rfl rfl hlr).trans
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hnorm (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ₑ =
      ENNReal.ofReal (g.cV (γ t) (jV (n := n) γ t)) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  simp_rw [hnorm]
  calc
    _ ≤ ∫⁻ _ in Icc l r, ENNReal.ofReal B :=
      MeasureTheory.setLIntegral_mono' measurableSet_Icc
        (fun t ht => ENNReal.ofReal_le_ofReal (hv t ht))
    _ = ENNReal.ofReal (B * (r - l)) := by
      rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
        Real.volume_Icc, ENNReal.ofReal_mul hB]
private theorem ubz {κ : Type*} {circumference : κ → ℝ}
    (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k))
    {r s C B₀ B₁ : ℝ} (hrs : r ≤ s) (hsub : Icc r s ⊆ Ioo a b)
    (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (_hB₁ : 0 ≤ B₁)
    (hRm : ∀ t ∈ Icc r s, ∀ q : M, (F.connection t).iQ q ≤ C)
    (hv : ∀ k t x, t ∈ Icc r s → oc (P k).flow (c k) t x ≤ B₀)
    (kq : ∀ k t x, t ∈ Icc r s → ah2 (P k).flow (c k) t x ≤ B₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k t u x y, t ∈ Icc r s → u ∈ Icc r s →
      (F.metric s).edist (c k x t).1 (c k y u).1 ≤
        ENNReal.ofReal (B * (|t - u| + |x - y|)) := by
  let g := F.metric s
  let D := Real.exp ((n : ℝ) * C * (s - r))
  let B := D * max B₀ B₁
  have hD : 0 ≤ D := Real.exp_nonneg _
  have hB : 0 ≤ B := mul_nonneg hD (hB₀.trans (le_max_left _ _))
  let := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : RiemannianBundle (Qd (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Qw (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric (𝓡 n) M
  have hnorm {t : ℝ} (ht : t ∈ Icc r s) (q : M) (V : Qd (𝓡 n) q) :=
    ubw hrs (fun _ h => Ioo_subset_Icc_self (hsub h)) hC hRm ht q V
  have oD (k : κ) (t : ℝ) (ht : t ∈ Icc r s) (x y : ℝ) (hxy : x ≤ y) :
      edist (c k x t).1 (c k y t).1 ≤ ENNReal.ofReal (B * (y - x)) := by
    let := (P k).charts.chartedSpace
    have hfst : Qr (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : (P k).charts.Point → M) :=
      contMDiff_fst.comp (P k).charts.aI7
    have ubA : Qr (𝓡 (n + 1)) (𝓡 n) 1 (Prod.fst : (P k).charts.Point → M) :=
      hfst.of_le (by simp)
    have hc1 : Qr 𝓘(ℝ, ℝ) (𝓡 (n + 1)) 1 (fun z => c k z t) :=
      ((hc k).wA_regular t (Ioo_subset_Icc_self (hsub ht))).of_le (by norm_num)
    apply otj g hxy hB (ubA.comp hc1).contMDiffOn
    intro z _hz
    have r8 : oc F (fun x t => (c k x t).1) t z ≤
        oc (P k).flow (c k) t z := by
      have heq := oth (P k) (c k) (hc k)
        (Ioo_subset_Icc_self (hsub ht)) z
      have hp := oY.aPJ F (fun x t => (c k x t).1) t z
      have hvp := oY.aPJ (P k).flow (c k) t z
      nlinarith [mul_nonneg (sq_nonneg (oc (P k).flow (c k) t z))
        (sq_nonneg (aoD (P k) (c k) t z))]
    exact (hnorm ht _ _).trans (mul_le_mul_of_nonneg_left
      ((r8.trans (hv k t z ht)).trans (le_max_left _ _)) hD)
  have htime (k : κ) (t u : ℝ) (ht : t ∈ Icc r s) (hu : u ∈ Icc r s)
      (x : ℝ) (htu : t ≤ u) :
      edist (c k x t).1 (c k x u).1 ≤ ENNReal.ofReal (B * (u - t)) := by
    let := (P k).charts.chartedSpace
    have hfst : Qr (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : (P k).charts.Point → M) :=
      contMDiff_fst.comp (P k).charts.aI7
    have aak : Qi 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun τ => (c k x τ).1) (Icc t u) :=
      hfst.comp_contMDiffOn ((hc k).aoa.comp
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        (fun τ hτ => ⟨mem_univ _, hsub ⟨ht.1.trans hτ.1, hτ.2.trans hu.2⟩⟩))
    apply otj g htu hB (aak.of_le (by simp))
    intro τ hτ
    have k6m : τ ∈ Icc r s := ⟨ht.1.trans hτ.1, hτ.2.trans hu.2⟩
    exact (hnorm k6m _ _).trans (mul_le_mul_of_nonneg_left
      (((ubB (P k) (c k) (hc k) (hsub k6m) x).trans
        (kq k τ x k6m)).trans (le_max_right _ _)) hD)
  have fea (k : κ) (t : ℝ) (ht : t ∈ Icc r s) (x y : ℝ) :
      edist (c k x t).1 (c k y t).1 ≤ ENNReal.ofReal (B * |x - y|) := by
    rcases le_total x y with hxy | hyx
    · simpa only [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] using
        oD k t ht x y hxy
    · rw [edist_comm]
      simpa only [abs_of_nonneg (sub_nonneg.mpr hyx)] using oD k t ht y x hyx
  have aI4 (k : κ) (t u : ℝ) (ht : t ∈ Icc r s) (hu : u ∈ Icc r s) (x : ℝ) :
      edist (c k x t).1 (c k x u).1 ≤ ENNReal.ofReal (B * |t - u|) := by
    rcases le_total t u with htu | hut
    · simpa only [abs_sub_comm t u, abs_of_nonneg (sub_nonneg.mpr htu)] using
        htime k t u ht hu x htu
    · rw [edist_comm]
      simpa only [abs_of_nonneg (sub_nonneg.mpr hut)] using htime k u t hu ht x hut
  refine ⟨B, hB, ?_⟩
  intro k t u x y ht hu
  change edist (c k x t).1 (c k y u).1 ≤ _
  calc
    _ ≤ edist (c k x t).1 (c k x u).1 + edist (c k x u).1 (c k y u).1 :=
      edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (B * |t - u|) + ENNReal.ofReal (B * |x - y|) :=
      add_le_add (aI4 k t u ht hu x) (fea k u hu x y)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
noncomputable def k54 {circumference : ℝ}
    (P : oY.ac5 F circumference) (c : ℝ → ℝ → P.charts.Point)
    (hc : aeE P.flow c) {r s : ℝ} (hsub : Icc r s ⊆ Ioo a b) :
    C((Ioo r s ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)), M) := by
  let := P.charts.chartedSpace
  have h : Ql (fun z : ℝ × ℝ => (c z.2 z.1).1) (Ioo r s ×ˢ univ) :=
    continuous_fst.comp_continuousOn (hc.continuous.comp
      (continuous_snd.prodMk continuous_fst).continuousOn
      (fun _ hz => ⟨mem_univ _, Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self hz.1))⟩))
  exact ⟨fun z => (c z.1.2 z.1.1).1, h.domRestrict⟩
theorem osz
    (hcompact : Qf (univ : Set M)) {circumference : ℕ → ℝ}
    (P : ∀ k, oY.ac5 F (circumference k))
    (c : ∀ k, ℝ → ℝ → (P k).charts.Point)
    (hc : ∀ k, aeE (P k).flow (c k))
    {r s C B₀ B₁ : ℝ} (hrs : r ≤ s) (hsub : Icc r s ⊆ Ioo a b)
    (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hRm : ∀ t ∈ Icc r s, ∀ q : M, (F.connection t).iQ q ≤ C)
    (hv : ∀ k t x, t ∈ Icc r s → oc (P k).flow (c k) t x ≤ B₀)
    (kq : ∀ k t x, t ∈ Icc r s → ah2 (P k).flow (c k) t x ≤ B₁) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ q : C((Ioo r s ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)), M),
        Tendsto (fun k => k54 (P (σ k)) (c (σ k)) (hc (σ k)) hsub)
          atTop (𝓝 q) := by
  obtain ⟨B, hB, hb⟩ :=
    ubz P c hc hrs hsub hC hB₀ hB₁ hRm hv kq
  let := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨(F.metric s).toRiemannianMetric⟩
  let : Qw (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨(F.metric s).inner, (F.metric s).contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric (𝓡 n) M
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  let Ω : Set (ℝ × ℝ) := Ioo r s ×ˢ univ
  let : LocallyCompactSpace Ω := (isOpen_Ioo.prod isOpen_univ).locallyCompactSpace
  let f (k : ℕ) := k54 (P k) (c k) (hc k) hsub
  have zO (k : ℕ) : LipschitzWith ⟨2 * B, by positivity⟩ (f k : Ω → M) := by
    intro z w
    have h := hb k z.1.1 w.1.1 z.1.2 w.1.2
      (Ioo_subset_Icc_self z.2.1) (Ioo_subset_Icc_self w.2.1)
    have hfst : |z.1.1 - w.1.1| ≤ dist z w := by
      rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_left _ _
    have hsnd : |z.1.2 - w.1.2| ≤ dist z w := by
      rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact le_max_right _ _
    refine h.trans ?_
    calc
      _ ≤ ENNReal.ofReal ((2 * B) * dist z w) :=
        ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_le_mul_of_nonneg_left hfst hB,
            mul_le_mul_of_nonneg_left hsnd hB])
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), edist_dist,
          ENNReal.ofReal_eq_coe_nnreal (by positivity)]
        rfl
  exact ubu f ⟨2 * B, by positivity⟩ zO
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff Manifold
namespace PoincareMT.ak2
open amO atB
theorem omi {n : ℕ}
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))} (D : aO g)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : Even m)
    (hH : ContDiffOn ℝ 1 H (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (xg : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      aEQ H r z = z ^ m • Q z)
    (hF : ContinuousOn
      (fun z => bdK (g.jd (H z)) (Q z))
      (closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hunit : ∀ z ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
      let T := (bdK (g.jd (H z)) (Q z)).1
      g.inner (H z) T T = 1)
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {f : ℝ → ℝ}
    (hc : ContDiffAt ℝ 2 c (f 0)) (hc0 : deriv c (f 0) ≠ 0)
    (hf : ContDiff ℝ 1 f) (hmono : Monotone f ∨ Antitone f)
    (aak : ∀ᶠ t : ℝ in 𝓝 0, H (t : ℂ) = c (f t)) :
    let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
    let F := fun z => bdK (g.jd (H z)) (Q z)
    let T := fun t : ℝ => (F (t : ℂ)).1
    let V := fun s : ℝ =>
      (Real.sqrt (g.inner (c s) (deriv c s) (deriv c s)))⁻¹ • deriv c s
    ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 1 T t ∧
      g.inner (H (t : ℂ))
        (deriv T t + ajw D (H (t : ℂ))
          (fderivWithin ℝ H K (t : ℂ) 1) (T t)) (F (t : ℂ)).2 =
        g.inner (H (t : ℂ))
          ((Real.sqrt (g.inner (c (f t)) (deriv c (f t)) (deriv c (f t))))⁻¹ •
            (deriv V (f t) + ajw D (c (f t))
              (deriv c (f t)) (V (f t)))) (fderivWithin ℝ H K (t : ℂ) I) := by
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let F := fun z => bdK (g.jd (H z)) (Q z)
  let T := fun t : ℝ => (F (t : ℂ)).1
  let V := fun s : ℝ =>
    (Real.sqrt (g.inner (c s) (deriv c s) (deriv c s)))⁻¹ • deriv c s
  obtain ⟨ε, hε, heq, _hT0⟩ :=
    omj g hr hm hH xg hF hunit hc hc0 hf hmono aak
  have h4P : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have iJ : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ)‖ < r :=
    continuous_ofReal.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  have hcd : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 c (f t) :=
    hf.continuous.continuousAt.eventually (hc.eventually (by norm_num))
  have dlt : ∀ᶠ t in 𝓝 (0 : ℝ), deriv c (f t) ≠ 0 := by
    have hv : ContinuousAt (deriv c) (f 0) := by
      simpa only [fderiv_apply_one_eq_deriv] using
        ((hc.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply
          (continuousAt_const (x := f 0) (y := (1 : ℝ))))
    exact hf.continuous.continuousAt.eventually (hv.eventually_ne hc0)
  filter_upwards [iJ, hcd, dlt, heq.eventually_nhds, aak.eventually_nhds]
    with t ht hct hcv hTeq hce
  have hKt : (t : ℂ) ∈ K := ⟨mem_closedBall_zero_iff.mpr ht.le, by simp⟩
  have hvalue : H (t : ℂ) = c (f t) := hce.self_of_nhds
  have hV : ContDiffAt ℝ 1 V (f t) :=
    omk g hct hcv contDiffAt_id
  have jsg : T =ᶠ[𝓝 t] fun s => ε • V (f s) := hTeq
  have hTd : ContDiffAt ℝ 1 T t :=
    ((contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => ε) t).smul
      (hV.comp t hf.contDiffAt)).congr_of_eventuallyEq jsg
  refine ⟨hTd, ?_⟩
  let L := fderivWithin ℝ H K (t : ℂ)
  let A := aM2 (Q (t : ℂ))
  let B := a7H (Q (t : ℂ))
  let tau := Real.sqrt (g.inner (H (t : ℂ)) A A)
  let speed := Real.sqrt (g.inner (c (f t)) (deriv c (f t)) (deriv c (f t)))
  have hA : A ≠ 0 := by
    intro hz
    have hh := hunit (t : ℂ) hKt
    change g.inner (H (t : ℂ)) (tau⁻¹ • A) (tau⁻¹ • A) = 1 at hh
    simp only [hz, smul_zero, map_zero] at hh
    exact zero_ne_one hh
  have kB : 0 < tau := Real.sqrt_pos.mpr (g.pos _ _ hA)
  have oM : 0 < speed := Real.sqrt_pos.mpr (g.pos _ _ hcv)
  have hLT : L 1 = (t ^ m * tau) • T t := by
    have hh : aM2 (aEQ H r (t : ℂ)) = L 1 := by
      simpa only [amD, L.fderiv, L, aEQ, K] using
        (b97 L 0).1
    rw [xg (t : ℂ) hKt, (fdH _ _).1] at hh
    simp only [← Complex.ofReal_pow, ofReal_re, ofReal_im, zero_smul, add_zero] at hh
    rw [← hh]
    change t ^ m • A = (t ^ m * tau) • (tau⁻¹ • A)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ kB.ne', mul_one]
  have hLN : L I = (t ^ m * tau) • (F (t : ℂ)).2 := by
    have hh : a7H (aEQ H r (t : ℂ)) = L I := by
      simpa only [amD, L.fderiv, L, aEQ, K] using
        (b97 L 0).2
    rw [xg (t : ℂ) hKt, (fdH _ _).2] at hh
    simp only [← Complex.ofReal_pow, ofReal_re, ofReal_im, neg_zero, zero_smul,
      zero_add] at hh
    rw [← hh]
    change t ^ m • B = (t ^ m * tau) • (tau⁻¹ • B)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ kB.ne', mul_one]
  have oml : L 1 = deriv f t • deriv c (f t) := by
    have tTe : (fun s : ℝ => H (s : ℂ)) =ᶠ[𝓝 t] c ∘ f := hce
    exact (h4p hH ht).unique
      (((hct.differentiableAt (by norm_num)).hasDerivAt.scomp t
        (hf.differentiable one_ne_zero t).hasDerivAt).congr_of_eventuallyEq tTe)
  have tTf : g.inner (c (f t)) (V (f t)) (V (f t)) = 1 := by
    change g.inner (c (f t)) (speed⁻¹ • deriv c (f t))
      (speed⁻¹ • deriv c (f t)) = 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hs : speed ^ 2 = g.inner (c (f t)) (deriv c (f t)) (deriv c (f t)) :=
      Real.sq_sqrt (g.pos _ _ hcv).le
    rw [← hs]
    field_simp
  have aev : deriv c (f t) = speed • V (f t) := by
    change deriv c (f t) = speed • (speed⁻¹ • deriv c (f t))
    rw [smul_smul, mul_inv_cancel₀ oM.ne', one_smul]
  have jg : ε * deriv f t = (t ^ m * tau) * speed⁻¹ := by
    have hh := congrArg (fun v => g.inner (c (f t)) v (V (f t)))
      (oml.symm.trans hLT)
    rw [aev, jsg.self_of_nhds] at hh
    simp only [smul_smul, map_smul, smul_apply, smul_eq_mul, tTf, mul_one] at hh
    have h : ε * deriv f t * speed = t ^ m * tau := by
      calc
        _ = ε * (deriv f t * speed) := by ring
        _ = ε * (t ^ m * tau * ε) := by rw [hh]
        _ = (t ^ m * tau) * (ε * ε) := by ring
        _ = _ := by rw [h4P, mul_one]
    calc
      _ = (ε * deriv f t * speed) * speed⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ oM.ne', mul_one]
      _ = _ := by rw [h]
  have tTg : deriv T t = ε • (deriv f t • deriv V (f t)) := by
    have hh := ((hV.differentiableAt one_ne_zero).hasDerivAt.scomp t
      (hf.differentiable one_ne_zero t).hasDerivAt).const_smul ε
    exact (hh.congr_of_eventuallyEq jsg).deriv
  change g.inner (H (t : ℂ))
    (deriv T t + ajw D (H (t : ℂ)) (L 1) (T t)) (F (t : ℂ)).2 =
      g.inner (H (t : ℂ))
        (speed⁻¹ • (deriv V (f t) + ajw D (c (f t))
          (deriv c (f t)) (V (f t)))) (L I)
  rw [tTg, oml, jsg.self_of_nhds, hvalue, hLN]
  simp only [map_smul, smul_apply, smul_smul, map_add, add_apply, smul_eq_mul]
  rw [jg]
  ring
end PoincareMT.ak2
namespace PoincareMT.ak2
open Proofs.M09
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
  {gE : RiemannianMetric n (Qa ℝ (Fin n))}
theorem omm
    (D : aO g) (DE : aO gE) (p : M)
    {eta : ℝ → M} (jh : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 n) ∞ eta)
    (l7 : ∀ s, jV (n := n) eta s ≠ 0) {t : ℝ}
    (hsource : eta t ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (d7 : ∀ᶠ y in 𝓝 ((chartAt (EuclideanSpace ℝ (Fin n)) p) (eta t)),
      ∀ a b : EuclideanSpace ℝ (Fin n),
        gE.inner y a b = g.inner ((chartAt (EuclideanSpace ℝ (Fin n)) p).symm y)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) p).symm y a)
          (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) p).symm y b)) :
    let q := (chartAt (EuclideanSpace ℝ (Fin n)) p) ∘ eta
    let V := fun s : ℝ =>
      (Real.sqrt (gE.inner (q s) (deriv q s) (deriv q s)))⁻¹ • deriv q s
    (g.cV (eta t) (jV (n := n) eta t))⁻¹ •
        adf D eta
          (fun s => (g.cV (eta s) (jV (n := n) eta s))⁻¹ •
            jV (n := n) eta s) t =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) p).symm (q t)
        ((Real.sqrt (gE.inner (q t) (deriv q t) (deriv q t)))⁻¹ •
          (deriv V t + ajw DE (q t) (deriv q t) (V t))) := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) p
  let q := c ∘ eta
  let U := eta ⁻¹' c.source
  let V := fun s : ℝ =>
    (Real.sqrt (gE.inner (q s) (deriv q s) (deriv q s)))⁻¹ • deriv q s
  have hU : IsOpen U := c.open_source.preimage jh.continuous
  have hq : ContDiffOn ℝ ∞ q U :=
    (contMDiffOn_chart.comp jh.contMDiffOn (fun _ hs => hs)).contDiffOn
  have hqd : ContDiffOn ℝ ∞ (deriv q) U := by
    simpa only [fderiv_apply_one_eq_deriv] using
      (hq.fderiv_of_isOpen hU (by simp)).clm_apply (contDiffOn_const (c := (1 : ℝ)))
  have aKL (s : ℝ) (hs : s ∈ U) :
      aaf p (deriv q s) (eta s) = jV (n := n) eta s :=
    bOK p eta s (deriv q s) hs
      ((jh s).mdifferentiableAt (by simp))
      ((hq.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hpush (s : ℝ) (hs : s ∈ U) (a : EuclideanSpace ℝ (Fin n)) :
      aaf p a (eta s) = mfderiv (𝓡 n) (𝓡 n) c.symm (q s) a := by
    have hh := aUn p a (c (eta s)) (c.map_source hs)
    rw [c.left_inv hs] at hh
    exact hh
  have hdf (s : ℝ) (hs : s ∈ U) :
      jV (n := n) eta s = mfderiv (𝓡 n) (𝓡 n) c.symm (q s) (deriv q s) :=
    (aKL s hs).symm.trans (hpush s hs _)
  have a7I (s : ℝ) (hs : s ∈ U) : deriv q s ≠ 0 := by
    intro hz
    apply l7 s
    rw [hdf s hs, hz, map_zero]
  have hV : ContDiffOn ℝ ∞ V U := by
    have hG : ContDiffOn ℝ ∞ (fun s => gE.jd (q s)) U :=
      (contDiff_iff_contDiffAt.mpr gE.afL).comp_contDiffOn hq
    have hpos (s : ℝ) (hs : s ∈ U) : 0 < gE.inner (q s) (deriv q s) (deriv q s) :=
      gE.pos _ _ (a7I s hs)
    exact ((((hG.clm_apply hqd).clm_apply hqd).sqrt (fun s hs => (hpos s hs).ne')).inv
      (fun s hs => (Real.sqrt_pos.mpr (hpos s hs)).ne')).smul hqd
  have cr9 : ∀ᶠ s in 𝓝 t, ∀ a b : EuclideanSpace ℝ (Fin n),
      gE.inner (q s) a b = g.inner (c.symm (q s))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (q s) a)
        (mfderiv (𝓡 n) (𝓡 n) c.symm (q s) b) :=
    (hq.continuousOn.continuousAt (hU.mem_nhds hsource)).eventually d7
  have oM : ∀ᶠ s in 𝓝 t,
      g.cV (eta s) (jV (n := n) eta s) =
        Real.sqrt (gE.inner (q s) (deriv q s) (deriv q s)) := by
    filter_upwards [hU.mem_nhds hsource, cr9] with s hs hm
    have hh := hm (deriv q s) (deriv q s)
    have hinv : c.symm (q s) = eta s := c.left_inv hs
    rw [hinv] at hh
    simpa +instances only [RiemannianMetric.cV, hdf s hs]
      using! congrArg Real.sqrt hh.symm
  have hunit : (fun s => (g.cV (eta s) (jV (n := n) eta s))⁻¹ •
      jV (n := n) eta s) =ᶠ[𝓝 t]
      fun s => aaf p (V s) (eta s) := by
    filter_upwards [hU.mem_nhds hsource, oM] with s hs hsp
    rw [hsp, hpush s hs, hdf s hs, map_smul]
  have hpull := oY.epz D p ((jh t).mdifferentiableAt (by simp))
    hsource hU hsource V hV
  have hconn : D.connection (aaf p (V t)) (eta t)
      (mfderiv (𝓡 n) (𝓡 n) c.symm (q t) (deriv q t)) =
        mfderiv (𝓡 n) (𝓡 n) c.symm (q t)
          (ajw DE (q t) (deriv q t) (V t)) := by
    have hh := olk D DE p (c.map_source hsource) d7
      (deriv q t) (V t)
    rw [c.left_inv hsource] at hh
    exact hh
  have a0y := (oY.bsN D hunit).trans hpull
  rw [hpush t hsource, hdf t hsource, hconn] at a0y
  change (g.cV (eta t) (jV (n := n) eta t))⁻¹ •
    adf D eta
      (fun s => (g.cV (eta s) (jV (n := n) eta s))⁻¹ •
        jV (n := n) eta s) t =
      mfderiv (𝓡 n) (𝓡 n) c.symm (q t)
        ((Real.sqrt (gE.inner (q t) (deriv q t) (deriv q t)))⁻¹ •
          (deriv V t + ajw DE (q t) (deriv q t) (V t)))
  have hh := congrArg (fun w : TangentSpace (𝓡 n) (eta t) =>
    (Real.sqrt (gE.inner (q t) (deriv q t) (deriv q t)))⁻¹ • w) a0y
  simpa +instances only [oM.self_of_nhds, map_smul, map_add, smul_add] using! hh
end PoincareMT.ak2
namespace PoincareMT.aAy
open amO atB ak2 Proofs.M09
variable {M : Type*} [Qb M] [T2Space M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem tTh (S : aAy g connection gamma)
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (qo gamma))
    (l7 : ∀ t : ℝ, jV (n := 3) (qo gamma) t ≠ 0)
    {x : aW} (hx : ‖x‖ = 1)
    (gE : RiemannianMetric 3 lQ) (DE : aO gE)
    {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : Even m) (Q : ℂ → Fin 3 → ℂ)
    (W : (p : M) → TangentSpace (𝓡 3) p)
    (hW : ∀ s, W (qo gamma s) = bSv.dzK connection gamma s) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let chart := chartAt lQ (S.disk.map x)
    let P := e ∘ awh (e.symm x)
    let H := chart ∘ S.disk.map ∘ P
    let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
    let F := fun z => bdK (gE.jd (H z)) (Q z)
    let T := fun t : ℝ => (F (t : ℂ)).1
    MapsTo P K n7 → MapsTo (S.disk.map ∘ P) K chart.source →
      ContDiffOn ℝ 1 H K →
      (∀ z ∈ K, ∀ᶠ y in 𝓝 (H z), ∀ a b : lQ,
        gE.inner y a b = g.inner (chart.symm y)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y b)) →
      (∀ z ∈ K, aEQ H r z = z ^ m • Q z) → ContinuousOn F K →
      (∀ z ∈ K, gE.inner (H z) (F z).1 (F z).1 = 1) →
      ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 1 T t ∧
        gE.inner (H (t : ℂ))
          (deriv T t + ajw DE (H (t : ℂ))
            (fderivWithin ℝ H K (t : ℂ) 1) (T t)) (F (t : ℂ)).2 =
          -g.inner (S.disk.map (P (t : ℂ))) (W (S.disk.map (P (t : ℂ))))
            (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
              (P (t : ℂ)) (P (t : ℂ))) := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let p := e.symm x
  let chart := chartAt lQ (S.disk.map x)
  let P := e ∘ awh p
  let H := chart ∘ S.disk.map ∘ P
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let F := fun z => bdK (gE.jd (H z)) (Q z)
  let T := fun t : ℝ => (F (t : ℂ)).1
  change MapsTo P K n7 → MapsTo (S.disk.map ∘ P) K chart.source →
    ContDiffOn ℝ 1 H K → _
  intro hP hsource hH d7 xg hF hunit
  have hp : ‖p‖ = 1 := by
    change ‖orthonormalBasisOneI.repr.symm x‖ = 1
    rw [orthonormalBasisOneI.repr.symm.norm_map, hx]
  let a := Complex.arg p
  have hexp : Complex.exp ((a : ℂ) * I) = p := by
    simpa only [hp, ofReal_one, one_mul, a] using Complex.norm_mul_exp_arg_mul_I p
  have aTm (t : ℝ) : e.symm (Proofs.lT.lO t) =
      Complex.exp ((t : ℂ) * I) := by
    rw [Complex.exp_ofReal_mul_I]
    rfl
  have k2U (t : ℝ) : P (t : ℂ) = Proofs.lT.lO (t + a) := by
    apply e.symm.injective
    change e.symm (e (awh p (t : ℂ))) = _
    rw [e.symm_apply_apply, aTm, ofReal_add, add_mul, Complex.exp_add, hexp]
    simp only [awh, mul_comm I (t : ℂ), mul_comm p]
  have hP0 : P (0 : ℂ) = x := by
    simp only [P, Function.comp_apply, awh, mul_zero, Complex.exp_zero,
      mul_one, p, e.apply_symm_apply]
  obtain ⟨h, hh, hlift, aAg⟩ := bSv.jsh S hsmooth l7
  let f := fun t : ℝ => h (t + a)
  let c := chart ∘ qo gamma
  let V := fun s : ℝ =>
    (Real.sqrt (gE.inner (c s) (deriv c s) (deriv c s)))⁻¹ • deriv c s
  let kappa := fun s : ℝ =>
    (Real.sqrt (gE.inner (c s) (deriv c s) (deriv c s)))⁻¹ •
      (deriv V s + ajw DE (c s) (deriv c s) (V s))
  have aM0 (t : ℝ) : qo gamma (f t) = S.disk.map (P (t : ℂ)) := by
    rw [k2U]
    exact (hlift (t + a)).symm
  have hf : ContDiff ℝ 1 f := hh.comp (contDiff_id.add contDiff_const)
  have hmono : Monotone f ∨ Antitone f := by
    rcases aAg with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inl (fun s t hst => hm.monotone (show s + a ≤ t + a by linarith))
    · exact Or.inr (fun s t hst => hm.antitone (show s + a ≤ t + a by linarith))
  have bmh : qo gamma (f 0) ∈ chart.source := by
    rw [aM0, ofReal_zero, hP0]
    exact mem_chart_source lQ _
  let J := qo gamma ⁻¹' chart.source
  have hJ : IsOpen J := chart.open_source.preimage hsmooth.continuous
  have hc : ContDiffOn ℝ ∞ c J :=
    (contMDiffOn_chart.comp hsmooth.contMDiffOn (fun _ ht => ht)).contDiffOn
  have bsL : ContDiffAt ℝ 2 c (f 0) :=
    (hc.contDiffAt (hJ.mem_nhds bmh)).of_le (WithTop.coe_le_coe.mpr le_top)
  have aev : deriv c (f 0) = mfderiv (𝓡 3) (𝓡 3) chart
      (qo gamma (f 0)) (jV (qo gamma) (f 0)) :=
    (bWa (S.disk.map x) (qo gamma) (f 0) bmh
      ((hsmooth (f 0)).mdifferentiableAt (by simp))).deriv
  have hc0 : deriv c (f 0) ≠ 0 := by
    intro hz
    apply l7 (f 0)
    apply ((mdifferentiable_chart (I := 𝓡 3) (S.disk.map x)).mfderiv bmh).injective
    change mfderiv (𝓡 3) (𝓡 3) chart (qo gamma (f 0))
      (jV (qo gamma) (f 0)) =
        mfderiv (𝓡 3) (𝓡 3) chart (qo gamma (f 0)) 0
    rw [← aev, hz, map_zero]
  have aak : ∀ᶠ t : ℝ in 𝓝 0, H (t : ℂ) = c (f t) := by
    filter_upwards with t
    exact congrArg chart (aM0 t).symm
  have hlocal := omi DE hr hm hH xg hF hunit
    bsL hc0 hf hmono aak
  have iJ : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ)‖ < r :=
    continuous_ofReal.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [hlocal, iJ] with t ht bxE
  have hKt : (t : ℂ) ∈ K := ⟨mem_closedBall_zero_iff.mpr bxE.le, by simp⟩
  have hsrc : S.disk.map (P (t : ℂ)) ∈ chart.source := hsource hKt
  have tTi : qo gamma (f t) ∈ chart.source := by rw [aM0]; exact hsrc
  have tTj : ∀ᶠ y in 𝓝 (c (f t)), ∀ v w : lQ,
      gE.inner y v w = g.inner (chart.symm y)
        (mfderiv (𝓡 3) (𝓡 3) chart.symm y v)
        (mfderiv (𝓡 3) (𝓡 3) chart.symm y w) := by
    change ∀ᶠ y in 𝓝 (chart (qo gamma (f t))), _
    rw [aM0]
    exact d7 (t : ℂ) hKt
  have aeF := omm connection DE (S.disk.map x)
    hsmooth l7 tTi tTj
  have k2V : (mfderiv (𝓡 3) (𝓡 3) chart.symm (H (t : ℂ))
      (kappa (f t)) : lQ) = W (S.disk.map (P (t : ℂ))) := by
    have hh : (bSv.dzK connection gamma (f t) : lQ) =
        mfderiv (𝓡 3) (𝓡 3) chart.symm (H (t : ℂ)) (kappa (f t)) := by
      change (bSv.dzK connection gamma (f t) : lQ) =
        mfderiv (𝓡 3) (𝓡 3) chart.symm (c (f t)) (kappa (f t)) at aeF
      have hvalue : c (f t) = H (t : ℂ) := congrArg chart (aM0 t)
      exact aeF.trans (congrArg (fun y : lQ =>
        (mfderiv (𝓡 3) (𝓡 3) chart.symm y (kappa (f t)) : lQ)) hvalue)
    exact hh.symm.trans ((hW (f t)).symm.trans
      (congrArg (fun y => (W y : lQ)) (aM0 t)))
  let L := fderivWithin ℝ H K (t : ℂ)
  let R := mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7
    (P (t : ℂ)) (P (t : ℂ))
  have hchain := jrO (S.disk.map x) S.cQf
    ((bsY hr).2.2.1 (t : ℂ) hKt) hKt
    (d5X p (t : ℂ)) hP hsrc I
  have hPI : orthonormalBasisOneI.repr (I * (I * awh p (t : ℂ))) =
      -P (t : ℂ) := by
    rw [← mul_assoc, I_mul_I, neg_one_mul, map_neg]
    rfl
  change L I = mfderiv (𝓡 3) (𝓡 3) chart (S.disk.map (P (t : ℂ)))
    (mfderivWithin (𝓡 2) (𝓡 3) S.disk.map n7 (P (t : ℂ))
      (orthonormalBasisOneI.repr (I * (I * awh p (t : ℂ))))) at hchain
  rw [hPI, map_neg, map_neg] at hchain
  have hcancel (v : TangentSpace (𝓡 3) (S.disk.map (P (t : ℂ)))) :
      mfderiv (𝓡 3) (𝓡 3) chart.symm (H (t : ℂ))
        (mfderiv (𝓡 3) (𝓡 3) chart (S.disk.map (P (t : ℂ))) v) = v :=
    congrArg (fun A : TangentSpace (𝓡 3) (S.disk.map (P (t : ℂ))) →L[ℝ]
      TangentSpace (𝓡 3) (S.disk.map (P (t : ℂ))) => A v)
      ((mdifferentiable_chart (I := 𝓡 3) (S.disk.map x)).symm_comp_deriv hsrc)
  have k2W : (mfderiv (𝓡 3) (𝓡 3) chart.symm (H (t : ℂ)) (L I) : lQ) =
      -R := by
    have hh := congrArg (fun v : lQ =>
      mfderiv (𝓡 3) (𝓡 3) chart.symm (H (t : ℂ)) v) hchain
    simpa +instances only [map_neg, hcancel] using! hh
  have hpair := (d7 (t : ℂ) hKt).self_of_nhds (kappa (f t)) (L I)
  have hinv : chart.symm (H (t : ℂ)) = S.disk.map (P (t : ℂ)) := chart.left_inv hsrc
  rw [hinv] at hpair
  change gE.inner (H (t : ℂ)) (kappa (f t)) (L I) =
    g.inner (S.disk.map (P (t : ℂ)))
      (mfderiv (𝓡 3) (𝓡 3) chart.symm (H (t : ℂ)) (kappa (f t)))
      (mfderiv (𝓡 3) (𝓡 3) chart.symm (H (t : ℂ)) (L I)) at hpair
  have aT8 : gE.inner (H (t : ℂ)) (kappa (f t)) (L I) =
      -g.inner (S.disk.map (P (t : ℂ))) (W (S.disk.map (P (t : ℂ)))) R := by
    have hh := hpair.trans (congrArg₂ (fun v w : lQ =>
      g.inner (S.disk.map (P (t : ℂ))) v w) k2V k2W)
    simpa +instances only [map_neg] using! hh
  exact ⟨ht.1, ht.2.trans aT8⟩
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric Complex MeasureTheory InnerProductSpace
open scoped Topology ContDiff Manifold Laplacian
namespace PoincareMT.ak2
open atB
def csu (lambda : aW → ℝ) (z : aW) : ℝ :=
  -(∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ (fun w => Real.log (lambda w)) y
    (EuclideanSpace.basisFun (Fin 2) ℝ i)) z
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2
private theorem omr (lambda : aW → ℝ) {z : ℂ}
    (hs : Qo ℝ ∞ (lambda ∘ orthonormalBasisOneI.repr) z)
    (hp : 0 < lambda (orthonormalBasisOneI.repr z)) :
    csu lambda (orthonormalBasisOneI.repr z) =
      -Δ (fun w => Real.log (lambda (orthonormalBasisOneI.repr w))) z / 2 := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let f := fun w : aW => Real.log (lambda w)
  have hc : Qo ℝ ∞ (f ∘ e) z := hs.log hp.ne'
  have hc' : Qo ℝ ∞ (f ∘ e) (e.symm (e z)) := by
    simpa only [e.symm_apply_apply] using hc
  have hreal : Qo ℝ ∞ f (e z) := by
    simpa only [Function.comp_def, e.apply_symm_apply] using
      hc'.comp (e z) e.symm.contDiff.contDiffAt
  have hh := olU f z
  change Δ (f ∘ e) z = Δ f (e z) at hh
  rw [olT (hreal.of_le (WithTop.coe_le_coe.mpr le_top))] at hh
  change -(∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ f y
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) (e z)
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2 = -Δ (f ∘ e) z / 2
  rw [hh]
theorem tTw
    {lambda b5l : aW → ℝ} {p : ℂ} (hp : ‖p‖ = 1)
    {r : ℝ} (hr : 0 < r)
    (hs : Qc ℝ ∞ (lambda ∘ orthonormalBasisOneI.repr) (ball (0 : ℂ) 1))
    (hnon : ∀ w ∈ n7, 0 ≤ lambda w)
    (hfinite : {w : aW | w ∈ n7 ∧ lambda w = 0}.Finite)
    (heq : ∀ z ∈ closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im},
      b5l (orthonormalBasisOneI.repr z) =
        lambda (orthonormalBasisOneI.repr (awh p z)) *
          ‖deriv (awh p) z‖ ^ 2)
    (hlocal : IntegrableOn (csu b5l)
      (orthonormalBasisOneI.repr.symm ⁻¹' (ball (0 : ℂ) r ∩ {z | 0 < z.im})) volume) :
    ∃ V : Set aW, V ∈ 𝓝[n7] (orthonormalBasisOneI.repr p) ∧
      IntegrableOn (csu lambda) V volume := by
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let P := awh p
  let Q := clk p
  let W0 := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  obtain ⟨s, hs0, hleft⟩ := Metric.mem_nhds_iff.mp (k2B hp0)
  let d := min r s / 2
  have hd : 0 < d := half_pos (lt_min hr hs0)
  have hdr : d < r := (half_lt_self (lt_min hr hs0)).trans_le (min_le_left _ _)
  have hds : d < s := (half_lt_self (lt_min hr hs0)).trans_le (min_le_right _ _)
  let W := ball (0 : ℂ) d ∩ {z | 0 < z.im}
  have hW : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hW0 : IsOpen W0 := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have fI9 : W ⊆ W0 := inter_subset_inter (ball_subset_ball hdr.le) Subset.rfl
  have hP : Qj ℂ ∞ P := gsI p
  have hPA (z : ℂ) : AnalyticAt ℂ P z := (hP.differentiable (by simp)).analyticAt z
  have hPn (z : ℂ) : deriv P z ≠ 0 := tQ8 hp0 z
  have hPD (z : ℂ) : Qn P (deriv P z) z :=
    (hP.differentiable (by simp) z).hasDerivAt
  have oms (z : ℂ) (hz : z ∈ W) : Q (P z) = z :=
    hleft ((ball_subset_ball hds.le) hz.1)
  have hinj : InjOn P W := fun z hz w hw hzw => by
    have hh := congrArg Q hzw
    rwa [oms z hz, oms w hw] at hh
  have csv (z : ℂ) (hz : z ∈ W0) : P z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact (h4x hp z).mpr hz.2
  have hPK (z : ℂ) (hz : z ∈ W0) : e (P z) ∈ n7 := by
    rw [n7, mem_closedBall_zero_iff]
    change ‖orthonormalBasisOneI.repr (P z)‖ ≤ 1
    rw [orthonormalBasisOneI.repr.norm_map]
    exact (mem_ball_zero_iff.mp (csv z hz)).le
  let T := {z : ℂ | z ∈ W ∧ lambda (e (P z)) = 0}
  have hT : T.Finite := by
    have himg : ((e ∘ P) '' T).Finite := hfinite.subset (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hPK z (fI9 hz.1), hz.2⟩)
    exact himg.of_finite_image (fun z hz w hw hzw => hinj hz.1 hw.1 (e.injective hzw))
  have hpre : e ⁻¹' (e.symm ⁻¹' W) = W := by
    ext z
    simp only [mem_preimage, e.symm_apply_apply]
  have hL : IntegrableOn (fun z => csu b5l (e z)) W volume := by
    have hh := (orthonormalBasisOneI.measurePreserving_repr.integrableOn_comp_preimage
      e.toHomeomorph.measurableEmbedding).mpr (hlocal.mono_set (preimage_mono fI9))
    change IntegrableOn (fun z => csu b5l (e z))
      (e ⁻¹' (e.symm ⁻¹' W)) volume at hh
    rwa [hpre] at hh
  let G := fun w : ℂ => csu lambda (e w)
  have aqO : IntegrableOn (fun z => |(fderiv ℝ P z).det| • G (P z)) W volume := by
    apply hL.congr
    filter_upwards [ae_restrict_mem hW.measurableSet,
      ae_restrict_of_ae (hT.countable.ae_notMem volume)] with z hz hn
    have hpos : 0 < lambda (e (P z)) :=
      lt_of_le_of_ne (hnon _ (hPK z (fI9 hz)))
        (fun h => hn ⟨hz, h.symm⟩)
    have aq3 := hs.contDiffAt (isOpen_ball.mem_nhds (csv z (fI9 hz)))
    have k2Y : b5l ∘ e =ᶠ[𝓝 z]
        fun w => (lambda ∘ e) (P w) * ‖deriv P w‖ ^ 2 := by
      filter_upwards [hW0.mem_nhds (fI9 hz)] with w hw
      exact heq w ⟨ball_subset_closedBall hw.1, (show 0 < w.im from hw.2).le⟩
    have tTx : Qo ℝ ∞ (fun w => ‖deriv P w‖ ^ 2) z :=
      (((hPA z).deriv.contDiffAt.restrict_scalars ℝ).norm ℝ (hPn z)).pow 2
    have tTz : Qo ℝ ∞ (b5l ∘ e) z :=
      ((aq3.comp z (hP.contDiffAt.restrict_scalars ℝ)).mul tTx)
        |>.congr_of_eventuallyEq k2Y
    have tTA : 0 < b5l (e z) := by
      change 0 < (b5l ∘ e) z
      rw [k2Y.self_of_nhds]
      exact mul_pos hpos (sq_pos_of_pos (norm_pos_iff.mpr (hPn z)))
    have aOs := tSS aq3 hpos (hPA z) (hPn z) k2Y
    change Δ (fun w => Real.log (b5l (orthonormalBasisOneI.repr w))) z =
      ‖deriv P z‖ ^ 2 * Δ (fun w => Real.log (lambda (orthonormalBasisOneI.repr w))) (P z)
      at aOs
    change csu b5l (orthonormalBasisOneI.repr z) = _
    rw [omr b5l tTz tTA,
      tSU (hPD z), abs_of_nonneg (sq_nonneg _)]
    dsimp only [G]
    change _ = _ • csu lambda (orthonormalBasisOneI.repr (P z))
    rw [omr lambda aq3 hpos, aOs]
    simp only [smul_eq_mul]
    ring
  have eL3 (z : ℂ) : Qs P (fderiv ℝ P z) z :=
    ((hP.restrict_scalars ℝ).differentiable (by simp) z).hasFDerivAt
  have a5l : IntegrableOn G (P '' W) volume :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hW.measurableSet
      (fun z _ => (eL3 z).hasFDerivWithinAt) hinj G).mpr
        aqO
  let N := {w : ℂ | w ≠ 0 ∧ ‖Q w‖ < d} ∩ closedBall (0 : ℂ) 1
  have hN : N ∈ 𝓝[closedBall (0 : ℂ) 1] p := by
    have hn : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] p, w ≠ 0 :=
      Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hp0))
        (fun _ h => h)
    have hq : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] p, ‖Q w‖ < d := by
      have hh := (oly hp).eventually
        (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hd))
      simpa only [dist_zero_right, Q] using hh
    filter_upwards [hn, hq, self_mem_nhdsWithin] with w hw hq hwK
    exact ⟨⟨hw, hq⟩, hwK⟩
  have bqs : N ⊆ P '' W ∪ sphere (0 : ℂ) 1 := by
    intro w hw
    have hwle : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw.2
    rcases lt_or_eq_of_le hwle with hlt | h4R
    · left
      have hright : P (Q w) = w := k2y hp0 hw.1.1
      refine ⟨Q w, ⟨mem_ball_zero_iff.mpr hw.1.2, ?_⟩, hright⟩
      apply (h4x hp (Q w)).mp
      change ‖P (Q w)‖ < 1
      rwa [hright]
    · exact Or.inr (by simpa only [mem_sphere, dist_zero_right] using h4R)
  have tTB : IntegrableOn G (sphere (0 : ℂ) 1) volume :=
    IntegrableOn.of_measure_zero (Measure.addHaar_sphere volume (0 : ℂ) 1)
  have hNI : IntegrableOn G N volume := (a5l.union tTB).mono_set bqs
  have hE : Tendsto e.symm (𝓝[n7] (e p)) (𝓝[closedBall (0 : ℂ) 1] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hh : Tendsto e.symm (𝓝[n7] (e p)) (𝓝 (e.symm (e p))) :=
        (e.symm.continuous.tendsto (e p)).mono_left nhdsWithin_le_nhds
      simpa only [e.symm_apply_apply] using hh
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [mem_closedBall_zero_iff]
      change ‖orthonormalBasisOneI.repr.symm w‖ ≤ 1
      rw [orthonormalBasisOneI.repr.symm.norm_map]
      exact mem_closedBall_zero_iff.mp hw
  refine ⟨e.symm ⁻¹' N, hE hN, ?_⟩
  have hh := (orthonormalBasisOneI.measurePreserving_repr_symm.integrableOn_comp_preimage
    e.symm.toHomeomorph.measurableEmbedding).mpr hNI
  change IntegrableOn (G ∘ e.symm) (e.symm ⁻¹' N) volume at hh
  simpa only [Function.comp_def, G, e.apply_symm_apply] using hh
end PoincareMT.ak2
namespace PoincareMT.aAy
open atB ak2
variable {M : Type*} [Qb M] [T2Space M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem tTC
    (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : Qr (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    {x : aW} (hx : ‖x‖ = 1) :
    ∃ V : Set aW, V ∈ 𝓝[n7] x ∧
      IntegrableOn (csu S.aAf) V volume := by
  obtain ⟨gE, DE, r, hr, _hmap, _hsource, _hH, _hHi, _hmetric, hnorm, _heq, hlocal⟩ :=
    S.tTu hinj hsmooth l7 hx
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let p := e.symm x
  let P := awh p
  let H := (chartAt lQ (S.disk.map x)) ∘ S.disk.map ∘ e ∘ P
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let lam := fun z : aW => gE.inner (H (e.symm z))
    (fderivWithin ℝ H K (e.symm z) 1) (fderivWithin ℝ H K (e.symm z) 1)
  have hp : ‖p‖ = 1 := (orthonormalBasisOneI.repr.symm.norm_map x).trans hx
  have xg (z : ℂ) (hz : z ∈ K) :
      lam (e z) = S.aAf (e (P z)) * ‖deriv P z‖ ^ 2 := by
    have hh := hnorm z hz 1
    change gE.inner (H z) (fderivWithin ℝ H K z 1) (fderivWithin ℝ H K z 1) =
      bLu g S.disk.map (e (P z)) * ‖I * P z‖ ^ 2 * ‖(1 : ℂ)‖ ^ 2 at hh
    dsimp only [lam]
    rw [e.symm_apply_apply]
    rw [(d5X p z).deriv]
    simpa +instances only [norm_one, one_pow, mul_one, aAf, bLv,
      bLu, bow] using! hh
  have hh := tTw hp hr S.fI0
    (fun w _ => S.fIZ w) S.jr3 xg hlocal
  change ∃ V : Set aW, V ∈ 𝓝[n7] (e p) ∧
    IntegrableOn (csu S.aAf) V volume at hh
  simpa only [p, e.apply_symm_apply] using hh
theorem tS4 (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : Qr (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0) :
    IntegrableOn (csu S.aAf) n7 volume := by
  have hlocal : LocallyIntegrableOn (csu S.aAf)
      n7 volume := by
    intro x hx
    have hnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    rcases lt_or_eq_of_le hnorm with lU | fq
    · obtain ⟨r, hr, _hsub, hI⟩ :=
        S.omd (mem_ball_zero_iff.mpr lU)
      exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), hI⟩
    · exact S.tTC hinj hsmooth l7 fq
  exact hlocal.integrableOn_isCompact (isCompact_closedBall (0 : aW) 1)
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace Complex
open scoped Topology ContDiff Manifold Laplacian
namespace PoincareMT.ak2
theorem tSN {u : aW → ℝ}
    {U S : Set aW} (hU : IsOpen U) (hS : S.Countable)
    (hu : Qc ℝ 1 u U)
    (hui : ∀ z ∈ U \ S, Qo ℝ 2 u z)
    (x : aW) {R : ℝ} (hR : 0 < R) (hRU : closedBall x R ⊆ U)
    (hL : IntegrableOn (Δ u) (closedBall x R)) :
    (∫ z in closedBall x R, Δ u z) =
      R * ∫ θ in (-Real.pi)..Real.pi,
        fderiv ℝ u (x + R • Proofs.lT.lO θ) (Proofs.lT.lO θ) := by
  let T := (toDual ℝ aW).symm.toContinuousLinearEquiv
  let X : aW → aW := fun z => T (fderiv ℝ u z)
  have hXC : Ql X U := T.continuous.comp_continuousOn
    ((hu.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn)
  have hXi (z : aW) (hz : z ∈ ball x R \ S) : Qo ℝ 1 X z :=
    T.contDiff.contDiffAt.comp z
      ((hui z ⟨hRU (ball_subset_closedBall hz.1), hz.2⟩).fderiv_right
        (m := 1) (by norm_num))
  have hdiv (z : aW) (hz : z ∈ ball x R \ S) :
      (∑ i : Fin 2, inner ℝ (fderiv ℝ X z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) = Δ u z := by
    have hd := ((hui z ⟨hRU (ball_subset_closedBall hz.1), hz.2⟩).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by simp)
    have h := T.hasFDerivAt.comp z hd.hasFDerivAt
    change HasFDerivAt X _ z at h
    rw [h.fderiv, laplacian_eq_iteratedFDeriv_orthonormalBasis u
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simp only [ContinuousLinearMap.comp_apply, T, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, toDual_symm_apply, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h := tSt X (Δ u) S hS x hR
    (hXC.mono hRU) hXi hL hdiv
  simpa only [X, T, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    toDual_symm_apply] using h
end PoincareMT.ak2
namespace PoincareMT.aAy
open ak2
variable {M : Type*} [Qb M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
theorem tSg (S : aAy g connection gamma) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let G := fun z : aW => -(∑ i : Fin 2, fderiv ℝ (fun y =>
      fderiv ℝ (fun w => Real.log (S.aAf w)) y
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2
    ∃ (B : Finset ℂ) (m : ℂ → ℕ) (v : aW → ℝ),
      (∀ z, z ∈ B ↔ z ∈ ball (0 : ℂ) 1 ∧ S.aAf (e z) = 0) ∧
      ContDiffOn ℝ 1 v (ball (0 : aW) 1) ∧
      (∀ z ∈ ball (0 : aW) 1, e.symm z ∉ B →
        v z = Real.log (S.aAf z) / 2 -
          ∑ a ∈ B, (m a : ℝ) * Real.log ‖z - e a‖) ∧
      ∀ R : ℝ, 0 < R → R < 1 →
        IntegrableOn G (closedBall (0 : aW) R) ∧
        (∫ z in closedBall (0 : aW) R, G z) =
          -R * ∫ θ in (-Real.pi)..Real.pi,
            fderiv ℝ v (R • Proofs.lT.lO θ) (Proofs.lT.lO θ) := by
  classical
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let U := ball (0 : aW) 1
  let G := fun z : aW => -(∑ i : Fin 2, fderiv ℝ (fun y =>
    fderiv ℝ (fun w => Real.log (S.aAf w)) y
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) / 2
  obtain ⟨B, m, u, hB, hu, hui, heq, _hfactors⟩ := S.tRq
  let E : Set aW := e.symm ⁻¹' (B : Set ℂ)
  let v : aW → ℝ := u ∘ e.symm
  have hE : E.Finite := B.finite_toSet.preimage e.symm.injective.injOn
  have hEC : IsClosed E := B.finite_toSet.isClosed.preimage e.symm.continuous
  have hmap (z : aW) (hz : z ∈ U) : e.symm z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    change ‖orthonormalBasisOneI.repr.symm z‖ < 1
    rw [orthonormalBasisOneI.repr.symm.norm_map]
    exact mem_ball_zero_iff.mp hz
  have hv : ContDiffOn ℝ 1 v U := hu.comp e.symm.contDiff.contDiffOn hmap
  have hvi : ContDiffOn ℝ ∞ v (U \ E) := hui.comp e.symm.contDiff.contDiffOn
    (fun z hz => ⟨hmap z hz.1, hz.2⟩)
  have hVE : IsOpen (U \ E) := isOpen_ball.sdiff hEC
  have oA (z : aW) (hz : z ∈ U) (hne : e.symm z ∉ B) :
      v z = Real.log (S.aAf z) / 2 -
        ∑ a ∈ B, (m a : ℝ) * Real.log ‖z - e a‖ := by
    have hh := heq (e.symm z) (hmap z hz) hne
    change u (e.symm z) = Real.log (S.aAf (e (e.symm z))) / 2 -
      ∑ a ∈ B, (m a : ℝ) * Real.log ‖e.symm z - a‖ at hh
    rw [e.apply_symm_apply] at hh
    have hn (a : ℂ) : ‖e.symm z - a‖ = ‖z - e a‖ := by
      have h := orthonormalBasisOneI.repr.norm_map (e.symm z - a)
      change ‖e (e.symm z - a)‖ = ‖e.symm z - a‖ at h
      simpa only [map_sub, e.apply_symm_apply] using h.symm
    change u (e.symm z) = _
    simpa only [hn] using hh
  have hsmooth (z : aW) (hz : z ∈ U) : ContDiffAt ℝ ∞ S.aAf z := by
    apply e.contDiffAt_comp_iff.mp
    exact S.fI0.contDiffAt (isOpen_ball.mem_nhds (hmap z hz))
  have aOs (z : aW) (hz : z ∈ U \ E) : Δ v z = -G z := by
    have hp : 0 < S.aAf z := by
      apply lt_of_le_of_ne (S.fIZ z)
      intro hzero
      apply hz.2
      exact (hB (e.symm z)).mpr ⟨hmap z hz.1, by
        change S.aAf (e (e.symm z)) = 0
        simpa only [e.apply_symm_apply] using hzero.symm⟩
    have hlog : ContDiffAt ℝ 2 (fun w => Real.log (S.aAf w)) z :=
      ((hsmooth z hz.1).log hp.ne').of_le (WithTop.coe_le_coe.mpr le_top)
    have hne (a : ℂ) (ha : a ∈ B) : z ≠ e a := by
      intro tSO
      apply hz.2
      change e.symm z ∈ B
      simpa only [tSO, e.symm_apply_apply] using ha
    have hlocal : v =ᶠ[𝓝 z] fun w => (1 / 2 : ℝ) * Real.log (S.aAf w) -
        ∑ a ∈ B, (m a : ℝ) * Real.log ‖w - e a‖ := by
      filter_upwards [hVE.mem_nhds hz] with w hw
      rw [oA w hw.1 hw.2]
      ring
    rw [tRI B e (fun a => (m a : ℝ)) hlog hne hlocal,
      olT hlog]
    dsimp only [G]
    ring
  have jsd : LocallyIntegrableOn G U := by
    intro z hz
    obtain ⟨r, hr, _hsub, hL⟩ := S.omd hz
    exact ⟨ball z r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr), hL⟩
  refine ⟨B, m, v, hB, hv, oA, ?_⟩
  intro R hR hR1
  have hRU : closedBall (0 : aW) R ⊆ U := closedBall_subset_ball hR1
  have hGR : IntegrableOn G (closedBall (0 : aW) R) :=
    jsd.integrableOn_compact_subset hRU (isCompact_closedBall 0 R)
  have hAE : (Δ v) =ᵐ[volume.restrict (closedBall (0 : aW) R)] fun z => -G z := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (hE.countable.ae_notMem volume)] with z hz hn
    exact aOs z ⟨hRU hz, hn⟩
  have hVL : IntegrableOn (Δ v) (closedBall (0 : aW) R) := hGR.neg.congr hAE.symm
  have ome := tSN isOpen_ball hE.countable hv
    (fun z hz => ((hvi.contDiffAt (hVE.mem_nhds hz)).of_le
      (WithTop.coe_le_coe.mpr le_top))) 0 hR hRU hVL
  rw [integral_congr_ae hAE, integral_neg] at ome
  simp only [zero_add] at ome
  refine ⟨hGR, ?_⟩
  linarith
end PoincareMT.aAy
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Complex Metric
open scoped Topology ContDiff
namespace PoincareMT.ak2
open amO atB
theorem tSn
    {lambda b5l : ℂ → ℝ} {p z : ℂ} (hp : ‖p‖ = 1)
    (aaY : Qu ℝ lambda (awh p z))
    (hne : lambda (awh p z) ≠ 0)
    (heq : b5l =ᶠ[𝓝 z] fun w =>
      lambda (awh p w) * ‖I * awh p w‖ ^ 2) :
    -fderiv ℝ (fun w => Real.log (b5l w)) z I / 2 =
      fderiv ℝ (fun w => Real.log (lambda w))
        (awh p z) (awh p z) / 2 + 1 := by
  let P := awh p
  have hP := (d5X p z).hasFDerivAt.restrictScalars ℝ
  have hPI : fderiv ℝ P z I = -P z := by
    rw [hP.fderiv]
    change I * (I * P z) = -P z
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  have iJ : ∀ᶠ w in 𝓝 z, lambda (P w) ≠ 0 :=
    (aaY.continuousAt.comp hP.continuousAt).eventually_ne hne
  have hB8 : (fun w => Real.log (b5l w)) =ᶠ[𝓝 z]
      fun w => Real.log (lambda (P w)) - 2 * w.im := by
    filter_upwards [heq, iJ] with w hw hn
    rw [hw, norm_mul, norm_I, one_mul, fIU hp,
      Real.log_mul hn (pow_ne_zero 2 (Real.exp_ne_zero _)), Real.log_pow, Real.log_exp]
    change Real.log (lambda (P w)) + (2 : ℝ) * -w.im = _
    ring
  have hD := ((aaY.log hne).hasFDerivAt.comp z hP.differentiableAt.hasFDerivAt).sub
    (Complex.imCLM.hasFDerivAt.const_mul (2 : ℝ))
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) hD.fderiv
  change fderiv ℝ (fun w => Real.log (lambda (P w)) - 2 * w.im) z I = _ at hv
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    Complex.imCLM_apply, I_im, mul_one] at hv
  dsimp only [P] at hPI
  rw [hPI, map_neg] at hv
  rw [hB8.fderiv_eq]
  linarith only [hv]
theorem tSo {n : ℕ}
    {g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))}
    (D : aO g) (m : ℕ)
    {H : ℂ → EuclideanSpace ℝ (Fin n)} {Q : ℂ → Fin n → ℂ}
    {lambda : ℂ → ℝ} {p z : ℂ} (hp : ‖p‖ = 1) (hz : 0 < z.im)
    (hH : ContDiffAt ℝ ∞ H z) (hQ : DifferentiableAt ℝ Q z) (bb6 : Q z ≠ 0)
    (aaY : DifferentiableAt ℝ lambda (awh p z))
    (xg : ∀ᶠ w in 𝓝 z, amD H w = w ^ m • Q w)
    (hnorm : ∀ᶠ w in 𝓝 z, ∀ v : ℂ,
      g.inner (H w) (fderiv ℝ H w v) (fderiv ℝ H w v) =
        lambda (awh p w) * ‖I * awh p w‖ ^ 2 * ‖v‖ ^ 2) :
    let F := fun w => bdK (g.jd (H w)) (Q w)
    fderiv ℝ (fun w => Real.log (lambda w))
        (awh p z) (awh p z) / 2 ≤
      g.inner (H z) (awK D H (fun w => (F w).1) z 1)
        (F z).2 - 1 := by
  let b5l := fun w => g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w 1)
  have abP : ∀ᶠ w in 𝓝 z,
      g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w 1) =
        g.inner (H w) (fderiv ℝ H w I) (fderiv ℝ H w I) ∧
      g.inner (H w) (fderiv ℝ H w 1) (fderiv ℝ H w I) = 0 := by
    filter_upwards [hnorm] with w hw
    have h1 := hw 1
    have hI := hw I
    have hsum := hw (1 + I)
    have tSp : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply]
    simp only [norm_one, norm_I, one_pow, mul_one] at h1 hI
    rw [tSp, map_add] at hsum
    simp only [map_add, add_apply] at hsum
    rw [g.symm (H w) (fderiv ℝ H w I) (fderiv ℝ H w 1)] at hsum
    exact ⟨h1.trans hI.symm, by linarith⟩
  have heq : b5l =ᶠ[𝓝 z] fun w =>
      lambda (awh p w) * ‖I * awh p w‖ ^ 2 := by
    filter_upwards [hnorm] with w hw
    simpa only [norm_one, one_pow, mul_one] using hw 1
  have hzne : z ≠ 0 := by
    intro h
    simp only [h, zero_im, lt_self_iff_false] at hz
  have h4H : amD H z ≠ 0 := by
    rw [xg.self_of_nhds]
    exact smul_ne_zero (pow_ne_zero m hzne) bb6
  have hpos : 0 < b5l z := by
    have hh := eL0 (g.jd (H z))
      (g.pos (H z)) h4H
      (by simpa +instances only [(b97 H z).1,
        (b97 H z).2] using! abP.self_of_nhds.1.symm)
    simpa +instances only [b5l, (b97 H z).1] using! hh
  have hne : lambda (awh p z) ≠ 0 := by
    intro h
    have he : b5l z =
        lambda (awh p z) * ‖I * awh p z‖ ^ 2 := heq.self_of_nhds
    rw [he, h, zero_mul] at hpos
    exact (lt_irrefl 0) hpos
  have ads := tSn hp aaY hne heq
  have aeS := (tSq D m hz hH hQ bb6 xg abP).2
  dsimp only at aeS ⊢
  linarith only [ads, aeS]
end PoincareMT.ak2
namespace PoincareMT.aAy
open amO atB ak2 MeasureTheory
open scoped Manifold
variable {M : Type*} [Qb M] [T2Space M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {connection : aO g}
  {gamma : yW (M := M)}
set_option maxHeartbeats 1200000 in
theorem tSr (S : aAy g connection gamma)
    (hinj : Function.Injective (gamma : q9 → M))
    (hsmooth : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (gamma ∘ al7))
    (l7 : ∀ s : ℝ, jV (n := 3) (gamma ∘ al7) s ≠ 0)
    {x : aW} (hx : ‖x‖ = 1) :
    let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
    let p := e.symm x
    let chart := chartAt lQ (S.disk.map x)
    let P := e ∘ awh p
    let H := chart ∘ S.disk.map ∘ P
    ∃ (gE : RiemannianMetric 3 lQ) (DE : aO gE)
      (r : ℝ) (m : ℕ) (Q : ℂ → Fin 3 → ℂ), 0 < r ∧ Even m ∧
      let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
      let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
      let F := fun z => bdK (gE.jd (H z)) (Q z)
      MapsTo P K n7 ∧ MapsTo (S.disk.map ∘ P) K chart.source ∧
      ContDiffOn ℝ 1 H K ∧ ContDiffOn ℝ ∞ H W ∧
      (∀ z ∈ K, ∀ᶠ y in 𝓝 (H z), ∀ a b : lQ,
        gE.inner y a b = g.inner (chart.symm y)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y a)
          (mfderiv (𝓡 3) (𝓡 3) chart.symm y b)) ∧
      (∀ z ∈ K, ∀ v : ℂ,
        gE.inner (H z) (fderivWithin ℝ H K z v) (fderivWithin ℝ H K z v) =
          bLu g S.disk.map (P z) *
            ‖I * awh p z‖ ^ 2 * ‖v‖ ^ 2) ∧
      ContinuousOn Q K ∧ ContDiffOn ℝ 1 Q W ∧
      (∀ z ∈ K, Q z ≠ 0) ∧
      (∀ z ∈ K, aEQ H r z = z ^ m • Q z) ∧
      ContinuousOn F K ∧ ContDiffOn ℝ 1 F W ∧
      (∀ z ∈ K, gE.inner (H z) (F z).1 (F z).1 = 1 ∧
        gE.inner (H z) (F z).1 (F z).2 = 0 ∧
        gE.inner (H z) (F z).2 (F z).2 = 1) ∧
      MemLp (fun z => fderiv ℝ F z 1) 2 (volume.restrict W) ∧
      MemLp (fun z => fderiv ℝ F z I) 2 (volume.restrict W) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ w ∈ K,
        ‖F z - F w‖ ≤ C * Real.sqrt ‖z - w‖) ∧
      ∀ z ∈ W,
        fderiv ℝ (fun w => Real.log (S.aAf (e w)))
            (awh p z) (awh p z) / 2 ≤
          gE.inner (H z) (awK DE H (fun w => (F w).1) z 1)
            (F z).2 - 1 := by
  obtain ⟨gE, DE, r, m, Q, hr, hm, hP, hsource, hH, hHi, hg, hn, _heq,
      hQc, hQi, bb6, hf, hFc, hFi, k2M, hF1, hFI, aru⟩ :=
    S.tSs hinj hsmooth l7 hx
  refine ⟨gE, DE, r, m, Q, hr, hm, hP, hsource, hH, hHi, hg, hn,
    hQc, hQi, bb6, hf, hFc, hFi, k2M, hF1, hFI, aru, ?_⟩
  let e := orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let p := e.symm x
  let P := e ∘ awh p
  let H := (chartAt lQ (S.disk.map x)) ∘ S.disk.map ∘ P
  let K := closedBall (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  let W := ball (0 : ℂ) r ∩ {z | 0 < z.im}
  have hp : ‖p‖ = 1 := by
    change ‖orthonormalBasisOneI.repr.symm x‖ = 1
    rw [orthonormalBasisOneI.repr.symm.norm_map, hx]
  have hW : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hWK : W ⊆ K := fun z hz =>
    ⟨ball_subset_closedBall hz.1, (show 0 < z.im from hz.2).le⟩
  intro z hz
  have cd4 : awh p z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((h4x hp z).mpr hz.2)
  apply tSo DE m hp hz.2
    (hHi.contDiffAt (hW.mem_nhds hz))
    ((hQi.contDiffAt (hW.mem_nhds hz)).differentiableAt one_ne_zero) (bb6 z (hWK hz))
    ((S.fI0.contDiffAt
      (isOpen_ball.mem_nhds cd4)).differentiableAt (by simp))
  · filter_upwards [hW.mem_nhds hz] with w hw
    have hh := hf w (hWK hw)
    simp only [aEQ, fderivWithin_of_mem_nhds (dzH hw)] at hh
    exact hh
  · filter_upwards [hW.mem_nhds hz] with w hw
    intro v
    have hh := hn w (hWK hw) v
    rw [fderivWithin_of_mem_nhds (dzH hw)] at hh
    simpa +instances only [aAf, bLv, bLu,
      bow, Function.comp_apply, e, p, P, H] using! hh
end PoincareMT.aAy
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.aqW
theorem tWG {g : Qa ℝ (Fin 3) → ℝ}
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : AbsolutelyContinuousOnInterval v (-Real.pi) Real.pi)
    (hper : v (-Real.pi) = v Real.pi)
    (hg : Qc ℝ 1 g (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (hinc : ∀ t ∈ Icc (-Real.pi) Real.pi, ∀ u ∈ Icc (-Real.pi) Real.pi,
      v u - v t = ∫ θ in t..u, d θ)
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ g y‖ ≤ K)
    (x : aW) (test : aW → ℝ) (ht : Qj ℝ 1 test) (i : Fin 2) :
    IntegrableOn (fun z => aTu g r v0 v d x i z * test z +
        aYN g r v0 v x z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) (closedBall x r) ∧
      (∫ z in closedBall x r, aTu g r v0 v d x i z * test z +
        aYN g r v0 v x z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        r * ∫ θ in (-Real.pi)..Real.pi,
          g (v θ) * test (ad2 x (r, θ)) * Proofs.lT.lO θ i := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hvc : Ql v (Icc (-Real.pi) Real.pi) := by
    simpa only [uIcc_of_le hπ] using hv.continuousOn
  have hL := k3s hr hρ hK hvc hg h0 hvb hd hD x
  let : IsFiniteMeasure (volume.restrict (closedBall x r)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall x r).measure_lt_top.ne
  have h1 : IntegrableOn (aTu g r v0 v d x i) (closedBall x r) :=
    (hL.2 i).integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have h0L : IntegrableOn (aYN g r v0 v x) (closedBall x r) :=
    hL.1.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hdt : Qk (fun z =>
      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
    (ht.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨(h1.mul_continuousOn ht.continuous.continuousOn (isCompact_closedBall x r)).add
    (h0L.mul_continuousOn hdt.continuousOn (isCompact_closedBall x r)), ?_⟩
  rw [jsI]
  calc
    _ = ∫ p in Ioc (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
          g (asZ r v0 v p.1 p.2) *
            fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
      apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
      intro p hp
      have hpt : p ∈ polarCoord.target := ⟨hp.1.1, hp.2⟩
      simp only [fJe g r v0 v d x i hpt,
        jsC g r v0 v x hpt]
    _ = ∫ p in Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi,
        p.1 * (aW4 g r v0 v d p.1 p.2 i * test (ad2 x p) +
          g (asZ r v0 v p.1 p.2) *
            fderiv ℝ test (ad2 x p) (EuclideanSpace.basisFun (Fin 2) ℝ i)) :=
      setIntegral_congr_set (Measure.set_prod_ae_eq
        (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)) (Ioo_ae_eq_Icc (α := ℝ) (μ := volume)))
    _ = _ := tW5 hr hρ hK hv hper hg h0 hvb hd hinc hD x test ht i
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT.aqW
theorem tXn {M : Type u} [Qb M]
    [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (e : M → Qa ℝ (Fin N))
    (he : Qr (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p (w : Qa ℝ (Fin N)), aTv g e p w w ≤ C * ‖w‖ ^ 2)
    (P : Qa ℝ (Fin 3) → M)
    {v d : ℝ → Qa ℝ (Fin 3)} {v0 : Qa ℝ (Fin 3)}
    {r ρ K : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hv : Ql v (Icc (-Real.pi) Real.pi))
    (hg : Qc ℝ 1 (e ∘ P) (ball 0 (2 * ρ)))
    (h0 : v0 ∈ closedBall 0 ρ)
    (hvb : MapsTo v (Icc (-Real.pi) Real.pi) (closedBall 0 ρ))
    (hd : MemLp d 2 (volume.restrict (Icc (-Real.pi) Real.pi)))
    (hD : ∀ y ∈ closedBall (0 : Qa ℝ (Fin 3)) ρ, ‖fderiv ℝ (e ∘ P) y‖ ≤ K)
    (x : aW) :
    IntegrableOn (axJ g e (aYN P r v0 v x)
      (aTu (e ∘ P) r v0 v d x)) (closedBall x r) ∧
    (∫ z in closedBall x r,
      axJ g e (aYN P r v0 v x)
        (aTu (e ∘ P) r v0 v d x) z) ≤
      (C * K ^ 2 / 4) * ∫ θ in Icc (-Real.pi) Real.pi, (‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2) := by
  let q := aYN P r v0 v x
  let D := aTu (e ∘ P) r v0 v d x
  have hL := k3s hr hρ hK hv hg h0 hvb hd hD x
  have hE : IntegrableOn (axJ g e q D) (closedBall x r) :=
    gs1 g e he hinj hemb compact hL.1.1 hL.2
  have hS : IntegrableOn (fun z => ∑ i : Fin 2, ‖D i z‖ ^ 2) (closedBall x r) := by
    apply integrable_finsetSum
    intro i _
    exact (memLp_two_iff_integrable_sq_norm (hL.2 i).1).mp (hL.2 i)
  have hpoint (z : aW) :
      axJ g e q D z ≤ (C / 2) * ∑ i : Fin 2, ‖D i z‖ ^ 2 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbound (q z) (D i z))
    rw [← Finset.mul_sum] at h
    unfold axJ
    nlinarith only [h]
  refine ⟨hE, ?_⟩
  calc
    _ ≤ ∫ z in closedBall x r, (C / 2) * ∑ i : Fin 2, ‖D i z‖ ^ 2 :=
      integral_mono_ae hE (hS.const_mul (C / 2)) (ae_of_all _ hpoint)
    _ = (C / 2) * ∫ z in closedBall x r, ∑ i : Fin 2, ‖D i z‖ ^ 2 := integral_const_mul _ _
    _ ≤ (C / 2) * ((K ^ 2 / 2) *
        ∫ θ in Icc (-Real.pi) Real.pi, (‖v θ - v0‖ ^ 2 + ‖d θ‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (tXE hr hρ hK hv hg h0 hvb hd hD x) (by positivity)
    _ = _ := by ring
end PoincareMT.aqW
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [Qe lQ M]
  [Qg (𝓡 3) ∞ M] {N : ℕ}
private theorem tZQ (g : RiemannianMetric 3 M)
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M} (F : awE e γ) :
    0 ≤ F.energy g := by
  apply integral_nonneg
  intro z
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact Finset.sum_nonneg fun i _ => h5w g e (F.value z) _
private theorem tZR (g : RiemannianMetric 3 M)
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M} (F : awE e γ)
    (he : Qr (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    {c C : ℝ} (hb : ∀ p (v : Qa ℝ (Fin N)),
      c * ‖v‖ ^ 2 ≤ aTv g e p v v ∧
        aTv g e p v v ≤ C * ‖v‖ ^ 2) :
    (c / 2) * (‖F.derivative 0‖ ^ 2 + ‖F.derivative 1‖ ^ 2) ≤ F.energy g := by
  have hi (i : Fin 2) : Integrable (fun z => ‖F.derivative i z‖ ^ 2)
      (volume.restrict n7) := (Lp.memLp (F.derivative i)).norm.integrable_sq
  have hbound := integral_mono
    ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul (c / 2))
    (F.boa g he hinj hemb compact)
    (fun z => (fJl g e hb F.value
      (fun i z => F.derivative i z) z).1)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i] at hbound
  simp only [← Lp.dzQ, Fin.sum_univ_two] at hbound
  exact hbound
theorem tZS (g : RiemannianMetric 3 M)
    {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
    (he : Qr (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e) (compact : Qf (univ : Set M))
    (hγ : Qk γ) (fJs : Function.Injective (e ∘ γ))
    {a b c : q9} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (F0 : awE e γ) (hF0 : F0.Normalized a b c) :
    ∃ G : awE e γ, G.eqo g a b c := by
  classical
  let S : Set ℝ := {x | ∃ F : awE e γ, F.Normalized a b c ∧ F.energy g = x}
  have hS : S.Nonempty := ⟨F0.energy g, F0, hF0, rfl⟩
  have cYx : BddBelow S := ⟨0, by
    rintro x ⟨F, _hF, rfl⟩
    exact tZQ g F⟩
  obtain ⟨v, tZT, bOj, bE0⟩ := exists_seq_tendsto_sInf hS cYx
  choose F b0E hFE using bE0
  have zQ : Tendsto (fun n => (F n).energy g) atTop (𝓝 (sInf S)) := by
    simpa only [hFE] using bOj
  obtain ⟨k, C, hk, _hC, d7⟩ := eqk g e he hinj compact
  let K := 2 * max (v 0) 0 / k
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hv0 : v 0 ≤ k * K / 2 := by
    dsimp only [K]
    have heq : k * (2 * max (v 0) 0 / k) / 2 = max (v 0) 0 := by field_simp
    rw [heq]
    exact le_max_left _ _
  have hd (n : ℕ) (i : Fin 2) : ‖(F n).derivative i‖ ≤ K + 1 := by
    have hc0 := tZR g (F n) he hinj hemb compact d7
    have he0 : (F n).energy g ≤ v 0 := by rw [hFE]; exact tZT (Nat.zero_le n)
    have hsum : ‖(F n).derivative i‖ ^ 2 ≤
        ‖(F n).derivative 0‖ ^ 2 + ‖(F n).derivative 1‖ ^ 2 := by
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    have hiK : ‖(F n).derivative i‖ ^ 2 ≤ K := by nlinarith
    nlinarith [norm_nonneg ((F n).derivative i)]
  obtain ⟨σ, G, hσ, hG, awx, aaj, _hboundary⟩ :=
    tZU F compact he.continuous hγ fJs hab hac hbc b0E
      (by positivity : 0 ≤ K + 1) hd
  have hmin : G.energy g ≤ sInf S := tZH g he hinj hemb compact
    (fun n => F (σ n)) G awx (fun n i => hd (σ n) i) aaj
    (zQ.comp hσ.tendsto_atTop)
  refine ⟨G, hG, fun Q hQ => hmin.trans ?_⟩
  exact csInf_le cYx ⟨Q, hQ, rfl⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aKP
def jt7 {k : ℕ} (i : Fin k) : (Fin (k * 3) → ℝ) ≃L[ℝ]
    lQ × ({j : Fin k // j ≠ i} → Fin 3 → ℝ) :=
  let e : (Fin (k * 3) → ℝ) ≃ₗ[ℝ]
      (Fin 3 → ℝ) × ({j : Fin k // j ≠ i} → Fin 3 → ℝ) :=
    { toEquiv := ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl ℝ)).trans
        (Equiv.curry (Fin k) (Fin 3) ℝ)).trans (Equiv.funSplitAt i (Fin 3 → ℝ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv.trans
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ _))
theorem t8C {k : ℕ} (i : Fin k) (u : Fin 3 → ℝ) :
    jt7 i (cQn i u) = (WithLp.toLp 2 u, 0) := by
  apply Prod.ext
  · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).injective
    ext j
    change (if (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = i then
      ContinuousLinearMap.proj (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 else 0) u = u j
    rw [finProdFinEquiv.symm_apply_apply]
    simp
  · ext j l
    change (if (finProdFinEquiv.symm (finProdFinEquiv (j.1, l))).1 = i then
      ContinuousLinearMap.proj (finProdFinEquiv.symm (finProdFinEquiv (j.1, l))).2 else 0) u = 0
    rw [finProdFinEquiv.symm_apply_apply]
    simp [j.2]
theorem t8D {k : ℕ} (i : Fin k) (u : lQ) :
    (jt7 i).symm (u, 0) = cQn i u.ofLp := by
  apply (jt7 i).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, t8C]
set_option maxHeartbeats 800000 in
theorem t8E {k : ℕ} (i : Fin k)
    (Q : (Fin (k * 3) → ℝ) × lQ → lQ)
    (w : (Fin (k * 3) → ℝ) × lQ)
    (hQ : Qo ℝ 1 Q w) (hw : Q w = 0)
    (aPN : Function.Bijective
      ((fderiv ℝ (fun p => Q (p, w.2)) w.1).comp (cQn i))) :
    ∃ (U : Set (Fin (k * 3) → ℝ)) (W : Set ((Fin (k * 3) → ℝ) × lQ))
        (phi : (Fin (k * 3) → ℝ) → (Fin (k * 3) → ℝ) × lQ)
        (coordinate : (Fin (k * 3) → ℝ) × lQ → (Fin (k * 3) → ℝ)),
      IsOpen U ∧ IsOpen W ∧ w ∈ W ∧ Qc ℝ 1 phi U ∧ Qk coordinate ∧
      (∀ v ∈ U, Q (phi v) = 0 ∧ coordinate (phi v) = v) ∧
      (∀ z ∈ W, Q z = 0 → coordinate z ∈ U ∧ phi (coordinate z) = z) := by
  let e := jt7 i
  let T := e.symm.prodCongr (ContinuousLinearEquiv.refl ℝ lQ)
  let v := (e w.1, w.2)
  have hTv : T v = w := by simp [T, v]
  have hQt : Qo ℝ 1 (Q ∘ T) v := by
    apply (hTv ▸ hQ).comp v T.contDiff.contDiffAt
  have hderiv : fderiv ℝ (Q ∘ T) v = (fderiv ℝ Q w).comp T.toContinuousLinearMap := by
    have t8F : Qs Q (fderiv ℝ Q w) (T v) := by
      rw [hTv]
      exact hQ.differentiableAt_one.hasFDerivAt
    exact (t8F.comp v T.hasFDerivAt).fderiv
  have u7 : fderiv ℝ (fun p => Q (p, w.2)) w.1 = (fderiv ℝ Q w).comp
      ((ContinuousLinearMap.id ℝ (Fin (k * 3) → ℝ)).prod
        (0 : (Fin (k * 3) → ℝ) →L[ℝ] lQ)) := by
    simpa +instances only [Function.comp_def, Prod.eta, id_eq] using!
      (hQ.differentiableAt_one.hasFDerivAt.comp w.1
        ((hasFDerivAt_id (𝕜 := ℝ) w.1).prodMk (hasFDerivAt_const w.2 w.1))).fderiv
  have hcol (u : lQ) :
      fderiv ℝ (Q ∘ T) v ((u, 0), 0) =
        (fderiv ℝ (fun p => Q (p, w.2)) w.1) (cQn i u.ofLp) := by
    rw [hderiv, u7]
    change fderiv ℝ Q w (e.symm (u, 0), 0) = _
    rw [t8D]
    rfl
  have hBt : Function.Bijective
      (fun u : lQ => fderiv ℝ (Q ∘ T) v ((u, 0), 0)) := by
    rw [funext hcol]
    exact aPN.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).bijective
  obtain ⟨U, W, phi, hU, hW, hvW, jw, yI, wL⟩ :=
    t8G (Q ∘ T) v hQt (by simpa only [Function.comp_apply, hTv] using hw) hBt
  let coordinate (z : (Fin (k * 3) → ℝ) × lQ) := e.symm (z.2, (e z.1).2)
  have hc : Qk coordinate := e.symm.continuous.comp
    (continuous_snd.prodMk ((e.continuous.comp continuous_fst).snd))
  refine ⟨e ⁻¹' U, T.symm ⁻¹' W, T ∘ phi ∘ e, coordinate,
    hU.preimage e.continuous, hW.preimage T.symm.continuous, ?_,
    T.contDiff.contDiffOn.comp (jw.comp e.contDiff.contDiffOn (fun _ hz => hz))
      (fun _ _ => mem_univ _), hc, ?_, ?_⟩
  · change T.symm w ∈ W
    have heq : T.symm w = v := by simp [T, v]
    exact heq ▸ hvW
  · intro u hu
    obtain ⟨hzero, hinv⟩ := yI (e u) hu
    refine ⟨hzero, ?_⟩
    change e.symm ((phi (e u)).2, (e (e.symm (phi (e u)).1)).2) = u
    rw [ContinuousLinearEquiv.apply_symm_apply, hinv, ContinuousLinearEquiv.symm_apply_apply]
  · intro z hz hzero
    have hzt : (Q ∘ T) (T.symm z) = 0 := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hzero
    obtain ⟨hmem, heq⟩ := wL (T.symm z) hz hzt
    have cZv : e (coordinate z) = ((T.symm z).2, (T.symm z).1.2) := by
      simp [coordinate, T]
    refine ⟨?_, ?_⟩
    · change e (coordinate z) ∈ U
      exact cZv ▸ hmem
    · change T (phi (e (coordinate z))) = z
      rw [cZv, heq, ContinuousLinearEquiv.apply_symm_apply]
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aKP
local notation "ang" => (fun x : ℝ =>
  (Subtype.mk (Proofs.lT.lO x) (Proofs.lT.amC x) : q9))
def dPE (z : lQ) : (q9 × q9) × ℝ :=
  ((ang (z 0), ang (z 1)), z 2)
theorem osh : IsOpenQuotientMap dPE := by
  have osi : IsOpenQuotientMap ang := by
    refine ⟨gtI,
      Proofs.lT.aDi.continuous.subtype_mk _, ?_⟩
    intro U hU
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← jub x]
    exact image_mem_map (hU.mem_nhds hx)
  let A : lQ →L[ℝ] (ℝ × ℝ) × ℝ :=
    ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)).prod (EuclideanSpace.proj 2)
  have hinj : Function.Injective A := by
    intro z w h
    have h0 := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) h
    have h1 := congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.2) h
    have h2 := congrArg (fun v : (ℝ × ℝ) × ℝ => v.2) h
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hsurj : Function.Surjective A := by
    rintro ⟨⟨x, y⟩, t⟩
    exact ⟨WithLp.toLp 2 ![x, y, t], rfl⟩
  let e : lQ ≃L[ℝ] (ℝ × ℝ) × ℝ := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  exact ((osi.prodMap osi).prodMap IsOpenQuotientMap.id).comp
    e.toHomeomorph.isOpenQuotientMap
variable {M : Type u} [Qb M] [Qe lQ M]
  [Qg (𝓡 3) ∞ M] {a b : ℝ} {F : bY 3 M (Icc a b)} {J : Set ℝ}
private theorem t8R (C : bFj F J) (hJ : IsOpen J) :
    Ql (fun z : q9 × ℝ => C.loops z.2 z.1) (univ ×ˢ J) := by
  let Gamma : ℝ → ℝ → yW (M := M) := fun _ => C.loops
  have ahj : Qi 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡 3) 1
      (fun z => qo (Gamma z.1.2 z.2) z.1.1) ((univ ×ˢ univ) ×ˢ J) :=
    (C.aoa.of_le (by simp)).comp
      (contDiff_fst.fst.prodMk contDiff_snd).contMDiff.contMDiffOn
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  have hc := t8S Gamma univ J isOpen_univ hJ ahj
  exact hc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
    (fun z hz => ⟨⟨mem_univ _, mem_univ (0 : ℝ)⟩, hz.2⟩)
variable [T2Space M] [CompactSpace M]
set_option maxHeartbeats 1000000 in
theorem t8M (C : bFj F J)
    (hJ : IsOpen J) (K : Set ℝ) (hK : Qf K) (hKJ : K ⊆ J)
    (rho : ℝ) (jD : 0 < rho) :
    ∃ (k : ℕ) (d : Fin k → ℝ) (beta : Fin k → aW → ℝ)
        (dQ : Fin k → Fin 3 → M × ℝ → M) (q : Fin k → M)
        (U : Fin k → Set ((Fin 3 → ℝ) × lQ)),
      (∀ i, 0 < d i) ∧ (∀ i, Qj ℝ ∞ (beta i)) ∧
      (∀ i w, beta i w ∈ Icc (0 : ℝ) 1) ∧
      (∀ i j, Qi ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ i j)
        (univ ×ˢ Ioo (-(d i)) (d i))) ∧
      (∀ i j y, dQ i j (y, 0) = y) ∧ (∀ i, IsOpen (U i)) ∧
      (∀ i w, w ∈ U i → w.2 2 ∈ J ∧
        qo (C.loops (w.2 2)) (w.2 0) ∈ (chartAt lQ (q i)).source ∧
        qo (C.loops (w.2 2)) (w.2 1) ∈ (chartAt lQ (q i)).source) ∧
      (∀ i, Qc ℝ 1 (cal C (dQ i)
        (fun _ x => beta i (Proofs.lT.lO x)) (List.finRange 3) (q i)) (U i)) ∧
      (∀ i w, w ∈ U i → Function.Bijective (fderiv ℝ (fun p =>
        cal C (dQ i) (fun _ x => beta i (Proofs.lT.lO x))
          (List.finRange 3) (q i) (p, w.2)) w.1)) ∧
      ∀ w : (q9 × q9) × ℝ, w.2 ∈ K → rho ≤ dist w.1.1 w.1.2 →
        C.loops w.2 w.1.1 = C.loops w.2 w.1.2 →
          ∃ i z, (0, z) ∈ U i ∧ dPE z = w := by
  classical
  let D : Set ((q9 × q9) × ℝ) :=
    {w | w.2 ∈ K ∧ rho ≤ dist w.1.1 w.1.2 ∧ C.loops w.2 w.1.1 = C.loops w.2 w.1.2}
  have hD : Qf D := t8T (fun t x => C.loops t x) K hK
    ((t8R C hJ).mono (prod_mono Subset.rfl hKJ)) rho
  have hlocal (w : D) :
      ∃ (z : lQ) (d : ℝ) (beta : aW → ℝ) (dQ : Fin 3 → M × ℝ → M)
          (q : M) (U : Set ((Fin 3 → ℝ) × lQ)),
        dPE z = w.1 ∧ 0 < d ∧ Qj ℝ ∞ beta ∧
        (∀ v, beta v ∈ Icc (0 : ℝ) 1) ∧
        (∀ j, Qi ((𝓡 3).prod (𝓘(ℝ, ℝ))) (𝓡 3) ∞ (dQ j)
          (univ ×ˢ Ioo (-d) d)) ∧ (∀ j y, dQ j (y, 0) = y) ∧
        IsOpen U ∧ (0, z) ∈ U ∧
        (∀ v ∈ U, v.2 2 ∈ J ∧
          qo (C.loops (v.2 2)) (v.2 0) ∈ (chartAt lQ q).source ∧
          qo (C.loops (v.2 2)) (v.2 1) ∈ (chartAt lQ q).source) ∧
        Qc ℝ 1 (cal C dQ
          (fun _ x => beta (Proofs.lT.lO x)) (List.finRange 3) q) U ∧
        ∀ v ∈ U, Function.Bijective (fderiv ℝ (fun p =>
          cal C dQ (fun _ x => beta (Proofs.lT.lO x))
            (List.finRange 3) q (p, v.2)) v.1) := by
    obtain ⟨z, hz⟩ := osh.surjective w.1
    have hx : ang (z 0) = w.1.1.1 := congrArg (fun v => v.1.1) hz
    have hy : ang (z 1) = w.1.1.2 := congrArg (fun v => v.1.2) hz
    have ht : z 2 = w.1.2 := congrArg Prod.snd hz
    have htJ : z 2 ∈ J := ht ▸ hKJ w.2.1
    have hxy : ang (z 0) ≠ ang (z 1) := by
      rw [hx, hy]
      intro h
      have hs := w.2.2.1
      rw [h, dist_self] at hs
      exact (not_le_of_gt jD) hs
    have heq : qo (C.loops (z 2)) (z 0) =
        qo (C.loops (z 2)) (z 1) := by
      apply ((C.loops (z 2)).boundary (ang (z 0))).trans
      apply Eq.trans _ ((C.loops (z 2)).boundary (ang (z 1))).symm
      rw [hx, hy, ht]
      exact w.2.2.2
    obtain ⟨d, beta, dQ, U, hd, aam, hbound, _, _, aaV, hzero, hU, hzU, hQU, hBU⟩ :=
      t8n C hJ z (ht ▸ hKJ w.2.1) hxy heq
    let q := qo (C.loops (z 2)) (z 0)
    have hc (i : Fin 3) : ContinuousAt (fun v : lQ =>
        qo (C.loops (v 2)) (v i)) z := by
      have jU : Qj ℝ ∞ (fun v : lQ => (v i, v 2)) :=
        (EuclideanSpace.proj i : lQ →L[ℝ] ℝ).contDiff.prodMk
          (EuclideanSpace.proj 2 : lQ →L[ℝ] ℝ).contDiff
      exact ((C.aoa.contMDiffAt ((isOpen_univ.prod hJ).mem_nhds
        ⟨mem_univ _, ht ▸ hKJ w.2.1⟩)).comp z jU.contMDiff.contMDiffAt).continuousAt
    have hxq : qo (C.loops (z 2)) (z 0) ∈ (chartAt lQ q).source :=
      mem_chart_source _ _
    have hyq : qo (C.loops (z 2)) (z 1) ∈ (chartAt lQ q).source :=
      heq ▸ hxq
    have iJ : ∀ᶠ v : lQ in 𝓝 z, v 2 ∈ J ∧
        qo (C.loops (v 2)) (v 0) ∈ (chartAt lQ q).source ∧
        qo (C.loops (v 2)) (v 1) ∈ (chartAt lQ q).source := by
      filter_upwards
        [(EuclideanSpace.proj 2 : lQ →L[ℝ] ℝ).continuous.continuousAt.preimage_mem_nhds
          (hJ.mem_nhds htJ),
        (hc 0).preimage_mem_nhds ((chartAt lQ q).open_source.mem_nhds hxq),
        (hc 1).preimage_mem_nhds ((chartAt lQ q).open_source.mem_nhds hyq)]
        with v hv hxv hyv
      exact ⟨hv, hxv, hyv⟩
    obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.mp iJ
    refine ⟨z, d, beta, dQ, q, U ∩ (univ ×ˢ O), hz, hd, aam, hbound, aaV, hzero,
      hU.inter (isOpen_univ.prod hOo), ⟨hzU, mem_univ _, hzO⟩,
      fun v hv => hO hv.2.2, hQU.mono inter_subset_left, ?_⟩
    exact fun v hv => hBU v hv.1
  choose z d beta dQ q U hz hd aam hbound aaV hzero hU hzU hsource hQU hBU using hlocal
  let O : D → Set ((q9 × q9) × ℝ) :=
    fun i => dPE '' {v | (0, v) ∈ U i}
  have hO (i : D) : IsOpen (O i) :=
    osh.isOpenMap _ ((hU i).preimage (continuous_const.prodMk continuous_id))
  have hcover : D ⊆ ⋃ i : D, O i := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, z ⟨w, hw⟩, hzU ⟨w, hw⟩, hz ⟨w, hw⟩⟩
  obtain ⟨L, hL⟩ := hD.elim_finite_subcover O hO hcover
  let e : Fin L.card ≃ L := L.equivFin.symm
  refine ⟨L.card, fun i => d (e i).1, fun i => beta (e i).1,
    fun i => dQ (e i).1, fun i => q (e i).1, fun i => U (e i).1,
    fun i => hd _, fun i => aam _, fun i => hbound _, fun i => aaV _,
    fun i => hzero _, fun i => hU _, fun i => hsource _, fun i => hQU _, fun i => hBU _, ?_⟩
  intro w ht hs heq
  obtain ⟨i, hi, v, hv, hvi⟩ := mem_iUnion₂.mp (hL ⟨ht, hs, heq⟩)
  refine ⟨e.symm ⟨i, hi⟩, v, ?_, hvi⟩
  simpa only [e.apply_symm_apply, mem_ofPred_eq] using hv
end PoincareMT.aKP
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
open amv
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b L : ℝ} [Fact (0 < L)]
local notation "W" => EuclideanSpace ℝ ι
local notation "StateV" => State ((ℤ × Fin 2) × ι)
local notation "Y" => C(AddCircle c9, W)
local notation "YR" => C(AddCircle c9, ℝ)
theorem tHF
    (F : bY n M (Icc a b)) (hab : a < b)
    (hcompact : IsCompact (univ : Set M))
    {e : M → W} (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : ContMDiffOn 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    {γ : ℝ → M} (hγp : Function.Periodic γ L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 2 γ)
    (ajq : ∀ x, jV (n := n) γ x ≠ 0)
    (hunit : ∀ x, oc F (fun y _ => γ y) a x = 1) :
    let κ := L / c9
    ∃ δ : ℝ, ∃ hδ : 0 < δ, a + 2 * δ < b ∧
      ∃ R J : ℝ, 0 ≤ R ∧ 0 ≤ J ∧
      ∃ (cn : ℕ → ℝ → ℝ → M) (a8S : ℕ → ℝ),
        (∀ j, bxP F (cn j) (Icc a (a + 2 * δ))) ∧
        (∀ j, a8S j ∈ Icc (κ / 2) (3 * κ / 2)) ∧
        Tendsto a8S atTop (𝓝 κ) ∧
        (∀ j x, oc F (cn j) a x = a8S j) ∧
        (∀ j t, t ∈ Icc a (a + 2 * δ) → ∀ x,
          abB F (cn j) t x ≤ R) ∧
        (∀ j t, t ∈ Ioc a (a + δ) → ∀ x,
          (F.metric t).cV (cn j x t) (abb F (cn j) 1 t x) ≤
            J / Real.sqrt (t - a)) ∧
      ∃ (Rn Sn Hn : ℕ → C(Icc a (a + δ), Y)) (r s h : C(Icc a (a + δ), Y))
        (Vn Wn : ℕ → ℝ → YR) (v g : ℝ → YR),
        Tendsto Rn atTop (𝓝 r) ∧ Tendsto Sn atTop (𝓝 s) ∧ Tendsto Hn atTop (𝓝 h) ∧
        (∀ j (t : Icc a (a + δ)) (x : ℝ),
          Rn j t (x : AddCircle c9) = e (cn j x t)) ∧
        (∀ j (t : Icc a (a + δ)) (x : ℝ), Sn j t (x : AddCircle c9) =
          mfderiv (𝓡 n) 𝓘(ℝ, W) e (cn j x t) (afv F (cn j) t x)) ∧
        (∀ j (t : Icc a (a + δ)) (x : ℝ), Hn j t (x : AddCircle c9) =
          mfderiv (𝓡 n) 𝓘(ℝ, W) e (cn j x t) (adK F (cn j) t x)) ∧
        (∀ j t, t ∈ Icc a (a + δ) → ∀ x : ℝ,
          Vn j t (x : AddCircle c9) = oc F (cn j) t x) ∧
        (∀ j t, t ∈ Icc a (a + δ) → ∀ x : ℝ,
          Wn j t (x : AddCircle c9) = deriv (oc F (cn j) t) x) ∧
        ContinuousOn v (Icc a (a + δ)) ∧ ContinuousOn g (Icc a (a + δ)) ∧
        TendstoUniformlyOn Vn v atTop (Icc a (a + δ)) ∧
        TendstoUniformlyOn Wn g atTop (Icc a (a + δ)) ∧
        (∀ (t : Icc a (a + δ)) z, r t z ∈ U) ∧
        (∀ x : ℝ, r ⟨a, le_rfl, le_add_of_nonneg_right hδ.le⟩
          (x : AddCircle c9) = e (γ (κ * x))) ∧
        (∀ t ∈ Icc a (a + δ), ∀ x : ℝ, 0 < v t (x : AddCircle c9)) ∧
        v a = ContinuousMap.const _ κ ∧ g a = 0 := by
  classical
  dsimp only
  let : Fact (0 < c9) := ⟨Real.two_pi_pos⟩
  let κ := L / c9
  have hκ : 0 < κ := div_pos Fact.out Real.two_pi_pos
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  obtain ⟨T, hT, bLs, _hT1, w, wn, m, u, psi, _hwn, abf,
      hm, hU6, _hqc, _hqxc, _hqp, ajO, cG6, oC, acg⟩ :=
    tJq F he hU heU hρ hρe hγp hγ ajq hunit
      (show 0 < (b - a) / 2 by linarith) (show (b - a) / 2 < b - a by linarith)
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  let V := fun z : StateV => avR lambda z hT.le (u z)
  let q := bOL (L := L) hT.le w (u w)
  let qn := fun j => bOL (L := L) hT.le (wn j) (u (wn j))
  let c0 := fun x => e (γ x)
  let cn := fun j x t => ρ (qn j (t - a) (psi j (t - a) (κ * x)))
  have hqn (j : ℕ) : ContDiffOn ℝ ∞ (Function.uncurry (qn j)) (Icc 0 T ×ˢ univ) :=
    (acg j).1
  have zW (j : ℕ) := (acg j).2.1
  have tJv (j : ℕ) := (acg j).2.2.1
  have hZ5 (j : ℕ) := (acg j).2.2.2.1
  have oh6 (j : ℕ) := (acg j).2.2.2.2.1
  have jpV (j : ℕ) := (acg j).2.2.2.2.2.2.1
  have ae0 (j : ℕ) := (acg j).2.2.2.2.2.2.2
  have cG5 (j : ℕ) := (ae0 j).1
  have c9c (j : ℕ) := (ae0 j).2.1
  have oh7 (j : ℕ) := (ae0 j).2.2.1
  have tJw (j : ℕ) := (ae0 j).2.2.2.1
  have ck6 (j : ℕ) := (ae0 j).2.2.2.2.1
  have hcn (j : ℕ) := (ae0 j).2.2.2.2.2.2.1
  have jpt (j : ℕ) : ∀ x, cn j x a = ρ (qn j 0 (κ * x)) :=
    (ae0 j).2.2.2.2.2.2.2.1
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have d5l (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (qn j t) := by
    have hmap : ContDiff ℝ ∞ (fun x : ℝ => (t, x)) := contDiff_const.prodMk contDiff_id
    have hs := (hqn j).comp_contDiff hmap (fun _ => ⟨ht, mem_univ _⟩)
    exact hs
  have hc0 : ContDiff ℝ 2 c0 :=
    ((he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).comp hγ).contDiff
  have hq0 : q 0 = c0 := funext ajO
  have tJx (x : ℝ) : c0 x ∈ U ∧
      mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (c0 x) (deriv c0 x) ≠ 0 := by
    have hx := cG6 0 hT0 x
    change q 0 x ∈ U ∧ mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (q 0 x) (deriv (q 0) x) ≠ 0 at hx
    rwa [hq0] at hx
  obtain ⟨R0, hR0, csc⟩ := tJy F ha he hU heU hρ hρe
    hc0 (fun x => congrArg e (hγp x)) (fun j => qn j 0)
    (fun j => (d5l j 0 hT0).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (fun j => tJv j 0) tJx (fun j => hZ5 j 0 hT0)
    (fun j => oh6 j 0 hT0) oC
  have tJz (j : ℕ) (x : ℝ) : abB F (cn j) a x ≤ R0 := by
    rw [fH7 F (d := fun y (_ : ℝ) => ρ (qn j 0 (κ * y))) (jpt j)]
    exact csc j κ hκ x
  have haT : a < a + T / 4 := by linarith only [hT]
  have hTb : a + T / 4 < b := by linarith only [bLs, hT]
  obtain ⟨δ, hδ, hδT, hδ1, R, J, hR, hJ, hcap, nQ⟩ :=
    ogK F hcompact haT hTb.le cn hcn
      (show 0 ≤ R0 by linarith only [hR0]) tJz
  have hδb : a + 2 * δ < b := hδT.trans_lt hTb
  have hδS : δ ≤ T / 4 := by linarith only [hδT, hδ]
  have oh8 : δ ≤ T := by linarith only [hδS, hT]
  have hsub : Icc (0 : ℝ) δ ⊆ Icc 0 T := Icc_subset_Icc_right oh8
  have csd : Icc (0 : ℝ) δ ⊆ Icc 0 (T / 4) := Icc_subset_Icc_right hδS
  have haδ : a < a + δ := lt_add_of_pos_right a hδ
  have grh : a < a + 2 * δ := by linarith only [hδ]
  have aMf : Icc a (a + 2 * δ) ⊆ Icc a (a + T / 4) := Icc_subset_Icc_right hδT
  have dOE : Icc a (a + δ) ⊆ Icc a (a + 2 * δ) :=
    Icc_subset_Icc_right (by linarith only [hδ])
  have tO : Icc a (a + δ) ⊆ Icc a (a + T / 4) := dOE.trans aMf
  have fcK : Icc a (a + 2 * δ) ⊆ Icc a b := Icc_subset_Icc_right hδb.le
  have dlK : Icc a (a + δ) ⊆ Icc a b := dOE.trans fcK
  let czn := bkh F a (a + 2 * δ) fcK grh
  let bE8 := bkh F a (a + δ) dlK haδ
  have gri (j : ℕ) : aeE czn (cn j) :=
    bLl (hcn j) a (a + 2 * δ) aMf grh
  have dy9 (j : ℕ) : aeE bE8 (cn j) :=
    bLl (hcn j) a (a + δ) tO haδ
  obtain ⟨b49, dza, af6, _hRm, _hRic⟩ :=
    epA F hcompact
  have epF : awg bE8 b49 b49 b49 :=
    dlF af6 a (a + δ) dlK haδ
  let inc : C(Icc (0 : ℝ) δ, Icc (0 : ℝ) T) :=
    ⟨fun t => ⟨t, hsub t.property⟩, continuous_subtype_val.subtype_mk _⟩
  let Vn := fun j => (V (wn j)).comp inc
  let V0 := (V w).comp inc
  have bE9 : Tendsto Vn atTop (𝓝 V0) := (inc.continuous_precomp.tendsto (V w)).comp abf
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  let jet := fun (z : StateV) (x : AddCircle L) =>
    (E (akB (L := L) 1 0 (by omega) z x),
      E (akB (L := L) 1 1 (by omega) z x))
  have aWj (z : StateV) (t : Icc (0 : ℝ) δ) (x : ℝ) :
      jet ((V z).comp inc t) (x : AddCircle L) =
        (bOL (L := L) hT.le z (u z) t x,
          deriv (bOL (L := L) hT.le z (u z) t) x) := by
    have r8 : projIcc 0 T hT.le (t : ℝ) = inc t :=
      projIcc_of_mem hT.le (hsub t.property)
    apply Prod.ext
    · change _ = bOL (L := L) hT.le z (u z) t x
      simp only [bOL, r8]
      rfl
    · have hd := (grf (L := L) hT.le z (u z)).2.2.2 t x
      rw [r8] at hd
      exact hd.deriv.symm
  have hU9 (j : ℕ) (t : Icc (0 : ℝ) δ) (x : AddCircle L) :
      (jet (Vn j t) x).1 ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (jet (Vn j t) x).1 (jet (Vn j t) x).2 ≠ 0 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [aWj]
    exact hZ5 j t (hsub t.property) y
  have c8Z (t : Icc (0 : ℝ) δ) (x : AddCircle L) :
      (jet (V0 t) x).1 ∈ U ∧
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (jet (V0 t) x).1 (jet (V0 t) x).2 ≠ 0 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [aWj]
    exact cG6 t (hsub t.property) y
  obtain ⟨K, hK, hKU, _hK0, hKn, mu, Lambda, hmu, aA9,
      _LA, _LB, _LD, aCM, _hAlip, _hBlip, _hDlip⟩ :=
    oe3 F he hU hρ Vn V0 bE9 hU9 c8Z
  have hqmem (j : ℕ) (t : Icc (0 : ℝ) δ) (x : ℝ) :
      (qn j t x, deriv (qn j t) x) ∈ K := by
    have hx := hKn j t (x : AddCircle L)
    change jet (Vn j t) (x : AddCircle L) ∈ K at hx
    rwa [aWj] at hx
  have ag1 (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      MDifferentiable 𝓘(ℝ, ℝ) (𝓡 n) (fun x => ρ (qn j t x)) := by
    intro x
    exact ((hρ.contMDiffAt (hU.mem_nhds (hZ5 j t ht x).1)).mdifferentiableAt
      (by simp)).comp x ((d5l j t ht).contMDiff.mdifferentiable (by simp) x)
  have aev (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
      jV (n := n) (fun y => ρ (qn j t y)) x =
        mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (qn j t x) (deriv (qn j t) x) := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (ρ ∘ qn j t) x) 1 = _
    erw [mfderiv_comp x
      ((hρ.contMDiffAt (hU.mem_nhds (hZ5 j t ht x).1)).mdifferentiableAt (by simp))
      ((d5l j t ht).contMDiff.mdifferentiable (by simp) x),
      ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  have fcL (j : ℕ) (x : ℝ) : oc F (cn j) a x = κ * m j := by
    calc
      _ = oc F (fun y (_ : ℝ) => ρ (qn j 0 (κ * y))) a x :=
        d5e F (jpt j)
      _ = κ * oc F (fun y (_ : ℝ) => ρ (qn j 0 y)) a (κ * x) :=
        cr5 F (fun y (_ : ℝ) => ρ (qn j 0 y)) (t := a) (x := x)
          (ag1 j 0 hT0 _) (by
          simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul κ) hκ.le
      _ = κ * m j := congrArg (κ * ·) (jpV j _)
  have c83 (t : ℝ) (ht : t ∈ Icc a (a + δ)) : t - a ∈ Icc (0 : ℝ) δ :=
    ⟨sub_nonneg.mpr ht.1, by linarith only [ht.2]⟩
  have hU7 (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (T / 4)) :
      ContDiff ℝ ∞ (psi j t) := by
    have hmap : ContDiff ℝ ∞ (fun x : ℝ => (t, x)) := contDiff_const.prodMk contDiff_id
    have hs := (oh7 j).comp_contDiff hmap (fun _ => ⟨ht, mem_univ _⟩)
    exact hs
  let ell := (1 / 2 : ℝ) * Real.exp (-(b49 + R) * ((a + δ) - a)) * Real.sqrt mu
  let upper := (3 / 2 : ℝ) * Real.exp ((b49 + R) * ((a + δ) - a)) * Real.sqrt Lambda
  have eLh (j : ℕ) : 0 < ell ∧ 0 < upper ∧
      ∀ t ∈ Icc (0 : ℝ) δ, ∀ x, ell ≤ deriv (psi j t) x ∧ deriv (psi j t) x ≤ upper := by
    have hb := ofh bE8 haδ
      (fun x t => ρ (qn j (t - a) x)) (fun t => psi j (t - a))
      hκ (hm j).1 (hm j).2 hmu aA9 dza hR epF
      (fun t ht => ag1 j (t - a) (hsub (c83 t ht)))
      (fun t ht x => by
        rw [aev j (t - a) (hsub (c83 t ht))]
        exact (hZ5 j (t - a) (hsub (c83 t ht)) x).2)
      (fun t ht => (hU7 j (t - a) (csd (c83 t ht))).differentiable (by simp))
      (fun t ht => ck6 j (t - a) (csd (c83 t ht)))
      (fun x => by simpa only [sub_self] using cG5 j x)
      (fun x => by
        change oc F (fun y t => ρ (qn j (t - a) y)) a x = m j
        calc
          _ = oc F (fun y (_ : ℝ) => ρ (qn j 0 y)) a x :=
            d5e F (fun y => by rw [sub_self])
          _ = m j := jpV j x)
      (fun t ht x => by
        have hp := aCM t (dlK ht) _ (hqmem j ⟨t - a, c83 t ht⟩ x)
        have heq : awC F ρ t (qn j (t - a) x)
            (deriv (qn j (t - a)) x) =
              (oc bE8 (fun y s => ρ (qn j (s - a) y)) t x ^ 2)⁻¹ := by
          unfold awC
          rw [← aev j (t - a) (hsub (c83 t ht))]
          exact congrArg (fun z : ℝ => z⁻¹) (oY.cr6 bE8
            (fun y s => ρ (qn j (s - a) y)) t x).symm
        rwa [heq] at hp)
      (dy9 j) (fun t ht => hcap j t (dOE (Ioo_subset_Icc_self ht)))
    refine ⟨hb.1, hb.2.1, ?_⟩
    intro t ht x
    have hat : a + t ∈ Icc a (a + δ) :=
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    simpa only [ell, upper, add_sub_cancel_left] using hb.2.2 (a + t) hat x
  have hell : 0 < ell := (eLh 0).1
  have oh9 (j : ℕ) (t : Icc (0 : ℝ) δ) : DifferentiableAt ℝ
      (fun r : ℝ => arK (L := L) r (Vn j t)) 0 :=
    (zW j (inc t)).differentiableAt (by simp)
  obtain ⟨sigma, Dn, d, oO, kXO, ck4, ck3, hd0⟩ :=
    ofi F hU hρ hδ
      (show δ < b - a by linarith only [hδb, hδ]) hK hKU Vn V0 bE9 qn
      (fun j => (hqn j).mono (prod_mono hsub Subset.rfl))
      (fun j t x => (congrArg Prod.fst (aWj (wn j) t x)).symm)
      oh9 hKn psi
      (fun j => ((oh7 j).mono (prod_mono csd Subset.rfl)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1))
      (fun j t ht => c9c j t (csd ht)) cG5
      (fun j t ht x => (tJw j t (csd (Ioo_subset_Icc_self ht)) x).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hδS))) hell
      (fun j t ht x => ((eLh j).2.2 t ht x).1)
      (fun j t ht x => ((eLh j).2.2 t ht x).2)
  let dlL := fun j => cn (sigma j)
  let a8S := fun j => κ * m (sigma j)
  have bE7 (j : ℕ) : a8S j ∈ Icc (κ / 2) (3 * κ / 2) := by
    have hlo := mul_le_mul_of_nonneg_left (hm (sigma j)).1 hκ.le
    have hhi := mul_le_mul_of_nonneg_left (hm (sigma j)).2 hκ.le
    constructor <;> dsimp only [a8S] <;> linarith only [hlo, hhi]
  have bOj : Tendsto a8S atTop (𝓝 κ) := by
    simpa only [a8S, Function.comp_def, mul_one] using
      (tendsto_const_nhds.mul (hU6.comp oO.tendsto_atTop))
  have hm0 : 0 < κ / 2 := by positivity
  have hmV : κ / 2 ≤ 3 * κ / 2 := by linarith only [hκ]
  obtain ⟨Rn, Sn, Hn, r, s, h, hRn, hSn, hHn, a2L, bz5, biO, hrU, hr0⟩ :=
    oe5 czn hcompact hδ
      (show δ ≤ 1 by linarith only [hδ1, hδ]) (show a + δ < a + 2 * δ by linarith)
      hR hm0 hmV he hU heU hρ hρe (fun j => Vn (sigma j)) V0 Dn d
      (fun j => psi (sigma j)) dlL a8S kXO ck4 (fun j => oh9 (sigma j))
      (fun j t x => hU9 (sigma j) t (x : AddCircle L))
      (fun j t x => by
        have hd := congrArg Prod.fst (aWj (wn (sigma j)) t x)
        change (jet (Vn (sigma j) t) (x : AddCircle L)).1 =
          e (ρ ((jet (Vn (sigma j) t) (x : AddCircle L)).1))
        rw [hd]
        exact oh6 (sigma j) t (hsub t.property) x)
      (fun t x => c8Z t (x : AddCircle L))
      (by
        have hz : (fun x : ℝ => (jet (V0 ⟨0, le_rfl, hδ.le⟩) (x : AddCircle L)).1) = c0 := by
          funext x
          exact (congrArg Prod.fst (aWj w ⟨0, le_rfl, hδ.le⟩ x)).trans (ajO x)
        change ContDiff ℝ 2 (fun x : ℝ => (jet (V0 ⟨0, le_rfl, hδ.le⟩) (x : AddCircle L)).1)
        rw [hz]
        exact hc0)
      (by
        intro eps oQ
        obtain ⟨N, hN⟩ := oC eps oQ
        refine ⟨N, fun j hj x => ?_⟩
        have hn : (fun y : ℝ => (jet (Vn (sigma j) ⟨0, le_rfl, hδ.le⟩)
            (y : AddCircle L)).1) = qn (sigma j) 0 :=
          funext fun y => congrArg Prod.fst (aWj (wn (sigma j)) ⟨0, le_rfl, hδ.le⟩ y)
        have hz : (fun y : ℝ => (jet (V0 ⟨0, le_rfl, hδ.le⟩) (y : AddCircle L)).1) = c0 :=
          funext fun y => (congrArg Prod.fst (aWj w ⟨0, le_rfl, hδ.le⟩ y)).trans (ajO y)
        change ‖deriv (deriv (fun y : ℝ => (jet (Vn (sigma j) ⟨0, le_rfl, hδ.le⟩)
          (y : AddCircle L)).1)) x - deriv (deriv (fun y : ℝ =>
            (jet (V0 ⟨0, le_rfl, hδ.le⟩) (y : AddCircle L)).1)) x‖ < eps
        rw [hn, hz]
        exact (hN (sigma j) (hj.trans (oO.id_le j)) x).2.2)
      ell hell
      (fun j t => (hU7 (sigma j) t (csd t.property)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1))
      (fun j t x => ((eLh (sigma j)).2.2 t t.property x).1) ck3
      (fun j => cG5 (sigma j)) (fun j => gri (sigma j)) bE7
      (fun j => fcL (sigma j))
      (fun j t ht => hcap (sigma j) t (Ioo_subset_Icc_self ht))
      (fun j t x => by
        change ρ (qn (sigma j) ((a + t) - a)
          (psi (sigma j) ((a + t) - a) (κ * x))) = _
        rw [add_sub_cancel_left]
        exact congrArg ρ (congrArg Prod.fst
          (aWj (wn (sigma j)) t (psi (sigma j) t (κ * x)))).symm) hd0
  obtain ⟨Vs, Ws, v, g, hVs, hWs, hvc, hgc, jpu, jpv, fcM, hv0, hg0, _hvg⟩ :=
    ofk bE8 haδ hcompact he hU heU hρ hρe
      dza hR hJ epF hm0 hmV dlL (fun j => dy9 (sigma j))
      a8S κ bE7 bOj (fun j => fcL (sigma j))
      (fun j t ht => hcap (sigma j) t (dOE (Ioo_subset_Icc_self ht)))
      (fun j t ht => nQ (sigma j) t (Ioo_subset_Ioc_self ht))
      Rn Sn Hn r s h hRn hSn hHn a2L bz5 biO hrU
  refine ⟨δ, hδ, hδb, R, J, hR, hJ, dlL, a8S, ?_, bE7, bOj,
    fun j => fcL (sigma j), fun j => hcap (sigma j), fun j => nQ (sigma j),
    Rn, Sn, Hn, r, s, h, Vs, Ws, v, g, hRn, hSn, hHn, a2L, bz5, biO,
    hVs, hWs, hvc, hgc, jpu, jpv, hrU, ?_, ?_, hv0, hg0⟩
  · intro j
    exact ⟨bsM (hcn (sigma j)).1 aMf,
      (hcn (sigma j)).2.mono (prod_mono Subset.rfl (interior_mono aMf))⟩
  · intro x
    exact (hr0 x).trans ((congrArg Prod.fst
      (aWj w ⟨0, le_rfl, hδ.le⟩ (κ * x))).trans (ajO (κ * x)))
  · intro t ht x
    exact (mul_pos hm0 (Real.exp_pos _)).trans_le (fcM t ht x).1
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space bY.aK7 bY.aK8
  bY.aK9 bY.bsl
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qy M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M] {K : oz n M}
noncomputable def eyH (S : afq K)
    (P : agf K) (j k : ℕ) :
    (S.ar9 P 0).apv.f9.carrier → M :=
  (equivShrink M).symm ∘ S.dF4 P j k
noncomputable def jZ7 (S : afq K)
    (P : agf K) (j k : ℕ) :
    M → (S.ar9 P 0).apv.f9.carrier :=
  S.mdd P j k ∘ equivShrink M
theorem yDK (S : afq K)
    (P : agf K) (j k : ℕ)
    {x : (S.ar9 P 0).apv.f9.carrier}
    (hx : S.blv P j x ∈
      (S.ar9 P j).apv.exhaustion k) :
    S.jZ7 P j k (S.eyH P j k x) = x := by
  simpa only [jZ7, eyH, Function.comp_apply,
    Equiv.apply_symm_apply] using S.yDy P j k hx
theorem p48 (S : afq K)
    (P : agf K) (j k : ℕ)
    {x : (S.ar9 P 0).apv.f9.carrier}
    (hx : S.blv P j x ∈
      (S.ar9 P j).apv.exhaustion k) :
    Qq (𝓡 n) (𝓡 n) ∞ (S.eyH P j k) x := by
  exact (Poincare.Manifold.buK (𝓡 n) M).symm.contMDiff.contMDiffAt.comp x
    (S.mdc P j k hx)
theorem yDL (S : afq K)
    (P : agf K) (j k : ℕ)
    {x : (S.ar9 P 0).apv.f9.carrier}
    (hx : S.blv P j x ∈
      (S.ar9 P j).apv.exhaustion k) :
    Qq (𝓡 n) (𝓡 n) ∞ (S.jZ7 P j k)
      (S.eyH P j k x) := by
  have hs := S.yDz P j k hx
  have he : equivShrink M (S.eyH P j k x) = S.dF4 P j k x :=
    (equivShrink M).apply_symm_apply _
  rw [← he] at hs
  exact hs.comp _ (Poincare.Manifold.buK (𝓡 n) M).contMDiff.contMDiffAt
noncomputable def mde (S : afq K)
    (P : agf K) (j k : ℕ)
    (agz : S.blv P j ''
      ((S.ar9 P 0).apv.exhaustion j) ⊆
        (S.ar9 P j).apv.exhaustion k) :
    bMQ
      (R := S.rescaling ((S.ar9 P j).apv.subsequence k))
      (S.dee P)
      (a9r j ×ˢ (S.ar9 P 0).apv.exhaustion j) := by
  let f := S.eyH P j k
  let g := S.jZ7 P j k
  have hleft : ∀ x ∈ (S.ar9 P 0).apv.exhaustion j, g (f x) = x :=
    fun x hx => S.yDK P j k (agz (mem_image_of_mem _ hx))
  refine {
    toFun := fun p => (p.1, f p.2)
    bv0 := fun _ _ => rfl
    dDu := ?_
    inverse := fun p => (p.1, g p.2)
    tA := ?_
    z7 := ?_
    cuy := ?_
    cBr := ?_ }
  · intro p hp q hq hpq
    have hs := congrArg Prod.snd hpq
    have hinv := congrArg g hs
    rw [hleft p.2 hp.2, hleft q.2 hq.2] at hinv
    exact Prod.ext (congrArg (fun z : ℝ × M => z.1) hpq) hinv
  · intro p hp
    exact Prod.ext rfl (hleft p.2 hp.2)
  · rintro _ ⟨p, hp, rfl⟩
    exact Prod.ext rfl (congrArg f (hleft p.2 hp.2))
  · have hf : Qi (𝓡 n) (𝓡 n) ∞ f
        ((S.ar9 P 0).apv.exhaustion j) := by
      intro x hx
      exact (S.p48 P j k
        (agz (mem_image_of_mem _ hx))).contMDiffWithinAt
    exact contMDiffOn_fst.prodMk (hf.comp contMDiffOn_snd (fun _ hp => hp.2))
  · have hg : Qi (𝓡 n) (𝓡 n) ∞ g
        (f '' (S.ar9 P 0).apv.exhaustion j) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (S.yDL P j k
        (agz (mem_image_of_mem _ hx))).contMDiffWithinAt
    apply contMDiffOn_fst.prodMk
    apply hg.comp contMDiffOn_snd
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem f hp.2
theorem yDG (S : afq K)
    (P : agf K) (j k : ℕ)
    (agz : S.blv P j ''
      ((S.ar9 P 0).apv.exhaustion j) ⊆
        (S.ar9 P j).apv.exhaustion k) :
    (S.mde P j k agz).toFun (-1, (S.dee P).base) =
      (-1, S.base ((S.ar9 P j).apv.subsequence k)) := by
  change (-1, S.eyH P j k (S.dee P).base) =
    (-1, S.base ((S.ar9 P j).apv.subsequence k))
  refine Prod.ext rfl ?_
  change (equivShrink M).symm (S.dF4 P j k
    (S.ar9 P 0).apv.m4.base) = _
  rw [S.yDA P j k, Equiv.symm_apply_apply]
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.bY
theorem yGS
    {m : ℕ} {M : Type} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
    (hm : 0 < m) (F : ℕ → bY (m + 1) M (Iic 0))
    {δ Λ scale : ℝ} (hδ : 0 < δ) (hΛ : 0 ≤ Λ) (jg : 0 < scale)
    (hc : ∀ i t, t ≤ 0 → mC ((F i).metric t))
    (m5 : ∀ i t, t ≤ 0 → ∀ x : M, ∀ v : TangentSpace (𝓡 (m + 1)) x,
      0 ≤ ((F i).connection t).e4 x v v)
    (q : ℕ → M) (r L : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (aby : ∀ i, 4 * Real.exp (Λ * δ) * r i ≤ L i)
    (j4 : ∀ i t, t ∈ Icc (-δ) 0 → ∀ z ∈ ((F i).metric 0).ball (q i) (L i),
      ∀ v : TangentSpace (𝓡 (m + 1)) z,
        ((F i).connection t).e4 z v v ≤ Λ * ((F i).metric t).inner z v v)
    (minus plus : ℕ → ℝ → M) (a b : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (cqO : ∀ i, minus i 0 = q i) (cx8 : ∀ i, plus i 0 = q i)
    (aec : ∀ i, ∀ s ∈ Icc (0 : ℝ) (a i), ∀ t ∈ Icc (0 : ℝ) (a i),
      (((F i).metric 0).edist (minus i s) (minus i t)).toReal = |s - t|)
    (aeB : ∀ i, ∀ s ∈ Icc (0 : ℝ) (b i), ∀ t ∈ Icc (0 : ℝ) (b i),
      (((F i).metric 0).edist (plus i s) (plus i t)).toReal = |s - t|)
    (hx : ∀ i, minus i (a i) ∈ ((F i).metric 0).ball (q i) (r i))
    (hy : ∀ i, plus i (b i) ∈ ((F i).metric 0).ball (q i) (r i))
    (dps : Tendsto a atTop atTop) (dpt : Tendsto b atTop atTop)
    (hcos : Tendsto (fun i =>
      (a i ^ 2 + b i ^ 2 -
        (((F i).metric 0).edist (minus i (a i)) (plus i (b i))).toReal ^ 2) /
          (2 * a i * b i)) atTop (𝓝 (-1))) :
    let A := fun i => (((F i).metric (-δ)).edist (q i) (minus i (a i))).toReal
    let B := fun i => (((F i).metric (-δ)).edist (q i) (plus i (b i))).toReal
    (∀ i, 0 < A i ∧ 0 < B i) ∧
    Tendsto A atTop atTop ∧ Tendsto B atTop atTop ∧
    Tendsto (fun i =>
      (A i ^ 2 + B i ^ 2 -
        (((F i).metric (-δ)).edist (minus i (a i)) (plus i (b i))).toReal ^ 2) /
          (2 * A i * B i)) atTop (𝓝 (-1)) ∧
    ∃ cJn cJo : ℕ → ℝ → M,
      (∀ i, cJn i 0 = q i ∧ cJn i (A i) = minus i (a i) ∧
        cJo i 0 = q i ∧ cJo i (B i) = plus i (b i)) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (A i), ∀ t ∈ Icc (0 : ℝ) (A i),
        (((F i).metric (-δ)).edist (cJn i s) (cJn i t)).toReal = |s - t|) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (B i), ∀ t ∈ Icc (0 : ℝ) (B i),
        (((F i).metric (-δ)).edist (cJo i s) (cJo i t)).toReal = |s - t|) := by
  let A := fun i => (((F i).metric (-δ)).edist (q i) (minus i (a i))).toReal
  let B := fun i => (((F i).metric (-δ)).edist (q i) (plus i (b i))).toReal
  let error := (4 * (((m + 1 : ℕ) : ℝ)) * scale + 8 * Λ / scale) * δ
  have yJ : 0 ≤ error := by dsimp [error]; positivity
  have fTU (i : ℕ) : (((F i).metric 0).edist (q i) (minus i (a i))).toReal = a i := by
    rw [← cqO i, aec i 0 ⟨le_rfl, (ha i).le⟩ (a i) ⟨(ha i).le, le_rfl⟩,
      zero_sub, abs_neg, abs_of_pos (ha i)]
  have eS5 (i : ℕ) : (((F i).metric 0).edist (q i) (plus i (b i))).toReal = b i := by
    rw [← cx8 i, aeB i 0 ⟨le_rfl, (hb i).le⟩ (b i) ⟨(hb i).le, le_rfl⟩,
      zero_sub, abs_neg, abs_of_pos (hb i)]
  have dpv (i : ℕ) (x y : M) :
      (((F i).metric 0).edist x y).toReal ≤ (((F i).metric (-δ)).edist x y).toReal :=
    (F i).p57 (m5 i) (by linarith) x y
  have hadd (i : ℕ) (x y : M)
      (hx' : x ∈ ((F i).metric 0).ball (q i) (r i))
      (hy' : y ∈ ((F i).metric 0).ball (q i) (r i)) :
      (((F i).metric (-δ)).edist x y).toReal ≤
        (((F i).metric 0).edist x y).toReal + error := by
    simpa only [sub_neg_eq_add, zero_add] using
      (F i).toReal_edist_le_add_on_closed_terminal_ball hm (by linarith : -δ < 0)
        (hc i) (m5 i) hΛ jg (hr i)
        (by simpa only [sub_neg_eq_add, zero_add] using aby i)
        (q i) (j4 i) x y hx' hy'
  have aV6 (i : ℕ) : q i ∈ ((F i).metric 0).ball (q i) (r i) := by
    simpa only [RiemannianMetric.ball, mem_ofPred_eq, RiemannianMetric.edist,
      Manifold.riemannianEDist_self] using ENNReal.ofReal_pos.mpr (hr i)
  have hA (i : ℕ) : a i ≤ A i ∧ A i ≤ a i + error := by
    constructor
    · simpa only [fTU] using dpv i (q i) (minus i (a i))
    · simpa only [fTU] using hadd i (q i) (minus i (a i)) (aV6 i) (hx i)
  have hB (i : ℕ) : b i ≤ B i ∧ B i ≤ b i + error := by
    constructor
    · simpa only [eS5] using dpv i (q i) (plus i (b i))
    · simpa only [eS5] using hadd i (q i) (plus i (b i)) (aV6 i) (hy i)
  have hAp (i : ℕ) : 0 < A i := (ha i).trans_le (hA i).1
  have hBp (i : ℕ) : 0 < B i := (hb i).trans_le (hB i).1
  have adp (g : RiemannianMetric (m + 1) M) (q x y : M) :
      (g.edist x y).toReal ≤ (g.edist q x).toReal + (g.edist q y).toReal := by
    let := g.toMetricSpace
    change dist x y ≤ dist q x + dist q y
    simpa only [dist_comm x q] using dist_triangle x q y
  have yGT (i : ℕ) :
      (((F i).metric 0).edist (minus i (a i)) (plus i (b i))).toReal ≤ a i + b i := by
    simpa only [fTU, eS5] using
      adp ((F i).metric 0) (q i) (minus i (a i)) (plus i (b i))
  have lI9 := Poincare.air.Splitting.pls
    yJ ha hb (fun _ => ENNReal.toReal_nonneg) yGT
    dps dpt hcos hA hB (fun i => dpv i (minus i (a i)) (plus i (b i)))
    (fun i => adp ((F i).metric (-δ)) (q i) (minus i (a i)) (plus i (b i)))
  choose cJn hm0 ipu cuH using fun i =>
    ((F i).metric (-δ)).fTH
      (hc i (-δ) (by linarith)) (q i) (minus i (a i)) (hAp i)
  choose cJo hp0 dDT hpmin using fun i =>
    ((F i).metric (-δ)).fTH
      (hc i (-δ) (by linarith)) (q i) (plus i (b i)) (hBp i)
  exact ⟨(fun i => ⟨hAp i, hBp i⟩),
    tendsto_atTop_mono (fun i => (hA i).1) dps,
    tendsto_atTop_mono (fun i => (hB i).1) dpt, lI9,
    cJn, cJo, (fun i => ⟨hm0 i, ipu i, hp0 i, dDT i⟩), cuH, hpmin⟩
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.aaI
theorem yHF
    (n d : ℕ) (K Z : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {M : Type*} [Qb M] [T2Space M]
        [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
        (F : bY n M (Iic 0))
        {U : Set (Qa ℝ (Fin n))}, IsOpen U →
        ∀ {e : Qa ℝ (Fin n) → M}, Qi (𝓡 n) (𝓡 n) ∞ e U →
        (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∀ {x : Qa ℝ (Fin n)}, x ∈ U →
        (∀ t ∈ Icc (-δ) 0, ∀ v,
          a * ‖v‖ ^ 2 ≤ (F.metric t).c7 e x v v ∧
          (F.metric t).c7 e x v v ≤ b * ‖v‖ ^ 2) →
        (∀ j ≤ d, ∀ t ∈ Icc (-δ) 0,
          (F.connection t).aah j (e x) ≤ K j) →
        (∀ j ≤ d,
          ‖iteratedFDeriv ℝ j ((F.metric (-δ)).c7 e) x‖ ≤ Z j) →
        ∀ j ≤ d,
          ‖iteratedFDeriv ℝ j ((F.metric 0).c7 e) x -
            iteratedFDeriv ℝ j ((F.metric (-δ)).c7 e) x‖ ≤ B * δ := by
  obtain ⟨B, hB, htime⟩ := jL0 n d K Z hK ha hb
  refine ⟨B, hB, ?_⟩
  intro M _ _ _ _ F U hU e he hi δ hδ aBe x hx hell kq oC j hj
  let cJl := Poincare.Geometry.bY.ad8.asr F
    (show Iio (0 : ℝ) ⊆ Iic 0 from fun s hs => show s ≤ 0 from le_of_lt hs) ordConnected_Iio
    (show (Iio (0 : ℝ)).Nontrivial from
      ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩)
  let f := fun t : ℝ => iteratedFDeriv ℝ j ((F.metric t).c7 e) x
  have aox := cSA
    (F.bdY hU he) (uniqueDiffOn_Iic 0) hU j
  have hcont : Ql f (Icc (-δ) 0) := by
    exact aox.continuousOn.comp (f := fun t : ℝ => (t, x))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht.2, hx⟩)
  have hbound (t : ℝ) (ht : t ∈ Ico (-δ) 0) :
      ‖f t - f (-δ)‖ ≤ B * (t + δ) := by
    have hsub : Icc (-δ) t ⊆ Iio 0 := fun s hs => hs.2.trans_lt ht.2
    have hsub' : Icc (-δ) t ⊆ Icc (-δ) 0 :=
      Icc_subset_Icc le_rfl ht.2.le
    have h := (htime cJl isOpen_Iio hU he hi hsub
      (by linarith [ht.2] : t - (-δ) ≤ 1) (show -δ ∈ Icc (-δ) t from ⟨le_rfl, ht.1⟩)
      hx (fun s hs => hell s (hsub' hs))
      (fun l hl s hs => kq l hl s (hsub' hs)) oC j hj).2
      (-δ) ⟨le_rfl, ht.1⟩ t ⟨ht.1, le_rfl⟩
    change ‖f t - f (-δ)‖ ≤ B * |t - (-δ)| at h
    simpa only [sub_neg_eq_add, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t + δ)] using h
  have hzero : (0 : ℝ) ∈ closure (Ico (-δ) 0) := by
    rw [closure_Ico (by linarith : -δ ≠ (0 : ℝ))]
    exact ⟨by linarith, le_rfl⟩
  have hleft : ContinuousWithinAt (fun t => ‖f t - f (-δ)‖) (Ico (-δ) 0) 0 :=
    (((hcont 0 ⟨by linarith, le_rfl⟩).sub continuousWithinAt_const).norm).mono
      Ico_subset_Icc_self
  have hright : ContinuousWithinAt (fun t : ℝ => B * (t + δ)) (Ico (-δ) 0) 0 :=
    (continuous_const.mul (continuous_id.add continuous_const)).continuousWithinAt
  simpa only [zero_add, f] using
    ContinuousWithinAt.closure_le hzero hleft hright hbound
end PoincareMT.aaI
namespace PoincareMT.bGs
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
local instance afoD (D : d5 3) : Qt D.carrier :=
  connectedSpace_iff_univ.mpr D.connected
variable (C : ℕ → d5.{0} 3)
  (F : ∀ k, bY 3 (C k).carrier (Iic 0)) (p : ∀ k, (C k).carrier)
theorem yHG
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 0 ≤ R → ∀ᶠ k in atTop,
      ∀ t ≤ 0, ∀ x : (C k).carrier,
        ((F k).metric 0).edist (p k) x ≤ ENNReal.ofReal R →
        ((F k).connection t).aah m x ≤ D := by
  obtain ⟨D, hD, axL⟩ := P.bfE m 4 4 1
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨D, hD, ?_⟩
  intro R hR
  filter_upwards [hL.eventually_ge_atTop (R + 1)] with k hk t ht x hx
  have hshift : (fun s : ℝ => s + (t - 1)) '' Icc 0 1 ⊆ Iic 0 := by
    rintro _ ⟨s, hs, rfl⟩
    change s + (t - 1) ≤ 0
    linarith [hs.2]
  let Ft := (F k).translate (t - 1) hshift ordConnected_Icc
    (show (Icc (0 : ℝ) 1).Nontrivial from
      ⟨0, by norm_num, 1, by norm_num, by norm_num⟩)
  have hcompact : Qf (closure ((Ft.metric 0).ball x 1)) := by
    change IsCompact (closure (((F k).metric (0 + (t - 1))).ball x 1))
    exact ((F k).metric (0 + (t - 1))).aLd
      (hc k _ (by linarith)) x 1
  have kq : ∀ s ∈ Icc 0 1, ∀ y ∈ (Ft.metric 0).ball x 1,
      (Ft.connection s).iQ y ≤ 4 := by
    intro s hs y hy
    have aZ5 : y ∈ ((F k).metric (t - 1)).ball x 1 := by
      simpa only [Ft, bY.translate, zero_add] using hy
    have hy0 := fpy C F P hop k (t - 1) (by linarith) x 1 aZ5
    have bOe : y ∈ ((F k).metric 0).ball (p k) (R + 1) := by
      let : RiemannianBundle (Qd (𝓡 3) : (C k).carrier → Type _) :=
        ⟨((F k).metric 0).toRiemannianMetric⟩
      change ((F k).metric 0).edist (p k) y < ENNReal.ofReal (R + 1)
      rw [ENNReal.ofReal_add hR (by norm_num)]
      exact Manifold.riemannianEDist_triangle.trans_lt
        (ENNReal.add_lt_add_of_le_of_lt (ne_of_lt (hx.trans_lt ENNReal.ofReal_lt_top)) hx hy0)
    exact (le_abs_self _).trans (hbound k (s + (t - 1)) (by linarith [hs.2]) y
      (bOe.trans_le (ENNReal.ofReal_le_ofReal hk)))
  have clC : x ∈ (Ft.metric 0).ball x (1 / 2) := by
    change (Ft.metric 0).edist x x < ENNReal.ofReal (1 / 2)
    simp only [RiemannianMetric.edist, Manifold.riemannianEDist_self]
    positivity
  have hder := axL (C k).carrier 1 (by norm_num) (by norm_num)
    Ft x hcompact kq 1 (by norm_num) x clC
  change ((F k).connection (1 + (t - 1))).aah m x ≤
    D / (1 : ℝ) ^ ((m : ℝ) / 2) at hder
  rw [show 1 + (t - 1) = t by ring, Real.one_rpow, div_one] at hder
  exact hder
theorem yHH
    (P : auG)
    (hc : ∀ k t, t ≤ 0 → mC ((F k).metric t))
    (hop : ∀ k t, t ≤ 0 → ∀ x, ((F k).connection t).aaO x)
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hbound : ∀ k t, t ≤ 0 → ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
      |((F k).connection t).iQ x| ≤ 4)
    (d : ℕ) (Z : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 0 ≤ R → ∀ᶠ k in atTop,
      ∀ {U : Set (Qa ℝ (Fin 3))}, IsOpen U →
      ∀ {e : Qa ℝ (Fin 3) → (C k).carrier}, Qi (𝓡 3) (𝓡 3) ∞ e U →
      (∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) e y).IsInvertible) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {x : Qa ℝ (Fin 3)}, x ∈ U →
      ((F k).metric 0).edist (p k) (e x) ≤ ENNReal.ofReal R →
      (∀ v, a * ‖v‖ ^ 2 ≤ ((F k).metric (-δ)).c7 e x v v ∧
        ((F k).metric (-δ)).c7 e x v v ≤ b * ‖v‖ ^ 2) →
      (∀ j ≤ d,
        ‖iteratedFDeriv ℝ j (((F k).metric (-δ)).c7 e) x‖ ≤ Z j) →
      ∀ j ≤ d,
        ‖iteratedFDeriv ℝ j (((F k).metric 0).c7 e) x -
          iteratedFDeriv ℝ j (((F k).metric (-δ)).c7 e) x‖ ≤ B * δ := by
  choose K hK kq using fun j =>
    yHG C F p P hc hop L hL hbound j
  obtain ⟨B, hB, htime⟩ := aaI.yHF
    3 d K Z (fun j => (hK j).le) (a := Real.exp (-216) * a) (b := Real.exp 216 * b)
    (by positivity) (by positivity)
  refine ⟨B, hB, ?_⟩
  intro R hR
  filter_upwards [hL.eventually_ge_atTop (R + 1),
    (eventually_all_finite (Set.finite_Iic d)).mpr (fun j _ => kq j R hR)]
    with k hkL chw
  intro U hU e he hi δ hδ aBe x hx hdist hell oC j hj
  have apn : e x ∈ ((F k).metric 0).ball (p k) (L k) := by
    exact (hdist.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR |>.mpr
      (by linarith : R < R + 1))).trans_le (ENNReal.ofReal_le_ofReal hkL)
  have yHI : ∀ t ∈ Icc (-δ) 0, ∀ v,
      (Real.exp (-216) * a) * ‖v‖ ^ 2 ≤ ((F k).metric t).c7 e x v v ∧
      ((F k).metric t).c7 e x v v ≤ (Real.exp 216 * b) * ‖v‖ ^ 2 := by
    intro t ht v
    let w := mfderiv (𝓡 3) (𝓡 3) e x v
    have hn (s : ℝ) : 0 ≤ ((F k).metric s).inner (e x) w w := by
      by_cases hw : w = 0
      · simp [hw]
      · exact (((F k).metric s).pos _ _ hw).le
    have m5 : ∀ s ∈ Icc (-δ) 0,
        |((F k).connection s).e4 (e x) w w| ≤
          108 * ((F k).metric s).inner (e x) w w := by
      intro s hs
      have h := ((F k).connection s).bxt (e x) w
      have hdim : Module.finrank ℝ (Qd (𝓡 3) (e x)) = 3 := finrank_euclideanSpace_fin
      simp only [Fintype.card_fin, hdim] at h
      norm_num at h
      have hnorm := (le_abs_self _).trans (hbound k s hs.2 (e x) apn)
      nlinarith [mul_le_mul_of_nonneg_right hnorm (hn s)]
    have hcomp := (F k).cHo (convex_Icc (-δ) 0)
      (fun _ hs => hs.2) (e x) w 108 m5 ⟨le_rfl, by linarith⟩ ht
    have habs : |t - (-δ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hl : Real.exp (-216) ≤ Real.exp (-(2 * 108) * |t - (-δ)|) :=
      Real.exp_le_exp.mpr (by linarith)
    have hu : Real.exp ((2 * 108) * |t - (-δ)|) ≤ Real.exp 216 :=
      Real.exp_le_exp.mpr (by linarith)
    constructor
    · calc
        _ = Real.exp (-216) * (a * ‖v‖ ^ 2) := by ring
        _ ≤ Real.exp (-216) * ((F k).metric (-δ)).inner (e x) w w :=
          mul_le_mul_of_nonneg_left (hell v).1 (Real.exp_nonneg _)
        _ ≤ Real.exp (-(2 * 108) * |t - (-δ)|) * ((F k).metric (-δ)).inner (e x) w w :=
          mul_le_mul_of_nonneg_right hl (hn (-δ))
        _ ≤ _ := hcomp.1
    · calc
        _ ≤ Real.exp ((2 * 108) * |t - (-δ)|) * ((F k).metric (-δ)).inner (e x) w w := hcomp.2
        _ ≤ Real.exp 216 * ((F k).metric (-δ)).inner (e x) w w :=
          mul_le_mul_of_nonneg_right hu (hn (-δ))
        _ ≤ Real.exp 216 * (b * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hell v).2 (Real.exp_nonneg _)
        _ = _ := by ring
  exact htime (F k) hU he hi hδ aBe hx yHI
    (fun l hl t ht => chw l hl t ht.2 (e x) hdist) oC j hj
end PoincareMT.bGs
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.RiemannianMetric
private theorem lHK
    {n : ℕ} (U : Opens (Qa ℝ (Fin n)))
    (g : RiemannianMetric n U) (p x : U) :
    g.c7 (extChartAt (𝓡 n) p).symm (x : Qa ℝ (Fin n)) =
      g.inner x := by
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  have hc : extChartAt (𝓡 n) p = extChartAt (𝓡 n) x := by
    simp [extChartAt, Opens.chartAt_eq]
  rw [hc]
  ext v w
  change g.inner ((extChartAt (𝓡 n) x).symm x)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm x v)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm x w) = g.inner x v w
  have hx : (extChartAt (𝓡 n) x).symm (x : Qa ℝ (Fin n)) = x :=
    (extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)
  change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
    (x : Qa ℝ (Fin n)) = ContinuousLinearMap.id ℝ _ at hd
  rw [hd, hx]
  rfl
private theorem ioZ
    {n : ℕ} (U : Opens (Qa ℝ (Fin n)))
    (g : RiemannianMetric n U)
    (B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hcoeff : ∀ (x : U) v w, g.inner x v w = B x v w)
    (x : U) (v w : Qa ℝ (Fin n)) (r : ℕ) :
    iteratedFDeriv ℝ r
      (fun y => g.c7 (extChartAt (𝓡 n) x).symm y v w)
      (extChartAt (𝓡 n) x x) = iteratedFDeriv ℝ r (fun y => B y v w) x := by
  have heq : (fun y => g.c7 (extChartAt (𝓡 n) x).symm y v w)
      =ᶠ[𝓝 (x : Qa ℝ (Fin n))] (fun y => B y v w) := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    rw [lHK U g x ⟨y, hy⟩]
    exact hcoeff ⟨y, hy⟩ v w
  exact (heq.iteratedFDeriv ℝ r).eq_of_nhds
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
private theorem lHL
    {n : ℕ} {x₀ : Qa ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ)
    (apT : ℕ → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hseq : ∀ k, Qc ℝ ∞ (apT k) (Iic 0 ×ˢ closedBall x₀ ρ))
    (hB : Qc ℝ ∞ B (Iic 0 ×ˢ closedBall x₀ ρ))
    {t : ℝ} (ht : t ≤ 0) {x : Qa ℝ (Fin n)} (hx : x ∈ ball x₀ ρ)
    (nQ : ∀ r, Tendsto (fun k => iteratedFDerivWithin ℝ r (apT k)
      (Iic 0 ×ˢ closedBall x₀ ρ) (t, x)) atTop
      (𝓝 (iteratedFDerivWithin ℝ r B (Iic 0 ×ˢ closedBall x₀ ρ) (t, x))))
    (v w : Qa ℝ (Fin n)) :
    (∀ r, Tendsto (fun k => iteratedFDeriv ℝ r (fun y => apT k (t, y) v w) x) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun y => B (t, y) v w) x))) ∧
    Tendsto (fun k => derivWithin (fun s => apT k (s, x) v w) (Iic 0) t) atTop
      (𝓝 (derivWithin (fun s => B (s, x) v w) (Iic 0) t)) := by
  let E := Qa ℝ (Fin n)
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  have eSL : UniqueDiffOn ℝ (closedBall x₀ ρ) := by
    apply uniqueDiffOn_convex (convex_closedBall x₀ ρ)
    rw [interior_closedBall x₀ hρ.ne']
    exact ⟨x₀, by simpa using hρ⟩
  have hu := (uniqueDiffOn_Iic 0).prod eSL
  have hp : (t, x) ∈ Iic 0 ×ˢ closedBall x₀ ρ := ⟨ht, ball_subset_closedBall hx⟩
  have hs (C : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
      (hC : Qc ℝ ∞ C (Iic 0 ×ˢ closedBall x₀ ρ)) :
      Qc ℝ ∞ (fun z => C z v w) (Iic 0 ×ˢ closedBall x₀ ρ) :=
    (hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have heq (C : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
      (hC : Qc ℝ ∞ C (Iic 0 ×ˢ closedBall x₀ ρ)) (r : ℕ) :
      iteratedFDerivWithin ℝ r (fun z => C z v w) (Iic 0 ×ˢ closedBall x₀ ρ) (t, x) =
        L.compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ r C (Iic 0 ×ˢ closedBall x₀ ρ) (t, x)) := by
    exact L.iteratedFDerivWithin_comp_left (hC (t, x) hp) hu hp
      (WithTop.coe_le_coe.mpr (le_top : (r : ℕ∞) ≤ ⊤))
  have hj (r : ℕ) : Tendsto (fun k => iteratedFDerivWithin ℝ r
      (fun z => apT k z v w) (Iic 0 ×ˢ closedBall x₀ ρ) (t, x)) atTop
      (𝓝 (iteratedFDerivWithin ℝ r (fun z => B z v w)
        (Iic 0 ×ˢ closedBall x₀ ρ) (t, x))) := by
    rw [heq B hB r]
    have hpost := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin r => ℝ × E) (E →L[ℝ] E →L[ℝ] ℝ) ℝ L).continuous.tendsto _).comp
        (nQ r)
    exact hpost.congr (fun k => (heq (apT k) (hseq k) r).symm)
  exact ⟨fun r => PoincareMT.bcx.yFM
    hρ _ _ (fun k => hs _ (hseq k)) (hs _ hB) ht hx r (hj r),
    PoincareMT.bcx.yFN hρ _ _
      (fun k => hs _ (hseq k)) (hs _ hB) ht (ball_subset_closedBall hx) (hj 1)⟩
theorem yF9
    {n : ℕ} {x₀ : Qa ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ)
    (U : Opens (Qa ℝ (Fin n)))
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ ball x₀ ρ)
    (aeN : ℕ → bY n U (Iic 0))
    (apT : ℕ → ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hseq : ∀ k, Qc ℝ ∞ (apT k) (Iic 0 ×ˢ closedBall x₀ ρ))
    (hB : Qc ℝ ∞ B (Iic 0 ×ˢ closedBall x₀ ρ))
    (hcoeff : ∀ k t, t ≤ 0 → ∀ (x : U) (v w : Qd (𝓡 n) x),
      ((aeN k).metric t).inner x v w = apT k (t, x) v w)
    (hsymm : ∀ t ≤ 0, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v)
    (jG : ∀ t ≤ 0, ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧
      ∀ v, c * ‖v‖ ^ 2 ≤ B (t, x) v v)
    (nQ : ∀ r K, Qf K → K ⊆ Iic 0 ×ˢ closedBall x₀ ρ →
      Qh
        (fun k => iteratedFDerivWithin ℝ r (apT k) (Iic 0 ×ˢ closedBall x₀ ρ))
        (iteratedFDerivWithin ℝ r B (Iic 0 ×ˢ closedBall x₀ ρ)) atTop K) :
    ∃ F : bY n U (Iic 0), ∀ t ≤ 0, ∀ (x : U) (v w : Qd (𝓡 n) x),
      (F.metric t).inner x v w = B (t, x) v w := by
  obtain ⟨g, hg, dTx⟩ := RiemannianMetric.pi1
    U B (hB.mono (prod_mono subset_rfl (hU.trans ball_subset_closedBall))) hsymm jG
  let D : ∀ t, aO (g t) := fun t => (g t).fFD U
  have hj (t : ℝ) (ht : t ≤ 0) (x : U) (v w : Qa ℝ (Fin n)) := by
    apply lHL hρ apT B hseq hB ht (hU x.property) ?_ v w
    intro r
    exact (nQ r {(t, (x : Qa ℝ (Fin n)))} isCompact_singleton
      (singleton_subset_iff.mpr ⟨ht, ball_subset_closedBall (hU x.property)⟩)).tendsto_at
        (mem_singleton _)
  have heq := piX aeN g D (uniqueDiffOn_Iic 0) hg
  have bVO : ∀ t ∈ Iic (0 : ℝ), ∀ (x : U) (v w : Qd (𝓡 n) x),
      HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * (D t).e4 x v w) (Iic 0) t := by
    apply heq
    · intro t ht x r _ a c
      simpa only [RiemannianMetric.ioZ U (g t)
          (fun y => B (t, y)) (dTx t ht),
        RiemannianMetric.ioZ U ((aeN _).metric t)
          (fun y => apT _ (t, y)) (hcoeff _ t ht)] using
        (hj t ht x (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ c)).1 r
    · intro t ht x v w
      have hlim : derivWithin (fun s => (g s).inner x v w) (Iic 0) t =
          derivWithin (fun s => B (s, x) v w) (Iic 0) t :=
        derivWithin_congr (fun s hs => dTx s hs x v w) (dTx t ht x v w)
      have hsrc (k : ℕ) : derivWithin (fun s => ((aeN k).metric s).inner x v w) (Iic 0) t =
          derivWithin (fun s => apT k (s, x) v w) (Iic 0) t :=
        derivWithin_congr (fun s hs => hcoeff k s hs x v w) (hcoeff k t ht x v w)
      simpa only [hlim, hsrc] using (hj t ht x v w).2
  exact ⟨{
    metric := g
    connection := D
    interval := (aeN 0).interval
    nontrivial := (aeN 0).nontrivial
    smooth := hg
    equation := bVO }, dTx⟩
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
theorem yGa
    {n : ℕ} (C : ℕ → d5.{u} n)
    {x₀ : Qa ℝ (Fin n)} {ρ : ℝ} (hρ : 0 < ρ)
    (aeN : ∀ k, bY n (C k).carrier (Iic 0))
    (Φ : ∀ k, Qv (𝓡 n) (𝓡 n)
      (Qa ℝ (Fin n)) (C k).carrier ∞)
    (hsource : ∀ᶠ k : ℕ in atTop, closedBall x₀ ρ ⊆ (Φ k).source)
    (U : Opens (Qa ℝ (Fin n)))
    (hU : (U : Set (Qa ℝ (Fin n))) ⊆ ball x₀ ρ)
    (B : ℝ × Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qc ℝ ∞ B (Iic 0 ×ˢ closedBall x₀ ρ))
    (hsymm : ∀ t ≤ 0, ∀ x ∈ U, ∀ v w, B (t, x) v w = B (t, x) w v)
    (jG : ∀ t ≤ 0, ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧
      ∀ v, c * ‖v‖ ^ 2 ≤ B (t, x) v v)
    (nQ : ∀ r K, Qf K → K ⊆ Iic 0 ×ˢ closedBall x₀ ρ →
      Qh
        (fun k => iteratedFDerivWithin ℝ r
          (fun z : ℝ × Qa ℝ (Fin n) =>
            ((aeN k).metric z.1).c7 (Φ k) z.2)
          (Iic 0 ×ˢ closedBall x₀ ρ))
        (iteratedFDerivWithin ℝ r B (Iic 0 ×ˢ closedBall x₀ ρ)) atTop K) :
    ∃ F : bY n U (Iic 0), ∀ t ≤ 0, ∀ (x : U) (v w : Qd (𝓡 n) x),
      (F.metric t).inner x v w = B (t, x) v w := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsource
  have hUΦ (k : ℕ) : (U : Set (Qa ℝ (Fin n))) ⊆
      (Φ (max k N)).source :=
    (hU.trans ball_subset_closedBall).trans (hN _ (le_max_right k N))
  let aGh (k : ℕ) :=
    (aeN (max k N)).io0 (Φ (max k N)) U (hUΦ k)
  apply yF9 hρ U hU aGh
    (fun k z => ((aeN (max k N)).metric z.1).c7
      (Φ (max k N)) z.2) B ?_ hB ?_ hsymm jG ?_
  · intro k
    exact ((aeN (max k N)).bdY
      (Φ (max k N)).open_source (Φ (max k N)).contMDiffOn_toFun).mono
        (prod_mono subset_rfl (hN _ (le_max_right k N)))
  · intro k t _ x v w
    exact jL8 (aeN (max k N)) (Φ (max k N)) U (hUΦ k) t x v w
  · intro r K hK hKΩ
    apply (nQ r K hK hKΩ).congr
    filter_upwards [eventually_ge_atTop N] with k hk z _
    rw [max_eq_left hk]
end PoincareMT.bY
end
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 600000 in
theorem yQ9
    (bFE : c3z.{0, 0, 0, 0, 0})
    {n : ℕ} {s' s : ℝ} {T0 : ℝ≥0∞} {J : ℕ → Set ℝ}
    (hzero : s' < 0 ∧ 0 < s)
    {S : auw n s' s}
    (G : adL S)
    (axR : ∀ k, bY n (S.carrier k).carrier (J k))
    (htime : ∀ A : ℝ, 0 < A → ENNReal.ofReal A < T0 →
      ∀ᶠ k in atTop, Icc (-A) 0 ⊆ J k)
    (F : bY n G.f9.carrier (acV T0)) :
    let f := fun (q : G.f9.carrier) k
        (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
      ((axR (G.subsequence k)).metric z.1).c7
        ((fun y => ((G.embedding k).toFun (0, y)).2) ∘
          (extChartAt (𝓡 n) q).symm) z.2
    let g := fun (q : G.f9.carrier)
        (z : ℝ × EuclideanSpace ℝ (Fin n)) =>
      (F.metric z.1).c7 (extChartAt (𝓡 n) q).symm z.2
    (∀ (q : G.f9.carrier) (m : ℕ)
        (K : Set (ℝ × EuclideanSpace ℝ (Fin n))),
      IsCompact K → K ⊆ acV T0 ×ˢ
        (extChartAt (𝓡 n) q).target →
      TendstoUniformlyOn
        (fun k => iteratedFDerivWithin ℝ m (f q k)
          (acV T0 ×ˢ (extChartAt (𝓡 n) q).target))
        (iteratedFDerivWithin ℝ m (g q)
          (acV T0 ×ˢ (extChartAt (𝓡 n) q).target)) atTop K) →
    ∀ (q : G.f9.carrier) (p : EuclideanSpace ℝ (Fin n)),
      p ∈ (extChartAt (𝓡 n) q).target →
      ∀ t ∈ acV T0, ∀ (r : ℕ) (a b : Fin n),
        Tendsto (fun k => iteratedFDeriv ℝ r
          (fun y => f q k (t, y)
            (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b)) p) atTop
          (𝓝 (iteratedFDeriv ℝ r
            (fun y => g q (t, y)
              (EuclideanSpace.basisFun (Fin n) ℝ a)
              (EuclideanSpace.basisFun (Fin n) ℝ b)) p)) := by
  classical
  intro f g qO q p hp t ht r a b
  let E := EuclideanSpace ℝ (Fin n)
  let : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let B := E →L[ℝ] E →L[ℝ] ℝ
  let c := extChartAt (𝓡 n) q
  obtain ⟨δ, hδ, hδH⟩ := Metric.isOpen_iff.mp
    (isOpen_Iio.preimage ENNReal.continuous_ofReal) (-t) ht.2
  let A := -t + δ / 2
  have hAt : -t < A := by dsimp only [A]; linarith
  have hA : 0 < A := (neg_nonneg.mpr ht.1).trans_lt hAt
  have hAh : ENNReal.ofReal A < T0 := by
    apply hδH
    change dist A (-t) < δ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hAt.le)]
    dsimp only [A]
    linarith
  have cQ : Ioc (-A) (0 : ℝ) ⊆ acV T0 := by
    intro u hu
    exact ⟨hu.2, (ENNReal.ofReal_le_ofReal (show -u ≤ A by linarith [hu.1])).trans_lt hAh⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_extChartAt_target (I := 𝓡 n) q) p hp
  let ρ : ℝ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  let U := Metric.ball p ρ
  let iC5 := Metric.closedBall p ρ
  have hU : IsOpen U := Metric.isOpen_ball
  have mfs : IsCompact iC5 := isCompact_closedBall p ρ
  have hKc : iC5 ⊆ c.target :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hUc : U ⊆ c.target := Metric.ball_subset_closedBall.trans hKc
  have hpU : p ∈ U := Metric.mem_ball_self hρ
  have lC {y : E} (hy : y ∈ c.target) :
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm y :=
    (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hy).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  obtain ⟨N, hN⟩ := G.aoZ
    (mfs.image_of_continuousOn
      ((contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono hKc))
  let ψ (k : ℕ) : G.f9.carrier → (S.carrier (G.subsequence k)).carrier :=
    fun y => ((G.embedding k).toFun (0, y)).2
  have hmaps : ∀ᶠ k : ℕ in atTop,
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ (ψ k ∘ c.symm) U := by
    filter_upwards [eventually_ge_atTop N] with k hk y hy
    have hx : c.symm y ∈ G.exhaustion k := G.auQ hk
      (hN (mem_image_of_mem c.symm (Metric.ball_subset_closedBall hy)))
    exact (((G.embedding k).aVQ (G.ae9 k)
      hzero hx).comp y (lC (hUc hy))).contMDiffWithinAt
  let D := acV T0 ×ˢ c.target
  let cTY := Ioc (-A) (0 : ℝ) ×ˢ U
  have hsource : ∀ᶠ k : ℕ in atTop, ContDiffOn ℝ ∞ (f q k) cTY := by
    filter_upwards [hmaps,
      G.ahP.tendsto_atTop.eventually (htime A hA hAh)] with k hk yRa
    exact ((axR (G.subsequence k)).bdY hU hk).mono
      (prod_mono (fun u hu => yRa ⟨hu.1.le, hu.2⟩) (Subset.refl _))
  have htarget : ContDiffOn ℝ ∞ (g q) cTY :=
    (F.bdY hU
      ((contMDiffOn_extChartAt_symm (n := ∞) q).mono hUc)).mono
        (prod_mono cQ (Subset.refl _))
  have hinter : D ∩ (Ioi (-A) ×ˢ U) = cTY := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨⟨hz.2.1, hz.1.1.1⟩, hz.2.2⟩
    · intro z hz
      exact ⟨⟨cQ hz.1, hUc hz.2⟩, ⟨hz.1.1, hz.2⟩⟩
  have arT (v : ℝ × E → B) {z : ℝ × E} (hz : z ∈ cTY) :
      iteratedFDerivWithin ℝ r v cTY z = iteratedFDerivWithin ℝ r v D z := by
    rw [← hinter]
    exact iteratedFDerivWithin_inter_open (isOpen_Ioi.prod hU) ⟨hz.1.1, hz.2⟩
  have af9 : ({(t, p)} : Set (ℝ × E)) ⊆ cTY :=
    singleton_subset_iff.mpr ⟨⟨by linarith, ht.1⟩, hpU⟩
  have hlocal : TendstoUniformlyOn
      (fun k => iteratedFDerivWithin ℝ r (f q k) cTY)
      (iteratedFDerivWithin ℝ r (g q) cTY) atTop ({(t, p)} : Set (ℝ × E)) := by
    refine ((qO q r {(t, p)} isCompact_singleton
      (singleton_subset_iff.mpr ⟨ht, hp⟩)).congr ?_).congr_right ?_
    · exact Eventually.of_forall fun k z hz => (arT (f q k) (af9 hz)).symm
    · intro z hz
      exact (arT (g q) (af9 hz)).symm
  have hr : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have ag1 := bFE hlocal (uniqueDiffOn_Ioc (-A) 0)
    hU af9 hsource htarget hr
  let L : B →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ b)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin n) ℝ a))
  let Lr := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin r => E) B ℝ L
  have heval := (Lr.uniformContinuous.comp_tendstoUniformlyOn ag1).tendsto_at
    (mem_singleton (t, p))
  have abE : ContDiffAt ℝ ∞ (fun y => g q (t, y)) p :=
    (F.metric t).aii (lC hp)
  change Tendsto (fun k => iteratedFDeriv ℝ r (L ∘ fun y => f q k (t, y)) p)
    atTop (𝓝 (iteratedFDeriv ℝ r (L ∘ fun y => g q (t, y)) p))
  rw [L.iteratedFDeriv_comp_left abE hr]
  refine heval.congr' ?_
  filter_upwards [hmaps] with k hk
  exact (L.iteratedFDeriv_comp_left
    (((axR (G.subsequence k)).metric t).aii
      (hk.contMDiffAt (hU.mem_nhds hpU))) hr).symm
end PoincareMT.M30
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
  bY.aK7 bY.aK8 bY.aK9
  bY.bsl bY.bZx bY.bZy
theorem p7E
    {T B rho v : ℝ} (hT : 0 < T) (jD : 0 < rho) (hv : 0 < v)
    (N : ℕ → Type u)
    [∀ k, TopologicalSpace (N k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N k)]
    [∀ k, IsManifold (𝓡 3) ∞ (N k)]
    [∀ k, T3Space (N k)] [∀ k, SecondCountableTopology (N k)]
    [∀ k, ConnectedSpace (N k)]
    [∀ k, MeasurableSpace (N k)] [∀ k, BorelSpace (N k)]
    (G : ∀ k, bY 3 (N k) (Icc (-T) 0)) (p : ∀ k, N k)
    (kq : ∀ k, ∀ t ∈ Icc (-T) 0, ∀ x : N k,
      ((G k).connection t).iQ x ≤ B)
    (z9 : ∀ᶠ k in atTop, ENNReal.ofReal v ≤
      ((G k).metric 0).e6 (((G k).metric 0).ball (p k) rho))
    (hcompact : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop,
      IsCompact (closure (((G k).metric 0).ball (p k) A))) :
    ∃ H : axa 3 (-T / 2) (T / 2),
      ∀ k,
        let C := H.sequence.carrier k
        let : TopologicalSpace C.carrier := C.topologicalSpace
        let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier := C.chartedSpace
        let : IsManifold (𝓡 3) ∞ C.carrier := C.isManifold
        ∃ e : C.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N k,
          e (H.sequence.flow k).base = p k ∧
          ∀ (t : ℝ) (x : C.carrier) (a b : TangentSpace (𝓡 3) x),
            ((H.sequence.flow k).flow.metric t).inner x a b =
              ((G k).metric (t - T / 2)).inner (e x)
                (mfderiv (𝓡 3) (𝓡 3) e x a) (mfderiv (𝓡 3) (𝓡 3) e x b) := by
  classical
  let K : ℝ := max B 1
  let L : ℝ := (3 : ℝ) ^ 3 * K
  let E : ℝ := Real.exp (L * T)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_right B 1)
  have hL : 0 ≤ L := mul_nonneg (by positivity) hK
  have hE : 0 < E := Real.exp_pos _
  have hzero : (0 : ℝ) ∈ Icc (-T) 0 := ⟨by linarith, le_rfl⟩
  have href : -(T / 2) ∈ Icc (-T) 0 := ⟨by linarith, by linarith⟩
  have m5 (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-T) 0) (x : N k)
      (w : TangentSpace (𝓡 3) x) :
      |((G k).connection t).e4 x w w| ≤ L * ((G k).metric t).inner x w w := by
    have hQ : 0 ≤ ((G k).metric t).inner x w w := by
      by_cases hw : w = 0
      · subst w; simp
      · exact (((G k).metric t).pos x w hw).le
    have hnorm := ((G k).connection t).bxt x w
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 :=
      finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((kq k t ht x).trans (le_max_left B 1))
        (by positivity)) hQ)
  have mfi (A : ℝ) (hA : 0 < A) : ∀ᶠ k in atTop,
      IsCompact (closure (((G k).metric (-(T / 2))).ball (p k) A)) := by
    filter_upwards [hcompact (E * A) (mul_pos hE hA)] with k hk
    apply hk.of_isClosed_subset isClosed_closure
    apply closure_mono
    have hball := (G k).d7o
      (convex_Icc (-T) 0) (Subset.refl _) (p k) A L href hzero
      (fun t ht x _ w => m5 k t ht x w)
    have bWB : |(0 : ℝ) - -(T / 2)| ≤ T := by
      rw [zero_sub, neg_neg, abs_of_pos (half_pos hT)]
      linarith
    have hexp : Real.exp (L * |(0 : ℝ) - -(T / 2)|) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bWB hL)
    intro x hx
    exact (hball hx).trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hexp hA.le))
  let yLz : ℕ → d5.{u} 3 := fun k => {
    carrier := N k
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := inferInstance
    chartedSpace := inferInstance
    isManifold := inferInstance
    t2Space := inferInstance
    t3Space := inferInstance
    abd := inferInstance
    connected := isConnected_univ }
  let gLs : ℕ → d5.{0} 3 := fun k => (yLz k).shrink
  have hshift : (fun t : ℝ => t + -(T / 2)) '' Ioo (-T / 2) (T / 2) ⊆
      Icc (-T) 0 := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hne : (Ioo (-T / 2) (T / 2)).Nontrivial := by
    refine ⟨-T / 4, ⟨by linarith, by linarith⟩,
      T / 4, ⟨by linarith, by linarith⟩, by linarith⟩
  let d6b (k : ℕ) : bY 3 (gLs k).carrier (Ioo (-T / 2) (T / 2)) :=
    (G k).shrink.translate (-(T / 2)) hshift ordConnected_Ioo hne
  let S : auw 3 (-T / 2) (T / 2) := {
    carrier := gLs
    flow := fun k => {
      base := equivShrink (N k) (p k)
      flow := d6b k
      e6 := (gLs k).cg9 ((d6b k).metric 0)
      dDG := fun _ _ => (1, 0)
      eSJ := fun _ _ => rfl
      dpn := fun _ _ => rfl } }
  have jUO (k : ℕ) (t : ℝ) (ht : t ∈ Ioo (-T / 2) (T / 2))
      (x : (gLs k).carrier) :
      ((S.flow k).flow.connection t).iQ x ≤ K := by
    change ((G k).shrink.connection (t - T / 2)).iQ x ≤ K
    rw [bY.cQ5]
    exact (kq k (t - T / 2) (hshift ⟨t, ht, rfl⟩) _).trans (le_max_left B 1)
  have eWW (k : ℕ) (A : ℝ) :
      (S.flow k).azx A = (equivShrink (N k)).symm ⁻¹'
        (((G k).metric (-(T / 2))).ball (p k) A) := by
    ext x
    change ((G k).shrink.metric (0 + -(T / 2))).edist
      (equivShrink (N k) (p k)) x < ENNReal.ofReal A ↔ _
    rw [zero_add, bY.cj6, Equiv.symm_apply_apply]
    rfl
  have ark : ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧ ∀ᶠ k in atTop,
      ENNReal.ofReal (κ * r ^ 3) ≤ (S.flow k).c2e r := by
    let r : ℝ := E * rho
    let w : ℝ := Real.exp (-((3 : ℝ) * L * T)) * v
    let iC3 : ℝ := w / r ^ 3
    let c : ℝ := (aO1 3).toReal
    have hr : 0 < r := mul_pos hE jD
    have hw : 0 < w := mul_pos (Real.exp_pos _) hv
    have p7F : 0 < iC3 := div_pos hw (pow_pos hr 3)
    have hc : 0 < c := ENNReal.toReal_pos (edN 3).ne'
      (f0K 3)
    have ad7 : iC3 * r ^ 3 = w := div_mul_cancel₀ _ (pow_ne_zero 3 hr.ne')
    refine ⟨r, iC3 / c, hr, div_pos p7F hc, ?_⟩
    filter_upwards [z9] with k hk
    have aE3 := yLA
      (G k) hT (p k) (kq k) hk
    have hvol := (aE3 (-(T / 2)) href).2
    have cQ : ENNReal.ofReal (iC3 * r ^ 3) ≤
        m7 ((G k).shrink.metric (-(T / 2)))
          (((G k).shrink.metric (-(T / 2))).ball (equivShrink (N k) (p k)) r) := by
      rw [ad7, auP,
        bY.eOf, Equiv.symm_apply_apply]
      exact hvol
    have dDH := gK6 (gLs k)
      ((G k).shrink.metric (-(T / 2)))
      (((G k).shrink.metric (-(T / 2))).ball (equivShrink (N k) (p k)) r)
      p7F hr cQ
    change ENNReal.ofReal ((iC3 / c) * r ^ 3) ≤
      (gLs k).cg9 ((G k).shrink.metric (0 + -(T / 2)))
        (((G k).shrink.metric (0 + -(T / 2))).ball (equivShrink (N k) (p k)) r)
    simpa only [zero_add] using dDH
  let H : axa 3 (-T / 2) (T / 2) := {
    aTF := ⟨by linarith, by linarith⟩
    sequence := S
    dTu := fun _ => rfl
    dpo := by
      intro A hA
      filter_upwards [mfi A hA] with k hk
      dsimp only
      rw [eWW]
      let e := (Poincare.Topology.SecondCountable.bBI (N k)).symm
      change IsCompact (closure (e ⁻¹' (((G k).metric (-(T / 2))).ball (p k) A)))
      rw [← e.preimage_closure]
      exact e.isCompact_preimage.mpr hk
    evx := by
      intro A _ I _ _ _ hI
      refine ⟨K, hK, Eventually.of_forall (fun k => ?_)⟩
      refine ⟨aNa.refl (S.flow k)
        (I ×ˢ (S.flow k).azx A), fun _ _ => rfl, ?_⟩
      exact ⟨hK, fun t ht x _ => jUO k t (hI ht) x⟩
    cmZ := by
      intro A _
      refine ⟨K, hK, Eventually.of_forall (fun k => ?_)⟩
      dsimp only
      intro _ _ t ht x _
      exact jUO k t ht x
    cSE := ark }
  refine ⟨H, ?_⟩
  intro k
  dsimp only
  refine ⟨(Poincare.Manifold.buK (𝓡 3) (N k)).symm, ?_, ?_⟩
  · exact (equivShrink (N k)).symm_apply_apply (p k)
  · intro t x a b
    rfl
end PoincareMT.M30
end
section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M30
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space
theorem yMk
    {n : ℕ} {a b : ℝ} {S : auw n a b}
    (G : adL S) (hzero : a < 0 ∧ 0 < b)
    {J : Set ℝ} (F : ∀ k, bY n (S.carrier k).carrier J)
    (q : G.f9.carrier)
    (U : Opens (Qa ℝ (Fin n)))
    (K : Set (Qa ℝ (Fin n))) (hK : Qf K)
    (hUK : (U : Set (Qa ℝ (Fin n))) ⊆ K)
    (aHh : K ⊆ (extChartAt (𝓡 n) q).target) :
    ∃ N : ℕ, ∃ aGh : ℕ → bY n U J,
      ∀ k (t : ℝ) (x : U) (v w : Qd (𝓡 n) x),
        ((aGh k).metric t).inner x v w =
          ((F (G.subsequence (max N k))).metric t).c7
            ((fun y => ((G.embedding (max N k)).toFun (0, y)).2) ∘
              (extChartAt (𝓡 n) q).symm) x v w := by
  classical
  have hcont : Ql (extChartAt (𝓡 n) q).symm K :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.mono aHh
  obtain ⟨N, hN⟩ := G.aoZ (hK.image_of_continuousOn hcont)
  let e (i : ℕ) :=
    (G.embedding i).baT (G.ae9 i) hzero
  let d (i : ℕ) : Qv (𝓡 n) (𝓡 n) G.f9.carrier
      (S.carrier (G.subsequence i)).carrier ∞ := {
    toPartialEquiv := (e i).toPartialEquiv
    open_source := (e i).open_source
    open_target := (e i).open_target
    contMDiffOn_toFun := fun x hx =>
      ((G.embedding i).aVQ (G.ae9 i) hzero hx).contMDiffWithinAt
    contMDiffOn_invFun := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((G.embedding i).cBx
        (G.ae9 i) hzero hx).contMDiffWithinAt }
  let c : Qv (𝓡 n) (𝓡 n) G.f9.carrier
      (Qa ℝ (Fin n)) ∞ := {
    toPartialEquiv := (chartAt (Qa ℝ (Fin n)) q).toPartialEquiv
    open_source := (chartAt (EuclideanSpace ℝ (Fin n)) q).open_source
    open_target := (chartAt (EuclideanSpace ℝ (Fin n)) q).open_target
    contMDiffOn_toFun := contMDiffOn_chart
    contMDiffOn_invFun := contMDiffOn_chart_symm }
  have cxT : (c.symm : Qa ℝ (Fin n) → G.f9.carrier) =
      (extChartAt (𝓡 n) q).symm := by
    rw [extChartAt_coe_symm]
    rfl
  have bW4 : c.target = (extChartAt (𝓡 n) q).target := by
    simp only [extChartAt_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ]
    rfl
  let Φ (i : ℕ) := c.symm.trans (d i)
  have yMB (i : ℕ) :
      (Φ i : Qa ℝ (Fin n) → (S.carrier (G.subsequence i)).carrier) =
        (fun y => ((G.embedding i).toFun (0, y)).2) ∘ (extChartAt (𝓡 n) q).symm := by
    change (fun y => ((G.embedding i).toFun (0, y)).2) ∘
      (c.symm : Qa ℝ (Fin n) → G.f9.carrier) = _
    rw [cxT]
  have yMC (i : ℕ) : (Φ i).source =
      (extChartAt (𝓡 n) q).target ∩ (extChartAt (𝓡 n) q).symm ⁻¹' G.exhaustion i := by
    change c.target ∩ (c.symm : EuclideanSpace ℝ (Fin n) → G.f9.carrier) ⁻¹'
      G.exhaustion i = _
    rw [bW4, cxT]
  have hU (k : ℕ) : (U : Set (Qa ℝ (Fin n))) ⊆ (Φ (max N k)).source := by
    rw [yMC]
    intro x hx
    exact ⟨aHh (hUK hx), G.auQ (le_max_left N k)
      (hN (mem_image_of_mem _ (hUK hx)))⟩
  let aGh (k : ℕ) :=
    (F (G.subsequence (max N k))).io0 (Φ (max N k)) U (hU k)
  refine ⟨N, aGh, ?_⟩
  intro k t x v w
  change (((F (G.subsequence (max N k))).io0
    (Φ (max N k)) U (hU k)).metric t).inner x v w = _
  rw [bY.jL8, yMB]
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oz
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qy M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
theorem waG
    (P : dS3.{u})
    (K : oz 3 M) (x : M) (v w : Qd (𝓡 3) x)
    (hv : (K.flow.metric 0).inner x v v = 1)
    (hw : (K.flow.metric 0).inner x w w = 1)
    (hvw : (K.flow.metric 0).inner x v w = 0)
    (hzero : (K.flow.connection 0).jW x v w v w = 0) :
    Nonempty (bfV K) ∨
      Nonempty (bvY K) ∨
      Nonempty (ais K) := by
  obtain ⟨c, _, F, q, hs, hc, hl, hm, jg, p8⟩ :=
    K.waN P x v w hv hw hvw hzero
  apply eva.waO F q hs hl hm
  apply jKH.waP q hc _ p8
  intro d hd
  let e := eva.lDJ q hl d hd
  obtain ⟨L, s, hsign, r, zF⟩ := F.waQ jg e
    (eva.waR q hl d hd F hm)
  exact ⟨L, s, r, hsign, zF⟩
end PoincareMT.oz
end
end
section
set_option maxHeartbeats 800000
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qe E M]
  [Qg (𝓡 3) ∞ M]
theorem wfT
    (F : bY 3 M (Iic 0))
    (q : M) {K : Set M} (hK : Qf K)
    (aHh : K ⊆ (extChartAt (𝓡 3) q).source)
    {ι : Type*} (f : ι → E → M)
    (hf : ∀ i, ∃ U, IsOpen U ∧ (0 : E) ∈ U ∧
      Qi (𝓡 3) (𝓡 3) ∞ (f i) U)
    (hmap : ∀ i, f i 0 ∈ K)
    (m : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hfj : ∀ i j, 1 ≤ j → j ≤ m + 1 →
      ‖iteratedFDeriv ℝ j ((extChartAt (𝓡 3) q) ∘ f i) 0‖ ≤ C)
    {κ : Type*} {l : Filter κ}
    {r : ℝ} (hr : 0 < r) {s : κ → ℝ} (hs : Tendsto s l (𝓝 r))
    (tau : κ → ℝ) (kB : ∀ k, tau k ∈ Icc (-1 : ℝ) 0)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in l, ∀ i j, j ≤ m →
      ‖iteratedFDeriv ℝ j (fun y =>
        s k • (F.metric (tau k / s k)).aiY (f i) y -
        r • (F.metric (tau k / r)).aiY (f i) y) 0‖ ≤ eta := by
  let c := extChartAt (𝓡 3) q
  let alpha := fun i => c ∘ f i
  let L := c '' K
  have hL : Qf L := hK.image_of_continuousOn
    ((continuousOn_extChartAt q).mono aHh)
  have hLc : L ⊆ c.target := image_subset_iff.mpr fun x hx => c.map_source (aHh hx)
  have aal (i : ι) : Qo ℝ ∞ (alpha i) 0 := by
    obtain ⟨U, hU, h0, hfi⟩ := hf i
    exact contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_extChartAt (n := ∞) (x := q)).contMDiffAt
        (by simpa only [extChartAt_source] using
          (isOpen_extChartAt_source (I := 𝓡 3) q).mem_nhds (aHh (hmap i)))).comp 0
          (hfi.contMDiffAt (hU.mem_nhds h0)))
  have hcoef (t : ℝ) (y : E) (hy : y ∈ c.target) :
      Qo ℝ ∞ ((F.metric t).aiY c.symm) y :=
    (F.metric t).b4O
      ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
        ((isOpen_extChartAt_target q).mem_nhds hy))
  let B := fun k y => s k • (F.metric (tau k / s k)).aiY c.symm y -
    r • (F.metric (tau k / r)).aiY c.symm y
  have hBs : ∀ᶠ k in l, ∀ y ∈ L, Qo ℝ ∞ (B k) y := by
    filter_upwards [] with k y hy
    exact ((hcoef _ y (hLc hy)).const_smul (s k)).sub
      ((hcoef _ y (hLc hy)).const_smul r)
  have hBj : ∀ delta : ℝ, 0 < delta → ∀ᶠ k in l, ∀ y ∈ L, ∀ j, j ≤ m →
      ‖iteratedFDeriv ℝ j (B k) y‖ ≤ delta := by
    intro delta hdelta
    have he (j : ℕ) : ∀ᶠ k in l, ∀ y ∈ L,
        ‖iteratedFDeriv ℝ j (B k) y‖ ≤ delta := by
      have hc := F.we8
        (isOpen_extChartAt_target q) (contMDiffOn_extChartAt_symm (n := ∞) q)
        hL hLc hr hs j
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc delta hdelta] with k hk y hy
      have h := (hk (tau k, y) ⟨kB k, hy⟩).le
      rw [dist_comm, dist_eq_norm] at h
      rw [show iteratedFDeriv ℝ j (B k) y =
          iteratedFDeriv ℝ j (fun z => s k •
            (F.metric (tau k / s k)).aiY c.symm z) y -
          iteratedFDeriv ℝ j (fun z => r •
            (F.metric (tau k / r)).aiY c.symm z) y from
        iteratedFDeriv_sub_apply
          (((hcoef _ y (hLc hy)).const_smul (s k)).of_le
            (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)))
          (((hcoef _ y (hLc hy)).const_smul r).of_le
            (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)))]
      exact h
    filter_upwards [(eventually_all_finite (finite_Iic m)).mpr
      (fun j _ => he j)] with k hk y hy j hj
    exact hk j hj y hy
  have hb := bmS.peN
    (B := B) (f := alpha) (fun _ : ι => (0 : E)) aal
    (fun i => mem_image_of_mem c (hmap i)) hBs m hC hfj hBj jh
  filter_upwards [hb] with k hk i j hj
  obtain ⟨U, hU, h0, hfi⟩ := hf i
  let V := U ∩ f i ⁻¹' c.source
  have hV : IsOpen V := hfi.continuousOn.isOpen_inter_preimage hU
    (isOpen_extChartAt_source (I := 𝓡 3) q)
  have h0V : (0 : E) ∈ V := ⟨h0, aHh (hmap i)⟩
  have wfU : Qc ℝ ∞ (alpha i) V := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (contMDiffOn_extChartAt (n := ∞) (x := q)).comp
      (hfi.mono inter_subset_left)
      (fun y hy => by simpa only [c, extChartAt_source] using hy.2)
  have heq : (fun y => (B k (alpha i y)).bilinearComp
      (fderiv ℝ (alpha i) y) (fderiv ℝ (alpha i) y)) =ᶠ[𝓝 (0 : E)]
      (fun y => s k • (F.metric (tau k / s k)).aiY (f i) y -
        r • (F.metric (tau k / r)).aiY (f i) y) := by
    filter_upwards [hV.mem_nhds h0V] with y hy
    have hcs := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (c.map_source hy.2))
    have hcomp : c.symm ∘ alpha i =ᶠ[𝓝 y] f i := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact c.left_inv hz.2
    have hdiff := (wfU.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
    have hsource := (F.metric (tau k / s k)).d37
      (hcs.mdifferentiableAt (by simp)) hdiff hcomp
    have abE := (F.metric (tau k / r)).d37
      (hcs.mdifferentiableAt (by simp)) hdiff hcomp
    ext v w
    exact congrArg₂ (fun a b : ℝ => s k * a - r * b)
      (congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v w) hsource)
      (congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v w) abE)
  rw [← (heq.iteratedFDeriv ℝ j).self_of_nhds]
  exact hk i j hj
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
  normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
namespace aGJ
variable {kappa : ℝ} {source target : awl kappa}
  {U : Set target.carrier.carrier}
theorem jKy
    (e : aGJ (source := source) (target := target) (Iic 0 ×ˢ U))
    (hU : IsOpen U) (q : target.carrier.carrier)
    {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target)
    (hx : (extChartAt (𝓡 3) q).symm z ∈ U) :
    Qq (𝓡 3) (𝓡 3) ∞
      (fun y ↦ (e.toFun (0, (extChartAt (𝓡 3) q).symm y)).2) z ∧
      Function.Injective (mfderiv (𝓡 3) (𝓡 3)
        (fun y ↦ (e.toFun (0, (extChartAt (𝓡 3) q).symm y)).2) z) := by
  let c := extChartAt (𝓡 3) q
  let f := fun x ↦ (e.toFun (0, x)).2
  have hc := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hz).contMDiffAt
    (extChartAt_target_mem_nhds' hz)
  have hf := e.eSy hU (show (0 : ℝ) ∈ Iic 0 by simp) hx
  refine ⟨hf.comp z hc, ?_⟩
  change Function.Injective (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) z)
  rw [mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
  have hi : (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm hz
  exact (e.pew hU (show (0 : ℝ) ∈ Iic 0 by simp) hx).comp hi.injective
private theorem wet
    (e : aGJ (source := source) (target := target) (Iic 0 ×ˢ U))
    (hU : IsOpen U)
    (nT : ∀ t : ℝ, t ≤ 0 → ∀ x ∈ U,
      (e.toFun (t, x)).2 = (e.toFun (0, x)).2)
    (q : target.carrier.carrier) (a b : Fin 3)
    {t : ℝ} (ht : t ≤ 0) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target)
    (hx : (extChartAt (𝓡 3) q).symm z ∈ U) :
    dDn e q a b (t, z) =
      (source.flow.flow.metric t).c7
        (fun y ↦ (e.toFun (0, (extChartAt (𝓡 3) q).symm y)).2) z
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
  exact e.lDk hU
    (fun s t x hx hs ht ↦ (nT s hs x hx).trans (nT t ht x hx).symm)
    q a b ht hz hx
end aGJ
namespace aqw
theorem weu
    {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    (f : ℝ × Qa ℝ (Fin 3) → ℝ)
    (hf : Qc ℝ ∞ f (Iic 0 ×ˢ closedBall x₀ ρ))
    {x : Qa ℝ (Fin 3)} (hx : x ∈ ball x₀ ρ) (r : ℕ) :
    iteratedFDeriv ℝ r (fun y ↦ f (0, y)) x =
      (cSr r f (0, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3))) := by
  have hset : Iic (0 : ℝ) ×ˢ closedBall x₀ ρ =ᶠ[𝓝 (0, x)]
      Iic 0 ×ˢ (univ : Set (Qa ℝ (Fin 3))) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hx)] with w hw
    apply propext
    change (w.1 ≤ 0 ∧ w.2 ∈ closedBall x₀ ρ) ↔ (w.1 ≤ 0 ∧ True)
    simp only [ball_subset_closedBall hw, and_true]
  dsimp only [cSr]
  rw [← iteratedFDerivWithin_congr_set hset r]
  exact bcx.fSK
    hρ f hf le_rfl hx r
theorem wev
    {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ} (hρ : 0 < ρ)
    (f g : ℝ × Qa ℝ (Fin 3) → ℝ)
    (hfg : EqOn f g (Iic 0 ×ˢ closedBall x₀ ρ))
    (hg : Qc ℝ ∞ g (Iic 0 ×ˢ closedBall x₀ ρ))
    {x : Qa ℝ (Fin 3)} (hx : x ∈ ball x₀ ρ) (r : ℕ) :
    iteratedFDeriv ℝ r (fun y ↦ g (0, y)) x =
      (cSr r f (0, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3))) := by
  have hset : Iic (0 : ℝ) ×ˢ closedBall x₀ ρ =ᶠ[𝓝 (0, x)]
      Iic 0 ×ˢ (univ : Set (Qa ℝ (Fin 3))) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hx)] with w hw
    apply propext
    change (w.1 ≤ 0 ∧ w.2 ∈ closedBall x₀ ρ) ↔ (w.1 ≤ 0 ∧ True)
    simp only [ball_subset_closedBall hw, and_true]
  dsimp only [cSr]
  have hxΩ : (0, x) ∈ Iic (0 : ℝ) ×ˢ closedBall x₀ ρ :=
    ⟨mem_Iic.mpr le_rfl, ball_subset_closedBall hx⟩
  have he := iteratedFDerivWithin_congr (𝕜 := ℝ) hfg hxΩ r
  rw [← iteratedFDerivWithin_congr_set hset r, he]
  exact bcx.fSK
    hρ g hg le_rfl hx r
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem wew
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (q : G.limit.carrier.carrier) {x₀ : Qa ℝ (Fin 3)} {ρ : ℝ}
    (hρ : 0 < ρ) (lC : closedBall x₀ ρ ⊆ (extChartAt (𝓡 3) q).target)
    (r : ℕ) (a b : Fin 3) :
    Qh
      (fun k ↦ iteratedFDeriv ℝ r (fun z ↦
        ((S.term (G.subsequence k)).flow.flow.metric 0).c7
          (fun y ↦ ((e k).toFun (0, (extChartAt (𝓡 3) q).symm y)).2) z
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)))
      (iteratedFDeriv ℝ r (fun z ↦
        (G.limit.flow.flow.metric 0).c7 (extChartAt (𝓡 3) q).symm z
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)))
      atTop (closedBall x₀ (ρ / 2)) := by
  let c := extChartAt (𝓡 3) q
  let Ω : Set (ℝ × Qa ℝ (Fin 3)) := Iic 0 ×ˢ closedBall x₀ ρ
  let f := fun k (z : ℝ × Qa ℝ (Fin 3)) ↦
    ((S.term (G.subsequence k)).flow.flow.metric z.1).c7
      (fun y ↦ ((e k).toFun (0, c.symm y)).2) z.2
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
  let g := fun z : ℝ × Qa ℝ (Fin 3) ↦
    (G.limit.flow.flow.metric z.1).c7 c.symm z.2
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
  let gs := G.limit.carrier.ahT q
    (fun t x v w ↦ (G.limit.flow.flow.metric t).inner x v w) a b
  have hg : Qc ℝ ∞ g Ω := by
    exact ((((G.limit.flow.flow.bdY
      (isOpen_extChartAt_target q) (contMDiffOn_extChartAt_symm (n := ∞) q)).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const).mono (prod_mono subset_rfl lC))
  obtain ⟨j, hj⟩ := G.aoZ
    ((isCompact_closedBall x₀ ρ).image_of_continuousOn
      ((continuousOn_extChartAt_symm q).mono lC))
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  have hf (k : ℕ) (hk : j ≤ k) : Qc ℝ ∞ (f k) Ω := by
    let W := c.target ∩ c.symm ⁻¹' G.exhaustion k
    have hW : IsOpen W :=
      (continuousOn_extChartAt_symm q).isOpen_inter_preimage
        (isOpen_extChartAt_target q) (G.ae9 k)
    have hs : Qi (𝓡 3) (𝓡 3) ∞
        (fun y ↦ ((e k).toFun (0, c.symm y)).2) W := fun y hy ↦
      ((e k).jKy (G.ae9 k) q hy.1 hy.2).1.contMDiffWithinAt
    apply ((((S.term (G.subsequence k)).flow.flow.bdY
      hW hs).clm_apply contDiffOn_const).clm_apply contDiffOn_const).mono
    exact prod_mono subset_rfl (fun y hy ↦
      ⟨lC hy, hmono hk (hj (mem_image_of_mem _ hy))⟩)
  have heq (k : ℕ) (hk : j ≤ k) :
      EqOn (dDn (e k) q a b) (f k) Ω := by
    intro z hz
    exact (e k).wet (G.ae9 k) (nT k)
      q a b hz.1 (lC hz.2) (hmono hk (hj (mem_image_of_mem _ hz.2)))
  have cQ : closedBall x₀ (ρ / 2) ⊆ ball x₀ ρ := closedBall_subset_ball (by linarith)
  have qO : Qh
      (fun k z ↦ cSr r (dDn (e k) q a b) (0, z))
      (fun z ↦ cSr r gs (0, z)) atTop (closedBall x₀ (ρ / 2)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, _, hN⟩ := hconv q j r ({0} ×ˢ closedBall x₀ (ρ / 2))
      (isCompact_singleton.prod (isCompact_closedBall _ _))
      (fun z hz ↦ ⟨(mem_singleton_iff.mp hz.1).le,
        lC (ball_subset_closedBall (cQ hz.2)),
        hj (mem_image_of_mem _ (ball_subset_closedBall (cQ hz.2)))⟩) ε hε
    filter_upwards [eventually_ge_atTop N] with k hk z hz
    simpa only [dist_eq_norm, norm_sub_rev] using hN k hk a b (0, z) ⟨mem_singleton 0, hz⟩
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ) (fun _ : Fin r ↦
      ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3)))
  have arT := P.uniformContinuous.comp_tendstoUniformlyOn qO
  have htarget := arT.congr_right (fun z hz ↦
    (weu hρ g hg (cQ hz) r).symm)
  apply htarget.congr
  filter_upwards [eventually_ge_atTop j] with k hk z hz
  exact (wev hρ _ (f k) (heq k hk) (hf k hk) (cQ hz) r).symm
theorem lDA (q : G.limit.carrier.carrier)
    {p : Qa ℝ (Fin 3)} (hp : p ∈ (extChartAt (𝓡 3) q).target) :
    ∀ᶠ z : ℕ × Qa ℝ (Fin 3) in atTop ×ˢ 𝓝 p,
      z.2 ∈ (extChartAt (𝓡 3) q).target ∧
        (extChartAt (𝓡 3) q).symm z.2 ∈ G.exhaustion z.1 := by
  let c := extChartAt (𝓡 3) q
  obtain ⟨j, hj⟩ := G.aoZ (isCompact_singleton (x := c.symm p))
  let W := c.target ∩ c.symm ⁻¹' G.exhaustion j
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) (G.ae9 j)
  have hpW : p ∈ W := ⟨hp, hj (mem_singleton _)⟩
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  filter_upwards [(eventually_ge_atTop j).prod_mk (hW.mem_nhds hpW)] with z hz
  exact ⟨hz.2.1, hmono hz.1 hz.2.2⟩
theorem pb8
    (hconv : aqw G e)
    (nT : ∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
      ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2)
    (q : G.limit.carrier.carrier) {p : Qa ℝ (Fin 3)}
    (hp : p ∈ (extChartAt (𝓡 3) q).target) (r : ℕ) (a b : Fin 3) :
    Tendsto (fun z : ℕ × Qa ℝ (Fin 3) ↦ iteratedFDeriv ℝ r (fun y ↦
      ((S.term (G.subsequence z.1)).flow.flow.metric 0).c7
        (fun w ↦ ((e z.1).toFun (0, (extChartAt (𝓡 3) q).symm w)).2) y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) z.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (iteratedFDeriv ℝ r (fun y ↦
        (G.limit.flow.flow.metric 0).c7 (extChartAt (𝓡 3) q).symm y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p)) := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds' hp)
  have hρ : 0 < R / 2 := by positivity
  have lC : closedBall p (R / 2) ⊆ (extChartAt (𝓡 3) q).target :=
    (closedBall_subset_ball (by linarith)).trans hsub
  have hu := hconv.wew nT q hρ lC r a b
  have wex : Qh
      (fun z : ℕ × Qa ℝ (Fin 3) ↦ iteratedFDeriv ℝ r (fun y ↦
        ((S.term (G.subsequence z.1)).flow.flow.metric 0).c7
          (fun w ↦ ((e z.1).toFun (0, (extChartAt (𝓡 3) q).symm w)).2) y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)))
      (iteratedFDeriv ℝ r (fun y ↦
        (G.limit.flow.flow.metric 0).c7 (extChartAt (𝓡 3) q).symm y
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)))
      (atTop ×ˢ 𝓝 p) (closedBall p (R / 2 / 2)) :=
    fun V hV ↦ tendsto_fst.eventually (hu V hV)
  have hs := (((G.limit.flow.flow.metric 0).aii
    ((contMDiffWithinAt_extChartAt_symm_target (n := ∞) q hp).contMDiffAt
      (extChartAt_target_mem_nhds' hp))).clm_apply
        (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))).clm_apply
          (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
  apply wex.tendsto_comp (hs.continuousAt_iteratedFDeriv
    (by exact_mod_cast le_top : (r : ℕ∞ω) ≤ ∞)).continuousWithinAt
  rw [nhdsWithin_eq_nhds.mpr (closedBall_mem_nhds p (by positivity : 0 < R / 2 / 2))]
  exact tendsto_snd
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance ae49 (C : d5.{0} 3) :
    Qt C.carrier := connectedSpace_iff_univ.mpr C.connected
namespace aGJ
variable {kappa : ℝ} {source target : awl kappa}
  {U : Set target.carrier.carrier}
  (e : aGJ (source := source) (target := target)
    (Iic 0 ×ˢ U))
theorem fjX (hU : IsOpen U)
    {t : ℝ} (ht : t ≤ 0) {x : target.carrier.carrier} (hx : x ∈ U) :
    Qq (𝓡 3) (𝓡 3) ∞ (fun y => (e.toFun (t, y)).2) x :=
  (e.fj0 ht).contMDiffAt (hU.mem_nhds hx)
theorem v8Y (hU : IsOpen U)
    {t : ℝ} (ht : t ≤ 0) {x : target.carrier.carrier} (hx : x ∈ U) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun y => (e.toFun (t, y)).2) x) := by
  let f := fun y => (e.toFun (t, y)).2
  let g := fun y => (e.inverse (t, y)).2
  have hpair (y : target.carrier.carrier) : e.toFun (t, y) = (t, f y) :=
    Prod.ext (e.bv0 t y) rfl
  have hmaps : MapsTo (fun y : source.carrier.carrier => (t, y)) (f '' U)
      (e.toFun '' (Iic 0 ×ˢ U)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(t, y), ⟨ht, hy⟩, hpair y⟩
  have hinv : ContMDiffWithinAt (𝓡 3) (𝓡 3) ∞ g (f '' U) (f x) := by
    have hs := e.cBr (t, f x) (hmaps ⟨x, hx, rfl⟩)
    exact (hs.comp (f x) (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id) hmaps).snd
  have hleft : ∀ y ∈ U, (g ∘ f) y = id y := by
    intro y hy
    have h := congrArg Prod.snd (e.tA (t, y) ⟨ht, hy⟩)
    simpa only [hpair, Function.comp_apply, id_eq, g] using h
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f x :=
    (e.fjX hU ht hx).mdifferentiableAt (by simp)
  have hu : UniqueMDiffWithinAt (𝓡 3) U x := hU.uniqueMDiffWithinAt hx
  have hcomp := mfderivWithin_comp x (hinv.mdifferentiableWithinAt (by simp))
    hf.mdifferentiableWithinAt (fun y hy => ⟨y, hy, rfl⟩) hu
  rw [mfderivWithin_congr_of_mem hleft hx, mfderivWithin_id hu,
    mfderivWithin_eq_mfderiv hu hf] at hcomp
  intro v w hvw
  have h := congrArg (mfderivWithin (𝓡 3) (𝓡 3) g (f '' U) (f x)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h
  exact h
theorem v8Z (hU : IsOpen U)
    {t : ℝ} (ht : t ≤ 0) {x : target.carrier.carrier} (hx : x ∈ U) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (fun y => (e.toFun (t, y)).2) x) := by
  have hi := e.v8Y hU ht hx
  have hfin : Module.finrank ℝ (Qd (𝓡 3) x) =
      Module.finrank ℝ (Qd (𝓡 3) ((e.toFun (t, x)).2)) := rfl
  let : FiniteDimensional ℝ (Qd (𝓡 3) x) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.finiteDimensional_of_finite
  let : FiniteDimensional ℝ (Qd (𝓡 3) ((e.toFun (t, x)).2)) := by
    unfold TangentSpace
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.finiteDimensional_of_finite
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi⟩
theorem pbH (hU : IsOpen U)
    {t : ℝ} (ht : t ≤ 0) : IsOpen ((fun y => (e.toFun (t, y)).2) '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  rw [← Poincare.bVy
    (e.fjX hU ht hx)
    (e.v8Z hU ht hx)]
  exact image_mem_map (hU.mem_nhds hx)
theorem lDj (hU : IsOpen U)
    {t : ℝ} (ht : t ≤ 0) {x : target.carrier.carrier} (hx : x ∈ U) :
    Qq (𝓡 3) (𝓡 3) ∞ (fun y => (e.inverse (t, y)).2)
      (e.toFun (t, x)).2 := by
  let f := fun y => (e.toFun (t, y)).2
  have hmaps : MapsTo (fun y : source.carrier.carrier => (t, y)) (f '' U)
      (e.toFun '' (Iic 0 ×ˢ U)) := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨(t, z), ⟨ht, hz⟩, Prod.ext (e.bv0 t z) rfl⟩
  have hs := e.cBr.comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn hmaps
  exact (hs (f x) (mem_image_of_mem f hx)).snd.contMDiffAt
    ((e.pbH hU ht).mem_nhds (mem_image_of_mem f hx))
noncomputable def v80 (hU : IsOpen U)
    {t : ℝ} (ht : t ≤ 0) :
    Qm target.carrier.carrier source.carrier.carrier := by
  let f := fun x => (e.toFun (t, x)).2
  let f' := fun y => (e.inverse (t, y)).2
  have hleft (x : target.carrier.carrier) (hx : x ∈ U) : f' (f x) = x := by
    have hp : e.toFun (t, x) = (t, f x) := Prod.ext (e.bv0 t x) rfl
    simpa only [hp] using congrArg Prod.snd (e.tA (t, x) ⟨ht, hx⟩)
  exact {
    toFun := f
    invFun := f'
    source := U
    target := f '' U
    map_source' := fun x hx => mem_image_of_mem f hx
    map_target' := by rintro _ ⟨x, hx, rfl⟩; simpa only [hleft x hx] using hx
    left_inv' := hleft
    right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hleft x hx]
    open_source := hU
    open_target := e.pbH hU ht
    continuousOn_toFun := fun x hx =>
      (e.fjX hU ht hx).continuousAt.continuousWithinAt
    continuousOn_invFun := by
      rintro _ ⟨x, hx, rfl⟩
      exact (e.lDj hU ht hx).continuousAt.continuousWithinAt }
end aGJ
namespace aFe
variable {kappa : ℝ} {S : ami kappa}
  (G : aFe S)
  (e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j))
noncomputable def aWz
    (N : d9 (G.limit.flow.flow.metric 0)) (ε : ℝ) (k : ℕ) :
    Qm e8 (S.term (G.subsequence k)).carrier.carrier :=
  (N.aMz.trans
    ((e k).v80 (G.ae9 k) (t := 0) le_rfl)).restrOpen
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) (isOpen_univ.prod isOpen_Ioo)
@[simp] theorem pbI
    (N : d9 (G.limit.flow.flow.metric 0)) (ε : ℝ) (k : ℕ)
    (z : e8) :
    G.aWz e N ε k z = ((e k).toFun (0, N.cO z)).2 := rfl
@[simp] theorem ae5a
    (N : d9 (G.limit.flow.flow.metric 0)) (ε : ℝ) (k : ℕ)
    (x : (S.term (G.subsequence k)).carrier.carrier) :
    (G.aWz e N ε k).symm x =
      N.dD ((e k).inverse (0, x)).2 := rfl
theorem pbJ
    (N : d9 (G.limit.flow.flow.metric 0)) {ε : ℝ} (hε : N.epsilon < ε) :
    univ ×ˢ Icc (-ε⁻¹) ε⁻¹ ⊆ N.acG := by
  have hinv : ε⁻¹ < N.epsilon⁻¹ :=
    (inv_lt_inv₀ (N.epsilon_pos.trans hε) N.epsilon_pos).mpr hε
  intro z hz
  exact ⟨hz.1, (neg_lt_neg hinv).trans_le hz.2.1, hz.2.2.trans_lt hinv⟩
theorem v81
    (N : d9 (G.limit.flow.flow.metric 0)) {ε : ℝ} (hε : N.epsilon < ε) :
    ∀ᶠ k in atTop, N.cO '' (univ ×ˢ Icc (-ε⁻¹) ε⁻¹) ⊆ G.exhaustion k := by
  have hcompact : Qf (univ ×ˢ Icc (-ε⁻¹) ε⁻¹ : Set e8) :=
    isCompact_univ.prod isCompact_Icc
  have hsmooth := N.acz.mono (G.pbJ N hε)
  obtain ⟨j, hj⟩ := G.aoZ
    (hcompact.image_of_continuousOn hsmooth.continuousOn)
  exact (eventually_ge_atTop j).mono fun k hk => hj.trans (G.auQ hk)
theorem v82
    (N : d9 (G.limit.flow.flow.metric 0)) {ε : ℝ} (hε : N.epsilon < ε) :
    ∀ᶠ k in atTop,
      let f := G.aWz e N ε k
      f.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
        (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) ∧
      ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f.symm f.target ∧
      f '' (univ ×ˢ ({0} : Set ℝ)) ⊆ f.target := by
  filter_upwards [G.v81 N hε] with k hk
  let f := G.aWz e N ε k
  have cQ : univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ ⊆ N.acG :=
    (prod_mono subset_rfl Ioo_subset_Icc_self).trans
      (G.pbJ N hε)
  have hsub : univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ ⊆ N.cO ⁻¹' G.exhaustion k := by
    intro z hz
    exact hk (mem_image_of_mem N.cO ⟨hz.1, hz.2.1.le, hz.2.2.le⟩)
  have hsource : f.source = univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ := by
    change (N.acG ∩ N.cO ⁻¹' G.exhaustion k) ∩
      (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹) = _
    exact inter_eq_right.mpr fun z hz => ⟨cQ hz, hsub hz⟩
  refine ⟨hsource, ?_, ?_, ?_⟩
  · intro z hz
    exact (((e k).fjX (G.ae9 k)
      (t := 0) le_rfl (hsub hz)).comp z
        (N.acz.contMDiffAt
          (N.aJf.mem_nhds (cQ hz)))).contMDiffWithinAt
  · intro x hx
    have hxf := f.map_target hx
    rw [hsource] at hxf
    have yQ := (e k).lDj
      (G.ae9 k) (t := 0) le_rfl (hsub hxf)
    have heq : ((e k).toFun (0, N.cO (f.symm x))).2 = x := f.right_inv hx
    rw [heq] at yQ
    have wL : ((e k).inverse (0, x)).2 = N.cO (f.symm x) := by
      have h := congrArg Prod.snd ((e k).tA (0, N.cO (f.symm x))
        ⟨by simp, hsub hxf⟩)
      have hpair : (e k).toFun (0, N.cO (f.symm x)) = (0, x) :=
        Prod.ext ((e k).bv0 _ _) heq
      simpa only [hpair] using h
    have hxN : ((e k).inverse (0, x)).2 ∈ N.carrier := by
      rw [wL]
      exact N.acj (cQ hxf)
    exact ((N.afX.contMDiffAt
      (N.rO.mem_nhds hxN)).comp x yQ).contMDiffWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    apply f.map_source
    rw [hsource]
    have hpos := inv_pos.mpr (N.epsilon_pos.trans hε)
    exact ⟨hz.1, by simpa only [mem_singleton_iff.mp hz.2] using
      (show          (0 : ℝ) ∈ Ioo (-ε⁻¹) ε⁻¹ from ⟨neg_neg_of_pos hpos, hpos⟩)⟩
theorem v83
    (hbase : ∀ k, (e k).toFun (0, G.limit.base) = (0, (S.term (G.subsequence k)).base))
    (N : d9 (G.limit.flow.flow.metric 0)) (ε : ℝ) (k : ℕ)
    (q : aZ) (hq : N.cO (q, 0) = G.limit.base) :
    G.aWz e N ε k (q, 0) = (S.term (G.subsequence k)).base := by
  rw [pbI, hq, hbase]
end aFe
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
namespace bcx
theorem pbT
    {E F : Type*} [Qp E] [Qx ℝ E]
    [Qp F] [Qx ℝ F]
    {U : Set E} (hU : IsOpen U) (f : ℝ × E → F)
    (hf : Qc ℝ ∞ f (Iic 0 ×ˢ U))
    {t : ℝ} (ht : t ≤ 0) {x : E} (hx : x ∈ U) (r : ℕ) :
    iteratedFDeriv ℝ r (fun y => f (t, y)) x =
      (iteratedFDerivWithin ℝ r f (Iic 0 ×ˢ (univ : Set E)) (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let ρ := δ / 2
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hball : closedBall x ρ ⊆ U :=
    (closedBall_subset_ball (by dsimp only [ρ]; linarith)).trans hδU
  have hset : Iic 0 ×ˢ closedBall x ρ =ᶠ[𝓝 (t, x)]
      Iic 0 ×ˢ (univ : Set E) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self hρ))] with z hz
    apply propext
    change (z.1 ≤ 0 ∧ z.2 ∈ closedBall x ρ) ↔ (z.1 ≤ 0 ∧ True)
    simp only [ball_subset_closedBall hz, and_true]
  rw [fSK hρ f
    (hf.mono (prod_mono subset_rfl hball)) ht (mem_ball_self hρ) r,
    iteratedFDerivWithin_congr_set hset r]
end bcx
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
local instance ae5g (C : d5.{0} 3) :
    Qt C.carrier := connectedSpace_iff_univ.mpr C.connected
namespace aqw
variable {kappa : ℝ} {S : ami kappa}
  {G : aFe S}
  {e : ∀ j, aGJ
    (source := S.term (G.subsequence j)) (target := G.limit) (Iic 0 ×ˢ G.exhaustion j)}
theorem v9d
    (hconv : aqw G e)
    (nT : ∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
        ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2)
    (q : G.limit.carrier.carrier) (j r : ℕ) (a b : Fin 3)
    {K : Set (ℝ × Qa ℝ (Fin 3))} (hK : Qf K)
    (hKU : K ⊆ {p | p.1 ≤ 0 ∧ p.2 ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p.2 ∈ G.exhaustion j}) :
    Qh
      (fun k p => iteratedFDeriv ℝ r
        (fun y => dDn (e k) q a b (p.1, y)) p.2)
      (fun p => iteratedFDeriv ℝ r
        (fun y => d5.ahT G.limit.carrier q
          (fun t x v w => (G.limit.flow.flow.metric t).inner x v w) a b (p.1, y)) p.2)
      atTop K := by
  let f := fun k => dDn (e k) q a b
  let g := d5.ahT G.limit.carrier q
    (fun t x v w => (G.limit.flow.flow.metric t).inner x v w) a b
  have z8 : Qh (fun k => cSr r (f k))
      (cSr r g) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, _, hN⟩ := hconv q j r K hK hKU ε hε
    filter_upwards [eventually_ge_atTop N] with k hk p hp
    simpa only [dist_eq_norm, norm_sub_rev] using hN k hk a b p hp
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := ℝ)
    (fun _ : Fin r => ContinuousLinearMap.inr ℝ ℝ (Qa ℝ (Fin 3)))
  have aAt := P.uniformContinuous.comp_tendstoUniformlyOn z8
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  apply (aAt.congr ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop j] with k hjk p hp
    let U := (extChartAt (𝓡 3) q).target ∩
      (extChartAt (𝓡 3) q).symm ⁻¹' G.exhaustion k
    have hU : IsOpen U :=
      (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
        (isOpen_extChartAt_target q) (G.ae9 k)
    have hf : Qc ℝ ∞ (f k) (Iic 0 ×ˢ U) :=
      (e k).v84 (G.ae9 k)
        (fun s t x hx hs ht => nT k s t x hs ht hx) q a b
    exact (bcx.pbT hU
      (f k) hf (hKU hp).1 ⟨(hKU hp).2.1, hmono hjk (hKU hp).2.2⟩ r).symm
  · intro p hp
    have hg : Qc ℝ ∞ g (Iic 0 ×ˢ (extChartAt (𝓡 3) q).target) :=
      (G.limit.flow.flow.bdY
        (isOpen_extChartAt_target q) (contMDiffOn_extChartAt_symm (n := ∞) q))
        |>.clm_apply (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))
        |>.clm_apply (contDiffOn_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
    exact (bcx.pbT
      (isOpen_extChartAt_target q) g hg (hKU hp).1 (hKU hp).2.1 r).symm
theorem v9c
    (hconv : aqw G e)
    (nT : ∀ j (s t : ℝ) (x : G.limit.carrier.carrier),
      s ≤ 0 → t ≤ 0 → x ∈ G.exhaustion j →
        ((e j).toFun (s, x)).2 = ((e j).toFun (t, x)).2)
    (q : G.limit.carrier.carrier) (j r : ℕ) (a b : Fin 3)
    {K : Set (ℝ × Qa ℝ (Fin 3))} (hK : Qf K)
    (hKU : K ⊆ {p | p.1 ≤ 0 ∧ p.2 ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p.2 ∈ G.exhaustion j}) :
    Qh
      (fun k p => iteratedFDeriv ℝ r (fun y =>
        ((S.term (G.subsequence k)).flow.flow.metric p.1).c7
          ((fun x => ((e k).toFun (0, x)).2) ∘ (extChartAt (𝓡 3) q).symm) y
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) p.2)
      (fun p => iteratedFDeriv ℝ r (fun y =>
        (G.limit.flow.flow.metric p.1).c7 (extChartAt (𝓡 3) q).symm y
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) p.2)
      atTop K := by
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  apply (hconv.v9d nT q j r a b hK hKU).congr
  filter_upwards [eventually_ge_atTop j] with k hjk p hp
  let U := (extChartAt (𝓡 3) q).target ∩
    (extChartAt (𝓡 3) q).symm ⁻¹' G.exhaustion k
  have hU : IsOpen U :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target q) (G.ae9 k)
  have hpU : p.2 ∈ U := ⟨(hKU hp).2.1, hmono hjk (hKU hp).2.2⟩
  have heq : (fun y => dDn (e k) q a b (p.1, y))
      =ᶠ[𝓝 p.2] (fun y =>
        ((S.term (G.subsequence k)).flow.flow.metric p.1).c7
          ((fun x => ((e k).toFun (0, x)).2) ∘ (extChartAt (𝓡 3) q).symm) y
          (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    exact (e k).lDk (G.ae9 k)
      (fun s t x hx hs ht => nT k s t x hs ht hx) q a b
      (hKU hp).1 hy.1 hy.2
  exact (heq.iteratedFDeriv ℝ r).eq_of_nhds
end aqw
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.al3
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold
variable {n : ℕ} {C : ℕ → d5.{0} n} {J : ℕ → Set ℝ}
    (F : ∀ k, bY n (C k).carrier (J k)) {p : ∀ k, (C k).carrier} {T : ℝ}
    (G : al3 C (fun k => (F k).metric) p T)
    (hT : 0 < T)
    (htime : ∀ a b : ℝ, b < T → ∀ᶠ k in atTop, Icc a b ⊆ J k)
include hT htime
theorem ioL {K : ℝ}
    (hbound : ∀ a b : ℝ, b < T → ∀ R : ℝ, 0 < R → ∀ᶠ k in atTop,
      ∀ t ∈ Ioo a b, ∀ x ∈ ((F k).metric t).ball (p k) R,
        ((F k).connection t).iQ x ≤ K) :
    ∀ t ∈ Iio T, ∀ x : G.f9.carrier,
      (G.m4.connection t).iQ x ≤ K := by
  intro t ht x
  obtain ⟨a, b, ha, hb, hbT, htw⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr ht)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually (htime a b hbT))
  let W := G.window F (ha.trans hb) hbT.le N hN
  apply W.ioL ⟨ha, hb⟩ ?_ t
    (htw (mem_singleton t)) x
  intro R hR
  exact (G.ahP.tendsto_atTop.comp (tendsto_add_atTop_nat N)).eventually
    (hbound a b hbT R hR)
theorem eSK
    (yZ : ∀ t ∈ Iio T, ∀ᶠ k in atTop, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x) :
    ∀ t ∈ Iio T, ∀ x : G.f9.carrier,
      (G.m4.connection t).aaO x := by
  intro t ht
  obtain ⟨a, b, ha, hb, hbT, htw⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr ht)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually (htime a b hbT))
  let W := G.window F (ha.trans hb) hbT.le N hN
  apply W.eSK t (htw (mem_singleton t))
  exact (G.ahP.tendsto_atTop.comp (tendsto_add_atTop_nat N)).eventually
    (yZ t ht)
theorem jLX {c : ℝ}
    (hscalar : ∀ᶠ k in atTop, c ≤ ((F k).connection 0).aF (p k)) :
    c ≤ (n : ℝ) ^ 2 * (G.m4.connection 0).iQ G.base := by
  obtain ⟨a, b, ha, hb, hbT, _⟩ := cmY hT
    isCompact_singleton (singleton_subset_iff.mpr hT)
  obtain ⟨N, hN⟩ := dpi
    (G.ahP.tendsto_atTop.eventually (htime a b hbT))
  let W := G.window F (ha.trans hb) hbT.le N hN
  apply W.jLX ⟨ha, hb⟩
  exact (G.ahP.tendsto_atTop.comp (tendsto_add_atTop_nat N)).eventually
    hscalar
end PoincareMT.al3
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF
variable {M : Type u} [Qb M] [T2Space M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {X : Set M}
structure ll7
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤) where
  endPoint : letI := aD6 g U hfinite
    UniformSpace.Completion U
  jA1 : letI := aD6 g U hfinite
    endPoint ∉ range ((↑) : U → UniformSpace.Completion U)
  alpha : ℝ
  jA0 : 0 < alpha
  wall : M → ℝ
  vam : letI := aD6 g U hfinite
    Qk (fun x : U => dist (x : UniformSpace.Completion U) endPoint)
  radius_pos : letI := aD6 g U hfinite
    ∀ x : U, 0 < dist (x : UniformSpace.Completion U) endPoint
  gxy : letI := aD6 g U hfinite
    ∀ eta : ℝ, 0 < eta → ∃ c : ℝ, 1 / 2 < c ∧ c < 1 ∧
      ∀ x : U, c < (A.inverse x).2 →
        dist (x : UniformSpace.Completion U) endPoint < eta
  jA2 : letI := aD6 g U hfinite
    ∀ x : U, dist (x : UniformSpace.Completion U) endPoint < alpha → 0 < wall x
  segments : letI := aD6 g U hfinite
    ∀ p q : U, 0 < wall p → 0 < wall q →
      ∃ mu : ℝ → U, mu 0 = p ∧ mu 1 = q ∧ Qk mu ∧
        (∀ t : ℝ, (3 / 4 : ℝ) ≤ (A.inverse (mu t)).2) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          (ag0 g U).edist (mu s) (mu t) =
            ENNReal.ofReal |s - t| * (ag0 g U).edist p q
  llm : letI := aD6 g U hfinite
    let r : U → ℝ := fun x => dist (x : UniformSpace.Completion U) endPoint
    ∀ p : U, 0 < wall p → ∃ gamma : ℝ → U,
      gamma 0 = p ∧ Isometry (fun t : Ico (0 : ℝ) (r p) => gamma t.1) ∧
      (∀ s ∈ Ico (0 : ℝ) (r p), ∀ t ∈ Ico (0 : ℝ) (r p),
        dist (gamma s) (gamma t) = |s - t|) ∧
      (∀ t ∈ Ico (0 : ℝ) (r p), r (gamma t) = r p - t) ∧
      ∀ t ∈ Ico (0 : ℝ) (r p), (3 / 4 : ℝ) ≤ (A.inverse (gamma t)).2
  cRt : letI := aD6 g U hfinite
    PseudoMetricSpace (au1 endPoint alpha)
  oPQ : letI := aD6 g U hfinite
    letI := cRt
    CompactSpace (UniformSpace.Completion (au1 endPoint alpha))
  vao : letI := aD6 g U hfinite
    letI := cRt
    ∀ P Q : au1 endPoint alpha, dist P Q ≤ 2
  vap : letI := aD6 g U hfinite
    letI := cRt
    ∀ P Q : au1 endPoint alpha, Tendsto
      (fun p : ℝ × ℝ => bhn (fun s t => dist (P.point s) (Q.point t)) p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (dist P Q ^ 2))
  vaq : letI := aD6 g U hfinite
    letI := cRt
    ∀ P Q : au1 endPoint alpha, Tendsto
      (fun h : ℝ => dist (P.point h) (Q.point h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (dist P Q))
  oPS : letI := aD6 g U hfinite
    letI := cRt
    ∀ P Q : au1 endPoint alpha, ∀ r s : ℝ, 0 < r → 0 < s → Tendsto
      (fun h : ℝ => dist (P.point (h * r)) (Q.point (h * s)) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (aYZ r s (dist P Q)))
  oPR : letI := aD6 g U hfinite
    letI := cRt
    ∀ P Q : au1 endPoint alpha, ∀ s ∈ Ioo (0 : ℝ) P.length,
      ∀ t ∈ Ioo (0 : ℝ) Q.length,
        bhn (fun u v => dist (P.point u) (Q.point v)) s t ≤ dist P Q ^ 2
  vas : letI := aD6 g U hfinite
    letI := cRt
    ∀ P Q : au1 endPoint alpha, ∀ s ∈ Ioc (0 : ℝ) P.length,
      ∀ t ∈ Ioc (0 : ℝ) Q.length,
        dist (P.point s) (Q.point t) ≤ aYZ s t (dist P Q)
  vat : letI := aD6 g U hfinite
    letI := cRt
    ∀ P Q : au1 endPoint alpha,
      dist P Q = 0 ↔ au1.idY P Q
  jBw : letI := aD6 g U hfinite
    letI := cRt
    ∀ x y z : UniformSpace.Completion (au1 endPoint alpha),
      ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
        aYZ r t (dist x z) ≤
          aYZ r s (dist x y) + aYZ s t (dist y z)
theorem u7u
    [Qy M] [BorelSpace M] [T3Space M]
    (T : auu g X) (A : ae2 T.carrier)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) = A.tail true (1 / 2))
    (hA : at2 T.carrier A.asu T.cylinder.asu)
    (D0 : aO g) (hR : Ql D0.aF T.carrier)
    (hratio : ∀ i ∈ T.chain.shape.active,
      ∀ y ∈ (T.chain.b9 i).carrier, ∀ z ∈ (T.chain.b9 i).carrier,
        D0.aF y ≤ 2 * D0.aF z)
    (bjc : ∀ B : ℝ, ∃ d : ℝ, 1 / 2 < d ∧ d < 1 ∧
      ∀ x ∈ T.carrier, d < (A.inverse x).2 → B < D0.aF x)
    {B : ℝ} (hB : 0 < B) (hdiam : aog g (U : Set M) ≤ ENNReal.ofReal B)
    (cQ : T.epsilon ≤ bqP)
    (hfinite : ∀ p q : U, adk g (U : Set M) (p : M) (q : M) ≠ ⊤)
    (DU : aO (ag0 g U))
    (hsec : DU.ahW) :
    Nonempty (ll7 T A U hfinite) := by
  classical
  let := aD6 g U hfinite
  have fgw : IsPreconnected (U : Set M) := by
    rw [hU]
    exact A.idB true (by norm_num) (by norm_num)
  let : PreconnectedSpace U := Subtype.preconnectedSpace fgw
  obtain ⟨E, abY, afe, mo, _htriangle, htail, _hsequences,
      i, _hi, f, b, _hbhalf, hb1, hf, hzero, hNU, tW, aDQ, bAh⟩ :=
    vau T A U hU hA D0 hR hratio bjc
      hB hdiam cQ hfinite
  obtain ⟨alpha, aal, _hminimum, _hsphere, _hcross, _hnonpositive, avZ⟩ :=
    vav T A U hU i f hf hzero hNU (b := b) hb1 tW
      hfinite E abY htail
  obtain ⟨m, hm⟩ := u92 T A U hU hA
    D0.aF hR hratio bjc f hfinite DU hsec
      E alpha abY aal htail avZ aDQ
  let := m
  obtain ⟨_htotally, hcompact, bs4, aox, ayt, abK, j4, acP⟩ := hm
  have ll5 := vaw abK
  have vax := u9P ll5
  exact ⟨{
    endPoint := E
    jA1 := abY
    alpha := alpha
    jA0 := aal
    wall := f
    vam := afe
    radius_pos := mo
    gxy := htail
    jA2 := avZ
    segments := aDQ
    llm := bAh
    cRt := m
    oPQ := hcompact
    vao := bs4
    vap := aox
    vaq := ayt
    oPS := abK
    oPR := j4
    vas := fun P Q s hs t ht =>
      P.oPN Q (j4 P Q) s hs t ht
    vat := acP
    jBw := vax }⟩
end PoincareMT.nF
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
universe u
namespace PoincareMT.nF.adv
variable {epsilon C A : ℝ}
  {E : ∀ n : ℕ, amR.{u} epsilon C A
    ((n : ℝ) + 1) ((n : ℝ) + 1)}
theorem aez (H : adv E) (k : ℕ) :
    0 < (E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩ :=
  lt_of_lt_of_le (by positivity) (E (k + H.shift)).fNO
theorem oUI (H : adv E) :
    Tendsto (fun k => (E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (E (k + H.shift)).basepoint⟩) atTop atTop :=
  (u7A E).bts.comp
    H.vn7.tendsto_atTop
theorem vn8 (H : adv E) (k : ℕ) :
    0 < (E (k + H.shift)).flow.scalar
      ⟨(E (k + H.shift)).time, (H.segment k).path (H.segment k).lower⟩ := by
  rw [(H.segment k).ctV]
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hB)) (H.aez k)
theorem vn9 (H : adv E) (k : ℕ) :
    (((k + H.shift : ℕ) : ℝ) + 1) / (32 * (max C 2) ^ 4) <
      (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, (H.segment k).path (H.segment k).upper⟩ /
        (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, (H.segment k).path (H.segment k).lower⟩ := by
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  apply (div_lt_div_iff₀ (by positivity : 0 < 32 * (max C 2) ^ 4)
    (H.vn8 k)).2
  rw [(H.segment k).ctV]
  have h := mul_lt_mul_of_pos_left (H.segment k).fOS
    (mul_pos (by norm_num : (0 : ℝ) < 16) (sq_pos_of_pos hB))
  nlinarith only [h]
theorem vnu (H : adv E) :
    Tendsto (fun k =>
      (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, (H.segment k).path (H.segment k).upper⟩ /
        (E (k + H.shift)).flow.scalar
          ⟨(E (k + H.shift)).time, (H.segment k).path (H.segment k).lower⟩)
      atTop atTop := by
  have hB : 0 < max C 2 := lt_of_lt_of_le (by norm_num) (le_max_right C 2)
  have hindex : Tendsto (fun k : ℕ => ((k + H.shift : ℕ) : ℝ) + 1)
      atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) _ tendsto_natCast_atTop_atTop
    intro k
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) H.shift]
  exact tendsto_atTop_mono (fun k => (H.vn9 k).le)
    ((tendsto_div_const_atTop_of_pos
      (by positivity : 0 < 32 * (max C 2) ^ 4)).2 hindex)
end PoincareMT.nF.adv
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nF.a70
variable {epsilon C A D₀ D : ℝ}
  {E : amR.{u} epsilon C A D₀ D}
def eQa (S : a70 E) :
    Set (E.flow.slice E.time).carrier :=
  {x | ∃ N ∈ S.cover.vP, x ∈ N.carrier}
theorem gyT (S : a70 E)
    (N : d9 (E.flow.metric E.time)) (hN : N ∈ S.cover.vP) :
    N.center ∈ S.cover.X := by
  obtain ⟨J, rfl, hcenter⟩ := S.provenance N hN
  exact hcenter
end a70
theorem etF :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        S.eQa ⊆ S.aGk.cover.X ∧
          S.eQa ⊆ S.aGk.carrier ∧
          ∀ x ∈ S.eQa,
            8 * (max C 2) ^ 2 * E.flow.scalar ⟨E.time, E.basepoint⟩ ≤
                E.flow.scalar ⟨E.time, x⟩ ∧
              E.flow.scalar ⟨E.time, x⟩ ≤ 2 * E.flow.scalar ⟨E.time, S.path S.upper⟩ := by
  obtain ⟨l8, hpos, ap3, hratio⟩ :=
    iG.cIg.{u}
  refine ⟨l8, hpos, ap3, ?_⟩
  intro epsilon C A D₀ D E S hQ cQ
  let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
  have hB : 2 ≤ max C 2 := le_max_right C 2
  have hBQ : 0 < (max C 2) ^ 2 * Q :=
    mul_pos (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hB)) hQ
  have hbounds (N : d9 (E.flow.metric E.time)) (hN : N ∈ S.cover.vP)
      (x : (E.flow.slice E.time).carrier) (hx : x ∈ N.carrier) :
      8 * (max C 2) ^ 2 * Q ≤ E.flow.scalar ⟨E.time, x⟩ ∧
        E.flow.scalar ⟨E.time, x⟩ ≤ 2 * E.flow.scalar ⟨E.time, S.path S.upper⟩ := by
    have hcenter := S.gyT N hN
    rw [S.cgA] at hcenter
    obtain ⟨v, hv, hcenter⟩ := hcenter
    have sW := S.gyC v hv
    have oQ : N.epsilon ≤ l8 := by
      rw [S.cover.aR8 N hN, S.byi]
      exact cQ
    have hcN := N.abQ N.aay
    have hlo := hratio (E.flow.slice E.time).carrier (E.flow.metric E.time)
      (E.flow.connection E.time) N oQ N.center hcN x hx
    have hhi := hratio (E.flow.slice E.time).carrier (E.flow.metric E.time)
      (E.flow.connection E.time) N oQ x hx N.center hcN
    change E.flow.scalar ⟨E.time, N.center⟩ ≤ 2 * E.flow.scalar ⟨E.time, x⟩ at hlo
    change E.flow.scalar ⟨E.time, x⟩ ≤ 2 * E.flow.scalar ⟨E.time, N.center⟩ at hhi
    rw [← hcenter] at hlo hhi
    constructor <;> nlinarith only [hlo, hhi, sW.1, sW.2]
  have hsubset : S.eQa ⊆ S.aGk.cover.X := by
    rintro x ⟨N, hN, hx⟩
    have ceK : N.carrier ⊆ {p | 4 * Q < E.flow.scalar ⟨E.time, p⟩} := by
      intro p hp
      have hlo := (hbounds N hN p hp).1
      change 4 * Q < E.flow.scalar ⟨E.time, p⟩
      have hsq : 1 ≤ (max C 2) ^ 2 := by nlinarith only [hB]
      have hcomp := mul_le_mul_of_nonneg_right hsq hQ.le
      nlinarith only [hlo, hcomp, hQ]
    have hcN := N.abQ N.aay
    have aor := N.c06.subset_connectedComponentIn hcN ceK
    have hcomp := connectedComponentIn_eq
      (S.aGk.cgA ▸ S.lqQ (S.gyT N hN))
    rw [← hcomp, ← S.aGk.cgA] at aor
    exact aor hx
  refine ⟨hsubset, hsubset.trans S.aGk.gy1, ?_⟩
  rintro x ⟨N, hN, hx⟩
  exact hbounds N hN x hx
theorem jDj :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ (1 / 200 : ℝ) ∧
      ∀ {epsilon C A D₀ D : ℝ} (E : amR.{u} epsilon C A D₀ D)
        (S : a70 E),
        0 < E.flow.scalar ⟨E.time, E.basepoint⟩ → epsilon ≤ l8 →
        S.path 0 ∉ S.eQa ∧ S.path 1 ∉ S.eQa := by
  obtain ⟨l8, hpos, ap3, wD⟩ := etF.{u}
  refine ⟨l8, hpos, ap3, ?_⟩
  intro epsilon C A D₀ D E S hQ cQ
  have hbounds := (wD E S hQ cQ).2.2
  let Q := E.flow.scalar ⟨E.time, E.basepoint⟩
  let B := max C 2
  have hB : 2 ≤ B := le_max_right C 2
  have am1 : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hBQ : 0 < B * Q := mul_pos am1 hQ
  constructor
  · intro hmem
    have hlo := (hbounds (S.path 0) hmem).1
    have hstart := S.aGk.ctV
    have fdi := mul_le_mul_of_nonneg_right hB hBQ.le
    nlinarith only [hlo, hstart, fdi, hBQ]
  · intro hmem
    have hhi := (hbounds (S.path 1) hmem).2
    rw [S.jDI] at hhi
    have jDS : 0 < E.flow.scalar ⟨E.time, S.path 1⟩ :=
      lt_trans (by positivity) S.aGk.fOS
    have hdenom : 0 < 2 * B := by positivity
    have j8 : (E.flow.scalar ⟨E.time, S.path 1⟩ / (2 * B)) * (2 * B) =
        E.flow.scalar ⟨E.time, S.path 1⟩ := div_mul_cancel₀ _ hdenom.ne'
    have hmul := mul_le_mul_of_nonneg_right hhi hdenom.le
    have fdi := mul_le_mul_of_nonneg_right hB jDS.le
    nlinarith only [j8, hmul, fdi, jDS]
end PoincareMT.nF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
open Set
universe u v
namespace PoincareMT
noncomputable section
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
def auf.u4u
    {K : mO} {T : ayA K}
    {C : Type v} [Qb C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (e : auf F T C) : aPa e where
  metric := e.toaFv.geometry.metric
  smooth := e.toaFv.geometry.smooth
  abS := e.toaFv.geometry.abS
  abS_eq := e.toaFv.geometry.abS_eq
  ahN := e.toaFv.geometry.ahN
theorem u4v
    (bvI : ao8.{v} n)
    (D : arj F S) (T : a83)
    (dnk : ∀ (C : Type v) [Qb C]
      [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
      (K : mO) (e : aFv F (T.interval K) C)
      (G : aX3 e) (c : a82 G.metric),
      c0J D G c) : aR5.{u, v} D T := by
  refine
    { u4d := fun _ _ _ _ _ e => ⟨e.geometry⟩
      ic2 := fun _ _ _ _ _ _ G => bvI.jAz G
      fge := dnk
      oND := fun _ _ _ _ _ e G => fNq e G
      jAy := ?_
      gxi := ?_
      oNE := ?_
      lkB := ?_ }
  · intro C _ _ _ K e G c
    exact lkw D e G c
      (dnk C K e.toaFv G.toaX3 c)
      (fNq e G)
  · intro C _ _ _ K e G h
    obtain ⟨c⟩ := bvI.jAz G.toaX3
    exact oNA D e G c
      (dnk C K e.toaFv G.toaX3 c)
      (fNq e G) h
  · intro h C _ _ _ K e
    let G := e.u4u
    obtain ⟨c⟩ := bvI.jAz G.toaX3
    refine ⟨G, oNA D e G c
      (dnk C K e.toaFv G.toaX3 c)
      (fNq e G) ?_⟩
    exact fun p _ u v => h p u v
  · intro B C _ _ _ K e G c hc hp
    exact u36 D T B C K e G c
      (fun b => dnk (C b) (K b) (e b).toaFv
        (G b).toaX3 (c b))
      (fun b => fNq (e b) (G b)) hc hp
theorem oNK
    (bvI : ao8.{v} n)
    (D : arj F S) (T : a83) :
    aR5.{u, v} D T := by
  apply u4v bvI D T
  intro C _ _ _ K e G c
  exact u4b D G c
theorem aR5.u4w
    {D : arj F S} {T : a83}
    (h : aR5.{u, 0} D T) (cover : b08 F T) :
    a0G D ↔
      ∀ b, ∀ c : a82 (cover.metric b).metric,
        eOK (cover.metric b).metric c (cover.interval b) := by
  constructor
  · intro he b c
    apply (h.jAy (cover.wA b) (cover.interval b)
      (cover.cylinder b) (cover.metric b) c).mp
    exact fun p _ u v => he p u v
  · intro he
    let c : ∀ b, a82 (cover.metric b).metric := fun b =>
      (h.ic2 (cover.wA b) (cover.interval b)
        (cover.cylinder b).toaFv
        (cover.metric b).toaX3).some
    exact h.lkB cover.index (fun b => cover.wA b) cover.interval
      cover.cylinder cover.metric c cover.covers (fun b => he b (c b))
namespace aYX
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : ℝ → RiemannianMetric n M}
theorem oNL (P : aYX g I)
    (D : arj P.e9 P.slices) :
    a0G D ↔
      esN D (range P.amx.tol9) := by
  constructor
  · exact fun h p _ u v => h p u v
  · intro h p u v
    exact h p ⟨p, P.bIM p⟩ u v
def u4x (P : aYX g I)
    (D : arj P.e9 P.slices)
    (jsa : aR5.{u, u} D P.oZ) : asF g I where
  product := P
  cover := P.jN
  aIM := D
  equation_iff := by
    intro c
    rw [P.oNL D]
    have h := jsa.jAy M I P.amx P.aGg
    rw [P.dQ4] at h
    exact h c
  u4y := fun h => jsa.gxi M I
    P.amx P.aGg ((P.oNL D).mp h)
end aYX
theorem u4z
    (fNr : dQ5.{u} n)
    (bvI : ao8.{u} n)
    (ic0 : ∀ (X : Type u) [Qb X] (time : X → ℝ)
      (I : mO) (F : ald n X time I)
      (S : ∀ t : ℝ, aFQ F t) (T : a83)
      (_cover : b08 F T) (D : arj F S),
      dnn D)
    (oNM : ∀ (X : Type u) [Qb X] (time : X → ℝ)
      (I : mO) (F : ald n X time I)
      (S : ∀ t : ℝ, aFQ F t) (T : a83)
      (_cover : b08 F T) (D : arj F S),
      aR5.{u, u} D T)
    (v8 : ∀ (X : Type u) [Qb X] (time : X → ℝ)
      (I : mO) (F : ald n X time I)
      (S : ∀ t : ℝ, aFQ F t) (T : a83)
      (_cover : b08 F T) (D : arj F S),
      aR5.{u, 0} D T) : aaM.{u} n := by
  refine
    { a1E := ?_
      gauges := oNM
      bjb := v8
      u4A := ?_
      dno := ?_ }
  · intro X _ time I F S T cover
    exact ⟨bvI.oNN S,
      ic0 X time I F S T cover⟩
  · intro X _ time I F S T cover D
    exact (v8 X time I F S T cover D).u4w cover
  · intro M _ _ _ _ _ _ g I hg
    obtain ⟨P⟩ := fNr.dno M g I hg
    obtain ⟨D⟩ := bvI.oNN P.slices
    exact ⟨P.u4x D
      (oNM (I.domain × M) (fun p => p.1.val) I P.e9
        P.slices P.oZ P.jN D)⟩
theorem u4B
    (fNr : dQ5.{u} n)
    (bvI : ao8.{u} n)
    (v8 : ao8.{0} n)
    (ic0 : ∀ (X : Type u) [Qb X] (time : X → ℝ)
      (I : mO) (F : ald n X time I)
      (S : ∀ t : ℝ, aFQ F t) (T : a83)
      (_cover : b08 F T) (D : arj F S),
      dnn D) : aaM.{u} n := by
  apply u4z fNr bvI ic0
  · intro X _ time I F S T cover D
    exact oNK bvI D T
  · intro X _ time I F S T cover D
    exact oNK v8 D T
theorem u4C (n : ℕ)
    (fNr : dQ5.{u} n)
    (bvI : ao8.{u} n)
    (v8 : ao8.{0} n) :
    aaM.{u} n := by
  apply u4B fNr bvI v8
  intro X _ time I F S T cover D
  exact u4D bvI v8 D T cover
end
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vF8
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) (aeH : ∃ a ∈ I.domain, a < T)
    (Z : G.Horizontal x) :
    ∃ c : ℝ, 0 < c ∧ ∃ U : Set (G.Horizontal x),
      IsOpen U ∧ Z ∈ U ∧ U ×ˢ Icc 0 c ⊆ aXj G T x := by
  obtain ⟨b, ⟨t₀, x₀⟩, rfl⟩ := G.jN.covers x
  have ht₀ : t₀.val = T := ((G.jN.cylinder b).asE (t₀, x₀)).symm.trans hbase
  have ffO : ∃ a ∈ I.domain, a < t₀.val := by simpa only [ht₀] using aeH
  obtain ⟨bIT, aJh, htime⟩ :=
    o0B b t₀ (lvx b t₀ x₀ ffO)
  obtain ⟨c, hc, _, U, hU, hZU, ajU⟩ :=
    vF9 jo j5 b t₀ x₀ Z aJh htime
  exact ⟨c, hc, U, hU, hZU, ht₀ ▸ ajU⟩
theorem vGa
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (hbase : G.e9.rW x = T) (Z : G.Horizontal x) :
    ∃ U : Set (G.Horizontal x × ℝ), IsOpen U ∧ (Z, 0) ∈ U ∧
      U ∩ b1B G T x ⊆ aXj G T x := by
  by_cases aeH : ∃ a ∈ I.domain, a < T
  · obtain ⟨c, hc, U, hU, hZU, ajU⟩ :=
      vF8 jo j5 hbase aeH Z
    refine ⟨U ×ˢ Iio c, hU.prod isOpen_Iio, ⟨hZU, hc⟩, ?_⟩
    intro z hz
    exact ajU ⟨hz.1.1, hz.2.1, hz.1.2.le⟩
  · refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    intro z hz
    have hnonneg : T ≤ T - z.2 ^ 2 :=
      le_of_not_gt (fun hlt => aeH ⟨T - z.2 ^ 2, hz.2.2, hlt⟩)
    exact Or.inl (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg z.2)))
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
private theorem ltX {T τ σ : ℝ} (h : τ = σ) (q : G.Point)
    (hq : G.e9.rW q = T - τ) (hq' : G.e9.rW q = T - σ)
    (f : G.Point → ℝ) (Y : G.Horizontal q) :
    baM G ⟨q, hq⟩ f Y Y =
      baM G ⟨q, hq'⟩ f Y Y := by
  subst σ
  rfl
theorem vKT
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (hmin : ajV p) (hfix : V.cms)
    (f : G.Point → ℝ) (O : Set G.Point) (hO : IsOpen O)
    (hp : R.curve (Real.sqrt b) ∈ O)
    (hf : Qi (gI n) (𝓘(ℝ, ℝ)) ∞ f O)
    (afT : a5G V =ᶠ[𝓝 0]
      (fun v => (2 * Real.sqrt b) * f (V.wJ (Real.sqrt b) v)))
    (hdf : ∀ W : G.Horizontal (R.curve (Real.sqrt b)),
      mvfderiv (gI n) f (R.curve (Real.sqrt b)) W.val =
        G.e9.q8.inner (R.curve (Real.sqrt b))
          (R.zP (Real.sqrt b)) W / (2 * Real.sqrt b))
    (hq : G.e9.rW (R.curve (Real.sqrt b)) = T - b) :
    ct7 V D = (2 * Real.sqrt b) *
      baM G ⟨R.curve (Real.sqrt b), hq⟩ f
        (axO V (Real.sqrt b)) (axO V (Real.sqrt b)) := by
  have hb : 0 < b := p.akW.trans_lt p.ad4
  have hc : 2 * Real.sqrt b ≠ 0 := (mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)).ne'
  have hs : Real.sqrt b ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have kJ := afT.deriv.deriv_eq
  simp only [deriv_const_mul_field', deriv_const_mul_field] at kJ
  have hchain := oXK
    (j5.bjb X time I G.e9 G.slices G.oZ G.jN G.wC)
    V D hs f O hO hp hf
  rw [ltX (Real.sq_sqrt hb.le) _ _ hq f _, hdf] at hchain
  obtain ⟨_, d, hd, heq⟩ := gzG v8 jo j5 V D
    (fun _ hs W => dR0 v8 j5 hmin
      D.bXf hs W)
  rw [hchain, hd.deriv, heq, ltW V D hfix] at kJ
  have hcancel := mul_div_cancel₀
    (G.e9.q8.inner (R.curve (Real.sqrt b))
      (R.zP (Real.sqrt b))
      (d8Z V D (Real.sqrt b) hs)) hc
  nlinarith
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
  {R : agU G p}
private theorem luh {q r : G.Point} (h : q = r)
    (f : G.Point → ℝ) (A : G.Horizontal q) :
    mvfderiv (gI n) f r (h ▸ A).val =
      mvfderiv (gI n) f q A.val := by
  cases h
  rfl
theorem vyq
    (V : aoo G p R) {s : ℝ}
    (hs : s ∈ nU a b) {f : G.Point → ℝ}
    (hf : MDifferentiableAt (gI n) (𝓘(ℝ, ℝ)) f (R.curve s)) :
    Qn (fun v => f (V.wJ s v))
      (mvfderiv (gI n) f (R.curve s) (axO V s).val) 0 := by
  have hzero : (0 : ℝ) ∈ V.afZ := by
    rw [V.afZ_eq]
    exact ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hP : IsOpen V.afZ := V.afZ_eq ▸ isOpen_Ioo
  have hγ := ((lui V hs).contMDiffAt
    (hP.mem_nhds hzero)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt (gI n) (𝓘(ℝ, ℝ)) f
      (V.wJ s 0) := V.a0M s ▸ hf
  have h := (hf'.hasMFDerivAt.comp 0 hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  change HasDerivAt (fun v => f (V.wJ s v))
    (mvfderiv (gI n) f (V.wJ s 0)
      (mfderiv (𝓘(ℝ, ℝ)) (gI n) (V.wJ s) 0 1)) 0 at h
  rw [← fh5 V hs hzero] at h
  exact (luh (V.a0M s) f (cmw V s 0)) ▸ h
theorem oX3
    (j5 : aaM.{u} n)
    (W : G.Horizontal (R.curve (Real.sqrt b))) :
    ∃ V : aoo G p R, V.cms ∧
      axO V (Real.sqrt a) = 0 ∧
      axO V (Real.sqrt b) = W := by
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  obtain ⟨Z, hZ, erH⟩ := FiberBundle.gzI
    (I := gI n) (F := Qa ℝ (Fin n)) W
  obtain ⟨EZ⟩ := dok (G := G) (γ := R.curve)
    (Y := fun r => Z (R.curve r)) hab
      (hZ.comp_contMDiffOn (R.smooth.mono R.adn))
  let Y := cA1 (Real.sqrt a) (Real.sqrt b) (fun r => Z (R.curve r))
  have j6 := gzE (P := fun r => Z (R.curve r)) hab
  have hY := dR1 (bmN EZ)
    (R.smooth.mono R.adn)
  obtain ⟨V, hfix, aaL, _⟩ :=
    jEM R j5 Y hY j6.1
  refine ⟨V, hfix, (aaL _ ⟨le_rfl, hab.le⟩).trans j6.1, ?_⟩
  exact (aaL _ ⟨hab.le, le_rfl⟩).trans (j6.2.trans erH)
theorem luc
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (hp : ajV p)
    (U : Set G.Point) (hU : IsOpen U) (hy : y ∈ U)
    (hf : Qi (gI n) (𝓘(ℝ, ℝ)) ∞
      (azw G T a x) U)
    (W : G.Horizontal (R.curve (Real.sqrt b))) :
    mvfderiv (gI n) (azw G T a x)
        (R.curve (Real.sqrt b)) W.val =
      G.e9.q8.inner (R.curve (Real.sqrt b))
        (R.zP (Real.sqrt b)) W / (2 * Real.sqrt b) := by
  have hb := p.akW.trans_lt p.ad4
  have hs : Real.sqrt b ∈ nU a b :=
    ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩
  have hpoint : R.curve (Real.sqrt b) = y := by
    rw [R.agrees _ hs, Real.sq_sqrt hb.le, p.aQy]
  have hRU : R.curve (Real.sqrt b) ∈ U := by rwa [hpoint]
  obtain ⟨V, hfix, hleft, hright⟩ := oX3 j5 W
  obtain ⟨E⟩ := dCl R
  have fO := fP1 v8 j5 E
    (fun _ ht Z => dR0 v8 j5 hp E ht Z)
    V hleft
  rw [hright] at fO
  have hscalar := vyq V hs
    (((hf _ hRU).contMDiffAt (hU.mem_nhds hRU)).mdifferentiableAt
      (by simp))
  rw [hright] at hscalar
  have o8 := oX1 j5 V hp hfix U hU hy hf
  have heq := o8.hasDerivAt_eq_zero (fO.sub (hscalar.const_mul (2 * Real.sqrt b)))
  apply (eq_div_iff (mul_pos zero_lt_two (Real.sqrt_pos.mpr hb)).ne').mpr
  nlinarith [heq]
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} {p : zH G T τ₁ τ₂ x y}
  {R : agU G p}
theorem vBA
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (hmin : ajV p) (hfix : b1C V)
    (hzero : ct7 V D = 0)
    {s : ℝ} (hs : s ∈ nU τ₁ τ₂)
    (W : G.Horizontal (R.curve s)) :
    let Q := dbH
      (j5.bjb X time I G.e9 G.slices
        G.oZ G.jN G.wC) D.aD9
    bAC G R Q s W = 0 := by
  dsimp only
  let Q := dbH
    (j5.bjb X time I G.e9 G.slices
      G.oZ G.jN G.wC) D.aD9
  have hab := Real.sqrt_lt_sqrt p.akW p.ad4
  obtain ⟨Z, hZ, hZs⟩ := FiberBundle.gzI
    (I := gI n) (F := EuclideanSpace ℝ (Fin n)) W
  obtain ⟨EZ⟩ := dok (G := G) (γ := R.curve)
    (Y := fun r => Z (R.curve r)) hab
      (hZ.comp_contMDiffOn (R.smooth.mono R.adn))
  have hcont := (gz4 R Q EZ jo j5).continuousOn
  have hz : EqOn (fun r => bAC G R Q r (Z (R.curve r)))
      (fun _ => 0) (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
    intro r hr
    exact vBB v8 jo j5 V D
      hmin hfix hzero hr _
  have hclosed := hz.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
    (show nU τ₁ τ₂ ⊆ closure (Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) by
      rw [closure_Ioo hab.ne]
      exact Subset.rfl)
  simpa only [hZs] using hclosed hs
theorem vBC
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (V : aoo G p R) (D : a0L V)
    (hmin : ajV p) (hfix : b1C V)
    (hzero : ct7 V D = 0) : luv V D := by
  let Q := dbH
    (j5.bjb X time I G.e9 G.slices
      G.oZ G.jN G.wC) D.aD9
  obtain ⟨hleft, hright⟩ := lve V hfix
  exact ⟨Q, rfl, HEq.rfl, hleft, hright, fun _ hs W =>
    vBA v8 jo j5 V D hmin hfix hzero hs W⟩
theorem vzo
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n) :
    oYk G := by
  intro T τ₁ τ₂ x y p R V hmin hfix
  obtain ⟨D⟩ := cgG V
  have atM : ∀ s ∈ nU τ₁ τ₂, ∀ W : G.Horizontal (R.curve s),
      aCy G R D.bXf s W = 0 :=
    fun _ hs W => dR0 v8 j5 hmin
      D.bXf hs W
  exact ⟨D, gzG v8 jo j5 V D atM,
    fQm V D hfix, atM,
    lvh v8 jo j5 V D hmin hfix,
    vBC v8 jo j5 V D hmin hfix,
    vBD jo j5 V D⟩
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators ENNReal
namespace PoincareMT.aO
private theorem cSFₚ
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qd (𝓡 n) x)) :
    D.aF x = ∑ i, ∑ j,
      (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * D.e4 x (b i) (b j) := by
  let : Bundle.RiemannianBundle
      (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let B := ∑ i, D.a3N x
    (g.orthonormalBasis x i) (g.orthonormalBasis x i)
  have h := cew (E := Qd (𝓡 n) x)
    B b (g.orthonormalBasis x)
  change (∑ i, B (g.orthonormalBasis x i) (g.orthonormalBasis x i)) =
    ∑ i, ∑ j, (Matrix.of (fun i j => g.inner x (b i) (b j)))⁻¹ i j * B (b i) (b j) at h
  simpa only [B, LinearMap.sum_apply, bEt,
    e4, aF] using h
theorem d3a
    {n : ℕ} {α : Type*} {l : Filter α}
    {aa1 : α → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (aiq : ∀ i, aO (aa1 i)) (D : aO g)
    (x : Qa ℝ (Fin n)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qa ℝ (Fin n)))
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ a c : ι,
      Tendsto (fun i => iteratedFDeriv ℝ r
        (fun y => (aa1 i).inner y (b a) (b c)) x) l
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x))) :
    Tendsto (fun i => (aiq i).aF x) l (𝓝 (D.aF x)) := by
  classical
  have hzero := (RiemannianMetric.em9 x b qO).1
  let bvd : α → Matrix ι ι ℝ := fun k i j => (aa1 k).inner x (b i) (b j)
  let G : Matrix ι ι ℝ := fun i j => g.inner x (b i) (b j)
  have a7E : Tendsto bvd l (𝓝 G) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (b i)).continuous.tendsto _).comp hzero)
  have hdet : G.det ≠ 0 := by
    let : Bundle.RiemannianBundle
        (Qd (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change (Matrix.gram ℝ (show Module.Basis ι ℝ (TangentSpace (𝓡 n) x) from b)).det ≠ 0
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have hinv : Tendsto (fun i => (bvd i)⁻¹) l (𝓝 G⁻¹) := by
    apply (continuousAt_matrix_inv G ?_).tendsto.comp a7E
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  simp_rw [cSFₚ _ x b]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i)) j).mul
    (fDk aiq D x (b i) (b j) b qO)
private theorem wqk
    {n : ℕ} {aa1 : ℕ → RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n (Qa ℝ (Fin n))}
    (x a b : Qa ℝ (Fin n)) (r : ℕ)
    (h : Tendsto (fun k => iteratedFDeriv ℝ r (aa1 k).jd x)
      atTop (𝓝 (iteratedFDeriv ℝ r g.jd x))) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (aa1 k).inner y a b) x)
      atTop (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y a b) x)) := by
  let E := Qa ℝ (Fin n)
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ b).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)
  have heq (g' : RiemannianMetric n (Qa ℝ (Fin n))) :
      iteratedFDeriv ℝ r (fun y => g'.inner y a b) x =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ r g'.jd x) := by
    ext v
    exact g'.eJF x a b r v
  have hpost := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin r => E) (E →L[ℝ] E →L[ℝ] ℝ) ℝ L).continuous.tendsto _).comp h
  change Tendsto (fun k => L.compContinuousMultilinearMap
    (iteratedFDeriv ℝ r (aa1 k).jd x)) atTop
    (𝓝 (L.compContinuousMultilinearMap (iteratedFDeriv ℝ r g.jd x))) at hpost
  rw [← heq g] at hpost
  exact hpost.congr (fun k => (heq (aa1 k)).symm)
theorem wql
    {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (aa1 : ℕ → RiemannianMetric n M) (aiq : ∀ k, aO (aa1 k))
    (Φ : ℕ → Qv (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) (hx : ∀ k, x ∈ (Φ k).source)
    (qO : ∀ r : ℕ, r ≤ 2 →
      Tendsto (fun k => iteratedFDeriv ℝ r ((aa1 k).c7 (Φ k)) x)
        atTop (𝓝 (iteratedFDeriv ℝ r g.jd x)))
    (hpos : ∀ᶠ k in atTop, (aiq k).aaO (Φ k x)) :
    D.aaO x ∧
      Tendsto (fun k => (aiq k).aF (Φ k x)) atTop
        (𝓝 (D.aF x)) := by
  have hreal (k : ℕ) :
      ∃ (g' : RiemannianMetric n (Qa ℝ (Fin n)))
        (_D' : aO g') (V : Set (Qa ℝ (Fin n))),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (Φ k).source ∧
          ∀ y ∈ V, g'.jd y = (aa1 k).c7 (Φ k) y := by
    apply RiemannianMetric.aIZ (Φ k).open_source (hx k)
      ((aa1 k).c7 (Φ k))
    · intro y hy
      exact ((aa1 k).aii
        ((Φ k).contMDiffOn.contMDiffAt ((Φ k).open_source.mem_nhds hy))).contDiffWithinAt
    · intro y _ a b
      exact (aa1 k).symm (Φ k y) _ _
    · intro y hy v hv
      apply (aa1 k).pos (Φ k y)
      intro hz
      apply hv
      have hd : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (Φ k) y :=
        ⟨Φ k, hy, Set.eqOn_refl _ _⟩
      apply (hd.mfderivToContinuousLinearEquiv (by simp)).injective
      change mfderiv (𝓡 n) (𝓡 n) (Φ k) y v = mfderiv (𝓡 n) (𝓡 n) (Φ k) y 0
      rw [map_zero]
      convert! hz using 1
  choose gs Ds V hVo hxV b54 heq using hreal
  have d7 (k : ℕ) : ∀ y ∈ V k, ∀ a b : Qd (𝓡 n) y,
      (gs k).inner y a b = (aa1 k).inner (Φ k y)
        (mfderiv (𝓡 n) (𝓡 n) (Φ k) y a) (mfderiv (𝓡 n) (𝓡 n) (Φ k) y b) := by
    intro y hy a b
    exact congrArg (fun B => B a b) (heq k y hy)
  have gDK (k : ℕ) : (Ds k).aF x = (aiq k).aF (Φ k x) :=
    (Ds k).av9 (aiq k) (hVo k)
      ((Φ k).contMDiffOn.mono (b54 k)) (d7 k) (hxV k)
  have mo : ∀ᶠ k in atTop, (Ds k).aaO x := by
    filter_upwards [hpos] with k hk
    exact ((Ds k).bOd (aiq k) (hVo k)
      ((Φ k).contMDiffOn.mono (b54 k)) (d7 k) (hxV k)).2 hk
  have bJa (r : ℕ) (hr : r ≤ 2) :
      Tendsto (fun k => iteratedFDeriv ℝ r (gs k).jd x)
        atTop (𝓝 (iteratedFDeriv ℝ r g.jd x)) := by
    apply (qO r hr).congr
    intro k
    symm
    have ae3 : (gs k).jd =ᶠ[𝓝 x] (aa1 k).c7 (Φ k) :=
      Filter.Eventually.mono ((hVo k).mem_nhds (hxV k)) (heq k)
    exact (ae3.iteratedFDeriv ℝ r).self_of_nhds
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hscalar (r : ℕ) (hr : r ≤ 2) (a c : Fin n) :
      Tendsto (fun k => iteratedFDeriv ℝ r (fun y => (gs k).inner y (b a) (b c)) x)
        atTop (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (b a) (b c)) x)) :=
    wqk x (b a) (b c) r (bJa r hr)
  refine ⟨pix Ds D x b hscalar mo, ?_⟩
  exact (d3a Ds D x b hscalar).congr gDK
end PoincareMT.aO
namespace PoincareMT.bY
universe u
end PoincareMT.bY
end
end
section
set_option maxSynthPendingDepth 8
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Topology Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
theorem wqB
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M) (q : ℕ → M)
    (hQ : ∀ i, 0 < (F.connection t₀).aF (q i))
    (hd : Tendsto (fun i => ((F.metric t₀).edist p (q i)).toReal) atTop atTop)
    {A C L : ℝ} (hA : 0 < A) (bdI : 0 ≤ C)
    (hratio : Tendsto (fun i => (F.connection t₀).aF (q i) *
      ((F.metric t₀).edist p (q i)).toReal ^ 2) atTop (𝓝 A))
    (avF : ∀ x, L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C) :
    ∃ K₀ S ρ : ℝ, 0 < K₀ ∧ 0 < S ∧ 0 < ρ ∧ ρ < S / 2 ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L₀ : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg
        ((F.connection t₀).aF (q (σ k))) (hQ (σ k)) t₀ ht₀
      (∀ k s, s ≤ 0 → mC ((G k).metric s)) ∧
      (∀ k s, s ≤ 0 → ∀ x, ((G k).connection s).aaO x) ∧
      (∀ k s, s ≤ 0 → ∀ x ∈ ((G k).metric 0).ball (q (σ k)) (2 * S),
        ((G k).connection s).iQ x ≤ K₀) ∧
      (∀ k, ((G k).connection 0).aF (q (σ k)) = 1) ∧
      (∀ k, (Φ k).source = Metric.ball 0 S ∧
        (Φ k).target = ((G k).metric 0).ball (q (σ k)) S ∧ Φ k 0 = q (σ k) ∧
        (∀ v w, ((G k).metric 0).c7
          (extChartAt (𝓡 n) (q (σ k))).symm (extChartAt (𝓡 n) (q (σ k)) (q (σ k)))
            (L₀ k v) (L₀ k w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q (σ k)) (Φ k w))
          (L₀ k).toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S, ((G k).metric 0).og
          (fun t => Φ k (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q (σ k)) (Φ k w) = ENNReal.ofReal ‖w‖) ∧
      ∃ (ayB : RiemannianMetric n (EuclideanSpace ℝ (Fin n)))
        (_D : aO ayB) (V : Set (EuclideanSpace ℝ (Fin n))),
        IsOpen V ∧ 0 ∈ V ∧ V ⊆ Metric.ball 0 (S / 4) ∧ V ⊆ Metric.ball 0 ρ ∧
        (∀ v w, ayB.inner 0 v w = inner ℝ v w) ∧
        (∀ m E, IsCompact E → E ⊆ V → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k)))
          (iteratedFDeriv ℝ m ayB.jd) atTop E) ∧
        ∃ B : ℝ × EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
          ContDiffOn ℝ ∞ B (Iic 0 ×ˢ Metric.closedBall 0 ρ) ∧
          (∀ x ∈ V, B (0, x) = ayB.jd x) ∧
          (∀ v w, B (0, 0) v w = inner ℝ v w) ∧
          (∀ m E, IsCompact E → E ⊆ Iic 0 ×ˢ Metric.closedBall 0 ρ → TendstoUniformlyOn
            (fun k => iteratedFDerivWithin ℝ m
              (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
                ((G k).metric z.1).c7 (Φ k) z.2)
              (Iic 0 ×ˢ Metric.closedBall 0 ρ))
            (iteratedFDerivWithin ℝ m B (Iic 0 ×ˢ Metric.closedBall 0 ρ)) atTop E) := by
  obtain ⟨K₀, S, hK₀, hS, σ₀, hσ₀, L₀, Φ, kq, hscalar, abp,
    ayB, D, V, hVo, aNU, hVS, hnorm, yP⟩ :=
    F.wqw hC hcomplete yZ hK hbound
      hκ ark hn t₀ ht₀ p q hQ hd hA bdI hratio avF
  let H := fun k => F.aCg
    ((F.connection t₀).aF (q (σ₀ k))) (hQ (σ₀ k)) t₀ ht₀
  have cBz : ∀ k t, t ≤ 0 → mC ((H k).metric t) := by
    intro k t ht
    apply F.dDO
    exact hcomplete _ ((add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg ht (hQ (σ₀ k)).le)).trans ht₀)
  have cuG : ∀ k t, t ≤ 0 → ∀ x,
      ((H k).connection t).aaO x := by
    intro k t ht x
    apply F.cJk
    exact yZ _ ((add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg ht (hQ (σ₀ k)).le)).trans ht₀) x
  obtain ⟨ρ, hρ, hρS, τ, hτ, B, hB, qO⟩ :=
    wqp hC hK₀ hS H
      cBz cuG (fun k => q (σ₀ k)) kq L₀ Φ
      (fun k => (abp k).1) (fun k => (abp k).2.2.1)
      (fun k => (abp k).2.2.2.1) (fun k => (abp k).2.2.2.2.1)
      (fun k => (abp k).2.2.2.2.2.1) (fun k => (abp k).2.2.2.2.2.2)
  have evD : ∀ m E, IsCompact E → E ⊆ V → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (((H (τ k)).metric 0).c7 (Φ (τ k))))
      (iteratedFDeriv ℝ m ayB.jd) atTop E := by
    intro m E hE hEV u hu
    exact hτ.tendsto_atTop.eventually (yP m E hE hEV u hu)
  let W : Set (EuclideanSpace ℝ (Fin n)) := V ∩ Metric.ball 0 ρ
  have aTp : 0 ∈ W := ⟨aNU, Metric.mem_ball_self hρ⟩
  have heq : ∀ x ∈ W, B (0, x) = ayB.jd x := by
    intro x hx
    have hpoint : (0, x) ∈ Iic (0 : ℝ) ×ˢ Metric.closedBall 0 ρ :=
      ⟨by simp, Metric.ball_subset_closedBall hx.2⟩
    have wqC := qO 0 {(0, x)} isCompact_singleton (singleton_subset_iff.mpr hpoint)
    have wqD := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → ℝ × EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn wqC
    have htime : Tendsto
        (fun k => ((H (τ k)).metric 0).c7 (Φ (τ k)) x)
        atTop (𝓝 (B (0, x))) := by
      simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using
        wqD.tendsto_at (mem_singleton (0, x))
    have wqE := evD 0 {x} isCompact_singleton (singleton_subset_iff.mpr hx.1)
    have wqF := (ContinuousMultilinearMap.uniformContinuous_eval_const
      (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn wqE
    have oD : Tendsto
        (fun k => ((H (τ k)).metric 0).c7 (Φ (τ k)) x)
        atTop (𝓝 (ayB.jd x)) := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
        wqF.tendsto_at (mem_singleton x)
    exact tendsto_nhds_unique htime oD
  refine ⟨K₀, S, ρ, hK₀, hS, hρ, hρS, fun k => σ₀ (τ k), hσ₀.comp hτ,
    fun k => L₀ (τ k), fun k => Φ (τ k), fun k => cBz (τ k),
    fun k => cuG (τ k), fun k => kq (τ k), fun k => hscalar (τ k),
    fun k => abp (τ k), ayB, D, W, hVo.inter Metric.isOpen_ball,
    aTp, fun x hx => hVS hx.1, inter_subset_right, hnorm,
    (fun m E hE hEW => evD m E hE (hEW.trans inter_subset_left)),
    B, hB, heq, ?_, qO⟩
  intro v w
  exact (congrArg (fun T => T v w) (heq 0 aTp)).trans (hnorm v w)
end PoincareMT.bY
end
section
set_option maxHeartbeats 1500000
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.bY
theorem wu5
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0)
    (Q : ℕ → ℝ) (hQ : ∀ k, 0 < Q k) (q : ℕ → M) (Ω : ℕ → Set M)
    (hscalar : Tendsto (fun k =>
      ((F.aCg (Q k) (hQ k) t₀ ht₀).connection 0).aF (q k))
      atTop (𝓝 0))
    {D : ℝ} (azo : ∀ᶠ k in atTop, ∀ x ∈ Ω k,
      (((F.aCg (Q k) (hQ k) t₀ ht₀).metric (-1)).edist x (q k)).toReal ≤ D) :
    let ρ := RiemannianMetric.bz2 n 1 1 κ
    ∃ c : ℝ, ∃ hc : 0 < c, Real.sqrt c * D < ρ / 8 ∧
      let H := fun k => F.aCg (c * Q k) (mul_pos hc (hQ k))
        (t₀ - 1 / Q k) (sub_nonpos.mpr (ht₀.trans (one_div_nonneg.mpr (hQ k).le)))
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
        (∀ k, (Φ k).source = Metric.ball 0 ρ ∧
          (Φ k).target = ((H (σ k)).metric 0).ball (q (σ k)) ρ ∧
          Φ k 0 = q (σ k) ∧
          Ω (σ k) ⊆ ((H (σ k)).metric 0).ball (q (σ k)) (ρ / 8) ∧
          (∀ v w, ((H (σ k)).metric 0).c7
            (extChartAt (𝓡 n) (q (σ k))).symm
            (extChartAt (𝓡 n) (q (σ k)) (q (σ k))) (L k v) (L k w) = inner ℝ v w) ∧
          HasFDerivAt (fun w => extChartAt (𝓡 n) (q (σ k)) (Φ k w))
            (L k).toContinuousLinearMap 0 ∧
          (∀ w ∈ Metric.ball 0 ρ, ((H (σ k)).metric 0).og
            (fun t => Φ k (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 ρ}) ∧
          (∀ w ∈ Metric.ball 0 ρ,
            ((H (σ k)).metric 0).edist (q (σ k)) (Φ k w) = ENNReal.ofReal ‖w‖) ∧
          ∀ t ≤ 0, ∀ x ∈ ((H (σ k)).metric 0).ball (q (σ k)) (2 * ρ),
            ((H (σ k)).connection t).iQ x ≤ 1) ∧
        ∀ m C, IsCompact C → C ⊆ Metric.ball 0 (ρ / 4) → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((H (σ k)).metric 0).c7 (Φ k)))
          (iteratedFDeriv ℝ m (fun _ : EuclideanSpace ℝ (Fin n) => innerSL ℝ)) atTop C := by
  classical
  let ρ := RiemannianMetric.bz2 n 1 1 κ
  have hρ : 0 < ρ := RiemannianMetric.dyU n 1 (by norm_num) κ
  have hρ1 : ρ < 1 := RiemannianMetric.dOe n 1 (by norm_num) κ
  let a : ℝ := ρ / (16 * (|D| + 1))
  have ha : 0 < a := div_pos hρ (by positivity)
  let c := a ^ 2
  have hc : 0 < c := sq_pos_of_pos ha
  have hsc : Real.sqrt c = a := Real.sqrt_sq ha.le
  have hsD : Real.sqrt c * D < ρ / 8 := by
    rw [hsc]
    have hadd : 0 < |D| + 1 := by positivity
    have bgS : a * (|D| + 1) = ρ / 16 := by dsimp [a]; field_simp
    have clG := mul_lt_mul_of_pos_left ((le_abs_self D).trans_lt (lt_add_one _)) ha
    rw [bgS] at clG
    linarith
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let G (k : ℕ) := F.aCg (Q k) (hQ k) t₀ ht₀
  have htime (k : ℕ) (s : ℝ) (hs : s ≤ 0) : t₀ + s / Q k ≤ 0 :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs (hQ k).le)).trans ht₀
  have cmX : ∀ k s, s ≤ 0 → mC ((G k).metric s) := by
    intro k s hs
    apply F.dDO
    exact hcomplete _ (htime k s hs)
  have cgg : ∀ k s, s ≤ 0 → ∀ x,
      ((G k).connection s).aaO x := by
    intro k s hs x
    apply F.cJk
    exact yZ _ (htime k s hs) x
  have wu6 : ∀ k, ∃ B : ℝ, 0 ≤ B ∧
      ∀ s ≤ 0, ∀ x, ((G k).connection s).iQ x ≤ B := by
    intro k
    have hQk := hQ k
    refine ⟨(n : ℝ) ^ 2 * ((Q k)⁻¹ * ((n : ℝ) ^ 2 * K)), by positivity, ?_⟩
    intro s hs x
    calc
      ((G k).connection s).iQ x ≤
          (n : ℝ) ^ 2 * ((G k).connection s).aF x :=
        ((G k).connection s).b1X
          (hC.acO n M ((G k).metric s) ((G k).connection s)) x
          (cgg k s hs x)
      _ = (n : ℝ) ^ 2 * ((Q k)⁻¹ *
          (F.connection (t₀ + s / Q k)).aF x) := by
        rw [show ((G k).connection s).aF x = _ from
          F.dTw (Q k) (hQ k) t₀ ht₀ s x]
      _ ≤ (n : ℝ) ^ 2 * ((Q k)⁻¹ * ((n : ℝ) ^ 2 * K)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hQk.le)
        exact (le_abs_self _).trans
          (((F.connection (t₀ + s / Q k)).bkD x).trans
            (mul_le_mul_of_nonneg_left (hbound _ (htime k s hs) x) (sq_nonneg _)))
  have wu7 := wu8
    hC G cmX cgg wu6 (by norm_num : (-1 : ℝ) < 0) (le_refl 0)
    q hscalar (2 / Real.sqrt c) (by positivity)
  have dod (k : ℕ) : t₀ - 1 / Q k ≤ 0 :=
    sub_nonpos.mpr (ht₀.trans (one_div_nonneg.mpr (hQ k).le))
  let H (k : ℕ) := F.aCg (c * Q k) (mul_pos hc (hQ k))
    (t₀ - 1 / Q k) (dod k)
  have pkQ (k : ℕ) (s : ℝ) (hs : s ≤ 0) : t₀ - 1 / Q k + s / (c * Q k) ≤ 0 :=
    (add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg hs (mul_pos hc (hQ k)).le)).trans (dod k)
  have cBz : ∀ k s, s ≤ 0 → mC ((H k).metric s) := by
    intro k s hs
    apply F.dDO
    exact hcomplete _ (pkQ k s hs)
  have cuG : ∀ k s, s ≤ 0 → ∀ x,
      ((H k).connection s).aaO x := by
    intro k s hs x
    apply F.cJk
    exact yZ _ (pkQ k s hs) x
  have wu9 (k : ℕ) (s : ℝ) (x : M) :
      ((H k).connection s).aF x =
        c⁻¹ * ((G k).connection (-1 + s / c)).aF x := by
    have heq : t₀ - 1 / Q k + s / (c * Q k) = t₀ + (-1 + s / c) / Q k := by
      field_simp [hc.ne', (hQ k).ne'] <;> ring
    rw [show ((H k).connection s).aF x = _ from
      F.dTw (c * Q k) (mul_pos hc (hQ k))
        (t₀ - 1 / Q k) (dod k) s x]
    rw [show ((G k).connection (-1 + s / c)).aF x = _ from
      F.dTw (Q k) (hQ k) t₀ ht₀ (-1 + s / c) x]
    rw [heq]
    ring
  have wva (k : ℕ) (r : ℝ) :
      ((H k).metric 0).ball (q k) r =
        ((G k).metric (-1)).ball (q k) (r / Real.sqrt c) := by
    have aBR : t₀ - 1 / Q k = t₀ + (-1) / Q k := by ring
    simp only [H, G, cm0, zero_div, add_zero,
      cJj, Real.sqrt_mul hc.le, aBR, div_div]
  have wvb (k : ℕ) (x y : M) :
      (((H k).metric 0).edist x y).toReal =
        Real.sqrt c * (((G k).metric (-1)).edist x y).toReal := by
    have aBR : t₀ - 1 / Q k = t₀ + (-1) / Q k := by ring
    simp only [H, G, cm0, zero_div, add_zero, aBR,
      beT, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_mul hc.le]
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    ring
  have pkR : ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ s ≤ 0, ∀ x ∈ ((H k).metric 0).ball (q k) 2,
        ((H k).connection s).iQ x < ε := by
    intro ε hε
    let C : ℝ := (n : ℝ) ^ 2 * (n : ℝ) ^ 2
    have bdI : 0 ≤ C := by dsimp [C]; positivity
    let δ : ℝ := ε * c / (C + 1)
    have hδ : 0 < δ := div_pos (mul_pos hε hc) (by positivity)
    have xg : (n : ℝ) ^ 2 * (c⁻¹ * ((n : ℝ) ^ 2 * δ)) < ε := by
      calc
        _ = C * ε / (C + 1) := by dsimp [δ, C]; field_simp
        _ < ε := (div_lt_iff₀ (by positivity : 0 < C + 1)).mpr (by nlinarith)
    filter_upwards [wu7 δ hδ] with k hk
    intro s hs x hx
    have hst : -1 + s / c ≤ -1 := by
      have := div_nonpos_of_nonpos_of_nonneg hs hc.le
      linarith
    have kL := hk (-1 + s / c) hst x ((wva k 2) ▸ hx)
    calc
      ((H k).connection s).iQ x ≤
          (n : ℝ) ^ 2 * ((H k).connection s).aF x :=
        ((H k).connection s).b1X
          (hC.acO n M ((H k).metric s) ((H k).connection s)) x
          (cuG k s hs x)
      _ = (n : ℝ) ^ 2 * (c⁻¹ * ((G k).connection (-1 + s / c)).aF x) := by
        rw [wu9]
      _ ≤ (n : ℝ) ^ 2 * (c⁻¹ * ((n : ℝ) ^ 2 * δ)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
        exact (le_abs_self _).trans
          ((((G k).connection (-1 + s / c)).bkD x).trans
            (mul_le_mul_of_nonneg_left kL.le (sq_nonneg _)))
      _ < ε := xg
  have lIK : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos lIK
  have hnA : (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2) = 1 := by field_simp
  have abp : ∀ᶠ k in atTop,
      ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ.target = ((H k).metric 0).ball (q k) ρ ∧
        Φ 0 = q k ∧ Ω k ⊆ ((H k).metric 0).ball (q k) (ρ / 8) ∧
        (∀ v w, ((H k).metric 0).c7 (extChartAt (𝓡 n) (q k)).symm
          (extChartAt (𝓡 n) (q k) (q k)) (L v) (L w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q k) (Φ w)) L.toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 ρ, ((H k).metric 0).og (fun t => Φ (t • w))
          {t : ℝ | t • w ∈ Metric.ball 0 ρ}) ∧
        (∀ w ∈ Metric.ball 0 ρ,
          ((H k).metric 0).edist (q k) (Φ w) = ENNReal.ofReal ‖w‖) ∧
        ∀ s ≤ 0, ∀ x ∈ ((H k).metric 0).ball (q k) (2 * ρ),
          ((H k).connection s).iQ x ≤ 1 := by
    filter_upwards [azo, pkR ((1 / (n : ℝ) ^ 2) / (n : ℝ) ^ 2) (by positivity)]
      with k hk cQ
    have dpr : ∀ x ∈ ((H k).metric 0).ball (q k) (2 * 1),
        ((H k).connection 0).aF x ≤ 1 / (n : ℝ) ^ 2 := by
      intro x hx
      have hh := cQ 0 le_rfl x (by simpa using hx)
      calc
        _ ≤ (n : ℝ) ^ 2 * (((1 / (n : ℝ) ^ 2) / (n : ℝ) ^ 2)) :=
          (le_abs_self _).trans
            ((((H k).connection 0).bkD x).trans
              (mul_le_mul_of_nonneg_left hh.le (sq_nonneg _)))
        _ = _ := by field_simp
    obtain ⟨_, _, aya, L, Φ, hsource, htarget, hzero, horth, hderiv, ow, hdist⟩ :=
      F.wvc hC hcomplete yZ
        hK hbound hκ ark hn (c * Q k) (mul_pos hc (hQ k))
        (t₀ - 1 / Q k) (dod k) 0 le_rfl (q k)
        (by norm_num : (0 : ℝ) < 1) (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2) dpr
        (by rw [hnA]; norm_num)
    simp only [hnA, one_pow, mul_one] at hsource htarget aya hdist
    refine ⟨L, Φ, hsource, htarget, hzero, ?_, horth, hderiv, ?_, hdist, ?_⟩
    · intro x hx
      letI := ((H k).metric 0).toMetricSpace
      rw [← ((H k).metric 0).toMetricSpace_ball, Metric.mem_ball]
      change (((H k).metric 0).edist x (q k)).toReal < ρ / 8
      rw [wvb]
      exact (mul_le_mul_of_nonneg_left (hk x hx) hsq.le).trans_lt hsD
    · intro w hw t ht
      exact ow w (Metric.ball_subset_ball hρ1.le hw) t (Metric.ball_subset_ball hρ1.le ht)
    · intro s hs x hx
      exact aya s hs x (hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 abp
  let τ : ℕ → ℕ := fun k => k + N
  have hτ : StrictMono τ := fun _ _ hij => Nat.add_lt_add_right hij N
  choose L Φ hsource htarget hzero hΩ horth hderiv ow hdist kq using
    fun k => hN (τ k) (Nat.le_add_left N k)
  have avF : ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ x ∈ ((H (τ k)).metric 0).ball (q (τ k)) (2 * ρ),
        ((H (τ k)).connection 0).iQ x ≤ ε := by
    intro ε hε
    filter_upwards [hτ.tendsto_atTop.eventually (pkR ε hε)] with k hk
    intro x hx
    exact (hk 0 le_rfl x (hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))).le
  obtain ⟨σ, hσ, qO⟩ := wvd
    hC (by norm_num : (0 : ℝ) < 1) hρ (by positivity : 0 < ρ / 4)
    (by linarith : ρ / 4 < ρ / 2) (fun k => H (τ k))
    (fun k => cBz (τ k)) (fun k => cuG (τ k)) (fun k => q (τ k))
    kq avF L Φ hsource hzero horth hderiv ow hdist
  refine ⟨c, hc, hsD, τ ∘ σ, hτ.comp hσ, L ∘ σ, Φ ∘ σ, ?_, qO⟩
  intro k
  exact ⟨hsource (σ k), htarget (σ k), hzero (σ k), hΩ (σ k), horth (σ k),
    hderiv (σ k), ow (σ k), hdist (σ k), kq (σ k)⟩
end PoincareMT.bY
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Topology Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
theorem wuS
    {n : ℕ} {M : Type u} {ι : Type*} [Qb M] [T3Space M]
    [SecondCountableTopology M] [Qt M] [NoncompactSpace M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q atTop (𝓝 0))
    (q : ι → ℕ → M)
    (hcenter : ∀ j i, 3 / 4 ≤
      (((F.aCg (Q i) (hQ i) t₀ ht₀).metric 0).edist p (q j i)).toReal)
    {S : ℝ} (hS : 0 < S) (cAS : S < 1 / 8)
    (L₀ : ℕ → ι → Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (Φ : ℕ → ι → Qv (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    (hsource : ∀ i j, (Φ i j).source = Metric.ball 0 S)
    (dcE : ∀ i j, Φ i j 0 = q j i)
    (horth : ∀ i j v w,
      ((F.aCg (Q i) (hQ i) t₀ ht₀).metric 0).c7
        (extChartAt (𝓡 n) (q j i)).symm (extChartAt (𝓡 n) (q j i) (q j i))
        (L₀ i j v) (L₀ i j w) = inner ℝ v w)
    (hderiv : ∀ i j, Qs (fun w => extChartAt (𝓡 n) (q j i) (Φ i j w))
      (L₀ i j).toContinuousLinearMap 0)
    (ow : ∀ i j w, w ∈ Metric.ball 0 S →
      ((F.aCg (Q i) (hQ i) t₀ ht₀).metric 0).og
        (fun t => Φ i j (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S})
    (hdist : ∀ i j w, w ∈ Metric.ball 0 S →
      ((F.aCg (Q i) (hQ i) t₀ ht₀).metric 0).edist (q j i) (Φ i j w) =
        ENNReal.ofReal ‖w‖)
    (g : ι → RiemannianMetric n (Qa ℝ (Fin n))) {R : ℝ} (hR : 0 < R)
    (yP : ∀ j x, x ∈ Metric.ball 0 R → Tendsto
      (fun i => ((F.aCg (Q i) (hQ i) t₀ ht₀).metric 0).c7
        (Φ i j) x) atTop (𝓝 ((g j).jd x))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ρ < S / 2 ∧ ∀ j : ι, ∀ m : ℕ,
      Qh
        (fun i (z : ℝ × Qa ℝ (Fin n)) => iteratedFDeriv ℝ m
          (((F.aCg (Q i) (hQ i) t₀ ht₀).metric z.1).c7
            (Φ i j)) z.2)
        (fun z => iteratedFDeriv ℝ m (g j).jd z.2) atTop
        (Icc (-1) 0 ×ˢ Metric.closedBall 0 ρ) := by
  let G (i : ℕ) := F.aCg (Q i) (hQ i) t₀ ht₀
  have htime (i : ℕ) (t : ℝ) (ht : t ≤ 0) : t₀ + t / Q i ≤ 0 :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg ht (hQ i).le)).trans ht₀
  have cmX : ∀ i t, t ≤ 0 → mC ((G i).metric t) := by
    intro i t ht
    apply F.dDO
    exact hcomplete _ (htime i t ht)
  have cgg : ∀ i t, t ≤ 0 → ∀ x,
      ((G i).connection t).aaO x := by
    intro i t ht x
    apply F.cJk
    exact yZ _ (htime i t ht) x
  have avF (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ j : ι, ∀ t ≤ 0,
      ∀ x ∈ ((G i).metric 0).ball (q j i) (2 * S),
        ((G i).connection t).iQ x < ε := by
    filter_upwards [F.lHy
      hC hcomplete yZ hK hbound t₀ ht₀ p hzero Q hQ hQzero
      (by norm_num : (0 : ℝ) < 1 / 2) hε] with i hi
    intro j t ht x hx
    have aby : 1 / 2 + 2 * S ≤ (((G i).metric 0).edist p (q j i)).toReal := by
      have hh := hcenter j i
      change 3 / 4 ≤ (((G i).metric 0).edist p (q j i)).toReal at hh
      linarith
    exact hi t ht x (((G i).metric 0).fkD p (q j i) aby x hx).le
  obtain ⟨r, hr, hrS, ag1⟩ :=
    piR hC n (by norm_num : (0 : ℝ) < 1) hS
  let r₀ : ℝ := min R r
  have hr₀ : 0 < r₀ := lt_min hR hr
  have lIR : r₀ ≤ R := min_le_left _ _
  have hr₀r : r₀ ≤ r := min_le_right _ _
  have wvP : r₀ < S := by linarith
  have hsub (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 r₀) :
      x ∈ Metric.closedBall 0 r :=
    (Metric.closedBall_subset_closedBall hr₀r) (Metric.ball_subset_closedBall hx)
  have csd : Metric.ball (0 : Qa ℝ (Fin n)) r₀ ⊆ Metric.ball 0 S :=
    Metric.ball_subset_ball wvP.le
  have hmaps (i : ℕ) (j : ι) (x : Qa ℝ (Fin n))
      (hx : x ∈ Metric.ball 0 r₀) :
      Φ i j x ∈ ((G i).metric 0).ball (q j i) (2 * S) := by
    change ((G i).metric 0).edist (q j i) (Φ i j x) < ENNReal.ofReal (2 * S)
    rw [hdist i j x (csd hx), ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg x)]
    have hxnorm : ‖x‖ < r₀ := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    linarith
  have he (i : ℕ) (j : ι) : Qi (𝓡 n) (𝓡 n) ∞ (Φ i j) (Metric.ball 0 S) := by
    simpa only [hsource i j] using (Φ i j).contMDiffOn
  have qO (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ j : ι,
      ∀ t ∈ Icc (-1) 0, ∀ x ∈ Metric.ball 0 r₀,
        ‖iteratedFDeriv ℝ m (((G i).metric t).c7 (Φ i j)) x‖ ≤ B := by
    obtain ⟨B, hB, nQ⟩ := ag1 1 (by norm_num) m
    refine ⟨B, hB, ?_⟩
    filter_upwards [avF 1 zero_lt_one] with i hi
    intro j t ht x hx
    exact nQ M (G i) (cmX i) (cgg i) (q j i)
      (fun s hs y hy => (hi j s hs y hy).le) (L₀ i j) (Φ i j) (hsource i j) (dcE i j)
      (horth i j) (hderiv i j) (ow i j) (hdist i j) t ht x (hsub x hx) m le_rfl
  refine ⟨r₀ / 2, by positivity, by linarith, by linarith, ?_⟩
  intro j m
  have hsmooth (i : ℕ) (t : ℝ) (_ht : t ∈ Icc (-1) 0) :
      Qc ℝ ∞ (((G i).metric t).c7 (Φ i j)) (Metric.ball 0 r₀) := by
    intro x hx
    exact (((G i).metric t).aii
      ((he i j).contMDiffAt (Metric.isOpen_ball.mem_nhds (csd hx)))).contDiffWithinAt
  have hpoint (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 r₀)
      (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ t ∈ Icc (-1) 0,
      dist (((G i).metric t).c7 (Φ i j) x)
        ((g j).jd x) < ε := by
    obtain ⟨B, hB, aB6⟩ := qO 0
    let c : ℝ := 2 * (n : ℝ) ^ 3 * B
    have hc : 0 ≤ c := by dsimp [c]; positivity
    let δ : ℝ := ε / (2 * (c + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have aqC : c * δ < ε / 2 := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : 0 < 2 * (c + 1))).mpr
      nlinarith
    have hterm := Metric.tendsto_nhds.mp
      (yP j x ((Metric.ball_subset_ball lIR) hx)) (ε / 2) (by positivity)
    filter_upwards [aB6, avF δ hδ, hterm] with i hi hiδ hit
    intro t ht
    have hnorm : ∀ s ∈ Icc (-1) 0,
        ‖((G i).metric s).c7 (Φ i j) x‖ ≤ B := by
      intro s hs
      simpa only [norm_iteratedFDeriv_zero] using hi j s hs x hx
    have aJy := (G i).wvt
      Metric.isOpen_ball (he i j) (csd hx) (by norm_num : (0 : ℝ) ≤ 1) hδ.le hB
      (fun s hs => (hiδ j s hs.2 (Φ i j x) (hmaps i j x hx)).le) hnorm ht
    have fO : dist (((G i).metric t).c7 (Φ i j) x)
        (((G i).metric 0).c7 (Φ i j) x) < ε / 2 := by
      rw [dist_eq_norm]
      apply aJy.trans_lt
      simpa only [c, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using aqC
    exact (dist_triangle _ (((G i).metric 0).c7 (Φ i j) x) _).trans_lt
      (by linarith)
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have hall := Poincare.Analysis.Calculus.wvs
    Metric.isOpen_ball (Icc (-1 : ℝ) 0)
    (fun i t => ((G i).metric t).c7 (Φ i j)) (g j).jd
    hsmooth hpoint (fun C _ aBf m => by
      obtain ⟨B, _, hB⟩ := qO m
      refine ⟨B, ?_⟩
      filter_upwards [hB] with i hi
      exact fun t ht x hx => hi j t ht x (aBf hx))
    m (isCompact_closedBall 0 (r₀ / 2)) (Metric.closedBall_subset_ball (by linarith)) hε
  filter_upwards [hall] with i hi z hz
  simpa only [dist_comm] using hi z.1 hz.1 z.2 hz.2
end PoincareMT.bY
end
end
section
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
universe u
namespace PoincareMT.bY
theorem wun
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    (hC : ai0.{u}) (F : bY n M (Iic 0))
    (hcomplete : ∀ t ≤ 0, mC (F.metric t))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : 0 < κ)
    (ark : ∀ t ≤ 0, ∀ x : M, ∀ r : ℝ, 0 < r →
      (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ (F.metric t).ball x r,
        (F.connection s).iQ y ≤ r⁻¹ ^ 2) →
      ENNReal.ofReal (κ * r ^ n) ≤ (F.metric t).e6 ((F.metric t).ball x r))
    (hn : 1 ≤ n) (t₀ : ℝ) (ht₀ : t₀ ≤ 0) (p : M)
    (hzero : ∀ C : ℝ, 0 < C → ∃ L : ℝ, ∀ x : M,
      L ≤ ((F.metric t₀).edist p x).toReal →
      (F.connection t₀).aF x * ((F.metric t₀).edist p x).toReal ^ 2 ≤ C)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQzero : Tendsto Q atTop (𝓝 0))
    (q : ℕ → ℕ → M)
    (hcenter : ∀ j k, 3 / 4 ≤
      (((F.aCg (Q k) (hQ k) t₀ ht₀).metric 0).edist p (q j k)).toReal) :
    ∃ S : ℝ, 0 < S ∧ S < 1 / 8 ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ L₀ : ℕ → ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∃ Φ : ℕ → ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞,
      let G := fun k => F.aCg (Q (σ k)) (hQ (σ k)) t₀ ht₀
      (∀ k j s, s ≤ 0 → ∀ x ∈ ((G k).metric 0).ball (q j (σ k)) (2 * S),
        ((G k).connection s).iQ x ≤ 5) ∧
      (∀ k j, (Φ k j).source = Metric.ball 0 S ∧
        (Φ k j).target = ((G k).metric 0).ball (q j (σ k)) S ∧
        Φ k j 0 = q j (σ k) ∧
        (∀ v w, ((G k).metric 0).c7
          (extChartAt (𝓡 n) (q j (σ k))).symm
          (extChartAt (𝓡 n) (q j (σ k)) (q j (σ k)))
            (L₀ k j v) (L₀ k j w) = inner ℝ v w) ∧
        HasFDerivAt (fun w => extChartAt (𝓡 n) (q j (σ k)) (Φ k j w))
          (L₀ k j).toContinuousLinearMap 0 ∧
        (∀ w ∈ Metric.ball 0 S, ((G k).metric 0).og
          (fun t => Φ k j (t • w)) {t : ℝ | t • w ∈ Metric.ball 0 S}) ∧
        ∀ w ∈ Metric.ball 0 S,
          ((G k).metric 0).edist (q j (σ k)) (Φ k j w) = ENNReal.ofReal ‖w‖) ∧
      ∃ B : ℕ → EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        (∀ j, ContDiffOn ℝ ∞ (B j) (Metric.ball 0 (S / 4))) ∧
        (∀ j m C, IsCompact C → C ⊆ Metric.ball 0 (S / 4) → TendstoUniformlyOn
          (fun k => iteratedFDeriv ℝ m (((G k).metric 0).c7 (Φ k j)))
          (iteratedFDeriv ℝ m (B j)) atTop C) ∧
        (∀ j v w, B j 0 v w = inner ℝ v w) ∧
        ∃ r : ℝ, 0 < r ∧ 2 * r < S / 4 ∧
          (∀ k j, ∀ x ∈ Metric.closedBall 0 (2 * r), ∀ v,
            (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ((G k).metric 0).c7 (Φ k j) x v v ∧
            ((G k).metric 0).c7 (Φ k j) x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
          ∀ j, ∀ x ∈ Metric.closedBall 0 (2 * r), ∀ v,
            (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ B j x v v ∧
            B j x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2 := by
  obtain ⟨S, hS, hSr, ae3⟩ := F.wu0
    hC hcomplete yZ hK hbound hκ ark hn t₀ ht₀ p hzero Q hQ hQzero
  obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
  let H := fun k => F.aCg (Q (k + N)) (hQ (k + N)) t₀ ht₀
  have adX (k j : ℕ) := hN (k + N) (by omega) (q j (k + N)) (hcenter j (k + N))
  choose L Φ hsource htarget dcE horth hderiv ow hdist using
    (fun k j => (adX k j).2)
  have cBz : ∀ k t, t ≤ 0 → mC ((H k).metric t) := by
    intro k t ht
    apply F.dDO
    exact hcomplete _ ((add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg ht (hQ (k + N)).le)).trans ht₀)
  have cuG : ∀ k t, t ≤ 0 → ∀ x,
      ((H k).connection t).aaO x := by
    intro k t ht x
    apply F.cJk
    exact yZ _ ((add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg ht (hQ (k + N)).le)).trans ht₀) x
  let f := fun j k => ((H k).metric 0).c7 (Φ k j)
  have he (k j : ℕ) : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (Φ k j) (Metric.ball 0 S) := by
    simpa only [hsource k j] using (Φ k j).contMDiffOn
  have hnorm (k j : ℕ) : ∀ v w, f j k 0 v w = inner ℝ v w :=
    ((H k).metric 0).bZM (q j (k + N))
      ((he k j).contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hS)))
      (dcE k j) (hderiv k j) (horth k j)
  obtain ⟨r, hr, hrS, cQ⟩ := RiemannianMetric.fa7
    (by positivity : 0 < S / 4) (5 : ℝ)
  have ads (k j : ℕ) (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Metric.ball 0 S) :
      ((H k).metric 0).og (fun t : ℝ => Φ k j (t • v))
          {t : ℝ | t • v ∈ Metric.ball 0 S} ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ((H k).metric 0).cV (Φ k j (t • v))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => Φ k j (s • v)) t 1) = ‖v‖ ∧
          ((H k).metric 0).edist (q j (k + N)) (Φ k j (t • v)) ≤
            ENNReal.ofReal ‖v‖ * ENNReal.ofReal t := by
    refine ⟨ow k j v hv, ?_⟩
    intro t ht
    refine ⟨((H k).metric 0).esR
      (q j (k + N)) (L k j) (dcE k j) (horth k j) (hderiv k j) (ow k j) hv ht, ?_⟩
    have htv : t • v ∈ Metric.ball 0 S := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt
        (by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hv)
    rw [hdist k j _ htv, norm_smul, Real.norm_of_nonneg ht.1,
      ENNReal.ofReal_mul ht.1, mul_comm]
  have aBS (k j : ℕ) (x : EuclideanSpace ℝ (Fin n))
      (hx : x ∈ Metric.closedBall 0 (2 * r)) (v : EuclideanSpace ℝ (Fin n)) :
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ f j k x v v ∧
        f j k x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2 := by
    have hb := ((H k).metric 0).goi ((H k).connection 0)
      (by linarith : 2 * r < S) cQ (he k j) (hnorm k j) (ads k j)
      (fun y hy => (adX k j).1 0 le_rfl y
        (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith : S ≤ 2 * S))))
    exact ((hb x hx).2 v).2
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (S / 4) ⊆ Metric.ball 0 S :=
    Metric.ball_subset_ball (by linarith)
  have hf (j k : ℕ) : ContDiffOn ℝ ∞ (f j k) (Metric.ball 0 (S / 4)) := by
    intro x hx
    exact (((H k).metric 0).aii
      ((he k j).contMDiffAt (Metric.isOpen_ball.mem_nhds (hsub hx)))).contDiffWithinAt
  have ipn : ∀ j (C : Set (EuclideanSpace ℝ (Fin n))), IsCompact C →
      C ⊆ Metric.ball 0 (S / 4) → ∀ m : ℕ,
      ∃ A : ℝ, ∀ᶠ k in atTop, ∀ x ∈ C, ‖iteratedFDeriv ℝ m (f j k) x‖ ≤ A := by
    intro j C _ bqH m
    obtain ⟨A, _, hA⟩ := ioV hC n m
      (by norm_num : (0 : ℝ) < 5) hS (by positivity : 0 < S / 4)
      (by linarith : S / 4 < S / 2)
    refine ⟨A, Eventually.of_forall ?_⟩
    intro k x hx
    exact hA M (H k) (cBz k) (cuG k) (q j (k + N))
      (adX k j).1 (L k j) (Φ k j) (hsource k j) (dcE k j)
      (horth k j) (hderiv k j) (ow k j) (hdist k j) x
      (Metric.ball_subset_closedBall (bqH hx))
  obtain ⟨τ, hτ, B, hB, qO⟩ :=
    Poincare.Analysis.Calculus.dPG
      (E := fun _ : ℕ => EuclideanSpace ℝ (Fin n))
      (F := fun _ : ℕ =>
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (Ω := fun _ => Metric.ball 0 (S / 4)) (fun _ => Metric.isOpen_ball) f hf ipn
  refine ⟨S, hS, hSr, fun k => τ k + N,
    (fun i j hij => Nat.add_lt_add_right (hτ hij) N),
    (fun k => L (τ k)), (fun k => Φ (τ k)), ?_, ?_, B, hB, qO, ?_, r, hr, hrS,
    (fun k j => aBS (τ k) j), ?_⟩
  · intro k j
    exact (adX (τ k) j).1
  · intro k j
    exact ⟨hsource (τ k) j, htarget (τ k) j, dcE (τ k) j,
      horth (τ k) j, hderiv (τ k) j, ow (τ k) j, hdist (τ k) j⟩
  · intro j v w
    have cAY : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 (S / 4) :=
      Metric.mem_ball_self (by positivity)
    have hconv : Tendsto (fun k => f j (τ k) 0) atTop (𝓝 (B j 0)) := by
      have nQ := qO j 0 {0} isCompact_singleton (singleton_subset_iff.mpr cAY)
      have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn nQ
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
        hvalue.tendsto_at (mem_singleton 0)
    have hvalue := ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto (B j 0 v)).comp
      (((ContinuousLinearMap.apply ℝ
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v).continuous.tendsto (B j 0)).comp hconv)
    exact tendsto_nhds_unique hvalue
      (tendsto_const_nhds.congr (fun k => (hnorm (τ k) j v w).symm))
  · intro j x hx v
    have hxS : x ∈ Metric.ball 0 (S / 4) := Metric.closedBall_subset_ball hrS hx
    have hconv : Tendsto (fun k => f j (τ k) x) atTop (𝓝 (B j x)) := by
      have nQ := qO j 0 {x} isCompact_singleton (singleton_subset_iff.mpr hxS)
      have hvalue := (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → EuclideanSpace ℝ (Fin n))).comp_tendstoUniformlyOn nQ
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
        hvalue.tendsto_at (mem_singleton x)
    have hvalue := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto (B j x v)).comp
      (((ContinuousLinearMap.apply ℝ
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v).continuous.tendsto (B j x)).comp hconv)
    exact ⟨ge_of_tendsto hvalue (Eventually.of_forall (fun k => (aBS (τ k) j x hx v).1)),
      le_of_tendsto' hvalue (fun k => (aBS (τ k) j x hx v).2)⟩
end PoincareMT.bY
end
end
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
attribute [local instance] aK7 aK8 aK9
theorem wo6
    {m : ℕ} (hC : ai0.{u}) (hm : 0 < m)
    (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
    (F : ∀ k, bY (m + 1) (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (A L : ℕ → ℝ)
    (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    {ν : ℝ} (hν : 0 < ν)
    (z9 : ∀ᶠ k in atTop, ENNReal.ofReal ν ≤
      ((F k).metric 0).e6 (((F k).metric 0).ball (p k) 1))
    {δ S' S r R ρ a b : ℝ} {N : ℕ} (hδ : 0 < δ) (aBe : δ < 1)
    (hS : S' < 0 ∧ 0 < S) (hr : 0 < r) (hρ : 0 < ρ)
    (hρR : 2 * ρ < R) (ha : 0 < a) (hb : 0 < b)
    {I : Set ℝ} (bF6 : Qf I) (hI : I ⊆ Iio δ) :
    ∃ T' a' b' : ℝ, T' < 0 ∧ I ⊆ Ioo T' δ ∧ 0 < a' ∧ 0 < b' ∧
      (∀ᶠ k in atTop,
        ∀ cover : axo (fun t => (F k).shrink.metric (t - δ))
            (equivShrink (C k).carrier (p k)) S' S r R ρ a b N,
          ∀ i,
            Qc ℝ ∞ (fun z : ℝ × Qa ℝ (Fin (m + 1)) =>
              ((F k).shrink.metric (z.1 - δ)).c7 (cover.chart i) z.2)
              (Ioo T' δ ×ˢ Metric.ball 0 R) ∧
            ∀ t ∈ Ioo T' δ, ∀ x ∈ Metric.closedBall 0 (2 * ρ), ∀ v,
              a' * ‖v‖ ^ 2 ≤ ((F k).shrink.metric (t - δ)).c7
                  (cover.chart i) x v v ∧
              ((F k).shrink.metric (t - δ)).c7 (cover.chart i) x v v ≤
                b' * ‖v‖ ^ 2) ∧
      ∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
        ∀ cover : axo (fun t => (F k).shrink.metric (t - δ))
            (equivShrink (C k).carrier (p k)) S' S r R ρ a b N,
          ∀ i, ∀ t ∈ I, ∀ x ∈ Metric.closedBall 0 ρ,
            ‖iteratedFDeriv ℝ d (fun z : ℝ × Qa ℝ (Fin (m + 1)) =>
              ((F k).shrink.metric (z.1 - δ)).c7 (cover.chart i) z.2)
              (t, x)‖ ≤ B := by
  obtain ⟨l, hl⟩ := bF6.bddBelow
  let q := min (-2) (l - δ - 1)
  have hq : q ≤ -2 := min_le_left _ _
  have hqI : I ⊆ Ioo (q + δ) δ := by
    intro t ht
    refine ⟨?_, hI ht⟩
    have hqt : q ≤ l - δ - 1 := min_le_right _ _
    linarith [hl ht]
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hA.eventually_ge_atTop (-q))
  have hsub (k : ℕ) : Icc q 0 ⊆ Icc (-A (k + j)) 0 :=
    Icc_subset_Icc (by linarith [hj (k + j) (Nat.le_add_left j k)]) le_rfl
  have hJj : ∀ k, Icc q 0 ⊆ interior (J (k + j)) :=
    fun k _ ht => hJ (k + j) (hsub k ht)
  have htail : Tendsto (fun k : ℕ => k + j) atTop atTop := tendsto_add_atTop_nat j
  obtain ⟨H, hHS⟩ := piz
    hC hm (fun k => C (k + j)) (fun k => J (k + j))
    (fun k => F (k + j)) (fun k => p (k + j)) (by linarith : q ≤ -1)
    hδ aBe.le (by linarith) hJj
    (fun k t ht => hcomplete (k + j) t (hsub k ht))
    (fun k t ht x => yZ (k + j) t (hsub k ht) x)
    (fun k => L (k + j)) (hL.comp htail)
    (fun k t ht x hx => hscalar (k + j) t (hsub k ht) x hx)
    hν (htail.eventually z9)
  obtain ⟨a', b', ha', hb', aBS⟩ :=
    H.gDH hS (N := N) hr hρ hρR ha hb
  have hsmooth := H.gDI (S' := S') (S := S)
    (A := r) (R := R) (ρ := ρ) (a := a) (b := b) (N := N)
  have qO (d : ℕ) := H.lHt
    (kD.local_derivative_estimates_small hC)
      hS bF6 hqI (N := N) hr hρ hρR ha hb d
  rcases H with ⟨hT, seq, hvol, hcompact, oD, hall, ark⟩
  dsimp only at hHS
  subst seq
  refine ⟨q + δ, a', b', by linarith, hqI, ha', hb', ?_, ?_⟩
  · rw [← map_add_atTop_eq_nat j]
    apply eventually_map.mpr
    filter_upwards [aBS] with k hk
    intro cover i
    exact ⟨hsmooth k cover i, hk cover i⟩
  · intro d
    obtain ⟨B, hB, hbound⟩ := qO d
    refine ⟨B, hB, ?_⟩
    rw [← map_add_atTop_eq_nat j]
    exact eventually_map.mpr hbound
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
def bd3 {n : ℕ} {M : Type*} [Qb M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) (δ : ℝ) :
    bY n M ((fun t : ℝ => t - δ) ⁻¹' J) :=
  F.translate (-δ) (by
    rintro _ ⟨t, ht, rfl⟩
    exact ht)
    ⟨fun x hx y hy z hz => F.interval.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
    (by
      obtain ⟨x, hx, y, hy, hxy⟩ := F.nontrivial
      refine ⟨x + δ, ?_, y + δ, ?_, ?_⟩
      · simpa using hx
      · simpa using hy
      · exact fun h => hxy (add_right_cancel h))
@[simp] theorem gDG {n : ℕ} {M : Type*} [TopologicalSpace M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) (δ t : ℝ) :
    (F.bd3 δ).metric t = F.metric (t - δ) := rfl
@[simp] theorem wpg {n : ℕ} {M : Type*} [TopologicalSpace M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    {J : Set ℝ} (F : bY n M J) (δ t : ℝ) :
    (F.bd3 δ).connection t = F.connection (t - δ) := rfl
theorem fTp
    (J : ℕ → Set ℝ) (A : ℕ → ℝ) (hA : Tendsto A atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k)) (δ a b : ℝ) (hb : b < δ) :
    ∀ᶠ k in atTop, Icc a b ⊆ (fun t : ℝ => t - δ) ⁻¹' J k := by
  filter_upwards [hA.eventually_ge_atTop (δ - a)] with k hk t ht
  change t - δ ∈ J k
  exact interior_subset (hJ k ⟨by linarith [ht.1], by linarith [ht.2]⟩)
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem wpf
    {m : ℕ} (hC : ai0.{u}) (hm : 0 < m)
    (C : ℕ → d5.{u} (m + 1)) (J : ℕ → Set ℝ)
    (F : ∀ k, bY (m + 1) (C k).carrier (J k))
    (p : ∀ k, (C k).carrier) (A L : ℕ → ℝ)
    (hA : Tendsto A atTop atTop) (hL : Tendsto L atTop atTop)
    (hJ : ∀ k, Icc (-A k) 0 ⊆ interior (J k))
    (hcomplete : ∀ k, ∀ t ∈ Icc (-A k) 0, mC ((F k).metric t))
    (yZ : ∀ k, ∀ t ∈ Icc (-A k) 0, ∀ x : (C k).carrier,
      ((F k).connection t).aaO x)
    (hscalar : ∀ k, ∀ t ∈ Icc (-A k) 0,
      ∀ x ∈ ((F k).metric 0).ball (p k) (L k),
        ((F k).connection t).aF x ≤ 4)
    (aC5 : ∀ k, ((F k).connection 0).aF (p k) = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ k in atTop,
      (1 : ℝ) / 2 ≤ (((F k).bd3 δ).connection 0).aF (p k) := by
  obtain ⟨ε, hε, a1J, adr⟩ := pis hC hm
  refine ⟨ε / 2, by positivity, by linarith, ?_⟩
  filter_upwards [hA.eventually_ge_atTop 2,
    hL.eventually_ge_atTop (64 * (((m + 1 : ℕ) : ℝ) + 8))] with k hkA hkL
  have hsub : Icc (-2 : ℝ) 0 ⊆ Icc (-A k) 0 :=
    Icc_subset_Icc (by linarith) le_rfl
  change (1 : ℝ) / 2 ≤ ((F k).connection (0 + -(ε / 2))).aF (p k)
  rw [zero_add]
  exact adr (C k).carrier (J k) (F k) (fun _ ht => hJ k (hsub ht))
    (fun t ht => hcomplete k t (hsub ht)) (fun t ht => yZ k t (hsub ht)) (p k)
    (fun t ht x hx => hscalar k t (hsub ht) x
      (hx.trans_le (ENNReal.ofReal_le_ofReal hkL))) (aC5 k)
    (-(ε / 2)) ⟨by linarith, by linarith⟩
end PoincareMT.bY
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.RiemannianMetric
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
theorem wpk
    {n : ℕ} (hn : 1 ≤ n) (C : ℕ → d5.{u} n)
    (g : ∀ k, RiemannianMetric n (C k).carrier)
    (D : ∀ k, aO (g k))
    (hcomplete : ∀ᶠ k in atTop, mC (g k))
    (m5 : ∀ᶠ k in atTop, ∀ x : (C k).carrier, ∀ v : Qd (𝓡 n) x,
      0 ≤ (D k).e4 x v v)
    (p : ∀ k, (C k).carrier) {ν : ℝ} (hν : 0 ≤ ν)
    (cs0 : ∀ R : ℝ, 0 < R → ∃ᶠ k in atTop,
      ENNReal.ofReal (ν * R ^ n) ≤ (g k).e6 ((g k).ball (p k) R)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop,
      ENNReal.ofReal (ν * r ^ n) ≤
        (g (σ k)).e6 ((g (σ k)).ball (p (σ k)) r) := by
  obtain ⟨σ, hσ, z9⟩ := extraction_forall_of_frequently
    (fun j : ℕ => ((cs0 ((j : ℝ) + 1) (by positivity)).and_eventually
      hcomplete).and_eventually m5)
  refine ⟨σ, hσ, ?_⟩
  intro r hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop r] with k hk
  have hR : 0 < (k : ℝ) + 1 := by positivity
  have aPA : ν ≤
      ((g (σ k)).e6 ((g (σ k)).ball (p (σ k)) ((k : ℝ) + 1))).toReal /
        ((k : ℝ) + 1) ^ n := by
    apply (le_div_iff₀ (pow_pos hR n)).mpr
    have h := ENNReal.toReal_mono
      ((g (σ k)).b44 (z9 k).1.2 _ _)
      (z9 k).1.1
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hν (pow_nonneg hR.le n))] using h
  have hratio := (g (σ k)).fHe (D (σ k)) hn
    (z9 k).1.2 (z9 k).2 (p (σ k)) hr hR (by linarith : r ≤ (k : ℝ) + 1)
  have cQ := (le_div_iff₀ (pow_pos hr n)).mp (aPA.trans hratio)
  exact (ENNReal.ofReal_le_ofReal cQ).trans_eq
    (ENNReal.ofReal_toReal
      ((g (σ k)).b44 (z9 k).1.2 _ _))
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ}
noncomputable def fTz (F : bY n M J)
    (Q : ℝ) (hQ : 0 < Q) (τ : ℝ) :
    bY n M ((fun s : ℝ => τ + s / Q) ⁻¹' J) := by
  have hK : ((fun s : ℝ => τ + s / Q) ⁻¹' J).OrdConnected :=
    F.interval.preimage_mono
      (fun _ _ h => _root_.add_le_add le_rfl (div_le_div_of_nonneg_right h hQ.le))
  have hi (t : ℝ) : τ + Q * (t - τ) / Q = t := by field_simp; ring
  have hne : ((fun s : ℝ => τ + s / Q) ⁻¹' J).Nontrivial := by
    obtain ⟨s, hs, t, ht, hst⟩ := F.nontrivial
    refine ⟨Q * (s - τ), ?_, Q * (t - τ), ?_, ?_⟩
    · simpa only [mem_preimage, hi] using hs
    · simpa only [mem_preimage, hi] using ht
    · intro h
      apply hst
      nlinarith [hQ]
  exact F.cmV Q hQ τ (fun _ hs => hs) hK hne
theorem woQ (_F : bY n M J)
    {Q τ a : ℝ} (hQ : 0 < Q)
    (hJ : Icc (τ + a / Q) τ ⊆ interior J) :
    Icc a 0 ⊆ interior ((fun s : ℝ => τ + s / Q) ⁻¹' J) := by
  intro s hs
  apply preimage_interior_subset_interior_preimage
    (show Continuous (fun s : ℝ => τ + s / Q) by fun_prop)
  apply hJ
  constructor
  · exact _root_.add_le_add le_rfl (div_le_div_of_nonneg_right hs.1 hQ.le)
  · simpa using _root_.add_le_add (le_refl τ) (div_le_div_of_nonneg_right hs.2 hQ.le)
@[simp] theorem woR (F : bY n M J)
    (Q : ℝ) (hQ : 0 < Q) (τ : ℝ) (p : M)
    (hbase : (F.connection τ).aF p = Q) :
    ((F.fTz Q hQ τ).connection 0).aF p = 1 := by
  change (asA _ _ Q hQ).aF p = 1
  rw [bnW, zero_div, add_zero, hbase, inv_mul_cancel₀ hQ.ne']
theorem woS (F : bY n M J)
    (Q : ℝ) (hQ : 0 < Q) (τ a L : ℝ) (p : M)
    (hscalar : ∀ t ∈ Icc (τ + a / Q) τ,
      ∀ x ∈ (F.metric τ).ball p (L / Real.sqrt Q),
        (F.connection t).aF x ≤ 4 * Q) :
    ∀ s ∈ Icc a 0, ∀ x ∈ ((F.fTz Q hQ τ).metric 0).ball p L,
      ((F.fTz Q hQ τ).connection s).aF x ≤ 4 := by
  intro s hs x hx
  change x ∈ (ac3 (F.metric (τ + 0 / Q)) Q hQ).ball p L at hx
  rw [cJj, zero_div, add_zero] at hx
  have ht : τ + s / Q ∈ Icc (τ + a / Q) τ := by
    constructor
    · exact _root_.add_le_add le_rfl (div_le_div_of_nonneg_right hs.1 hQ.le)
    · simpa using _root_.add_le_add (le_refl τ) (div_le_div_of_nonneg_right hs.2 hQ.le)
  change (asA _ _ Q hQ).aF x ≤ 4
  rw [bnW]
  calc
    Q⁻¹ * (F.connection (τ + s / Q)).aF x ≤ Q⁻¹ * (4 * Q) :=
      mul_le_mul_of_nonneg_left (hscalar _ ht x hx) (inv_nonneg.mpr hQ.le)
    _ = 4 := by field_simp
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qy M] [BorelSpace M] [T3Space M] [SecondCountableTopology M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem wne
    (jo : kD.{u}) (F : bY n M J) (hn : 1 ≤ n)
    (p : M) (a : ℝ) (hcomplete : mC (F.metric a))
    (yZ : ∀ x ∈ connectedComponent p,
      (F.connection a).aaO x)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ connectedComponent p,
      (F.connection a).bEA K x) :
    ∃ v : ℝ, 0 < v ∧ ∀ x ∈ connectedComponent p,
      ENNReal.ofReal v ≤ (F.metric a).e6 ((F.metric a).ball x 1) := by
  obtain ⟨K, hK, hb⟩ := hbound
  let G := F.baq p
  have kq (x : Poincare.atD (Qa ℝ (Fin n)) p) :
      (G.connection a).iQ x ≤ (n : ℝ) ^ 2 * K := by
    rw [F.ffA]
    exact (F.connection a).jfs x K hK
      (hb x x.property) (jo.acO n M (F.metric a) (F.connection a))
  obtain ⟨v, hv, z9⟩ := (G.metric a).tuJ
    (G.connection a) hn (F.ffz p a hcomplete)
    (mul_nonneg (sq_nonneg (n : ℝ)) hK) (by
      intro x u w
      refine ⟨(G.connection a).kHZ
        x ((F.er4 p a x).mpr
          (yZ x x.property)) u w, ?_⟩
      exact (le_abs_self _).trans
        (((G.connection a).dMz x u w).trans
          (kq x)))
  refine ⟨v, hv, ?_⟩
  intro x hx
  have h := z9 ⟨x, hx⟩
  rwa [F.ibi] at h
theorem wnf
    (jo : kD.{u}) (F : bY n M J) (hn : 1 ≤ n)
    (p : M) {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x ∈ connectedComponent p,
      (F.connection t).aaO x)
    (hbound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ connectedComponent p,
      (F.connection a).bEA K x) :
    ∃ d ∈ Ioc a b, ∃ v : ℝ, 0 < v ∧ ∀ t ∈ Icc a d,
      ∀ x ∈ connectedComponent p,
        ENNReal.ofReal v ≤ (F.metric t).e6 ((F.metric t).ball x 1) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  obtain ⟨v, hv, z9⟩ := F.wne
    jo hn p a (hcomplete a ha) (yZ a ha) hbound
  obtain ⟨P, hP, bdl⟩ := wng.{u} n
  let δ := min (b - a) (v / (2 * P))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hab) (div_pos hv (by positivity))
  have hδb : δ ≤ b - a := min_le_left _ _
  have hδv : P * δ ≤ v / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * P)).mp (min_le_right (b - a) (v / (2 * P)))
    change δ * (2 * P) ≤ v at h
    nlinarith
  refine ⟨a + δ, ⟨by linarith, by linarith⟩, v / 2, half_pos hv, ?_⟩
  intro t ht x hx
  have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.trans (by linarith)⟩
  let G := F.baq p
  let x' : Poincare.atD (Qa ℝ (Fin n)) p := ⟨x, hx⟩
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht'.2
  have hl := bdl _ J G a t ht.1 (hsub.trans hJ)
    (fun s _ => jo.acO n _ (G.metric s) (G.connection s))
    (fun s hs => F.ffz p s (hcomplete s (hsub hs)))
    (fun s hs y => (F.er4 p s y).mpr
      (yZ s (hsub hs) y y.property)) x'
  simp only [G, F.ibi] at hl
  have hfinite : (F.metric a).e6 ((F.metric a).ball x 1) ≠ ⊤ := by
    have wnh : (F.metric a).ball x 1 ⊆ {y | (F.metric a).edist x y ≤ ENNReal.ofReal 1} :=
      fun y hy => (show (F.metric a).edist x y < ENNReal.ofReal 1 from hy).le
    exact (lt_of_le_of_lt (measure_mono wnh)
      ((F.metric a).cy3
        ((F.metric a).aEl (hcomplete a ha) x 1))).ne
  have ae6R : v ≤ ((F.metric a).e6 ((F.metric a).ball x 1)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfinite).mp (z9 x hx)
  have htime : P * (t - a) ≤ v / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - a ≤ δ) hP.le).trans hδv
  apply ENNReal.ofReal_le_of_le_toReal
  change v / 2 ≤ ((F.metric t).e6 ((F.metric t).ball x 1)).toReal
  change ((F.metric a).e6 ((F.metric a).ball x 1)).toReal - P * (t - a) ≤
    ((F.metric t).e6 ((F.metric t).ball x 1)).toReal at hl
  linarith
end PoincareMT.bY
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.awI
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t2Space d5.t3Space d5.abd
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qy M] [BorelSpace M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qt M]
  {K : oz 3 M} {S : afq K}
theorem qi1
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B)
    (t : ℝ) (ht : t < 0) :
    Nonempty (bDC (L.convergence.limit.flow.metric (-1))
      (L.convergence.limit.flow.metric t) |t|) := by
  obtain ⟨E, hi, hs, cNW, _, hinv⟩ := L.zg8 hC hbound
  have hneg : (-1 : ℝ) < 0 := by norm_num
  have sO (s : ℝ) (hs0 : s < 0) (r : ℝ) (hr : r < 0) :
      Qr (𝓡 3) (𝓡 3) ∞ (E s r) := by
    apply contMDiffOn_univ.mp
    exact (hs s hs0).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun x _ => ⟨hr, mem_univ x⟩)
  let Ψ : Diffeomorph (𝓡 3) (𝓡 3)
      L.convergence.limit.carrier.carrier L.convergence.limit.carrier.carrier ∞ :=
    { toFun := E (-1) t
      invFun := E t (-1)
      left_inv := (hinv (-1) hneg t ht).1
      right_inv := (hinv (-1) hneg t ht).2
      contMDiff_toFun := sO (-1) hneg t ht
      contMDiff_invFun := sO t ht (-1) hneg }
  refine ⟨{ map := Ψ.symm, inner_eq := ?_ }⟩
  intro x v w
  have yQ (v : Qd (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) Ψ (Ψ.symm x)
        (mfderiv (𝓡 3) (𝓡 3) Ψ.symm x v) = v := by
    have h := mfderiv_comp x (Ψ.contMDiff.mdifferentiable (by simp) _)
      (Ψ.symm.contMDiff.mdifferentiable (by simp) x)
    have hcomp : Ψ ∘ Ψ.symm = id := funext Ψ.apply_symm_apply
    rw [hcomp, mfderiv_id] at h
    exact congrArg (fun A => A v) h.symm
  have h := L.zg9 (hs (-1) hneg)
    (fun r hr y => cNW (-1) hneg y r hr) (hi (-1) hneg) ht (Ψ.symm x)
    (mfderiv (𝓡 3) (𝓡 3) Ψ.symm x v) (mfderiv (𝓡 3) (𝓡 3) Ψ.symm x w)
  change (L.convergence.limit.flow.metric t).inner (Ψ (Ψ.symm x))
      (mfderiv (𝓡 3) (𝓡 3) Ψ (Ψ.symm x) (mfderiv (𝓡 3) (𝓡 3) Ψ.symm x v))
      (mfderiv (𝓡 3) (𝓡 3) Ψ (Ψ.symm x) (mfderiv (𝓡 3) (𝓡 3) Ψ.symm x w)) =
    (-t) * (L.convergence.limit.flow.metric (-1)).inner (Ψ.symm x)
      (mfderiv (𝓡 3) (𝓡 3) Ψ.symm x v) (mfderiv (𝓡 3) (𝓡 3) Ψ.symm x w) at h
  rw [yQ v, yQ w, Ψ.apply_symm_apply] at h
  simpa only [abs_of_neg ht] using h
def qiR
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B) :
    letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
      connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
    apL (L.qiU hC (hbound (-1) (by norm_num))) := by
  letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
    connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
  exact
    { flow := L.convergence.limit.flow
      drH := rfl
      ccu := L.qi1 hC hbound }
@[simp] theorem aftz
    (hC : kD.{u}) (L : awI S)
    (hbound : ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : L.convergence.limit.carrier.carrier,
        |(L.convergence.limit.flow.connection t).iQ x| ≤ B) :
    letI : ConnectedSpace L.convergence.limit.carrier.carrier :=
      connectedSpace_iff_univ.mpr L.convergence.limit.carrier.connected
    (L.qiR hC hbound).flow = L.convergence.limit.flow := rfl
end PoincareMT.awI
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
private noncomputable def pJ9
    {g : RiemannianMetric n V} (D : aO g) (x : V) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ (fun u v => D.aeZ u v x)
    (fun u v w => congrFun (D.g7K u v w) x)
    (fun c u v => congrFun (D.g7L c u v) x)
    (fun u v w => congrFun (D.g7J u v w) x)
    (fun c u v => congrFun (D.glB c u v) x)
theorem jTa
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0) (D1 : aO g1)
    (e : V ≃L[ℝ] V) (x u v w : V) (k : Fin n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let B := fun a c => D1.aeZ a c x - D0.aeZ a c x
    inner ℝ (b k) (e.symm (B u (B v w))) =
      ∑ l, inner ℝ (b k) (e.symm (B u (e (b l)))) * inner ℝ (b l) (e.symm (B v w)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let B := pJ9 D1 x - pJ9 D0 x
  have hrec : (∑ l, inner ℝ (b l) (e.symm (B v w)) • e (b l)) = B v w := by
    calc
      _ = e (∑ l, inner ℝ (b l) (e.symm (B v w)) • b l) := by
        simp only [map_sum, map_smul]
      _ = e (e.symm (B v w)) := congrArg e (b.sum_repr' (e.symm (B v w)))
      _ = B v w := e.apply_symm_apply _
  change inner ℝ (b k) (e.symm (B u (B v w))) = _
  conv_lhs => rw [← hrec]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro l _
  change inner ℝ (b l) (e.symm (B v w)) * inner ℝ (b k) (e.symm (B u (e (b l)))) =
    inner ℝ (b k) (e.symm (B u (e (b l)))) * inner ℝ (b l) (e.symm (B v w))
  ring
theorem pIk
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0) (D1 : aO g1)
    (e : V ≃L[ℝ] V) (x : V)
    (hzero : ∀ u v : V, D0.aeZ u v x = 0) (i j : Fin n) :
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let Delta := fun u v y => D1.aeZ u v y - D0.aeZ u v y
    let B := fun k i j => inner ℝ (b k) (e.symm (Delta (e (b i)) (e (b j)) x))
    let dB := fun l k i j =>
      inner ℝ (b k) (e.symm (fderiv ℝ (Delta (e (b i)) (e (b j))) x (e (b l))))
    D1.e4 x (e (b i)) (e (b j)) - D0.e4 x (e (b i)) (e (b j)) =
      ∑ k, ((dB k k i j - dB i k k j) +
        ∑ l, (B k k l * B l i j - B k i l * B l k j)) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let E := b.toBasis.map e.toLinearEquiv
  have jU (z : V) (k : Fin n) : E.repr z k = inner ℝ (b k) (e.symm z) := by
    change (b.toBasis.repr (e.symm z)) k = _
    exact b.repr_apply_apply (e.symm z) k
  have hE (k : Fin n) : E k = e (b k) := rfl
  dsimp only
  rw [xCg D0 D1 x hzero E]
  apply Finset.sum_congr rfl
  intro k _
  rw [jU, hE]
  have aj7 (v1 v2 v3 v4 : V) :
      inner ℝ (b k) (e.symm (v1 - v2 + v3 - v4)) =
        inner ℝ (b k) (e.symm v1) - inner ℝ (b k) (e.symm v2) +
          inner ℝ (b k) (e.symm v3) - inner ℝ (b k) (e.symm v4) := by
    simp only [map_sub, map_add, inner_sub_right, inner_add_right]
  rw [aj7]
  rw [jTa D0 D1 e x,
    jTa D0 D1 e x]
  rw [Finset.sum_sub_distrib]
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
private theorem ivC {F : kW.{u}} {s t : ℝ}
    {x : (F.slice s).carrier} {y : (F.slice t).carrier} (hst : s = t) (hxy : HEq x y) :
    (F.connection s).aF x = (F.connection t).aF y := by
  cases hst
  cases hxy
  rfl
theorem xB0
    (S : afB.{u})
    (B : aG5.{u} S.setup.C) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Q0 tau K : ℝ, 0 < Q0 ∧ 0 < tau ∧ tau ≤ 1 ∧ 0 < K ∧
      ∀ (p : afC S.constants)
        (_P : aqZ.{u})
        (F : kW.{u}) (O : adG F),
      F.n5 = S.setup.n5 → F.aj5 = S.constants →
      F.parameters.epsilon = S.setup.epsilon → F.parameters.C = S.setup.C →
      ∀ (W : al9 F) (H : apc W)
        {base Q r a : ℝ} (ht : base ∈ H.generalized.interval),
      base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → r⁻¹ ^ 2 ≤ Q →
      ai7 F →
      apl F (abg O ∩ Iio base) r →
      (∀ t ∈ abg O ∩ Ico (wO (p.i - 1)) O.H,
        F.parameters.delta t ≤ B.delta S.setup.n5 S.constants) →
      a ∈ Ico (-tau) 0 → ∀ x : (H.generalized.slice base).carrier,
      H.generalized.scalar ⟨base, x⟩ = Q →
      ∀ e : rJ F (F.slice base) base Q (Icc a 0)
        ((F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q)),
      (∀ hs y,
        y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q) →
          HEq (e.forward 0 hs y) y) →
      ∀ s (hs : s ∈ Icc a 0),
        ∀ y ∈ (F.metric base).ball (H.history.forward base ht x) (A / Real.sqrt Q),
          (F.connection (base + s / Q)).aF (e.forward s hs y) ≤ K * Q := by
  have xB1 : S.setup.epsilon ≤ S.aiz.bwf := by
    linarith [S.aiz.fmR, S.setup.epsilon_pos]
  obtain ⟨D0, D, hD0, hD, yP⟩ :=
    xz7 S S.setup.epsilon_pos xB1 S.setup.C_pos hA
  let L := max 1 D
  let A0 := aTJ S B
  let tau := (64 * A0 * L)⁻¹
  let Q0 := max D0 (max 128 B.bo6)
  have hL : 1 ≤ L := le_max_left _ _
  have alq : 0 < L := zero_lt_one.trans_le hL
  have hA0 : 1 ≤ A0 := le_max_left _ _
  have afeF : 0 < A0 := dqy S B
  have aB6 : 0 < 64 * A0 * L := by positivity
  have kB : 0 < tau := inv_pos.mpr aB6
  have cnl : tau ≤ 1 := by
    apply (inv_le_one₀ aB6).mpr
    nlinarith only [hA0, hL, mul_le_mul hA0 hL zero_le_one (by linarith only [hA0])]
  have hQ0 : 0 < Q0 := hD0.trans_le (le_max_left _ _)
  refine ⟨Q0, tau, 4 * L, hQ0, kB, cnl, by positivity, ?_⟩
  intro p P F O awR aPY he hC W H base Q r a ht hBase aAE aCi
    awX auz aGp ha x jg e agZ s hs y hy
  have hQ : 0 < Q := hQ0.trans_le aAE
  have xB2 : D0 ≤ Q := (le_max_left _ _).trans aAE
  have cJ1 : 128 ≤ Q := (le_max_left 128 B.bo6).trans
    ((le_max_right D0 _).trans aAE)
  have hBQ : B.bo6 ≤ Q := (le_max_right 128 B.bo6).trans
    ((le_max_right D0 _).trans aAE)
  have dbp : 0 < base :=
    (show 0 < wO p.i by unfold wO; positivity).trans_le hBase.1
  have aya : apl F (Ico 0 base) r := by
    intro t ht' htime z hz
    exact auz t ⟨⟨ht'.1, ht'.2.trans hBase.2⟩, ht'.2⟩ htime z hz
  have xB3 := yP F W H ht dbp hQ ha.2 he hC awX aya
    aCi x jg xB2 e agZ y hy
  have yA : (F.connection (base + 0 / Q)).aF
      (e.forward 0 ⟨ha.2.le, le_rfl⟩ y) = (F.connection base).aF y := by
    exact ivC (by simp) (agZ _ y hy)
  have tO : 64 * A0 * L * (-a) ≤ 1 := by
    calc
      _ ≤ (64 * A0 * L) * tau :=
        mul_le_mul_of_nonneg_left (by linarith only [ha.1]) aB6.le
      _ = 1 := mul_inv_cancel₀ aB6.ne'
  have gH0 : -(1 : ℝ) ≤ a := by linarith only [ha.1, cnl]
  have w8 := lW3 S B p O awR aPY hC
    hBase (by norm_num : (0 : ℝ) ≤ 1) (by norm_num; exact cJ1) hBQ aCi
    awX auz aGp P e ha.2.le gH0 hy hL
    (yA.trans_le (xB3.trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 D) hQ.le))) tO s hs
  exact w8
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
theorem xzT
    {g0 : k5} {G : anL g0}
    {atlas : a4w} {v gamma epsilon : ℝ} {z : cZ}
    (N : a6W atlas G v gamma z (Ioc (-(1 + gamma)) 0))
    (hge : gamma ≤ epsilon) (hepsilon : epsilon < 1 / 2) :
    ∃ E : d9 (G.metric v), E.epsilon = epsilon ∧
      E.connection = G.connection v ∧ E.center = z ∧
      E.cO = N.patch.coordinate ∧
      E.dD = N.patch.inverse := by
  have oQ : 0 < epsilon := N.epsilon_pos.trans_le hge
  have hzero : (0 : ℝ) ∈ Ioc (-(1 + gamma)) 0 := by
    constructor <;> linarith only [N.epsilon_pos]
  let K := (N.gHS hzero).tod9
  have hinv : epsilon⁻¹ ≤ K.epsilon⁻¹ := inv_anti₀ N.epsilon_pos hge
  have hdomain : ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      (1 : ℝ) * s + 0 ∈ Ioo (-K.epsilon⁻¹) K.epsilon⁻¹ := by
    intro s hs
    simpa only [one_mul, add_zero] using
      (show s ∈ Ioo (-K.epsilon⁻¹) K.epsilon⁻¹ from
        ⟨(neg_le_neg hinv).trans_lt hs.1, hs.2.trans_le hinv⟩)
  obtain ⟨q, hq⟩ := N.patch.brd
  have hcenter : K.cO (q, 0) = z := hq
  have hscalar : 0 < K.connection.aF (K.cO (q, 0)) := by
    rw [hcenter]
    exact N.ahx
  have hmap : K.cO ∘ ayO 1 0 = K.cO := by
    funext p
    simp only [Function.comp_apply, ayO, one_mul, add_zero]
  have lZ : acF epsilon 0 (fun p a b =>
      K.connection.aF (K.cO (q, 0)) *
        oP (G.metric v)
          (K.cO ∘ ayO 1 0) p a b) := by
    rw [hmap, hcenter]
    exact (N.gHS hzero).close.dT6
      N.epsilon_pos hge zero_lt_one
  let E := fXM K oQ hepsilon zero_lt_one hdomain q hscalar lZ
  refine ⟨E, rfl, rfl, hcenter, ?_, ?_⟩
  · exact hmap
  · change btW 1 0 ∘ N.patch.inverse = N.patch.inverse
    funext p
    simp only [Function.comp_apply, btW, sub_zero, div_one]
theorem xzU
    {g0 : k5} {G : anL g0}
    {atlas : a4w} {v gamma : ℝ} {z : cZ}
    (N : a6W atlas G v gamma z (Ioc (-(1 + gamma)) 0))
    (E : d9 (G.metric v)) (hge : gamma ≤ E.epsilon)
    (hmap : E.cO = N.patch.coordinate) :
    aiP E.epsilon (Icc (-1 : ℝ) 0)
      (fun u p a b => (G.connection v).aF z *
        oP (G.metric (v + u / (G.connection v).aF z))
          E.cO p a b) := by
  have hI : Icc (-1 : ℝ) 0 ⊆ Ioc (-(1 + gamma)) 0 := by
    intro u hu
    exact ⟨by linarith only [hu.1, N.epsilon_pos], hu.2⟩
  rw [hmap]
  apply aiP.dT6 N.epsilon_pos hge
    (fun _ hu => hu.2.trans_lt zero_lt_one)
  obtain ⟨hsmooth, B, hB, hbound⟩ := N.close
  exact ⟨fun u hu => hsmooth u (hI hu), B, hB,
    fun u hu => hbound u (hI hu)⟩
theorem xzV
    {g0 : k5} (standard : agj g0)
    {v gamma : ℝ} {z : cZ}
    (N : a6W standard.atlas standard.flow v gamma z
      (Ioc (-(1 + gamma)) 0)) (hv : v < 1)
    (E : d9 (standard.flow.metric v)) (hge : gamma ≤ E.epsilon)
    (hmap : E.cO = N.patch.coordinate) :
    ∃ lambda : ℝ, lambda ∈ Ioo (0 : ℝ) 1 ∧
      aiP E.epsilon (Icc (-1 : ℝ) 0)
        (fun u p a b => (standard.flow.connection v).aF z *
          awJ lambda 0
            (oP
              (standard.flow.metric (v + u / (standard.flow.connection v).aF z))
              E.cO) p a b) ∧
      ∀ nu : ℝ, 0 < nu → ∃ delta : ℝ, 0 < delta ∧
        ∀ s rho c : ℝ, |s - v| < delta →
          |rho - (standard.flow.connection v).aF z| < delta →
          |c| < delta →
          0 < rho ∧ |c| < (1 - lambda) * E.epsilon⁻¹ ∧
          ∀ u ∈ Icc (-1 : ℝ) 0, s + u / rho ∈ Ioo (0 : ℝ) 1 ∧
            ∀ q : aZ, ∀ r ∈ Icc (-E.epsilon⁻¹) E.epsilon⁻¹,
              ∀ j ≤ Nat.floor E.epsilon⁻¹, ∀ i l : Fin 3,
                ‖iteratedFDeriv ℝ j (fun y =>
                    rho * vh
                      (awJ lambda c
                        (oP (standard.flow.metric (s + u / rho))
                          E.cO)) (chartAt E₂ q) y i l -
                    (standard.flow.connection v).aF z *
                      vh
                        (awJ lambda 0
                          (oP
                            (standard.flow.metric (v + u /
                              (standard.flow.connection v).aF z))
                            E.cO)) (chartAt E₂ q) y i l) (0, r)‖ < nu := by
  let G := standard.flow
  let q := (G.connection v).aF z
  have hq : 0 < q := N.ahx
  have o8 : 0 < v - q⁻¹ := lYu N
  let a := (v - q⁻¹) / 2
  let b := (v + 1) / 2
  have ha : 0 < a := half_pos o8
  have acR : a < v - q⁻¹ := half_lt_self o8
  have htop : v < b := by dsimp only [b]; linarith only [hv]
  have hb : b < 1 := by dsimp only [b]; linarith only [hv]
  have hav : a < v := acR.trans (sub_lt_self _ (inv_pos.mpr hq))
  have hab : a < b := hav.trans htop
  have hI : Icc a b ⊆ Ico 0 G.base.lifetime := by
    intro t ht
    refine ⟨ha.le.trans ht.1, ?_⟩
    rw [standard.aNY]
    exact ht.2.trans_lt hb
  let F : bY 3 cZ (Icc a b) := {
    metric := G.metric
    connection := G.connection
    interval := ordConnected_Icc
    nontrivial := ⟨a, ⟨le_rfl, hab.le⟩, b, ⟨hab.le, le_rfl⟩, hab.ne⟩
    smooth := G.base.flow.smooth.mono (prod_mono hI Subset.rfl)
    equation := fun t ht y w w' => (G.base.flow.equation t (hI ht) y w w').mono hI }
  let B0 : ℝ → e8 → V →L[ℝ] V →L[ℝ] ℝ := fun u p =>
    let T : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := (G.metric (v + u / q)).inner (E.cO p)
    let J : V →L[ℝ] E₃ := mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.cO p
    q • T.bilinearComp J J
  have hB0 : aiP E.epsilon (Icc (-1 : ℝ) 0)
      (fun u p a b => B0 u p a b) := xzU N E hge hmap
  obtain ⟨lambda, aaY, lXW⟩ := lXX
    E.epsilon_pos (fun _ hu => hu.2) B0 hB0
  have hzero : |(0 : ℝ)| < (1 - lambda) * E.epsilon⁻¹ := by
    rw [abs_zero]
    exact mul_pos (sub_pos.mpr aaY.2) (inv_pos.mpr E.epsilon_pos)
  refine ⟨lambda, aaY, lXW 0 hzero, ?_⟩
  intro nu hnu
  have iJ := pH4 hab F E aaY
    (p0 := (v, q, (0 : ℝ))) (T := fun p : ℝ × ℝ × ℝ => p.1)
    (Q := fun p => p.2.1) (c := fun p => p.2.2)
    continuousAt_fst (continuousAt_fst.comp continuousAt_snd)
    (continuousAt_snd.comp continuousAt_snd) rfl hq acR htop
    (Nat.floor E.epsilon⁻¹) le_rfl hnu
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp iJ
  refine ⟨delta, hdelta, ?_⟩
  intro s rho c hs jD hc
  have hmem : (s, rho, c) ∈ Metric.ball (v, q, (0 : ℝ)) delta := by
    simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      using ⟨hs, jD, hc⟩
  obtain ⟨mo, hshift, avE⟩ := hball hmem
  refine ⟨mo, hshift, ?_⟩
  intro u hu
  obtain ⟨htime, qO⟩ := avE u hu
  exact ⟨⟨ha.trans_le htime.1, htime.2.trans_lt hb⟩, qO⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
local notation "E" => cZ
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
  [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
  {S : anL F.n5} {eta : ℝ}
  {J : Set ℝ} {U : Set (F.slice t).carrier}
  (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
  (initial : asT F t hT i A)
  (comparison : atT F S A eta e initial.chart)
  (hh : 0 < F.parameters.h t) {g : RiemannianMetric 3 E} (N : d9 g)
  (sigma : ℝ → ℝ) (lB : MapsTo sigma (Icc (-1 : ℝ) 0) J)
  (rho lambda c : ℝ)
noncomputable def cJ2 : ℝ → abl :=
  fun u => if hu : u ∈ Icc (-1 : ℝ) 0 then
    let hs := lB hu
    let phi := aXu e initial comparison (sigma u) hs
    let Q := (F.parameters.h t)⁻¹ ^ 2
    let g' := aEY (F.metric (t + sigma u / Q)) Q
      (sq_pos_of_pos (inv_pos.mpr hh))
    fun z v w => rho * awJ lambda c
      (oP g' (phi ∘ N.cO)) z v w
  else fun _ _ _ => 0
theorem xEp
    (hsource : N.carrier ⊆ F.n5.metric.ball 0 A)
    (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹) :
    ∀ u ∈ Icc (-1 : ℝ) 0, akJ N.epsilon
      (cJ2 e initial comparison hh N sigma lB rho lambda c u) := by
  intro u hu
  let phi := aXu e initial comparison (sigma u) (lB hu)
  let Q := (F.parameters.h t)⁻¹ ^ 2
  let g' := aEY (F.metric (t + sigma u / Q)) Q
    (sq_pos_of_pos (inv_pos.mpr hh))
  have aUu : N.carrier ⊆ phi.source := by
    rw [ddz]
    exact hsource
  have jU : Qi Ic (𝓡 3) ∞ (phi ∘ N.cO)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    phi.contMDiffOn_toFun.comp N.acz
      (fun _ hz => aUu (N.a4z hz.2))
  let B : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
    let T : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := g'.inner ((phi ∘ N.cO) z)
    let D : V →L[ℝ] E₃ := mfderiv Ic (𝓡 3) (phi ∘ N.cO) z
    T.bilinearComp D D
  have hB : akJ N.epsilon (fun z v w => B z v w) :=
    nD.b2g g' jU
  simp only [cJ2, dif_pos hu]
  change akJ N.epsilon
    (fun z v w => rho * awJ lambda c (fun z v w => B z v w) z v w)
  exact (jTO
    N.epsilon_pos aaY hc B hB).const_mul
theorem xEq
    (hsource : N.carrier ⊆ F.n5.metric.ball 0 A)
    (aaY : lambda ∈ Ioo (0 : ℝ) 1)
    (hc : |c| < (1 - lambda) * N.epsilon⁻¹)
    (m : ℕ) (K : ℝ)
    (yJ : ∀ (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0),
      let phi := aXu e initial comparison (sigma u) (lB hu)
      let Q := (F.parameters.h t)⁻¹ ^ 2
      let g' := aEY (F.metric (t + sigma u / Q)) Q
        (sq_pos_of_pos (inv_pos.mpr hh))
      ∀ q : aZ, ∀ z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹,
        ∀ j ≤ m, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            rho * vh
              (oP g' (phi ∘ N.cO)) (chartAt E₂ q) y a b -
            rho * vh
              (oP (S.metric (sigma u)) N.cO)
              (chartAt E₂ q) y a b) (0, z)‖ ≤ K) :
    ∀ u ∈ Icc (-1 : ℝ) 0, ∀ q : aZ,
      ∀ z ∈ Icc (-N.epsilon⁻¹) N.epsilon⁻¹,
        ∀ j ≤ m, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh
              (cJ2 e initial comparison hh N sigma lB rho lambda c u)
              (chartAt E₂ q) y a b -
            rho * vh
              (awJ lambda c
                (oP (S.metric (sigma u)) N.cO))
              (chartAt E₂ q) y a b) (0, z)‖ ≤ K := by
  intro u hu
  let phi := aXu e initial comparison (sigma u) (lB hu)
  let Q := (F.parameters.h t)⁻¹ ^ 2
  let g' := aEY (F.metric (t + sigma u / Q)) Q
    (sq_pos_of_pos (inv_pos.mpr hh))
  have aUu : N.carrier ⊆ phi.source := by
    rw [ddz]
    exact hsource
  have jU : ContMDiffOn Ic (𝓡 3) ∞ (phi ∘ N.cO)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    phi.contMDiffOn_toFun.comp N.acz
      (fun _ hz => aUu (N.a4z hz.2))
  let B : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
    let T : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := g'.inner ((phi ∘ N.cO) z)
    let D : V →L[ℝ] E₃ := mfderiv Ic (𝓡 3) (phi ∘ N.cO) z
    rho • T.bilinearComp D D
  let D : e8 → V →L[ℝ] V →L[ℝ] ℝ := fun z =>
    let T : E₃ →L[ℝ] E₃ →L[ℝ] ℝ := (S.metric (sigma u)).inner (N.cO z)
    let A : V →L[ℝ] E₃ := mfderiv Ic (𝓡 3) N.cO z
    rho • T.bilinearComp A A
  have hB : akJ N.epsilon (fun z v w => B z v w) :=
    (nD.b2g g' jU).const_mul
  have hD : akJ N.epsilon (fun z v w => D z v w) :=
    (nD.b2g
      (S.metric (sigma u)) N.acz).const_mul
  have hbound := xEr
    N.epsilon_pos aaY hc B D hB hD m (yJ u hu)
  intro q z hz j hj a b
  simp only [cJ2, dif_pos hu]
  change ‖iteratedFDeriv ℝ j (fun y =>
      vh
        (awJ lambda c (fun z v w => B z v w)) (chartAt E₂ q) y a b -
      vh
        (awJ lambda c (fun z v w => D z v w)) (chartAt E₂ q) y a b)
      (0, z)‖ ≤ K
  exact hbound q z hz j hj a b
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
theorem xz1
    {F : kW.{u}} (standard : agj F.n5)
    {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {A eta : ℝ} (hA : 2 * (F.n5.s9.radius + 5) < A)
    {J : Set ℝ}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
      ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
    (initial : asT F t hT i A)
    (comparison : atT F standard.flow A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J)
    (hbase : ∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
      HEq (e.forward 0 hzero y) y)
    (hh : 0 < F.parameters.h t) (jh : 0 < eta) (auU : eta ≤ 1 / 1000)
    (s : ℝ) (hs : s ∈ J) {y : (F.slice t).carrier}
    (hy : y ∈ ((F.event t hT).caps i).carrier) :
    ∃ gamma : ℝ → (F.slice (t + s / ((F.parameters.h t)⁻¹ ^ 2))).carrier,
      Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 1) ∧
      gamma 0 = e.forward s hs y ∧
      gamma 1 = e.forward s hs ((F.event t hT).caps i).tip ∧
      MapsTo gamma (Icc (0 : ℝ) 1)
        (e.forward s hs '' (F.metric t).ball ((F.event t hT).caps i).tip
          (A * F.parameters.h t)) ∧
      (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))).pathELength gamma 0 1 <
        ENNReal.ofReal (4 * (F.n5.s9.radius + 5) *
          F.parameters.h t) := by
  let A0 := F.n5.s9.radius
  let D0 := 2 * (A0 + 5)
  let h := F.parameters.h t
  have hA0 : 0 < A0 := F.n5.s9.radius_pos
  have hD0 : 0 < D0 := by dsimp only [D0]; positivity
  have agt : 0 < A := hD0.trans hA
  have hA5 : A0 + 5 < A := by linarith only [hA, hA0]
  have hyU := iwm hT i hA5 hy
  obtain ⟨z, hz, hzy⟩ := comparison.choose_spec.2.2.2.1.symm ▸ hyU
  have hdist := Proofs.je.lXI agt e initial comparison
    hzero hbase hh jh auU hz
  have o9 := ((F.event t hT).caps i).bTI hy
  have jT3 : ((F.metric t).edist ((F.event t hT).caps i).tip y).toReal ≤
      (A0 + 5) * h := by
    have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top o9
    change ((F.metric t).edist ((F.event t hT).caps i).tip y).toReal ≤
      (ENNReal.ofReal (h * (A0 + 5))).toReal at hbound
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ h * (A0 + 5))] at hbound
    nlinarith only [hbound]
  have afeA : (F.n5.metric.edist 0 z).toReal < D0 := by
    rw [hzy] at hdist
    calc
      _ ≤ (101 / 100 : ℝ) * h⁻¹ * ((F.metric t).edist
          ((F.event t hT).caps i).tip y).toReal := hdist
      _ ≤ (101 / 100 : ℝ) * h⁻¹ * ((A0 + 5) * h) :=
        mul_le_mul_of_nonneg_left jT3 (by positivity)
      _ = (101 / 100 : ℝ) * (A0 + 5) := by
        field_simp [show h ≠ 0 from hh.ne']
      _ < D0 := by dsimp only [D0]; linarith only [hA0]
  have xz3 : z ∈ F.n5.metric.ball 0 D0 := by
    change F.n5.metric.edist 0 z < ENNReal.ofReal D0
    apply (ENNReal.toReal_lt_toReal (F.n5.metric.edist_ne_top 0 z)
      ENNReal.ofReal_ne_top).mp
    rwa [ENNReal.toReal_ofReal hD0.le]
  obtain ⟨p, hp0, hp1, hp, uj, hball⟩ :=
    F.n5.metric.cY5 0 z xz3
  let clock : ℝ → ℝ := fun r => 1 - r
  let path := p ∘ clock
  have lB : Qj ℝ 1 clock := contDiff_const.sub contDiff_id
  have cuX : MapsTo clock (Icc (0 : ℝ) 1) (Icc 0 1) := by
    intro r hr
    constructor <;> dsimp only [clock] <;> linarith only [hr.1, hr.2]
  have abf : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 path (Icc 0 1) :=
    hp.comp lB.contMDiff.contMDiffOn cuX
  have lYx : MapsTo path (Icc (0 : ℝ) 1) (F.n5.metric.ball 0 A) := by
    intro r hr
    exact (hball (cuX hr)).trans_le (ENNReal.ofReal_le_ofReal hA.le)
  have ano : F.n5.metric.pathELength path 0 1 =
      F.n5.metric.pathELength p 0 1 := by
    let : Bundle.RiemannianBundle (Qd (𝓡 3) : cZ → Type _) :=
      ⟨F.n5.metric.toRiemannianMetric⟩
    have hd : MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) p (Icc (clock 1) (clock 0)) := by
      simpa only [clock, sub_self, sub_zero] using hp.mdifferentiableOn one_ne_zero
    have heq := Manifold.pathELength_comp_of_antitoneOn (I := 𝓡 3) (M := cZ) zero_le_one
      (show AntitoneOn clock (Icc (0 : ℝ) 1) from
        fun _ _ _ _ hab => sub_le_sub_left hab 1)
      (lB.differentiable one_ne_zero).differentiableOn hd
    convert! heq using 1
    simp only [clock, sub_self, sub_zero]
    rfl
  let f := aXu e initial comparison s hs
  have hf (w : cZ) (hw : w ∈ F.n5.metric.ball 0 A) :
      Qq (𝓡 3) (𝓡 3) 1 f w := by
    have hwf : w ∈ f.source := by rwa [ddz]
    exact (f.contMDiffOn_toFun.contMDiffAt (f.open_source.mem_nhds hwf)).of_le (by simp)
  have kL : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 (f ∘ path) (Icc 0 1) :=
    (show ContMDiffOn (𝓡 3) (𝓡 3) 1 f (F.n5.metric.ball 0 A) from
      fun w hw => (hf w hw).contMDiffWithinAt).comp abf lYx
  refine ⟨f ∘ path, kL, ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, path, clock, sub_zero, hp1,
      iwp, hzy, f]
  · simp only [Function.comp_apply, path, clock, sub_self, hp0,
      iwp, initial.dEb, f]
  · intro r hr
    refine ⟨initial.chart (path r), ?_, rfl⟩
    exact comparison.choose_spec.2.2.2.1 ▸ mem_image_of_mem initial.chart (lYx hr)
  · have hnorm (w : cZ) (hw : w ∈ F.n5.metric.ball 0 A)
        (v : Qd (𝓡 3) w) :=
      xz4 standard e initial comparison hh jh auU
        s hs hw v
    have hlen := F.n5.metric.ir8
      (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))) f hf
      (by positivity : 0 ≤ 2 * h) hnorm path 0 1 abf lYx
    rw [ano] at hlen
    have hstrict := ENNReal.mul_lt_mul_right
      (ne_of_gt (ENNReal.ofReal_pos.mpr (show 0 < 2 * h by positivity)))
      ENNReal.ofReal_ne_top uj
    apply hlen.trans_lt (hstrict.trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * h)]
    congr 1
    dsimp only [D0, A0, h]
    ring
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT.Proofs.je
theorem xxV
    (xxW : cnA.{u} →
      lW9.{u})
    (iwd : ecb.{u} →
      ∀ C : ℝ, 1 ≤ C → Nonempty (aG5.{u} C))
    (lX8 : jSX.{u})
    (fXG : ∀ (S : afB.{u})
      (N : aKm S),
      Nonempty (a0R S N)) :
    dQU.{u} :=
  { xxX := xxW
    pIw := iwd
    jSU := lX8
    induction := fXG }
theorem xxY
    (iwd : ecb.{u} →
      ∀ C : ℝ, 1 ≤ C → Nonempty (aG5.{u} C))
    (lX8 : jSX.{u})
    (fXG : ∀ (S : afB.{u})
      (N : aKm S),
      Nonempty (a0R S N)) :
    dQU.{u} :=
  xxV PoincareMT.je.pEw
    iwd lX8 fXG
theorem xxZ
    (hC : kD.{u})
    (iwd : ecb.{u} →
      ∀ C : ℝ, 1 ≤ C → Nonempty (aG5.{u} C))
    (fXG : ∀ (S : afB.{u})
      (N : aKm S),
      Nonempty (a0R S N)) :
    dQU.{u} :=
  xxY iwd
    (PoincareMT.aKp.jSU hC) fXG
theorem xlf
    (P : alX.{u})
    (fXG : ∀ (S : afB.{u})
      (N : aKm S),
      Nonempty (a0R S N)) :
    dQU.{u} :=
  xxZ P.m04
    (PoincareMT.je.lVK P) fXG
end PoincareMT.Proofs.je
end
