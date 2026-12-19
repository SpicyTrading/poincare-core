/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Int.Init
import PoincareCore.Part428
import PoincareCore.Part429
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => MeasurableSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => BorelSpace
local notation:max "Qg" => IsCompact
local notation:max "Qh" => OpenPartialHomeomorph
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => TangentSpace
local notation:max "Qk" => ContDiff
local notation:max "Ql" => ConnectedSpace
local notation:max "Qm" => Continuous
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => ContMDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M] [CompactSpace M]
  [Qc (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
local notation "S" => Set.ofPred (fun p : aW => p 1 ∈ Icc (0 : ℝ) 1)
theorem uuP (D : aO g) (A : agw g c0 c1)
    {r : ℝ} (hr : 0 < r) (ai4 : A.area = aMt g c0 c1)
    (hAc : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.map S)
    (hAi : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map aHP)
    (aD2 : ∀ᵐ p ∂volume.restrict pJ,
      r * xZ g A.map p 0 0 = r⁻¹ * xZ g A.map p 1 1 ∧
        xZ g A.map p 0 1 = 0)
    (hinj : ∀ p ∈ pJ,
      Function.Injective (mfderivWithin (𝓡 2) (𝓡 n) A.map pJ p))
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ p ∈ ay3, D.oH (A.map p)
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (0 : Fin 2) 1))
      (mfderiv (𝓡 2) (𝓡 n) A.map p (EuclideanSpace.single (1 : Fin 2) 1)) ≤ K)
    (c : Bool → ℝ → M) (sigma : Bool → ℝ → ℝ)
    (hc : ∀ u, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (c u))
    (hcv : ∀ u s, jV (n := n) (c u) s ≠ 0)
    (oO : ∀ u, ContDiff ℝ 1 (sigma u)) (hmono : ∀ u, Monotone (sigma u))
    (htrace : ∀ u s, A.map (g8 s (if u then 1 else 0)) = c u (sigma u s)) :
    let kappa := fun u s => (g.cV (c u s) (jV (n := n) (c u) s))⁻¹ •
      adf D (c u)
        (fun y => (g.cV (c u y) (jV (n := n) (c u) y))⁻¹ •
          jV (n := n) (c u) y) s
    let C := fun (u : Bool) theta =>
      let p := g8 theta (if u then 1 else 0)
      g.inner (A.map p) (kappa u (sigma u theta))
        (mfderivWithin (𝓡 2) (𝓡 n) A.map S p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    (∀ u, IntervalIntegrable (C u) volume 0 c9) ∧
      r⁻¹ * ((∫ theta in (0 : ℝ)..c9, C true theta) -
        ∫ theta in (0 : ℝ)..c9, C false theta) ≤ K * A.area := by
  let kappa := fun u s => (g.cV (c u s) (jV (n := n) (c u) s))⁻¹ •
    adf D (c u)
      (fun y => (g.cV (c u y) (jV (n := n) (c u) y))⁻¹ •
        jV (n := n) (c u) y) s
  let C := fun (u : Bool) theta =>
    let p := g8 theta (if u then 1 else 0)
    g.inner (A.map p) (kappa u (sigma u theta))
      (mfderivWithin (𝓡 2) (𝓡 n) A.map S p (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  let L := fun (u : Bool) (h theta : ℝ) =>
    (if u then 1 else -1) *
      fderiv ℝ (fun p => Real.log (xZ g A.map p 0 0))
        (g8 theta (if u then 1 - h else h)) (EuclideanSpace.basisFun (Fin 2) ℝ 1) / 2
  obtain ⟨hB, h, hh, -, -, hconv⟩ := uwK D A hr ai4
    hAc hAi aD2 hinj c sigma hc hcv oO hmono htrace
  have hC (u : Bool) : IntervalIntegrable (C u) volume 0 c9 := by
    have hu := hB u
    change IntervalIntegrable (fun theta => (if u then -1 else 1) * C u theta)
      volume 0 c9 at hu
    cases u
    · simpa only [Bool.false_eq_true, if_false, one_mul] using hu
    · apply hu.neg.congr
      intro theta _
      change -((-1 : ℝ) * C true theta) = C true theta
      ring
  have hcl (u : Bool) :
      Tendsto (fun k => ∫ theta in (0 : ℝ)..c9, L u (h k) theta) atTop
        (𝓝 ((if u then -1 else 1) * ∫ theta in (0 : ℝ)..c9, C u theta)) := by
    have hu := hconv u
    change Tendsto (fun k => ∫ theta in (0 : ℝ)..c9, L u (h k) theta) atTop
      (𝓝 (∫ theta in (0 : ℝ)..c9, (if u then -1 else 1) * C u theta)) at hu
    simpa only [intervalIntegral.integral_const_mul] using hu
  have abE := ((hcl false).add (hcl true)).const_mul (-r⁻¹)
  simp only [Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul] at abE
  have hbound : -r⁻¹ *
      ((∫ theta in (0 : ℝ)..c9, C false theta) +
        -(∫ theta in (0 : ℝ)..c9, C true theta)) ≤ K * A.area := by
    apply le_of_tendsto abE
    apply Eventually.of_forall
    intro k
    have z8 := uwz D A hr ai4 aD2 hAc hAi
      hinj (lo := h k) (hi := 1 - h k) (hh k).1
        (by linarith [(hh k).2]) (by linarith [(hh k).1]) hK hsec
    simp only [L, Bool.false_eq_true, if_false, if_true, one_mul, neg_one_mul,
      intervalIntegral.integral_div, intervalIntegral.integral_neg,
      EuclideanSpace.basisFun_apply]
    nlinarith only [z8]
  exact ⟨hC, by nlinarith only [hbound]⟩
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff intervalIntegral
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) 1)
theorem uts
    {U V : aW → ℝ} (hU : Integrable U mu) (hV : Integrable V mu)
    {c : ℝ} (hc : 0 ≤ c)
    (fO : ∀ eta rho : ℝ → ℝ, Qk ℝ ∞ eta →
      Function.Periodic eta c9 → Qk ℝ ∞ rho → HasCompactSupport rho →
      (∫ p in S, deriv eta (p 0) * rho (p 1) * U p +
        eta (p 0) * deriv rho (p 1) * V p) = 0)
    (kJ : ∀ eta rho : ℝ → ℝ, Qk ℝ ∞ eta →
      Function.Periodic eta c9 → Qk ℝ ∞ rho → HasCompactSupport rho →
      tsupport rho ⊆ Ioo (0 : ℝ) 1 →
      (∫ p in S, deriv eta (p 0) * rho (p 1) * (-c * V p) +
        eta (p 0) * deriv rho (p 1) * U p) = 0)
    (j : ℤ) :
    bSF (fun x => Real.cos (j * x)) V =ᵐ[nu] (fun _ => 0) ∧
    bSF (fun x => Real.sin (j * x)) V =ᵐ[nu] (fun _ => 0) ∧
    (j ≠ 0 →
      bSF (fun x => Real.cos (j * x)) U =ᵐ[nu] (fun _ => 0) ∧
      bSF (fun x => Real.sin (j * x)) U =ᵐ[nu] (fun _ => 0)) := by
  have hcos : Qk ℝ ∞ (fun x : ℝ => Real.cos (j * x)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin : Qk ℝ ∞ (fun x : ℝ => Real.sin (j * x)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have h08 : Function.Periodic (fun x : ℝ => Real.cos (j * x)) c9 := by
    intro x
    change Real.cos (j * (x + 2 * Real.pi)) = Real.cos (j * x)
    rw [mul_add, Real.cos_add_int_mul_two_pi]
  have dP5 : Function.Periodic (fun x : ℝ => Real.sin (j * x)) c9 := by
    intro x
    change Real.sin (j * (x + 2 * Real.pi)) = Real.sin (j * x)
    rw [mul_add, Real.sin_add_int_mul_two_pi]
  have hcos' (x : ℝ) : deriv (fun x : ℝ => Real.cos (j * x)) x =
      -(j : ℝ) * Real.sin (j * x) := by
    simpa only [id_eq, mul_one, neg_mul, mul_neg, mul_comm] using
      (((hasDerivAt_id x).const_mul (j : ℝ)).cos).deriv
  have h8f (x : ℝ) : deriv (fun x : ℝ => Real.sin (j * x)) x =
      (j : ℝ) * Real.cos (j * x) := by
    simpa only [id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id x).const_mul (j : ℝ)).sin).deriv
  have hcm := oAt hU hV hc hcos hsin hcos'
    (by simpa only [neg_neg] using h8f)
    (fun rho hr hs => fO _ rho hcos h08 hr hs)
    (fun rho hr hs ht => kJ _ rho hsin dP5 hr hs ht)
  have hsm := oAt hU hV hc hsin hcos h8f hcos'
    (fun rho hr hs => fO _ rho hsin dP5 hr hs)
    (fun rho hr hs ht => kJ _ rho hcos h08 hr hs ht)
  refine ⟨hcm.1, hsm.1, fun hj => ?_⟩
  have hjr : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
  constructor
  · filter_upwards [hsm.2] with s hs
    exact (mul_eq_zero.mp hs).resolve_left hjr
  · filter_upwards [hcm.2] with s hs
    exact (mul_eq_zero.mp hs).resolve_left (neg_ne_zero.mpr hjr)
theorem utt
    {U V : aW → ℝ} (hU : Integrable U mu) (hV : Integrable V mu) {c : ℝ}
    (kJ : ∀ rho : ℝ → ℝ, Qk ℝ ∞ rho → HasCompactSupport rho →
      tsupport rho ⊆ Ioo (0 : ℝ) 1 →
      (∫ p in S, deriv (fun _ : ℝ => (1 : ℝ)) (p 0) * rho (p 1) * (-c * V p) +
        (1 : ℝ) * deriv rho (p 1) * U p) = 0)
    (bqz : (∫ p in S, U p) = 0) :
    bSF (fun _ => 1) U =ᵐ[nu] (fun _ => 0) := by
  have hi := jvT (theta := fun _ => 1) continuous_const hU
  obtain ⟨b, hb⟩ := M08.jvU (by norm_num : (0 : ℝ) < 1)
    (bSF (fun _ => 1) U)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr hi)
    (by
      intro rho hr hs ht
      have h := laa (hV.const_mul (-c)) hU contDiff_const hr
        (kJ rho hr hs ht)
      simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← integral_Icc_eq_integral_Ioc, smul_eq_mul, deriv_const, bSF,
        zero_mul, integral_zero, mul_zero, neg_zero] using h)
  have aJx : (∫ s in Icc (0 : ℝ) 1, bSF (fun _ => 1) U s) = 0 := by
    have h := h8g (theta := fun _ => 1) (rho := fun _ => 1)
      continuous_const continuous_const hU
    simpa only [one_mul, bqz] using h
  have hb0 : b = 0 := by
    rw [integral_congr_ae hb] at aJx
    simpa using aJx
  filter_upwards [hb] with s hs
  exact hs.trans hb0
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal Manifold
namespace PoincareMT
def h7Q (r a b q00 q01 q10 q11 : ℝ) : ℝ :=
  (r * a * q00 + r⁻¹ * a⁻¹ * (b ^ 2 * q00 + b * q01 + b * q10 + q11)) / 2
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M]
  {e : M → Qb ℝ (Fin m)} {c0 c1 d0 d1 : ℝ → M}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem amP.utD
    (A : amP (n := n) e c0 c1)
    (B : amP (n := n) e d0 d1)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ)
    (T : aW ≃ₜ aW) (hT : Differentiable ℝ T)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S) (hmap : B.map = A.map ∘ T)
    (aPw : ∀ i, ∀ᵐ p ∂mu, B.column i p =
      if i = 0 then fderiv ℝ T p e0 0 • A.column 0 (T p)
      else fderiv ℝ T p e1 0 • A.column 0 (T p) + A.column 1 (T p)) :
    B.anI Q r = ∫ p in S, h7Q r
      (fderiv ℝ T (T.symm p) e0 0) (fderiv ℝ T (T.symm p) e1 0)
      (Q (A.map p) (A.column 0 p) (A.column 0 p))
      (Q (A.map p) (A.column 0 p) (A.column 1 p))
      (Q (A.map p) (A.column 1 p) (A.column 0 p))
      (Q (A.map p) (A.column 1 p) (A.column 1 p)) := by
  let J := fun p : aW => h7Q r
    (fderiv ℝ T (T.symm p) e0 0) (fderiv ℝ T (T.symm p) e1 0)
    (Q (A.map p) (A.column 0 p) (A.column 0 p))
    (Q (A.map p) (A.column 0 p) (A.column 1 p))
    (Q (A.map p) (A.column 1 p) (A.column 0 p))
    (Q (A.map p) (A.column 1 p) (A.column 1 p))
  change B.anI Q r = ∫ p in S, J p
  rw [← h7Z T hT kJ hpos hpre J]
  unfold amP.anI
  apply integral_congr_ae
  filter_upwards [aPw 0, aPw 1] with p hc0 hc1
  simp only [ite_true] at hc0
  simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false] at hc1
  rw [hc0, hc1, hmap]
  simp only [J, h7Q, Homeomorph.symm_apply_apply,
    Function.comp_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  field_simp [(hpos p).ne']
  ring
namespace ah9
variable {R : Qb ℝ (Fin m) →L[ℝ] aW} {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
theorem uqN
    (A : ah9 (n := n) (m := m) e R c0 c1 H0 H1 k D)
    (hc0 : Qm (e ∘ c0)) (hc1 : Qm (e ∘ c1))
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (Q : M → E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ)
    (hmin : ∀ B : ah9 (n := n) (m := m) e R c0 c1 H0 H1 k D,
      A.annulus.anI Q r ≤ B.annulus.anI Q r)
    (T : aW ≃ₜ aW) (hT : Qk ℝ ∞ T) (hi : Qk ℝ ∞ T.symm)
    (kJ : ∀ p, T p 1 = p 1) (hpos : ∀ p, 0 < fderiv ℝ T p e0 0)
    (hpre : T ⁻¹' S = S)
    (hzero : ∀ s, T (g8 0 s) = g8 0 s)
    (p8 : ∀ s, T (g8 c9 s) = g8 c9 s)
    (hshift : ∀ x s, T (g8 (x + c9) s) =
      T (g8 x s) + g8 c9 0) :
    A.annulus.anI Q r ≤ ∫ p in S, h7Q r
      (fderiv ℝ T (T.symm p) e0 0) (fderiv ℝ T (T.symm p) e1 0)
      (Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 0 p))
      (Q (A.annulus.map p) (A.annulus.column 0 p) (A.annulus.column 1 p))
      (Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 0 p))
      (Q (A.annulus.map p) (A.annulus.column 1 p) (A.annulus.column 1 p)) := by
  obtain ⟨B, hmap, aPw, -⟩ := A.k9i hc0 hc1 hH0 hH1
    T hT hi kJ hpos hpre hzero p8 hshift
  rw [← A.annulus.utD B.annulus Q r T
    (hT.differentiable (by simp)) kJ hpos hpre hmap aPw]
  exact hmin B
end ah9
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Metric MeasureTheory Topology
open scoped Topology Manifold ContDiff
namespace PoincareMT.ah9
open Proofs.lT bs8
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
theorem upC {n m N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin m)}
    {axK : EuclideanSpace ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
    {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
    (A : ah9 (n := n) e axK c0 c1 H0 H1 k D)
    (he : ContMDiff (𝓡 n) (𝓡 m) 1 e) (hei : IsClosedEmbedding e)
    (hA : ContMDiffOn (𝓡 2) (𝓡 n) 1 A.annulus.map (interior pJ))
    (hc0 : Continuous (e ∘ c0)) (hc1 : Continuous (e ∘ c1))
    (hH0 : ∀ y, H0 (y + c9) = H0 y + D)
    (hH1 : ∀ y, H1 (y + c9) = H1 y + D)
    (H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N + 1)))
    (P : EuclideanSpace ℝ (Fin (N + 1)) → M)
    (beta : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    {Lip : NNReal} {rho delta eta K p x width epsilon R : ℝ}
    (jD : 0 < rho) (hdelta : 0 < delta) (hK : 0 ≤ K) (hk : k ≠ 0)
    (hH : ContDiff ℝ 1 H) (zO : LipschitzWith Lip H)
    (hHD : ∀ y, ‖fderiv ℝ H y‖ ≤ K)
    (hP : ContMDiffOn (𝓡 (N + 1)) (𝓡 n) 1 P (ball 0 (2 * rho)))
    (aam : ContDiffOn ℝ 1 beta (ball 0 (2 * rho)))
    (d6r : ∀ y ∈ closedBall 0 rho, axK (e (P y)) = lO (k * beta y))
    (hPD : ∀ y ∈ closedBall 0 rho, ‖fderiv ℝ (e ∘ P) y‖ ≤ K)
    (hcap : ∀ q : M, dist (e q) (e (c0 p)) < delta →
      ‖H (e q)‖ < rho / 4 ∧ P (H (e q)) = q)
    (mJ : ∀ t ∈ Ioo (-eta) eta,
      H (e (c0 (t + p))) = EuclideanSpace.single 0 t ∧
        P (EuclideanSpace.single 0 t) = c0 (t + p))
    (fKg : ∀ t, axK (e (c0 t)) = lO (k * H0 t))
    (ko : ∀ y ∈ Icc (x - width) (x + width),
      A.arz y - p ∈ Ioo (-eta) eta ∧
        dist (e (c0 (A.arz y))) (e (c0 p)) < delta / 2)
    (oT : 0 < width) (hx : width < x) (p8 : x + width < c9)
    (ju : width < 1) (hepsilon : 0 < epsilon) (hR : R ≤ width) :
    let old := fun z => e (A.annulus.map (z + g8 x 0))
    let col := fun i z => A.annulus.column i (z + g8 x 0)
    let ph := fun z => A.phase (z + g8 x 0)
    let uqB := fun i z => A.azH i (z + g8 x 0)
    ∀ᵐ r ∂volume.restrict (Icc epsilon R),
      let angular := fun theta => (-r * Real.sin theta) • col 0 (r • lO theta) +
        (r * Real.cos theta) • col 1 (r • lO theta)
      let S := closedBall (0 : aW) r ∩ {z | 0 ≤ z 1}
      Real.pi * (∫ theta in Icc (0 : ℝ) Real.pi, ‖angular theta‖ ^ 2) < (delta / 2) ^ 2 →
      ∃ (sigma : ℝ → ℝ) (f : aW → M)
        (V : Fin 2 → aW → EuclideanSpace ℝ (Fin m))
        (u : aW → ℝ) (W : Fin 2 → aW → ℝ),
        Continuous sigma ∧ Monotone sigma ∧
        (∀ y, sigma (y + c9) = sigma y + c9) ∧
        sigma 0 ∈ Icc (0 : ℝ) c9 ∧
        EqOn sigma A.arz (Icc 0 c9 \ Icc (x - r) (x + r)) ∧
        MemLp (e ∘ f) 2 (volume.restrict S) ∧
        (∀ i, MemLp (V i) 2 (volume.restrict S)) ∧
        MemLp u 2 (volume.restrict S) ∧ (∀ i, MemLp (W i) 2 (volume.restrict S)) ∧
        (∀ i, ∀ z ∈ S, V i z ∈ range (mfderiv (𝓡 n) (𝓡 m) e (f z))) ∧
        (∀ z ∈ S, axK (e (f z)) = lO (k * u z)) ∧
        (∀ (test : aW → ℝ), ContDiff ℝ 1 test → ∀ (i : Fin 2) (j : Fin m),
          (∫ z in S, V i z j * test z + e (f z) j * fderiv ℝ test z (basis i)) =
            (∫ z in S, col i z j * test z + old z j * fderiv ℝ test z (basis i)) +
            (basis 1) i *
              ((∫ s in (-r)..r, e (c0 (A.arz (s + x))) j * test (s • basis 0)) -
                ∫ s in (-r)..r, e (c0 (sigma (s + x))) j * test (s • basis 0))) ∧
        (∀ (test : aW → ℝ), ContDiff ℝ 1 test → ∀ i : Fin 2,
          (∫ z in S, W i z * test z + u z * fderiv ℝ test z (basis i)) =
            (∫ z in S, uqB i z * test z + ph z * fderiv ℝ test z (basis i)) +
            (basis 1) i *
              ((∫ s in (-r)..r, H0 (A.arz (s + x)) * test (s • basis 0)) -
                ∫ s in (-r)..r, H0 (sigma (s + x)) * test (s • basis 0))) ∧
        (∫ z in S, ∑ i : Fin 2, ‖V i z‖ ^ 2) ≤
          (K ^ 4 / 2) * (1 + 4 * Real.pi ^ 2) *
            ∫ theta in Icc (0 : ℝ) Real.pi, ‖angular theta‖ ^ 2 := by
  have htarget := A.uqC he hei hA hc0 hc1 hH0 hH1
    oT hx p8 ju hepsilon hR
  have zW := A.up9 he.continuous hH0 hH1
    hx p8 ju hepsilon hR
  filter_upwards [htarget, zW, ae_restrict_mem measurableSet_Icc] with r ht hp hrI
  dsimp only
  intro cQ
  have hr : 0 < r := hepsilon.trans_le hrI.1
  have hrW : r ≤ width := hrI.2.trans hR
  obtain ⟨hang, gamma, hgc, hg, k9q, hg0, k9r, uqD, _, alh⟩ := ht
  obtain ⟨_, L, hL, _, hL0, _, _, k9s, auN⟩ := hp
  have hwr := ko (r + x) (by constructor <;> linarith)
  have hwl := ko (-r + x) (by constructor <;> linarith)
  have hLc : ContinuousOn L (Icc (0 : ℝ) Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using hL.continuousOn
  obtain ⟨f, V, u, W, hf, hV, hu, hW, aks, uqE, eIG, feC, hE⟩ :=
    uqF e he axK H P beta c0 H0 jD hdelta hK hk hr
      hH zO hHD hP aam d6r hPD hcap mJ hwr.1 hwl.1 H0.continuous
      fKg gamma _ L hg hang uqD hg0 k9r hLc hL0 (auN gamma hgc k9q) hwr.2 cQ
  obtain ⟨sigma, hsc, hsm, hsp, hsn, uqG, uqH⟩ :=
    A.uqh hH0 hH1
      (show 0 < x - r by linarith) (show x - r < x + r by linarith)
      (show x + r < c9 by linarith)
  let label := fun s => AffineMap.lineMap (A.arz (-r + x)) (A.arz (r + x))
    ((s + r) / (2 * r))
  have agN (s : ℝ) (hs : s ∈ Icc (-r) r) : sigma (s + x) = label s := by
    rw [uqG (s + x) (by constructor <;> linarith [hs.1, hs.2])]
    have hleft : x - r = -r + x := by ring
    rw [hleft, add_comm x r]
    change AffineMap.lineMap _ _ _ = AffineMap.lineMap _ _ _
    congr 1
    ring
  refine ⟨sigma, f, V, u, W, hsc, hsm, hsp, hsn, uqH,
    hf, hV, hu, hW, aks, uqE, ?_, ?_, hE⟩
  · intro test af3 i j
    have hdiam : (∫ s in (-r)..r, e (c0 (sigma (s + x))) j * test (s • basis 0)) =
        ∫ s in (-r)..r, e (c0 (label s)) j * test (s • basis 0) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [agN s (by simpa only [uIcc_of_le (by linarith : -r ≤ r)] using hs)]
    rw [eIG test af3 i j, alh test af3 i j, hdiam]
    ring
  · intro test af3 i
    have hdiam : (∫ s in (-r)..r, H0 (sigma (s + x)) * test (s • basis 0)) =
        ∫ s in (-r)..r, H0 (label s) * test (s • basis 0) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [agN s (by simpa only [uIcc_of_le (by linarith : -r ≤ r)] using hs)]
    rw [feC test af3 i, k9s test af3 i, hdiam]
    ring
end PoincareMT.ah9
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped Manifold ContDiff
namespace PoincareMT.M64
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "S" => interior pJ
theorem uqq
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → EuclideanSpace ℝ (Fin m))
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) 1 e) (hei : IsEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    (axK : EuclideanSpace ℝ (Fin m) →L[ℝ] aW)
    (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e axK c0 c1 H0 H1 (c9 / circumference) degree)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point)
    (B : Q.charts.Point → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (hB : Continuous B)
    {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hdiag : ∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {r : ℝ} (hr : 0 < r)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1)
        e axK c0 c1 H0 H1 (c9 / circumference) degree,
      A.annulus.anI B r ≤ C.annulus.anI B r)
    (hA : ContinuousOn A.annulus.map S) {p : aW} (hp : p ∈ S) :
    let G := xZ g A.annulus.map
    let U := fun z => r * G z 0 0 - r⁻¹ * G z 1 1
    let W := fun z => -2 * G z 0 1
    let v := EuclideanSpace.basisFun (Fin 2) ℝ
    fderiv ℝ U p (v 0) = r⁻¹ * fderiv ℝ W p (v 1) ∧
      fderiv ℝ U p (v 1) = -r * fderiv ℝ W p (v 0) := by
  have hsm := fKf
    P Q e he hei yA axK bb9 A g B hB hb hdiag hr ai4 hA
  apply unO g isOpen_interior hsm hp hr
  let D := aIg (Real.sqrt r) (Real.sqrt_pos.mpr hr).ne'
  obtain ⟨q, u, R, hR, -, hu, hut, hmap, ai3⟩ :=
    ozf
      P Q e he hei yA axK bb9 A g B hB hb hdiag hr ai4 hA hp
  have hpt : D.symm p ∈ D ⁻¹' ball p R := by
    simpa only [mem_preimage, D.apply_symm_apply] using mem_ball_self hR
  apply uio g q
    (isOpen_ball.preimage D.continuous) hu
    (fun z hz => hut (ball_subset_closedBall hz)) ?_ hpt (ai3 _ hpt)
  intro z hz
  exact hmap (ball_subset_closedBall hz)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option warningAsError true
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT.M64
variable {n m : ℕ} {M : Type*} [Qa M] [CompactSpace M]
  [Qc (Qb ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
theorem uhi
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (e : Q.charts.Point → E)
    (he : ContMDiff (𝓡 ((n + 1) + 1)) (𝓡 m) ∞ e) (hei : Topology.IsEmbedding e)
    (yA : q6.aKE (n := (n + 1) + 1) e)
    (axK : E →L[ℝ] aW) (bb9 : ∀ q, axK (e q) = aSK q.1.2)
    {c0 c1 : ℝ → Q.charts.Point} {H0 H1 : ℝ ≃o ℝ} {degree : ℝ}
    (A : ah9 (n := (n + 1) + 1)
      e axK c0 c1 H0 H1 (c9 / circumference) degree)
    (g : RiemannianMetric ((n + 1) + 1) Q.charts.Point) (LC : aO g)
    (B : Q.charts.Point → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Continuous B) {bound : ℝ} (hb : ∀ q, ‖B q‖ ≤ bound)
    (hdiag : ∀ (q : Q.charts.Point) (v : TangentSpace (𝓡 ((n + 1) + 1)) q),
      B q (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v)
        (mfderiv (𝓡 ((n + 1) + 1)) (𝓡 m) e q v) = g.inner q v v)
    {modulus : ℝ} (aYI : 0 < modulus)
    (ai4 : ∀ C : ah9 (n := (n + 1) + 1)
        e axK c0 c1 H0 H1 (c9 / circumference) degree,
      A.annulus.anI B modulus ≤ C.annulus.anI B modulus)
    (hA : ContinuousOn A.annulus.map S) :
    let D := aIg (Real.sqrt modulus) (Real.sqrt_pos.mpr aYI).ne'
    let f := e ∘ (A.annulus.map ∘ D)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ D ⁻¹' S,
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ f) p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ f p (EuclideanSpace.single i 1)‖ ^ 2 := by
  let : Fact (0 < circumference) := ⟨P.circle.positive⟩
  let : Fact (0 < auxiliary) := ⟨Q.circle.positive⟩
  let D := aIg (Real.sqrt modulus) (Real.sqrt_pos.mpr aYI).ne'
  let f := A.annulus.map ∘ D
  obtain ⟨C0, hC0, hgrowth⟩ := uhG LC he
  refine ⟨C0 * (max bound 0 / 2), by positivity, fun p hp => ?_⟩
  obtain ⟨q, u, R, hR, -, hus, hut, hmap, ai3⟩ :=
    ozf P Q e (he.of_le (by simp)) hei
      yA axK bb9 A g B hB hb hdiag aYI ai4 hA hp
  have hpB : p ∈ D ⁻¹' ball (D p) R := by
    change D p ∈ ball (D p) R
    exact mem_ball_self hR
  have hU : IsOpen (D ⁻¹' ball (D p) R) := isOpen_ball.preimage D.continuous
  have hu2 : ContDiffAt ℝ 2 (u ∘ D) p :=
    (hus.contDiffAt (hU.mem_nhds hpB)).of_le (WithTop.coe_le_coe.mpr le_top)
  have htarget : (u ∘ D) p ∈ (extChartAt (𝓡 ((n + 1) + 1)) q).target :=
    hut (mem_closedBall_self hR.le)
  have heq : ((extChartAt (𝓡 ((n + 1) + 1)) q).symm ∘ (u ∘ D)) =ᶠ[𝓝 p] f := by
    filter_upwards [hU.mem_nhds hpB] with z hz
    exact hmap (ball_subset_closedBall hz)
  have z8 := hgrowth q (u ∘ D) f p hu2 htarget heq (ai3 p hpB)
  have hcs := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds htarget)
  have hf : MDifferentiableAt (𝓡 2) (𝓡 ((n + 1) + 1)) f p :=
    ((hcs.mdifferentiableAt (by simp)).comp p
      (hu2.contMDiffAt.mdifferentiableAt (by norm_num))).congr_of_eventuallyEq heq.symm
  have zQ := umP g e (he.of_le (by simp))
    B hdiag hf ((hb (f p)).trans (le_max_left bound 0))
  simp only [EuclideanSpace.basisFun_apply] at z8
  exact z8.trans ((mul_le_mul_of_nonneg_left zQ hC0).trans_eq (by ring))
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.ah9
open Proofs.lT
variable {n m : ℕ} {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin n)) M]
  {e : M → Qb ℝ (Fin m)}
  {R : Qb ℝ (Fin m) →L[ℝ] aW} {c0 c1 : ℝ → M}
  {H0 H1 : ℝ ≃o ℝ} {k D : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "I" => Icc (0 : ℝ) c9
local notation "T" => a6B
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem jvy
    (A : ah9 (n := n) e R c0 c1 H0 H1 k D)
    (hc0 : Qm (e ∘ c0)) (hc1 : Qm (e ∘ c1))
    (bO1 : Function.Periodic c0 c9)
    (bLF : Function.Periodic c1 c9)
    (hH0 : ∀ x, H0 (x + c9) = H0 x + D)
    (hH1 : ∀ x, H1 (x + c9) = H1 x + D)
    (hD : lO (k * D) = lO 0) :
    ∃ B : ah9 (n := n) e R c0 c1 H0 H1 k D,
      B.annulus.map = A.annulus.map ∘ T ∧
      (∀ i, ∀ᵐ p ∂mu, B.annulus.column i p = A.annulus.column i (T p)) ∧
      B.arz = cQB A.arz ∧
      B.aBB = cQB A.aBB := by
  have hl := A.cQq hH0 hH1
  obtain ⟨O, hO, hcol⟩ := A.annulus.jvy (hc0.comp hl.1) (hc1.comp hl.2)
  let l0 := cQB A.arz
  let l1 := cQB A.aBB
  let j0 := eM8 A.arz
  let j1 := eM8 A.aBB
  let C : ℝ := (j0 : ℝ) * D
  let offset : ℝ := A.offset + ((j1 - j0 : ℤ) : ℝ) * D
  have hb0 (x : ℝ) : c0 (l0 x) = c0 (A.arz (bfA x)) :=
    oyE bO1 A.cQr x
  have hb1 (x : ℝ) : c1 (l1 x) = c1 (A.aBB (bfA x)) :=
    oyE bLF A.cQs x
  let B0 : amP (n := n) e (c0 ∘ l0) (c1 ∘ l1) := {
    map := O.map
    a5r := O.a5r
    column := O.column
    tangent := O.tangent
    bIp := O.bIp
    boundary := fun phi hp => by
      convert O.boundary phi hp using 1
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [Function.comp_apply, hb0, hb1]
    aAh := O.aAh }
  let u := cQA A.phase D
  let W := fun (i : Fin 2) (p : aW) => A.azH i (T p)
  have hu : MemLp u 2 mu := uoX (Lp.memLp A.phase) D
  have huC : MemLp (fun p => u p - C) 2 mu :=
    hu.sub (biZ continuous_const)
  have hW (i : Fin 2) : MemLp (W i) 2 mu :=
    fKr (Lp.memLp (A.azH i))
  let phase := huC.toLp (fun p => u p - C)
  let column := fun i => (hW i).toLp (W i)
  have zW : (phase : aW → ℝ) =ᵐ[mu] fun p => u p - C := huC.coeFn_toLp
  have aPw (i : Fin 2) : (column i : aW → ℝ) =ᵐ[mu] W i :=
    (hW i).coeFn_toLp
  let b0 : ℝ → ℝ := fun x => H0 (A.arz (x + c9 / 2))
  let b1 : ℝ → ℝ := fun x => H1 (A.aBB (x + c9 / 2)) + A.offset
  have b0c : Qm b0 := H0.continuous.comp (hl.1.comp (continuous_id.add_const _))
  have b1c : Qm b1 :=
    (H1.continuous.comp (hl.2.comp (continuous_id.add_const _))).add_const _
  have fq : ∀ phi : aW → ℝ, Qk ℝ 1 phi →
      (∫ p in S, phi p * W 1 p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        ∫ x in I, phi (g8 x 1) * b1 x - phi (g8 x 0) * b0 x := by
    intro phi hp
    exact uoH (Lp.memLp A.phase)
      (Lp.memLp (A.azH 1)) (H0.continuous.comp hl.1)
      ((H1.continuous.comp hl.2).add_const _)
      (fun x => by simp only [Function.comp_apply, A.cQr, hH0])
      (fun x => by simp only [Function.comp_apply, A.cQs, hH1]; ring)
      A.csK hp
  have ajN : ∀ phi : aW → ℝ, Qk ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * W 0 p) + (∫ p in S, fderiv ℝ phi p e0 * u p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) :=
    upm (Lp.memLp A.phase)
      (Lp.memLp (A.azH 0)) A.czU
  have fda (x : ℝ) : H0 (l0 x) = b0 x - C :=
    oyF hH0 x
  have h1O (x : ℝ) : H1 (l1 x) + offset = b1 x - C := by
    rw [show H1 (l1 x) = H1 (A.aBB (x + c9 / 2)) - (j1 : ℝ) * D from
      oyF hH1 x]
    dsimp only [offset, b1, C]
    rw [Int.cast_sub]
    ring
  have bFu : ∀ phi : aW → ℝ, Qk ℝ 1 phi →
      (∫ p in S, phi p * column 1 p) + (∫ p in S, fderiv ℝ phi p e1 * phase p) =
        ∫ x in I, phi (g8 x 1) * (H1 (l1 x) + offset) -
          phi (g8 x 0) * H0 (l0 x) := by
    intro phi hp
    have hc : (∫ p in S, phi p * column 1 p) = ∫ p in S, phi p * W 1 p :=
      integral_congr_ae ((aPw 1).mono fun p h => congrArg (phi p * ·) h)
    have hv : (∫ p in S, fderiv ℝ phi p e1 * phase p) =
        ∫ p in S, fderiv ℝ phi p e1 * (u p - C) :=
      integral_congr_ae (zW.mono fun p h => congrArg (fderiv ℝ phi p e1 * ·) h)
    simp_rw [fda, h1O]
    rw [hc, hv]
    exact ox5 hu b0c b1c fq C hp
  have fKu : ∀ phi : aW → ℝ, Qk ℝ 1 phi →
      (∀ s ∈ Icc (0 : ℝ) 1,
        phi (g8 c9 s) = phi (g8 0 s)) →
      (∫ p in S, phi p * column 0 p) + (∫ p in S, fderiv ℝ phi p e0 * phase p) =
        D * ∫ s in Icc (0 : ℝ) 1, phi (g8 c9 s) := by
    intro phi hp hs
    have hc : (∫ p in S, phi p * column 0 p) = ∫ p in S, phi p * W 0 p :=
      integral_congr_ae ((aPw 0).mono fun p h => congrArg (phi p * ·) h)
    have hv : (∫ p in S, fderiv ℝ phi p e0 * phase p) =
        ∫ p in S, fderiv ℝ phi p e0 * (u p - C) :=
      integral_congr_ae (zW.mono fun p h => congrArg (fderiv ℝ phi p e0 * ·) h)
    rw [hc, hv]
    exact ox7 hu ajN C hp hs
  have hpD := uo2 hD
  have hpC : lO (k * C) = lO 0 := by
    simpa only [C, mul_zero] using hpD.int_mul_eq j0
  have k9z : lO (k * offset) = lO 0 := by
    exact (hpD.int_mul (j1 - j0) A.offset).trans A.dPR
  have auN := uoZ hD A.cay
  let B : ah9 (n := n) e R c0 c1 H0 H1 k D := {
    arz := l0
    aBB := l1
    c9X := oyH A.c9X
    c9Y := oyH A.c9Y
    cQr := oyI A.cQr
    cQs := oyI A.cQs
    d6p := Ico_subset_Icc_self oyJ
    d6q := Ico_subset_Icc_self oyJ
    annulus := B0
    phase := phase
    azH := column
    cZU := k8P bFu fKu
    cay := by
      filter_upwards [auN, zW] with p ho hp
      change R (e (O.map p)) = lO (k * phase p)
      rw [hO, hp, h7K hpC]
      exact ho
    offset := offset
    dPR := k9z
    csK := bFu
    czU := fKu }
  exact ⟨B, hO, hcol, rfl, rfl⟩
end PoincareMT.ah9
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem k7Z
    {H : Plane → ℝ} (hHc : Qm H)
    (hHs : Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1) :
    ∃ J : Plane → Plane →L[ℝ] ℝ,
      Qn J (closure aaP) ∧ EqOn J (fderiv ℝ H) aaP ∧
      ∀ x ∈ closure aaP, x ∉ aaP → J x ≠ 0 := by
  have hdc : Qn (fderiv ℝ H) aaP :=
    (contMDiffOn_iff_contDiffOn.mp hHs).continuousOn_fderiv_of_isOpen
      a5t (by simp)
  have hclosed : closure aaP ⊆ {x : Plane | 0 ≤ a2T x} :=
    closure_minimal (fun x hx => ((csL x).mpr hx).le)
      (isClosed_le continuous_const eq8.continuous)
  have fq (x : Plane) (hx : x ∈ closure aaP) (hxA : x ∉ aaP) :
      ∃ L : Plane →L[ℝ] ℝ, L ≠ 0 ∧
        Tendsto (fderiv ℝ H) (𝓝[aaP] x) (𝓝 L) := by
    apply umh D hHc hHs ab7 hinner o9 ⟨x, hx⟩
    apply (fKk x).mp
    apply le_antisymm _ (hclosed hx)
    exact le_of_not_gt (fun hp => hxA ((csL x).mp hp))
  refine ⟨extendFrom aaP (fderiv ℝ H), ?_, extendFrom_extends hdc, ?_⟩
  · apply continuousOn_extendFrom subset_rfl
    intro x hx
    by_cases hxA : x ∈ aaP
    · exact ⟨fderiv ℝ H x, hdc x hxA⟩
    · obtain ⟨L, -, hL⟩ := fq x hx hxA
      exact ⟨L, hL⟩
  · intro x hx hxA
    obtain ⟨L, hLn, hL⟩ := fq x hx hxA
    rwa [extendFrom_eq hx hL]
theorem umi
    {H : Plane → ℝ} (hHc : Qm H)
    (hHs : Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hnon : ∀ x ∈ aaP, fderiv ℝ H x ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x ∈ aaP, c ≤ ‖fderiv ℝ H x‖ ∧ ‖fderiv ℝ H x‖ ≤ C := by
  obtain ⟨J, hJc, bi1, hJn⟩ :=
    k7Z D hHc hHs ab7 hinner o9
  have hclosed : closure aaP ⊆ {x : Plane | 0 ≤ a2T x} :=
    closure_minimal (fun x hx => ((csL x).mpr hx).le)
      (isClosed_le continuous_const eq8.continuous)
  have hK : Qg (closure aaP) :=
    dAq.of_isClosed_subset isClosed_closure hclosed
  have hKne : (closure aaP).Nonempty :=
    h7j.nonempty.mono subset_closure
  have hpos (x : Plane) (hx : x ∈ closure aaP) : 0 < ‖J x‖ := by
    apply norm_pos_iff.mpr
    by_cases hxA : x ∈ aaP
    · rw [bi1 hxA]
      exact hnon x hxA
    · exact hJn x hx hxA
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hKne hJc.norm
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hKne hJc.norm
  refine ⟨‖J a‖, ‖J b‖, hpos a ha, hpos b hb, ?_⟩
  intro x hx
  rw [← bi1 hx]
  exact ⟨hmin (subset_closure hx), hmax (subset_closure hx)⟩
theorem ulw
    {H : Plane → ℝ} {V : Cover → ℝ} (hHc : Qm H)
    (hHs : Qi (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hdV : ∀ z ∈ ajY, HasFDerivAt V (aVH D H z) z)
    (P : ℝ) (e : Qh Cover Cover)
    (hsource : e.source = ajY)
    (he : (e : Cover → Cover) = a1C H V P)
    (hes : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x ∈ aaP, c ≤ ‖fderiv ℝ H x‖ ∧ ‖fderiv ℝ H x‖ ≤ C := by
  apply umi D hHc hHs ab7 hinner o9
  intro x hx hzero
  obtain ⟨z, hz, rfl⟩ := juV hx
  have hzs : z ∈ e.source := hsource ▸ hz
  have hy := e.map_source hzs
  have hc := congrArg Prod.fst
    (k8y D hHs hdV P e hsource he hes hei hy (1, 0))
  simp only [a2S, Function.comp_apply, e.left_inv hzs, hzero, zero_apply] at hc
  norm_num at hc
end PoincareMT.agK
end
end
section
noncomputable section
open Set
open scoped ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem uiQ {z w : Cover}
    (hz : z ∈ ajY) (hw : w ∈ ajY)
    (heq : afM z = afM w) :
    ∃ k : ℤ, z = w + (0, (k : ℝ)) := by
  have hzpos : 0 < z.1 := zero_lt_one.trans hz.1
  have ar3 : 0 < w.1 := zero_lt_one.trans hw.1
  have hr : z.1 = w.1 := by
    have h := congrArg norm heq
    simpa only [afM, csN,
      abs_of_pos hzpos, abs_of_pos ar3] using h
  have hcos : Real.cos (2 * Real.pi * z.2) = Real.cos (2 * Real.pi * w.2) := by
    apply mul_left_cancel₀ ar3.ne'
    have h := congrArg (fun p : Plane => p 0) heq
    simpa [afM, bvw, EuclideanSpace.basisFun_apply, hr] using h
  have hsin : Real.sin (2 * Real.pi * z.2) = Real.sin (2 * Real.pi * w.2) := by
    apply mul_left_cancel₀ ar3.ne'
    have h := congrArg (fun p : Plane => p 1) heq
    simpa [afM, bvw, EuclideanSpace.basisFun_apply, hr] using h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (Real.Angle.cos_sin_inj hcos hsin)
  refine ⟨k, Prod.ext (by simpa using hr) ?_⟩
  change z.2 = w.2 + (k : ℝ)
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
  linear_combination hk
theorem uiR (e : Qh Cover Cover)
    (hsource : e.source = ajY)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1))
    {z : Cover} (hz : z ∈ e.source) (k : ℤ) :
    e (z + (0, (k : ℝ))) = e z + (0, (k : ℝ)) := by
  have aDz : Function.Periodic (fun t : ℝ => e (z.1, t) - (0, t)) 1 := by
    intro t
    have hzt : (z.1, t) ∈ e.source := by
      rw [hsource] at hz ⊢
      exact hz
    have h := av3 (z.1, t) hzt
    simp only [Prod.mk_add_mk, add_zero] at h
    change e (z.1, t + 1) - (0, t + 1) = e (z.1, t) - (0, t)
    rw [h]
    ext <;> simp
  have h := (aDz.int_mul k) z.2
  simp only [mul_one] at h
  change e (z.1, z.2 + (k : ℝ)) - (0, z.2 + (k : ℝ)) =
    e (z.1, z.2) - (0, z.2) at h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  have n9n : z + (0, (k : ℝ)) = (z.1, z.2 + (k : ℝ)) := by
    ext <;> simp
  rw [n9n]
  apply Prod.ext
  · simpa only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero, sub_zero,
      add_zero, Prod.eta] using h0
  · change (e (z.1, z.2 + (k : ℝ))).2 = (e z).2 + (k : ℝ)
    simp only [Prod.snd_sub] at h1
    change (e (z.1, z.2 + (k : ℝ))).2 = (e (z.1, z.2)).2 + (k : ℝ)
    linarith
theorem uiS (e : Qh Cover Cover)
    (hsource : e.source = ajY)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1))
    {y z : Cover} (hy : y ∈ e.target) (hz : z ∈ e.target)
    (heq : a2S e y = a2S e z) :
    ∃ k : ℤ, y = z + (0, (k : ℝ)) := by
  have hys := e.map_target hy
  have hzs := e.map_target hz
  obtain ⟨k, hk⟩ := uiQ (hsource ▸ hys) (hsource ▸ hzs) heq
  refine ⟨k, ?_⟩
  have h := congrArg e hk
  rw [e.right_inv hy, uiR e hsource av3 hzs k,
    e.right_inv hz] at h
  exact h
theorem uiT (e : Qh Cover Cover)
    (hsource : e.source = ajY)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1)) (a : ℝ) :
    InjOn (a2S e) (e.target ∩ {y | y.2 ∈ Ico a (a + 1)}) := by
  intro y hy z hz heq
  obtain ⟨k, hk⟩ := uiS e hsource av3 hy.1 hz.1 heq
  have hk2 : y.2 = z.2 + (k : ℝ) := congrArg Prod.snd hk
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [hy.2.1, hz.2.2]
  have hhi : (k : ℝ) < 1 := by linarith [hy.2.2, hz.2.1]
  have hlo' : (-1 : ℤ) < k := by exact_mod_cast hlo
  have bZX : k < 1 := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  simpa only [hk0, Int.cast_zero, Prod.mk_zero_zero, add_zero] using hk
theorem uiU (e : Qh Cover Cover)
    (hsource : e.source = ajY)
    (htarget : e.target = bSA)
    (av3 : ∀ z ∈ e.source, e (z + (0, 1)) = e z + (0, 1)) (a : ℝ) :
    a2S e '' (e.target ∩ {y | y.2 ∈ Ico a (a + 1)}) =
      aaP := by
  apply Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact bWw (hsource ▸ e.map_target hy.1)
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := juV hx
    have hzs : z ∈ e.source := hsource ▸ hz
    have hzt : e z ∈ e.target := e.map_source hzs
    let k : ℤ := ⌊(e z).2 - a⌋
    let y : Cover := ((e z).1, (e z).2 - (k : ℝ))
    have hyt : y ∈ e.target := by
      rw [htarget] at hzt ⊢
      exact hzt
    have uiV : y.2 ∈ Ico a (a + 1) := by
      have hlo := Int.fract_nonneg ((e z).2 - a)
      have hhi := Int.fract_lt_one ((e z).2 - a)
      dsimp only [Int.fract] at hlo hhi
      change a ≤ (e z).2 - (k : ℝ) ∧ (e z).2 - (k : ℝ) < a + 1
      dsimp only [k]
      constructor <;> linarith
    have p8 : Function.Periodic
        (fun t : ℝ => a2S e ((e z).1, t)) 1 := by
      intro t
      have ht : ((e z).1, t) ∈ e.target := by
        rw [htarget] at hzt ⊢
        exact hzt
      simpa only [Prod.mk_add_mk, add_zero] using
        ov4 e hsource htarget av3 ht
    refine ⟨y, ⟨hyt, uiV⟩, ?_⟩
    have h := p8.sub_int_mul_eq (x := (e z).2) k
    change a2S e y = afM z
    calc
      a2S e y = a2S e (e z) := by
        simpa only [y, mul_one, Prod.eta] using h
      _ = afM z := by
        simp only [a2S, Function.comp_apply, e.left_inv hzs]
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
local notation "Strip" => Set.preimage (fun p : Plane => p 1) (Ioo (0 : ℝ) 1)
def bAf : Plane →L[ℝ] Cover :=
  (EuclideanSpace.proj 1).prod (c9⁻¹ • EuclideanSpace.proj 0)
theorem feu (p : Plane) :
    bAf p = (p 1, c9⁻¹ * p 0) := rfl
private theorem k8l : 0 < c9 := by
  unfold c9
  positivity
theorem k8m : Function.Injective bAf := by
  intro v w hvw
  have h0 := congrArg Prod.snd hvw
  have h1 := congrArg Prod.fst hvw
  change c9⁻¹ * v 0 = c9⁻¹ * w 0 at h0
  change v 1 = w 1 at h1
  ext i
  fin_cases i
  · exact mul_left_cancel₀ (inv_ne_zero k8l.ne') h0
  · exact h1
theorem ukn (x s : ℝ) :
    bAf (g8 (x + c9) s) =
      bAf (g8 x s) + (0, 1) := by
  simp only [feu, g8, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.mk_add_mk, add_zero]
  congr 1
  rw [mul_add, inv_mul_cancel₀ k8l.ne']
theorem owV (y : Cover) :
    bAf (g8 (c9 * y.2) y.1) = y := by
  simp only [feu, g8, Matrix.cons_val_zero,
    Matrix.cons_val_one, ← mul_assoc, inv_mul_cancel₀ k8l.ne', one_mul]
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
section uPF
variable (L : (ℝ × ℝ) ≃L[ℝ] d6)
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc
    (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
    lo a b ua wa ub wb ra rb)
theorem jyo {u : ℝ} (hu : u ∈ B.cuts.left.parameter.source) :
    B.coordinates (m8.symm (0, B.cuts.left.parameter u)) =
      L (a, lo a) + u • L (ua, wa) := by
  rw [B.eJ7]
  change L (m8 (m8.symm
    (B.cuts.coordinates B.acq B.ajT (0, B.cuts.left.parameter u)))) = _
  rw [m8.apply_symm_apply, B.cuts.a33]
  simp only [b4Z, zero_mul, add_zero]
  change L (B.cuts.left.horizontal (B.cuts.left.parameter u),
    lo (B.cuts.left.horizontal (B.cuts.left.parameter u)) + B.cuts.left.parameter u) = _
  rw [B.cuts.left.c8C hu, B.cuts.left.map_eq, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [cPs, smul_eq_mul]
theorem jyp {u : ℝ} (hu : u ∈ B.cuts.right.parameter.source) :
    B.coordinates (m8.symm (1, B.cuts.right.parameter u)) =
      L (b, lo b) + u • L (ub, wb) := by
  rw [B.eJ7]
  change L (m8 (m8.symm
    (B.cuts.coordinates B.acq B.ajT (1, B.cuts.right.parameter u)))) = _
  rw [m8.apply_symm_apply, B.cuts.a33]
  have hx (z : ℝ) : B.cuts.A z + (B.cuts.B z - B.cuts.A z) = B.cuts.B z := by ring
  simp only [b4Z, one_mul, hx]
  change L (B.cuts.right.horizontal (B.cuts.right.parameter u),
    lo (B.cuts.right.horizontal (B.cuts.right.parameter u)) + B.cuts.right.parameter u) = _
  rw [B.cuts.right.c8C hu, B.cuts.right.map_eq, ← map_smul, ← map_add]
  congr 1
  ext <;> simp [cPs, smul_eq_mul]
theorem oIz :
    (fun u : ℝ => L (a, lo a) + u • L (ua, wa)) '' Ioo 0 ra ⊆
      (B.ajE false).map '' Ioo (0 : ℝ) 1 := by
  rintro q ⟨u, hu, rfl⟩
  have hus := B.cuts.left.ffx B.interface.ce3
    (Ioo_subset_Icc_self hu)
  have hz0 : 0 < B.cuts.left.parameter u := by
    simpa only [B.cuts.left.dQF] using
      B.cuts.left.strictMono B.cuts.left.dNV hus hu.1
  have hzr : B.cuts.left.parameter u < B.height 0 := by
    rw [B.c8p]
    exact B.cuts.left.strictMono hus B.interface.ce3 hu.2
  have hh := B.height_pos (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  refine ⟨B.cuts.left.parameter u / B.height 0,
    ⟨div_pos hz0 hh, (div_lt_one hh).mpr hzr⟩, ?_⟩
  rw [B.bSf]
  change B.coordinates (m8.symm
    (0, B.cuts.left.parameter u / B.height 0 * B.height 0)) = _
  rw [div_mul_cancel₀ _ hh.ne']
  exact jyo L B hus
theorem oIy :
    (fun u : ℝ => L (b, lo b) + u • L (ub, wb)) '' Ioo 0 rb ⊆
      (B.ajE true).map '' Ioo (0 : ℝ) 1 := by
  rintro q ⟨u, hu, rfl⟩
  have hus := B.cuts.right.ffx B.interface.ce2
    (Ioo_subset_Icc_self hu)
  have hz0 : 0 < B.cuts.right.parameter u := by
    simpa only [B.cuts.right.dQF] using
      B.cuts.right.strictMono B.cuts.right.dNV hus hu.1
  have hzr : B.cuts.right.parameter u < B.height 1 := by
    rw [B.crF]
    exact B.cuts.right.strictMono hus B.interface.ce2 hu.2
  have hh := B.height_pos (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  refine ⟨B.cuts.right.parameter u / B.height 1,
    ⟨div_pos hz0 hh, (div_lt_one hh).mpr hzr⟩, ?_⟩
  rw [B.bSf]
  change B.coordinates (m8.symm
    (1, B.cuts.right.parameter u / B.height 1 * B.height 1)) = _
  rw [div_mul_cancel₀ _ hh.ne']
  exact jyp L B hus
theorem uPA :
    L (a, lo a) + ra • L (ua, wa) ∈ B.bqG := by
  rw [← B.dNJ]
  refine ⟨0, by norm_num, ?_⟩
  change B.coordinates (m8.symm (0, B.height 0)) = _
  rw [B.c8p]
  exact jyo L B B.interface.ce3
theorem oHp :
    L (b, lo b) + rb • L (ub, wb) ∈ B.bqG := by
  rw [← B.dNJ]
  refine ⟨1, by norm_num, ?_⟩
  change B.coordinates (m8.symm (1, B.height 1)) = _
  rw [B.crF]
  exact jyp L B B.interface.ce2
end uPF
theorem uMF
    (L L' : (ℝ × ℝ) ≃L[ℝ] d6)
    {lo lo' : ℝ → ℝ} {a b ua wa ub wb ra r a' b' ua' wa' ub' wb' rb' : ℝ}
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      lo a b ua wa ub wb ra r)
    (B' : ajc
      (m8.trans L').toHomeomorph.toOpenPartialHomeomorph
      lo' a' b' ua' wa' ub' wb' r rb')
    {p d : d6}
    (hbase : L (b, lo b) = p) (aYT : L' (a', lo' a') = p)
    (hdir : L (ub, wb) = d) (ffq : L' (ua', wa') = d)
    (j8 : B.ajW = segment ℝ p (p + r • d))
    (dm6 : B'.akV = segment ℝ p (p + r • d))
    (hinter : B.carrier ∩ B'.carrier = segment ℝ p (p + r • d)) :
    (fun u : ℝ => p + u • d) '' Ioo 0 r ⊆ interior (B.carrier ∪ B'.carrier) := by
  have hleft : (fun u : ℝ => p + u • d) '' Ioo 0 r ⊆
      (B.ajE true).map '' Ioo (0 : ℝ) 1 := by
    simpa only [hbase, hdir] using oIy L B
  have hright : (fun u : ℝ => p + u • d) '' Ioo 0 r ⊆
      (B'.ajE false).map '' Ioo (0 : ℝ) 1 := by
    simpa only [aYT, ffq] using oIz L' B'
  apply (subset_inter hleft hright).trans
  apply B.jyq B' true false
  · rw [B.aVu, B'.aVu]
    simp only [Bool.false_eq_true, ↓reduceIte, j8, dm6]
  · rw [hinter, ← j8]
    exact fun _ hz => B.b9t (Or.inr hz)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface aeO
namespace PoincareMT
structure gwa
    {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
    {U : Set d6} (C : cHK alpha beta A B U) where
  face : J → Bool × Bool → auq d6
  coordinates : J → Bool × Bool → Qh d6 d6
  basis : J → Bool × Bool → AffineBasis (Fin 3) ℝ d6
  smooth : ∀ e i, Qi (𝓡 2) (𝓡 2) ∞ (coordinates e i) (coordinates e i).source
  yF : ∀ e i,
    Qi (𝓡 2) (𝓡 2) ∞ (coordinates e i).symm (coordinates e i).target
  source : ∀ e i, convexHull ℝ (range (basis e i)) ⊆ (coordinates e i).source
  carrier : ∀ e i, (face e i).carrier = coordinates e i '' convexHull ℝ (range (basis e i))
  boundary : ∀ e i k, ((face e i).boundary k).map = coordinates e i ∘
    adz (basis e i (k.succAbove 0)) (basis e i (k.succAbove 1))
  dQx : ∀ e i, (face e i).carrier =
    C.cap e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ C.radius e}
  iaE : ∀ e i (t : ℝ), ((face e i).boundary 0).map t =
    C.cap e i ((1 - t) * C.radius e, t * C.radius e)
  iaF : ∀ e i (t : ℝ), ((face e i).boundary 1).map t = C.cap e i (0, t * C.radius e)
  iaG : ∀ e i (t : ℝ), ((face e i).boundary 2).map t = C.cap e i (t * C.radius e, 0)
namespace cHK
variable {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
  {U : Set d6} (C : cHK alpha beta A B U)
theorem fLM (j : J) :
    (fun t : ℝ => C.chart j (0, t * C.radius j)) '' Icc 0 1 ∪
      (fun t : ℝ => C.chart j (t * C.radius j, 0)) '' Icc 0 1 ⊆ frontier U := by
  have u7 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t * C.radius j ∈ Icc 0 (C.radius j) :=
    ⟨mul_nonneg ht.1 (C.radius_pos j).le, mul_le_of_le_one_left (C.radius_pos j).le ht.2⟩
  rintro p (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · change C.chart j (0, t * C.radius j) ∈ frontier U
    rw [C.c0f]
    have h : beta j (t * C.radius j) ∈ C.carrier j ∩ frontier U := by
      rw [C.b5F]
      exact Or.inr ⟨t * C.radius j, u7 t ht, rfl⟩
    exact h.2
  · change C.chart j (t * C.radius j, 0) ∈ frontier U
    rw [C.c0e]
    have h : alpha j (t * C.radius j) ∈ C.carrier j ∩ frontier U := by
      rw [C.b5F]
      exact Or.inl ⟨t * C.radius j, u7 t ht, rfl⟩
    exact h.2
theorem lfz : Nonempty (gwa C) := by
  classical
  choose face n8 hzero hone htwo Q b hQ hQi hsource o7 fq using
    fun (j : J) (i : Bool × Bool) => d61
      (C.cap j i) (C.radius_pos j) (C.erR j i) (C.erS j i) (C.cHO j i)
  exact ⟨{
    face := face
    coordinates := Q
    basis := b
    smooth := hQ
    yF := hQi
    source := hsource
    carrier := o7
    boundary := fq
    dQx := n8
    iaE := hzero
    iaF := hone
    iaG := htwo }⟩
end cHK
namespace gwa
variable {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
  {U : Set d6} {C : cHK alpha beta A B U}
  (F : gwa C)
theorem fLS (j : J) :
    (⋃ i, ⋃ (_ : if C.positive j then i = (true, true) else i ≠ (true, true)),
      (F.face j i).carrier) = C.carrier j := by
  simp only [F.dQx]
theorem ab0 (j : J) (i : Bool × Bool) :
    (F.face j i).carrier ⊆ C.chart j '' ((C.chart j).source ∩
      (aey 0 i) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) := by
  rw [F.dQx]
  exact C.erU j i
theorem second (j : J) (i : Bool × Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((F.face j i).boundary 1).map t =
      C.chart j (aey 0 i (0, t * C.radius j)) := by
  rw [F.iaF]
  exact C.dQw j i _ ⟨mul_nonneg ht.1 (C.radius_pos j).le,
    mul_le_of_le_one_left (C.radius_pos j).le ht.2⟩
theorem first (j : J) (i : Bool × Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((F.face j i).boundary 2).map t =
      C.chart j (aey 0 i (t * C.radius j, 0)) := by
  rw [F.iaG]
  exact C.dQv j i _ ⟨mul_nonneg ht.1 (C.radius_pos j).le,
    mul_le_of_le_one_left (C.radius_pos j).le ht.2⟩
theorem chord (j : J) (i : Bool × Bool) (t : ℝ) : ((F.face j i).boundary 0).map t =
    (1 - t) • C.chart j (aey 0 i (C.radius j, 0)) +
      t • C.chart j (aey 0 i (0, C.radius j)) := by
  rw [F.iaE, C.erT,
    C.dQv j i (C.radius j) ⟨(C.radius_pos j).le, le_rfl⟩,
    C.dQw j i (C.radius j) ⟨(C.radius_pos j).le, le_rfl⟩]
theorem canonical (e : J) (i j : Bool × Bool) (hij : i ≠ j) :
    aqX (F.coordinates e i) (F.coordinates e j)
      (F.basis e i) (F.basis e j) := by
  apply jxN (C.chart e) (C.radius_pos e)
    (F.face e) (F.coordinates e) (F.basis e) (F.carrier e) (F.boundary e) (F.ab0 e)
    (fun i => ?_) (C.d7g e) (F.second e) (F.first e) i j hij
  rw [F.dQx]
  exact C.iaH e i
end gwa
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
namespace PoincareMT.cHK
variable {J : Type*} {alpha beta : J → ℝ → d6} {A B : J → ℝ}
  {U : Set d6} (C : cHK alpha beta A B U)
theorem jx3 (j : J) : C.radius j ≤ A j / 3 :=
  (C.cHP j).trans
    (div_le_div_of_nonneg_right (min_le_left (A j) (B j)) (by norm_num))
theorem jx4 (j : J) : C.radius j ≤ B j / 3 :=
  (C.cHP j).trans
    (div_le_div_of_nonneg_right (min_le_right (A j) (B j)) (by norm_num))
theorem fMa (j : J) : C.radius j < A j := by
  linarith only [C.radius_pos j, C.jx3 j]
theorem fMb (j : J) : C.radius j < B j := by
  linarith only [C.radius_pos j, C.jx4 j]
theorem lfF (j : J) (s : ℝ) (hs : s ∈ Icc 0 (C.radius j)) :
    alpha j s ∈ C.carrier j := by
  have h : alpha j s ∈ C.carrier j ∩ frontier U := by
    rw [C.b5F]
    exact Or.inl ⟨s, hs, rfl⟩
  exact h.1
theorem jxO (j : J) (s : ℝ) (hs : s ∈ Icc 0 (C.radius j)) :
    beta j s ∈ C.carrier j := by
  have h : beta j s ∈ C.carrier j ∩ frontier U := by
    rw [C.b5F]
    exact Or.inr ⟨s, hs, rfl⟩
  exact h.1
end PoincareMT.cHK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem oF6
    (f g : auq d6)
    (C D : Qh d6 d6)
    (b c : AffineBasis (Fin 3) ℝ d6)
    (hC : convexHull ℝ (range b) ⊆ C.source)
    (hD : convexHull ℝ (range c) ⊆ D.source)
    (hf : f.carrier = C '' convexHull ℝ (range b))
    (hg : g.carrier = D '' convexHull ℝ (range c))
    (hfb : ∀ k, (f.boundary k).map = C ∘
      adz (b (k.succAbove 0)) (b (k.succAbove 1)))
    (hgb : ∀ k, (g.boundary k).map = D ∘
      adz (c (k.succAbove 0)) (c (k.succAbove 1)))
    (cW : f.carrier ∩ g.carrier ⊆ frontier f.carrier)
    (k l : Fin 3)
    (himage : (f.boundary k).map '' Icc (0 : ℝ) 1 =
      (g.boundary l).map '' Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (f.boundary k).map t ∈ interior (f.carrier ∪ g.carrier) := by
  classical
  have erP := gvN f C b hC hfb k
  have c0m := gvN g D c hD hgb l
  have bH1 : (f.boundary k).map t ∈ (g.boundary l).map '' Icc (0 : ℝ) 1 := by
    rw [← himage]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  obtain ⟨s, hs, hsq⟩ := bH1
  have rP := Euler.jlp C b hC k (g.boundary l) c0m
    (by rw [← hfb]; exact himage.symm)
  have gvX (v : Fin 3) : (f.boundary k).map t ≠ C (b v) := by
    intro hv
    rw [hfb] at hv
    rcases Euler.fFX C b hC k v (Ioo_subset_Icc_self ht) hv with h | h
    · exact ht.1.ne' h
    · exact ht.2.ne h
  have oF7 : (f.boundary k).map t ∉ ({C (b (k.succAbove 0)), C (b (k.succAbove 1))} :
      Set d6) := by
    rintro (h | h)
    · exact gvX _ h
    · exact gvX _ (mem_singleton_iff.mp h)
  have hsopen : s ∈ Ioo (0 : ℝ) 1 := by
    have hs0 : s ≠ 0 := by
      intro h
      subst s
      exact oF7 (hsq ▸ rP.1)
    have hs1 : s ≠ 1 := by
      intro h
      subst s
      exact oF7 (hsq ▸ rP.2)
    exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
  let oF8 := ⋃ j : {j : Fin 3 // j ≠ k}, (f.boundary j).map '' Icc (0 : ℝ) 1
  let oF9 := ⋃ j : {j : Fin 3 // j ≠ l}, (g.boundary j).map '' Icc (0 : ℝ) 1
  have uJG : Qg oF8 := isCompact_iUnion (fun j =>
    isCompact_Icc.image_of_continuousOn (f.boundary j).smooth.continuousOn)
  have uJH : Qg oF9 := isCompact_iUnion (fun j =>
    isCompact_Icc.image_of_continuousOn (g.boundary j).smooth.continuousOn)
  have hnot : (f.boundary k).map t ∉ oF8 ∪ oF9 := by
    rintro (uJI | uJJ)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp uJI
      exact ffl f C b hC hfb (Ne.symm j.2) ht hj
    · obtain ⟨j, hj⟩ := mem_iUnion.mp uJJ
      rw [← hsq] at hj
      exact ffl g D c hD hgb (Ne.symm j.2) hsopen hj
  have uJK : closure (interior f.carrier) = f.carrier := by
    rw [hf]
    exact ckN C b hC
  have h9m : closure (interior g.carrier) = g.carrier := by
    rw [hg]
    exact ckN D c hD
  apply (f.boundary k).gvM (0 : d6)
    erP (by intro z _; simp) (f.jxE k) f.aoL g.aoL
    uJK h9m (f.jxF g cW) ht
    (f.aoL.frontier_subset
      (f.aPE k (mem_image_of_mem _ (Ioo_subset_Icc_self ht))))
    (hsq ▸ g.aoL.frontier_subset
      (g.aPE l (mem_image_of_mem _ hs)))
    ((uJG.union uJH).isClosed.isOpen_compl.mem_nhds hnot)
  · rintro q ⟨hqN, hq⟩
    rw [f.bLg] at hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq
    by_cases hjk : j = k
    · simpa only [hjk] using hj
    · exact False.elim (hqN (Or.inl (mem_iUnion.mpr ⟨⟨j, hjk⟩, hj⟩)))
  · rintro q ⟨hqN, hq⟩
    rw [g.bLg] at hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp hq
    by_cases hjl : j = l
    · subst j
      exact himage.symm ▸ hj
    · exact False.elim (hqN (Or.inr (mem_iUnion.mpr ⟨⟨j, hjl⟩, hj⟩)))
theorem uJL
    {I : Type*} (face : I → auq d6)
    (F : I → Qh d6 d6)
    (b : I → AffineBasis (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (b i)) ⊆ (F i).source)
    (o7 : ∀ i, (face i).carrier = F i '' convexHull ℝ (range (b i)))
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (b i (k.succAbove 0)) (b i (k.succAbove 1)))
    (cW : ∀ i j, i ≠ j → (face i).carrier ∩ (face j).carrier ⊆ frontier (face i).carrier)
    (p q : I × Fin 3) (hpq : p ≠ q)
    (hpair : au9 face p.1 p.2 = au9 face q.1 q.2) :
    ((face p.1).boundary p.2).map '' Ioo (0 : ℝ) 1 ⊆
      interior (⋃ i, (face i).carrier) := by
  have hij : p.1 ≠ q.1 := by
    intro h
    apply hpq
    apply Prod.ext h
    apply Euler.gpo face F b hsource fq q.1
    simpa only [h] using hpair
  rintro z ⟨t, ht, rfl⟩
  apply interior_mono (show (face p.1).carrier ∪ (face q.1).carrier ⊆ ⋃ i, (face i).carrier from
    union_subset (subset_iUnion (fun i => (face i).carrier) p.1)
      (subset_iUnion (fun i => (face i).carrier) q.1))
  exact oF6 (face p.1) (face q.1)
    (F p.1) (F q.1) (b p.1) (b q.1) (hsource p.1) (hsource q.1)
    (o7 p.1) (o7 q.1) (fq p.1) (fq q.1) (cW _ _ hij)
    p.2 q.2 ((dkW face _ _ _ _).mp hpair) ht
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Matrix
namespace PoincareMT
abbrev dQC (base alpha beta : ℝ → d6)
    (D A B : ℝ) (U : Set d6) :=
  cHK
    (![base, (fun s => base (D - s)), (fun s => alpha (A - s))] :
      Fin 3 → ℝ → d6)
    (![alpha, beta, (fun s => beta (B - s))] : Fin 3 → ℝ → d6)
    (![D, D, A] : Fin 3 → ℝ) (![A, B, B] : Fin 3 → ℝ) U
private theorem reverse_inj {gamma : ℝ → d6} {T : ℝ}
    (hi : InjOn gamma (Icc 0 T)) : InjOn (fun s => gamma (T - s)) (Icc 0 T) := by
  intro s hs t ht heq
  have h := hi ⟨by linarith [hs.2], by linarith [hs.1]⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ heq
  linarith
private theorem dAJ (gamma : ℝ → d6) (T : ℝ) :
    (fun s => gamma (T - s)) '' Icc 0 T = gamma '' Icc 0 T := by
  change (gamma ∘ fun s => T - s) '' Icc 0 T = _
  rw [image_comp, image_const_sub_Icc]
  simp only [sub_self, sub_zero]
theorem uNE
    {base alpha beta : ℝ → d6}
    (hc : Qk ℝ ∞ base) (ha : Qk ℝ ∞ alpha) (hb : Qk ℝ ∞ beta)
    {D A B : ℝ} (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (hci : InjOn base (Icc 0 D)) (hai : InjOn alpha (Icc 0 A))
    (hbi : InjOn beta (Icc 0 B))
    (bqE : base 0 = alpha 0) (bqF : base D = beta 0)
    (nZ : alpha A = beta B)
    (aM6 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 A, base s = alpha t → s = 0 ∧ t = 0)
    (aO8 : ∀ s ∈ Icc 0 D, ∀ t ∈ Icc 0 B, base s = beta t → s = D ∧ t = 0)
    (daq : LinearIndependent ℝ
      (![deriv base 0, deriv alpha 0] : Fin 2 → d6))
    (dar : LinearIndependent ℝ
      (![-deriv base D, deriv beta 0] : Fin 2 → d6))
    (dQk : LinearIndependent ℝ
      (![-deriv alpha A, -deriv beta B] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V)
    (hfU : frontier U = base '' Icc 0 D ∪ (alpha '' Icc 0 A ∪ beta '' Icc 0 B))
    (hfV : frontier V = frontier U) :
    Nonempty (dQC base alpha beta D A B U) := by
  let left : Fin 3 → ℝ → d6 :=
    ![base, (fun s => base (D - s)), (fun s => alpha (A - s))]
  let right : Fin 3 → ℝ → d6 :=
    ![alpha, beta, (fun s => beta (B - s))]
  let jx8 : Fin 3 → ℝ := ![D, D, A]
  let jx9 : Fin 3 → ℝ := ![A, B, B]
  let rest : Fin 3 → Set d6 :=
    ![beta '' Icc 0 B, alpha '' Icc 0 A, base '' Icc 0 D]
  have hl (j : Fin 3) : Qk ℝ ∞ (left j) := by
    fin_cases j
    · exact hc
    · exact hc.comp (contDiff_const.sub contDiff_id)
    · exact ha.comp (contDiff_const.sub contDiff_id)
  have hr (j : Fin 3) : Qk ℝ ∞ (right j) := by
    fin_cases j
    · exact ha
    · exact hb
    · exact hb.comp (contDiff_const.sub contDiff_id)
  have uNN (j : Fin 3) : 0 < jx8 j := by
    fin_cases j
    · exact hD
    · exact hD
    · exact hA
  have uNO (j : Fin 3) : 0 < jx9 j := by
    fin_cases j
    · exact hA
    · exact hB
    · exact hB
  have hli (j : Fin 3) : InjOn (left j) (Icc 0 (jx8 j)) := by
    fin_cases j
    · exact hci
    · exact reverse_inj hci
    · exact reverse_inj hai
  have hri (j : Fin 3) : InjOn (right j) (Icc 0 (jx9 j)) := by
    fin_cases j
    · exact hai
    · exact hbi
    · exact reverse_inj hbi
  have hbase (j : Fin 3) : right j 0 = left j 0 := by
    fin_cases j
    · exact bqE.symm
    · change beta 0 = base (D - 0)
      simpa only [sub_zero] using bqF.symm
    · change beta (B - 0) = alpha (A - 0)
      simpa only [sub_zero] using nZ.symm
  have hind (j : Fin 3) : LinearIndependent ℝ
      (![deriv (left j) 0, deriv (right j) 0] : Fin 2 → d6) := by
    fin_cases j
    · exact daq
    · change LinearIndependent ℝ
        (![deriv (fun s => base (D - s)) 0, deriv beta 0] : Fin 2 → d6)
      simpa only [deriv_comp_const_sub, sub_zero] using dar
    · change LinearIndependent ℝ
        (![deriv (fun s => alpha (A - s)) 0, deriv (fun s => beta (B - s)) 0] :
          Fin 2 → d6)
      simpa only [deriv_comp_const_sub, sub_zero] using dQk
  have hrest (j : Fin 3) : Qg (rest j) := by
    fin_cases j
    · exact isCompact_Icc.image hb.continuous
    · exact isCompact_Icc.image ha.continuous
    · exact isCompact_Icc.image hc.continuous
  have hnot (j : Fin 3) : left j 0 ∉ rest j := by
    fin_cases j
    · rintro ⟨t, ht, heq⟩
      exact hD.ne (aO8 0 ⟨le_rfl, hD.le⟩ t ht heq.symm).1
    · change base (D - 0) ∉ alpha '' Icc 0 A
      rw [sub_zero]
      rintro ⟨t, ht, heq⟩
      exact hD.ne' (aM6 D ⟨hD.le, le_rfl⟩ t ht heq.symm).1
    · change alpha (A - 0) ∉ base '' Icc 0 D
      rw [sub_zero]
      rintro ⟨s, hs, heq⟩
      exact hA.ne' (aM6 s hs A ⟨hA.le, le_rfl⟩ heq).2
  have jx7 : base 0 ≠ base D := by
    intro heq
    exact hD.ne (hci ⟨le_rfl, hD.le⟩ ⟨hD.le, le_rfl⟩ heq)
  have oHJ : base 0 ≠ alpha A := by
    intro heq
    exact hA.ne' (aM6 0 ⟨le_rfl, hD.le⟩ A ⟨hA.le, le_rfl⟩ heq).2
  have oHK : base D ≠ alpha A := by
    intro heq
    exact hD.ne' (aM6 D ⟨hD.le, le_rfl⟩ A ⟨hA.le, le_rfl⟩ heq).1
  have aDj : Function.Injective (fun j => left j 0) := by
    intro i j heq
    fin_cases i <;> fin_cases j
    · rfl
    · change base 0 = base (D - 0) at heq
      exact (jx7 (by simpa only [sub_zero] using heq)).elim
    · change base 0 = alpha (A - 0) at heq
      exact (oHJ (by simpa only [sub_zero] using heq)).elim
    · change base (D - 0) = base 0 at heq
      exact (jx7 (by simpa only [sub_zero] using heq.symm)).elim
    · rfl
    · change base (D - 0) = alpha (A - 0) at heq
      exact (oHK (by simpa only [sub_zero] using heq)).elim
    · change alpha (A - 0) = base 0 at heq
      exact (oHJ (by simpa only [sub_zero] using heq.symm)).elim
    · change alpha (A - 0) = base (D - 0) at heq
      exact (oHK (by simpa only [sub_zero] using heq.symm)).elim
    · rfl
  have cW (j : Fin 3) : frontier U =
      left j '' Icc 0 (jx8 j) ∪ right j '' Icc 0 (jx9 j) ∪ rest j := by
    fin_cases j
    · exact hfU.trans (union_assoc _ _ _).symm
    · change frontier U = (fun s => base (D - s)) '' Icc 0 D ∪
        beta '' Icc 0 B ∪ alpha '' Icc 0 A
      rw [dAJ, hfU]
      ac_rfl
    · change frontier U = (fun s => alpha (A - s)) '' Icc 0 A ∪
        (fun s => beta (B - s)) '' Icc 0 B ∪ base '' Icc 0 D
      rw [dAJ, dAJ, hfU]
      ac_rfl
  exact uNp left right jx8 jx9 rest hl hr
    uNN uNO hli hri hbase hind hrest hnot aDj hU hV hdisj cW hfV
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem jxU
    {alpha beta : ℝ → d6} {A B : ℝ}
    (hai : InjOn alpha (Icc 0 A))
    (hinter : (alpha '' Icc 0 A) ∩ (beta '' Icc 0 B) ⊆ {alpha 0, alpha A}) :
    Disjoint (alpha '' Ioo 0 A) (beta '' Icc 0 B) := by
  apply disjoint_left.mpr
  rintro p ⟨t, ht, rfl⟩ hp
  have hpoint := hinter ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, hp⟩
  rcases (show alpha t = alpha 0 ∨ alpha t = alpha A by simpa using hpoint) with h0 | hA
  · have he := hai ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, (ht.1.trans ht.2).le⟩ h0
    exact ht.1.ne' he
  · have he := hai ⟨ht.1.le, ht.2.le⟩ ⟨(ht.1.trans ht.2).le, le_rfl⟩ hA
    exact ht.2.ne he
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
namespace PoincareMT.avb
theorem t4f {M : Type*} {N : ℕ}
    {e : M → Qb ℝ (Fin N)} {γ : q9 → M}
    (F : awE e γ) {f : aW → M}
    (hf : f =ᵐ[volume.restrict (ball (0 : aW) 1)] F.value)
    {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ R : ℝ, 0 < R ∧
      (f ∘ aoX p) =ᵐ[
        volume.restrict (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1})]
          (F.value ∘ aoX p) := by
  obtain ⟨R, hR, _hleft, _hcap, _hreg, C, _hC, hdom⟩ :=
    oqj hp
  have hclosed : f =ᵐ[volume.restrict n7] F.value := by
    filter_upwards [ep8,
      ae_restrict_of_ae (ae_imp_of_ae_restrict hf)] with z hz heq
    exact heq hz
  exact ⟨R, hR, ae_of_ae_map (bWn p).continuous.measurable.aemeasurable
    (ae_mono hdom (Measure.ae_smul_measure hclosed C))⟩
theorem t4g
    {M : Type*} [Qa M] [Qc lQ M]
    [Qe (𝓡 3) ∞ M] {N : ℕ}
    (g : RiemannianMetric 3 M) (connection : aO g)
    {e : M → Qb ℝ (Fin N)}
    (he : Qp (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e x))
    (hemb : Topology.IsEmbedding e) (compact : Qg (univ : Set M))
    {γ : q9 → M} (hγ : Qm γ)
    (hsmooth : Qp (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (γ ∘ al7))
    (l7 : ∀ t, jV (n := 3) (γ ∘ al7) t ≠ 0)
    (F : awE e γ) (hmin : F.cQj g)
    {f : aW → M} (hf : dzS connection F f)
    {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ (r β H : ℝ) (q : aW → M),
      0 < r ∧ 0 < β ∧ β < 1 ∧ 0 < H ∧ Qn q (closedBall 0 r) ∧
      (q =ᵐ[volume.restrict (closedBall 0 r)] fun z =>
        if 0 ≤ z 1 then F.value (aoX p z)
          else F.value (aoX p (akb z))) ∧
      (∀ x ∈ closedBall (0 : aW) r, ∀ y ∈ closedBall (0 : aW) r,
        ‖e (q y) - e (q x)‖ ≤ H * dist y x ^ β) ∧
      (∀ s ∈ Icc (-r) r, q (s • EuclideanSpace.basisFun (Fin 2) ℝ 0) =
        γ (F.parameter (aNK hp s))) ∧
      EqOn q (f ∘ aoX p)
        (ball (0 : aW) r ∩ {z | 0 < z 1}) ∧
      Qi (𝓡 2) (𝓡 3) ∞ q (ball (0 : aW) r ∩ {z | 0 < z 1}) := by
  obtain ⟨R, β, H, q, hR, hβ, hβ1, hH, hq, gtn, aru, htrace⟩ :=
    t3n g he hinj hemb compact hγ hsmooth l7
      F hmin hp
  obtain ⟨Q, hQ, hpull⟩ := t4f F hf.k3E hp
  let r := min R Q
  have hr : 0 < r := lt_min hR hQ
  have hrR : r ≤ R := min_le_left _ _
  have hrQ : r ≤ Q := min_le_right _ _
  let U := ball (0 : aW) r ∩ {z | 0 < z 1}
  have hU : IsOpen U := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
  have hUR : U ⊆ closedBall (0 : aW) R :=
    inter_subset_left.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR))
  have hUQ : U ⊆ closedBall (0 : aW) Q ∩ {z | 0 ≤ z 1} := by
    intro z hz
    have hzpos : 0 < z 1 := hz.2
    exact ⟨closedBall_subset_closedBall hrQ (ball_subset_closedBall hz.1), hzpos.le⟩
  have hcap : MapsTo (aoX p) U (ball (0 : aW) 1) := by
    intro z hz
    rw [mem_ball_zero_iff, d6d hp, Real.exp_lt_one_iff]
    exact neg_neg_of_pos hz.2
  have hfs : Qi (𝓡 2) (𝓡 3) ∞ (f ∘ aoX p) U :=
    hf.smooth.comp (bWn p).contMDiff.contMDiffOn hcap
  have hAE : (e ∘ q) =ᵐ[volume.restrict U] e ∘ f ∘ aoX p := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUR gtn,
      ae_restrict_of_ae_restrict_of_subset hUQ hpull,
      ae_restrict_mem hU.measurableSet] with z hqz hfz hz
    have hzpos : 0 ≤ z 1 := hz.2.le
    simp only [if_pos hzpos] at hqz
    exact congrArg e (hqz.trans hfz.symm)
  have heq : EqOn q (f ∘ aoX p) U := by
    have hh := Measure.eqOn_open_of_ae_eq hAE hU
      (he.continuous.comp_continuousOn (hq.mono hUR))
      (he.continuous.comp_continuousOn hfs.continuousOn)
    exact fun z hz => hemb.injective (hh hz)
  refine ⟨r, β, H, q, hr, hβ, hβ1, hH,
    hq.mono (closedBall_subset_closedBall hrR),
    ae_restrict_of_ae_restrict_of_subset (closedBall_subset_closedBall hrR) gtn, ?_, ?_,
    heq, hfs.congr heq⟩
  · intro x hx y hy
    exact aru x (closedBall_subset_closedBall hrR hx) y
      (closedBall_subset_closedBall hrR hy)
  · intro s hs
    exact htrace s (Icc_subset_Icc (neg_le_neg hrR) hrR hs)
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Manifold PoincareMT.bY.Splitting
open scoped Manifold ContDiff Bundle
universe u v w
namespace PoincareMT.M30
theorem p8Z :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {ι : Type w} {N : ι → Type u} {M : Type v}
        [∀ i, Qa (N i)] [Qa M]
        [∀ i, T2Space (N i)] [∀ i, Ql (N i)]
        [T3Space M] [Ql M]
        [∀ i, Qc (Qb ℝ (Fin 3)) (N i)]
        [Qc (Qb ℝ (Fin 3)) M]
        [∀ i, Qe (𝓡 3) ∞ (N i)] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M],
      ∀ (_hC : kD.{u})
        (a : ι → ℝ) (_ha : ∀ i, a i < 0)
        (F : ∀ i, bY 3 (N i) (Icc (a i) 0)),
        (∀ i, ∀ t ∈ Icc (a i) 0, ∀ z : N i,
          ((F i).connection t).aaO z) →
      ∀ {g : RiemannianMetric 3 M} (D : aO g),
        D.adt → mC g →
        D.ahW →
      ∀ (e : ∀ i, N i → M),
        (∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i)) →
        (∀ i, ∀ z : N i, ∀ v1 v2 : Qj (𝓡 3) z,
          ((F i).metric 0).inner z v1 v2 = g.inner (e i z)
            (mfderiv (𝓡 3) (𝓡 3) (e i) z v1)
            (mfderiv (𝓡 3) (𝓡 3) (e i) z v2)) →
      ∀ p0 : M, D.iQ p0 ≠ 0 →
        (∀ x y : M, ∃ i, x ∈ range (e i) ∧ p0 ∈ range (e i) ∧ y ∈ range (e i)) →
      ∀ epsilon C : ℝ, 0 < epsilon → epsilon ≤ oB →
        (∀ x : M, 4 < D.aF x →
          (∃ N : d9 g, N.epsilon = epsilon ∧
            D.aF x ≤ max 1 C * D.aF N.center) ∨
            Qg (univ : Set M)) →
        ∃ B : ℝ, 4 ≤ B ∧ (∀ x : M, D.aF x ≤ B) ∧
          ∀ x : M, |D.iQ x| ≤ 13 * B := by
  classical
  obtain ⟨yST, hpos, _, mo⟩ :=
    RiemannianMetric.lFL.{v}
  obtain ⟨ySU, aag, cQ, ySV⟩ :=
    ySE.{v}
  refine ⟨min yST ySU, lt_min hpos aag,
    (min_le_right _ _).trans cQ, ?_⟩
  intro ι N M _ _ _ _ _ _ _ _ _ _ _ _ hC a ha F yZ
    g D hD hcomplete hsec e he d7 p0 aBm w7 epsilon C hepsilon hle ae8
  let : Nonempty M := ⟨p0⟩
  have hscalar : ∃ B : ℝ, 4 ≤ B ∧ ∀ x : M, D.aF x ≤ B := by
    by_cases hcompact : Qg (univ : Set M)
    · obtain ⟨B, hB⟩ := hcompact.bddAbove_image
        hD.atH.continuous.continuousOn
      exact ⟨max 4 B, le_max_left _ _, fun x =>
        (hB (mem_image_of_mem _ (mem_univ x))).trans (le_max_right _ _)⟩
    have dEg (x : M) (hx : 4 < D.aF x) :
        ∃ N : d9 g, N.epsilon = epsilon ∧
          D.aF x ≤ max 1 C * D.aF N.center :=
      (ae8 x hx).resolve_right hcompact
    by_cases erO : D.bR0
    · obtain ⟨rho, jD, hfloor⟩ := mo M g D hcomplete erO
        epsilon hepsilon (hle.trans (min_le_left _ _))
      refine ⟨max 4 (max 1 C * rho ^ (-2 : ℝ)), le_max_left _ _, ?_⟩
      intro x
      by_cases hx : 4 < D.aF x
      · obtain ⟨N, hN, hratio⟩ := dEg x hx
        have hcenter : 0 < D.aF N.center := by
          rw [D.aMm N.connection]
          exact N.aiy
        have jg : N.scale = D.aF N.center ^ (-1 / 2 : ℝ) := by
          rw [D.aMm N.connection]
          exact N.aye
        have ach : D.aF N.center ≤ rho ^ (-2 : ℝ) := by
          calc
            D.aF N.center = N.scale ^ (-2 : ℝ) := by
              rw [jg, ← Real.rpow_mul hcenter.le]
              norm_num
            _ ≤ rho ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos jD (hfloor N hN) (by norm_num)
        exact (hratio.trans (mul_le_mul_of_nonneg_left ach
          (zero_le_one.trans (le_max_left _ _)))).trans (le_max_right _ _)
      · exact (le_of_not_gt hx).trans (le_max_left _ _)
    by_cases nW : ∀ x : M, D.aF x ≤ 4
    · exact ⟨4, le_rfl, nW⟩
    push Not at nW
    obtain ⟨q, hq⟩ := nW
    obtain ⟨b9, ach, _⟩ := dEg q hq
    unfold aO.bR0 at erO
    push Not at erO
    obtain ⟨x, v1, v2, hv1, hv2, horth, hzero⟩ := erO
    have hzero' : D.jW x v1 v2 v1 v2 = 0 := by
      have hle' : D.jW x v1 v2 v1 v2 ≤ 0 := by
        simpa only [aO.oH, hv1, hv2, horth,
          one_mul, zero_pow (by decide : 2 ≠ 0), sub_zero, div_one] using hzero
      exact le_antisymm hle' (hsec x v1 v2)
    obtain ⟨hdim, hlocal⟩ := ySW
      hC a ha F yZ D e he d7 p0 aBm x v1 v2 hv1 hv2 horth hzero'
      (w7 x)
    obtain ⟨B, _, hB, _⟩ := ySV D hD hcomplete hsec hdim hlocal b9
      (ach ▸ hle.trans (min_le_right _ _))
    exact ⟨max 4 B, le_max_left _ _, fun y =>
      ((le_abs_self _).trans (hB y)).trans (le_max_right _ _)⟩
  obtain ⟨B, hB, hscalar⟩ := hscalar
  refine ⟨B, hB, hscalar, ?_⟩
  intro x
  have asM : 0 ≤ D.a1j x := by
    apply Real.sInf_nonneg
    rintro k ⟨v1, v2, _, rfl⟩
    exact hsec x v1 v2
  have aDz : D.agn x = 0 := max_eq_right (neg_nonpos.mpr asM)
  apply mfR D hD x (by linarith)
    (hscalar x)
  rw [aDz]
  linarith
end PoincareMT.M30
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
theorem wbV
    (P : aXn.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ kappa : ℝ, 0 < kappa → ∀ C₀ : ℝ, 0 < C₀ →
        ∃ C : ℝ, 0 < C ∧
          ∀ {S : ami kappa}
            {G : aFe S}
            {e : ∀ j, aGJ
              (source := S.term (G.subsequence j)) (target := G.limit)
              (Iic 0 ×ˢ G.exhaustion j)},
            aqw G e →
            (∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
              ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2) →
            ∀ A : nJ (G.limit.flow.flow.metric 0),
              A.epsilon ≤ l8 → A.aan ≤ C₀ →
              (∀ᶠ k in atTop, acF A.epsilon 0 (fun z v w ↦
                ((S.term (G.subsequence k)).flow.flow.connection 0).aF
                  ((e k).toFun (0, A.j9.center)).2 *
                oP ((S.term (G.subsequence k)).flow.flow.metric 0)
                  (G.aWz e A.j9 A.epsilon k) z v w)) →
              (∀ᶠ k in atTop, acF A.epsilon 0 (fun z v w ↦
                ((S.term (G.subsequence k)).flow.flow.connection 0).aF
                  ((e k).toFun (0, A.tZ.center)).2 *
                oP ((S.term (G.subsequence k)).flow.flow.metric 0)
                  (G.aWz e A.tZ A.epsilon k) z v w)) →
              ∀ᶠ k in atTop,
                ∃ B : nJ ((S.term (G.subsequence k)).flow.flow.metric 0),
                  B.epsilon = A.epsilon ∧ B.aan = C ∧
                  B.carrier = (fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier ∧
                  B.core = (fun x ↦ ((e k).toFun (0, x)).2) '' A.core ∧
                  B.vQ = (fun x ↦ ((e k).toFun (0, x)).2) '' A.vQ ∧
                  B.aa4 = (fun x ↦ ((e k).toFun (0, x)).2) '' A.aa4 ∧
                  B.aqJ = A.aqJ ∧
                  B.connection = (S.term (G.subsequence k)).flow.flow.connection 0 := by
  obtain ⟨D, hD, cZ0⟩ := wbW P
  obtain ⟨l8, aIk, cQ, lEm⟩ :=
    wbX P
  refine ⟨l8, aIk, cQ, ?_⟩
  intro kappa aaS C₀ hC₀
  obtain ⟨V, hV, lP⟩ := lEm kappa aaS
  let C := max (4 * C₀) (max D V)
  have lEn : 4 * C₀ ≤ C := le_max_left _ _
  have hDC : D ≤ C := (le_max_left D V).trans (le_max_right _ _)
  have hVC : V ≤ C := (le_max_right D V).trans (le_max_right _ _)
  have hC : 0 < C := (mul_pos (by norm_num) hC₀).trans_le lEn
  refine ⟨C, hC, ?_⟩
  intro S G e hconv nT A hepsilon cSv eak eam
  have hAC : A.aan ≤ C := by linarith
  have lEo : 4 * A.aan ≤ C := by linarith
  have kF : A.epsilon < 1 / 2 := by linarith [A.aBZ]
  have hcompact := A.djY (G.limit.flow.complete 0 le_rfl)
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  have hsup := (hconv.jKW nT A).eventually (lt_mem_nhds A.c1T)
  filter_upwards [eventually_ge_atTop j, eak, eam,
    hconv.jKX nT A.j9,
    hconv.jKX nT A.tZ,
    hconv.pdb nT A,
    hconv.pdc nT A,
    hconv.pdd nT A,
    lP hconv nT A hepsilon, hsup]
    with k hk eak eam fST fSU hscalar hdiam hvol lEp hsup
  let E := (e k).baT (mem_Iic.mpr le_rfl) (G.ae9 k)
  let g := (S.term (G.subsequence k)).flow.flow.metric 0
  let fSV := (S.term (G.subsequence k)).flow.flow.connection 0
  have fSW : A.carrier ⊆ G.exhaustion k :=
    subset_closure.trans (hj.trans (hmono hk))
  have hA : A.carrier ⊆ E.source := fSW
  have hE : Qi (𝓡 3) (𝓡 3) ∞ E E.source :=
    (e k).gCY (mem_Iic.mpr le_rfl) (G.ae9 k)
  have hEi : Qi (𝓡 3) (𝓡 3) ∞ E.symm E.target :=
    (e k).gCZ (mem_Iic.mpr le_rfl) (G.ae9 k)
  have fSX := A.aoh.trans fSW
  have inK := A.aEz.trans fSW
  have eao : (G.aWz e A.j9 A.epsilon k).source =
      univ ×ˢ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [A.afa, d9.acG] using
      G.fSY e A.j9 k fSX
  have fSZ : (G.aWz e A.tZ A.epsilon k).source =
      univ ×ˢ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [A.aA0, d9.acG] using
      G.fSY e A.tZ k inK
  let a5K := G.dcs e A.j9 A.epsilon_pos kF k
    eao fST eak
  let dpd := G.dcs e A.tZ A.epsilon_pos kF k
    fSZ fSU eam
  have dTk : a5K.carrier = E '' A.j9.carrier :=
    G.inL e A.j9 A.epsilon_pos kF k
      eao fST eak A.afa fSX
  have inM : dpd.carrier = E '' A.tZ.carrier :=
    G.inL e A.tZ A.epsilon_pos kF k
      fSZ fSU eam A.aA0 inK
  have fS0 : dpd.lK = E '' A.tZ.lK :=
    G.lEq e A.tZ A.epsilon_pos kF k
      fSZ fSU eam
  have lEr : a5K.region (-A.epsilon⁻¹) (-A.epsilon⁻¹ / 2) =
      E '' A.j9.region (-A.epsilon⁻¹) (-A.epsilon⁻¹ / 2) :=
    G.lEs e A.j9 A.epsilon_pos kF k
      eao fST eak A.afa fSX _ _
  obtain ⟨radius, aao, lower, jG, lEt⟩ := lEp
  have cBv : E '' A.core ⊆ E '' A.vQ := image_mono A.aUF
  obtain ⟨awQ, ay2⟩ :=
    cZ0 (S.term (G.subsequence k)).flow 0 C (E '' A.carrier) le_rfl hDC
  have fSC : aog g (E '' A.carrier) <
      ENNReal.ofReal (C * aem g fSV (E '' A.carrier) ^ (-1 / 2 : ℝ)) := by
    apply hdiam.trans_le
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right lEo
      (Real.rpow_nonneg hsup.le _))
  have fSD : m7 g (E '' A.carrier) <
      ENNReal.ofReal C *
        ENNReal.ofReal (aem g fSV (E '' A.carrier) ^ (-3 / 2 : ℝ)) :=
    hvol.trans_le (mul_le_mul' (ENNReal.ofReal_le_ofReal hAC) le_rfl)
  let B : nJ g := {
    epsilon := A.epsilon
    epsilon_pos := A.epsilon_pos
    aBZ := A.aBZ
    aan := C
    axN := hC
    carrier := E '' A.carrier
    rO := A.pde E hA
    vQ := E '' A.vQ
    aCB := A.pdg E hA
    core := E '' A.core
    aA1 := A.aA1.image E
    ar6 := A.pdh E hA
    puncture := A.puncture
    aqJ := A.aqJ
    aIN := A.lEu E hA hE hEi
    connection := fSV
    j9 := a5K
    afa := rfl
    aoh := by rw [dTk]; exact image_mono A.aoh
    baK := rfl
    al8 := by
      rw [dTk]
      exact A.pdi E hA
    aa4 := E '' A.aa4
    tZ := dpd
    aA0 := rfl
    aEz := by rw [inM]; exact image_mono A.aEz
    bq1 := rfl
    ar5 := by rw [fS0, ← A.ar5]
    a87 := by
      rw [dTk]
      exact A.pdj E hA
    aUy := by
      rw [lEr]
      exact A.pdk E hA
    aoY := image_mono A.aoY
    aFw := A.pdl E hA
    bdR := A.inN E hA hE hEi
    ahx := hscalar.1
    aPT := fSC
    aKj := ⟨hscalar.2.choose, hscalar.2.choose_spec.1.trans_le hAC,
      hscalar.2.choose_spec.2⟩
    aUB := fSD
    ajj := radius
    aOC := fun y hy ↦ (aao y (cBv hy)).1
    a28 := fun y hy ↦ (aao y (cBv hy)).2.1
    aZP := fun y hy ↦ (aao y (cBv hy)).2.2.1
    boL := fun y hy ↦ (aao y (cBv hy)).2.2.2.1
    bkV := ⟨lower, (inv_anti₀ hV hVC).trans_lt jG,
      fun y hy ↦ lEt y (cBv hy)⟩
    aND := awQ
    aUC := ay2 }
  exact ⟨B, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end aqw
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.measurableSpace d5.borelSpace
  d5.t2Space d5.t3Space d5.abd
  awl.connectedSpace
namespace aqw
theorem we1
    (P : aJL.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ kappa : ℝ, 0 < kappa → ∀ C₀ : ℝ, 0 < C₀ →
        ∃ C : ℝ, 0 < C ∧
          ∀ {S : ami kappa}
            {G : aFe S}
            {e : ∀ j, aGJ
              (source := S.term (G.subsequence j)) (target := G.limit)
              (Iic 0 ×ˢ G.exhaustion j)},
            aqw G e →
            (∀ k (t : ℝ), t ≤ 0 → ∀ x ∈ G.exhaustion k,
              ((e k).toFun (t, x)).2 = ((e k).toFun (0, x)).2) →
            ∀ A : nJ (G.limit.flow.flow.metric 0),
              A.epsilon ≤ l8 → A.aan ≤ C₀ →
              (∀ᶠ k in atTop, acF A.epsilon 0 (fun z v w ↦
                ((S.term (G.subsequence k)).flow.flow.connection 0).aF
                  ((e k).toFun (0, A.j9.center)).2 *
                oP ((S.term (G.subsequence k)).flow.flow.metric 0)
                  (G.aWz e A.j9 A.epsilon k) z v w)) →
              (∀ᶠ k in atTop, acF A.epsilon 0 (fun z v w ↦
                ((S.term (G.subsequence k)).flow.flow.connection 0).aF
                  ((e k).toFun (0, A.tZ.center)).2 *
                oP ((S.term (G.subsequence k)).flow.flow.metric 0)
                  (G.aWz e A.tZ A.epsilon k) z v w)) →
              ∀ᶠ k in atTop,
                ∃ B : nJ ((S.term (G.subsequence k)).flow.flow.metric 0),
                  B.epsilon = A.epsilon ∧ B.aan = C ∧
                  B.carrier = (fun x ↦ ((e k).toFun (0, x)).2) '' A.carrier ∧
                  B.core = (fun x ↦ ((e k).toFun (0, x)).2) '' A.core ∧
                  B.vQ = (fun x ↦ ((e k).toFun (0, x)).2) '' A.vQ ∧
                  B.aa4 = (fun x ↦ ((e k).toFun (0, x)).2) '' A.aa4 ∧
                  B.aqJ = A.aqJ ∧
                  B.connection = (S.term (G.subsequence k)).flow.flow.connection 0 := by
  obtain ⟨D, hD, cZ0⟩ := wez P
  obtain ⟨l8, aIk, cQ, lEm⟩ :=
    we0 P
  refine ⟨l8, aIk, cQ, ?_⟩
  intro kappa aaS C₀ hC₀
  obtain ⟨V, hV, lP⟩ := lEm kappa aaS
  let C := max (4 * C₀) (max D V)
  have lEn : 4 * C₀ ≤ C := le_max_left _ _
  have hDC : D ≤ C := (le_max_left D V).trans (le_max_right _ _)
  have hVC : V ≤ C := (le_max_right D V).trans (le_max_right _ _)
  have hC : 0 < C := (mul_pos (by norm_num) hC₀).trans_le lEn
  refine ⟨C, hC, ?_⟩
  intro S G e hconv nT A hepsilon cSv eak eam
  have hAC : A.aan ≤ C := by linarith
  have lEo : 4 * A.aan ≤ C := by linarith
  have kF : A.epsilon < 1 / 2 := by linarith [A.aBZ]
  have hcompact := A.djY (G.limit.flow.complete 0 le_rfl)
  obtain ⟨j, hj⟩ := G.aoZ hcompact
  have hmono : Monotone G.exhaustion := monotone_nat_of_le_succ G.aM9
  have hsup := (hconv.jKW nT A).eventually (lt_mem_nhds A.c1T)
  filter_upwards [eventually_ge_atTop j, eak, eam,
    hconv.jKX nT A.j9,
    hconv.jKX nT A.tZ,
    hconv.pdb nT A,
    hconv.pdc nT A,
    hconv.pdd nT A,
    lP hconv nT A hepsilon, hsup]
    with k hk eak eam fST fSU hscalar hdiam hvol lEp hsup
  let E := (e k).baT (mem_Iic.mpr le_rfl) (G.ae9 k)
  let g := (S.term (G.subsequence k)).flow.flow.metric 0
  let fSV := (S.term (G.subsequence k)).flow.flow.connection 0
  have fSW : A.carrier ⊆ G.exhaustion k :=
    subset_closure.trans (hj.trans (hmono hk))
  have hA : A.carrier ⊆ E.source := fSW
  have hE : Qi (𝓡 3) (𝓡 3) ∞ E E.source :=
    (e k).gCY (mem_Iic.mpr le_rfl) (G.ae9 k)
  have hEi : Qi (𝓡 3) (𝓡 3) ∞ E.symm E.target :=
    (e k).gCZ (mem_Iic.mpr le_rfl) (G.ae9 k)
  have fSX := A.aoh.trans fSW
  have inK := A.aEz.trans fSW
  have eao : (G.aWz e A.j9 A.epsilon k).source =
      univ ×ˢ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [A.afa, d9.acG] using
      G.fSY e A.j9 k fSX
  have fSZ : (G.aWz e A.tZ A.epsilon k).source =
      univ ×ˢ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹ := by
    simpa only [A.aA0, d9.acG] using
      G.fSY e A.tZ k inK
  let a5K := G.dcs e A.j9 A.epsilon_pos kF k
    eao fST eak
  let dpd := G.dcs e A.tZ A.epsilon_pos kF k
    fSZ fSU eam
  have dTk : a5K.carrier = E '' A.j9.carrier :=
    G.inL e A.j9 A.epsilon_pos kF k
      eao fST eak A.afa fSX
  have inM : dpd.carrier = E '' A.tZ.carrier :=
    G.inL e A.tZ A.epsilon_pos kF k
      fSZ fSU eam A.aA0 inK
  have fS0 : dpd.lK = E '' A.tZ.lK :=
    G.lEq e A.tZ A.epsilon_pos kF k
      fSZ fSU eam
  have lEr : a5K.region (-A.epsilon⁻¹) (-A.epsilon⁻¹ / 2) =
      E '' A.j9.region (-A.epsilon⁻¹) (-A.epsilon⁻¹ / 2) :=
    G.lEs e A.j9 A.epsilon_pos kF k
      eao fST eak A.afa fSX _ _
  obtain ⟨radius, aao, lower, jG, lEt⟩ := lEp
  have cBv : E '' A.core ⊆ E '' A.vQ := image_mono A.aUF
  obtain ⟨awQ, ay2⟩ :=
    cZ0 (S.term (G.subsequence k)).flow 0 C (E '' A.carrier) le_rfl hDC
  have fSC : aog g (E '' A.carrier) <
      ENNReal.ofReal (C * aem g fSV (E '' A.carrier) ^ (-1 / 2 : ℝ)) := by
    apply hdiam.trans_le
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right lEo
      (Real.rpow_nonneg hsup.le _))
  have fSD : m7 g (E '' A.carrier) <
      ENNReal.ofReal C *
        ENNReal.ofReal (aem g fSV (E '' A.carrier) ^ (-3 / 2 : ℝ)) :=
    hvol.trans_le (mul_le_mul' (ENNReal.ofReal_le_ofReal hAC) le_rfl)
  let B : nJ g := {
    epsilon := A.epsilon
    epsilon_pos := A.epsilon_pos
    aBZ := A.aBZ
    aan := C
    axN := hC
    carrier := E '' A.carrier
    rO := A.pde E hA
    vQ := E '' A.vQ
    aCB := A.pdg E hA
    core := E '' A.core
    aA1 := A.aA1.image E
    ar6 := A.pdh E hA
    puncture := A.puncture
    aqJ := A.aqJ
    aIN := A.lEu E hA hE hEi
    connection := fSV
    j9 := a5K
    afa := rfl
    aoh := by rw [dTk]; exact image_mono A.aoh
    baK := rfl
    al8 := by
      rw [dTk]
      exact A.pdi E hA
    aa4 := E '' A.aa4
    tZ := dpd
    aA0 := rfl
    aEz := by rw [inM]; exact image_mono A.aEz
    bq1 := rfl
    ar5 := by rw [fS0, ← A.ar5]
    a87 := by
      rw [dTk]
      exact A.pdj E hA
    aUy := by
      rw [lEr]
      exact A.pdk E hA
    aoY := image_mono A.aoY
    aFw := A.pdl E hA
    bdR := A.inN E hA hE hEi
    ahx := hscalar.1
    aPT := fSC
    aKj := ⟨hscalar.2.choose, hscalar.2.choose_spec.1.trans_le hAC,
      hscalar.2.choose_spec.2⟩
    aUB := fSD
    ajj := radius
    aOC := fun y hy ↦ (aao y (cBv hy)).1
    a28 := fun y hy ↦ (aao y (cBv hy)).2.1
    aZP := fun y hy ↦ (aao y (cBv hy)).2.2.1
    boL := fun y hy ↦ (aao y (cBv hy)).2.2.2.1
    bkV := ⟨lower, (inv_anti₀ hV hVC).trans_lt jG,
      fun y hy ↦ lEt y (cBv hy)⟩
    aND := awQ
    aUC := ay2 }
  exact ⟨B, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end aqw
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem jLn (N : d9 g) {x : M}
    (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hout : x ∉ N.carrier) {b : ℝ}
    (hb : b < N.epsilon⁻¹) : x ∈ closure (N.region b N.epsilon⁻¹) := by
  by_cases kF : b ≤ N.epsilon⁻¹ / 2
  · have hsub : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ N.region b N.epsilon⁻¹ :=
      fun _ hy => ⟨hy.1, kF.trans_lt hy.2.1, hy.2.2⟩
    exact closure_mono hsub hx
  have nW : -N.epsilon⁻¹ < N.epsilon⁻¹ / 2 := by
    linarith [inv_pos.mpr N.epsilon_pos]
  let K := N.cO '' (univ ×ˢ Icc (N.epsilon⁻¹ / 2) b)
  have hK : Qg K := N.aOz nW hb
  have hKsub : K ⊆ N.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    exact N.acj ⟨mem_univ _, nW.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
  have hcover : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆
      K ∪ N.region b N.epsilon⁻¹ := by
    intro y hy
    by_cases hby : b < (N.dD y).2
    · exact Or.inr ⟨hy.1, hby, hy.2.2⟩
    · exact Or.inl ⟨N.dD y,
        ⟨mem_univ _, hy.2.1.le, le_of_not_gt hby⟩,
        N.aif hy.1⟩
  have h := closure_mono hcover hx
  rw [closure_union, hK.isClosed.closure_eq] at h
  exact h.resolve_left (fun hy => hout (hKsub hy))
private theorem igL
    (N P : d9 g) {x : M} {σ : ℝ} (hσ : |σ| = 1)
    (hx : x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹))
    (hout : x ∉ N.carrier) (hxP : x ∈ P.lK)
    (aWY : ∀ (q : aZ) (a b : ℝ),
      a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
      b ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ → a ≤ b →
      (0.9 : ℝ) * (b - a) ≤ σ * ((P.dD (N.cO (q, b))).2 -
        (P.dD (N.cO (q, a))).2) ∧
      σ * ((P.dD (N.cO (q, b))).2 -
        (P.dD (N.cO (q, a))).2) ≤ (1.1 : ℝ) * (b - a))
    (aE5 : ∀ (q p : aZ) (a : ℝ),
      a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
      |(P.dD (N.cO (q, a))).2 -
        (P.dD (N.cO (p, a))).2| ≤ 5 * Real.pi)
    (q : aZ) {a : ℝ} (ha : a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹) :
    -(1.1 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤
        σ * (P.dD (N.cO (q, a))).2 ∧
      σ * (P.dD (N.cO (q, a))).2 ≤
        -(0.9 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi := by
  let f : M → ℝ := fun y => σ * (P.dD y).2
  let c := f (N.cO (q, a))
  have hcont : ContinuousAt f x := continuousAt_const.mul
    (P.afX.continuousOn.continuousAt
      (P.rO.mem_nhds (P.abQ hxP))).snd
  have hzero : f x = 0 := by
    obtain ⟨p, hp⟩ := P.bkT ▸ hxP
    have igM : (p, (0 : ℝ)) ∈ P.acG :=
      ⟨mem_univ _, neg_neg_of_pos (inv_pos.mpr P.epsilon_pos), inv_pos.mpr P.epsilon_pos⟩
    simp only [f, ← hp, P.aib igM, mul_zero]
  have hbounds (b : ℝ) (hab : a < b) (hb : b < N.epsilon⁻¹) :
      c + (0.9 : ℝ) * (b - a) - 5 * Real.pi ≤ 0 ∧
        0 ≤ c + (1.1 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi := by
    have bL9 := N.jLn hx hout hb
    have hpoint (y : M) (hy : y ∈ N.region b N.epsilon⁻¹) :
        c + (0.9 : ℝ) * (b - a) - 5 * Real.pi ≤ f y ∧
          f y ≤ c + (1.1 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi := by
      let z := N.dD y
      have hz : z.2 ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ :=
        ⟨ha.1.trans (hab.trans hy.2.1), hy.2.2⟩
      have hd := aWY z.1 a z.2 ha hz (hab.trans hy.2.1).le
      have ho : |σ * ((P.dD (N.cO (z.1, a))).2 -
          (P.dD (N.cO (q, a))).2)| ≤ 5 * Real.pi := by
        rw [abs_mul, hσ, one_mul]
        exact aE5 z.1 q a ha
      have hmap : N.cO (z.1, z.2) = y := N.aif hy.1
      rw [hmap] at hd
      obtain ⟨hol, hou⟩ := abs_le.mp ho
      dsimp [c, f]
      constructor <;> nlinarith [hy.2.1, hy.2.2]
    have hlo := ContinuousWithinAt.closure_le bL9 continuousWithinAt_const
      hcont.continuousWithinAt (fun y hy => (hpoint y hy).1)
    have hhi := ContinuousWithinAt.closure_le bL9 hcont.continuousWithinAt
      continuousWithinAt_const (fun y hy => (hpoint y hy).2)
    rw [hzero] at hlo hhi
    exact ⟨hlo, hhi⟩
  obtain ⟨b, hab, hb⟩ := exists_between ha.2
  have hlo := (hbounds b hab hb).2
  have j4 : c + (0.9 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤ 0 := by
    apply le_on_closure (s := Ioo a N.epsilon⁻¹)
      (f := fun b => c + (0.9 : ℝ) * (b - a) - 5 * Real.pi) (g := fun _ => (0 : ℝ))
      (fun b hb => (hbounds b hb.1 hb.2).1)
      (by fun_prop) continuousOn_const
    rw [closure_Ioo ha.2.ne]
    exact ⟨ha.2.le, le_rfl⟩
  change -(1.1 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤ c ∧
    c ≤ -(0.9 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi
  constructor <;> linarith
theorem lFC :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon = N.epsilon →
        ∀ x : M, x ∈ frontier N.carrier →
        x ∈ closure (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹) →
        x ∈ P.lK →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ (q : aZ) (a : ℝ), a ∈ Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹ →
            -(1.1 : ℝ) * (N.epsilon⁻¹ - a) - 5 * Real.pi ≤
                σ * (P.dD (N.cO (q, a))).2 ∧
              σ * (P.dD (N.cO (q, a))).2 ≤
                -(0.9 : ℝ) * (N.epsilon⁻¹ - a) + 5 * Real.pi := by
  obtain ⟨ε₁, hε₁, cQ, aor⟩ :=
    gDq.{u}
  obtain ⟨ε₂, hε₂, _, aAg⟩ := whj.{u}
  obtain ⟨ε₃, hε₃, _, mJ⟩ := pfn.{u}
  obtain ⟨ε₄, hε₄, _, lr6⟩ := whk.{u}
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)),
    (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hε heq x ag8 hx hxP
  have hN₁ := hε.trans (min_le_left _ _)
  have hN₂ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hN₃ := hε.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hN₄ := hε.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hr : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let S := Ioo (N.epsilon⁻¹ / 2) N.epsilon⁻¹
  have hdom : S ⊆ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro a ha
    exact ⟨by dsimp [S] at ha; linarith [ha.1], ha.2⟩
  have aiw := aor N P hN₁ heq ⟨x, hx, hxP⟩
  have hmem (q : aZ) (a : ℝ) (ha : a ∈ S) :
      N.cO (q, a) ∈ P.carrier := by
    apply aiw
    apply subset_closure
    have hqa : (q, a) ∈ N.acG := ⟨mem_univ _, hdom ha⟩
    refine ⟨N.acj hqa, ?_⟩
    simpa only [N.aib hqa, S, mem_Ioo] using ha
  have aWY (q : aZ) (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :=
    (mJ P N (heq ▸ hN₃) hN₃ q S isPreconnected_Ioo hdom (hmem q)).2 a ha b hb hab
  have aE5 (q p : aZ) (a : ℝ) (ha : a ∈ S) :=
    lr6 P N (heq ▸ hN₄) hN₄ (hdom ha) (fun q => hmem q a ha) q p
  have hnontrivial : ∃ a ∈ S, ∃ b ∈ S, a < b := by
    refine ⟨3 * N.epsilon⁻¹ / 4, ?_, 7 * N.epsilon⁻¹ / 8, ?_, ?_⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · linarith
  have hout : x ∉ N.carrier := (N.rO.frontier_eq ▸ ag8).2
  rcases aAg P N (heq ▸ hN₂) hN₂ S isPreconnected_Ioo hdom hmem hnontrivial with
    hmono | hanti
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro q a ha
    refine igL N P (σ := 1)
      (by norm_num) hx hout hxP ?_ aE5 q ha
    intro p a b ha hb hab
    have hd := aWY p a b ha hb hab
    have hnonneg := sub_nonneg.mpr ((hmono p).monotoneOn ha hb hab)
    simpa only [abs_of_nonneg hnonneg, one_mul] using hd
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro q a ha
    refine igL N P (σ := -1)
      (by norm_num) hx hout hxP ?_ aE5 q ha
    intro p a b ha hb hab
    have hd := aWY p a b ha hb hab
    have atw := sub_nonpos.mpr ((hanti p).antitoneOn ha hb hab)
    simpa only [abs_of_nonpos atw, neg_one_mul] using hd
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem whv :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon ≤ ε₀ →
        ∀ (q : aZ) {t₀ v δ : ℝ}, (v = 1 ∨ v = -1) → 0 < δ →
          MapsTo (fun s => P.cO (q, t₀ + v * s)) (Icc 0 δ) N.carrier →
          (N.dD (P.cO (q, t₀ + v * δ))).2 <
            (N.dD (P.cO (q, t₀))).2 →
          ∀ {L : ℝ}, 0 ≤ L →
            (∀ s ∈ Icc 0 (max δ L), t₀ + v * s ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹) →
            MapsTo (fun s => P.cO (q, t₀ + v * s)) (Icc 0 L) N.carrier →
            ∀ s ∈ Icc 0 L,
              (-1.1 : ℝ) ≤ v * deriv
                (fun t => (N.dD (P.cO (q, t))).2) (t₀ + v * s) ∧
              v * deriv (fun t => (N.dD (P.cO (q, t))).2)
                (t₀ + v * s) ≤ (-0.9 : ℝ) := by
  obtain ⟨ε₀, hε₀, cQ, hbounds⟩ := whu.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP q t₀ v δ hv hδ fPg aqD L _ hdom hprefix
  let S := (fun s : ℝ => t₀ + v * s) '' Icc 0 (max δ L)
  let f := fun t : ℝ => (N.dD (P.cO (q, t))).2
  have hS : IsPreconnected S := isPreconnected_Icc.image _
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have eMK : S ⊆ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ := by
    rintro _ ⟨s, hs, rfl⟩
    exact hdom s hs
  have lsd : ∀ t ∈ S, P.cO (q, t) ∈ N.carrier := by
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total δ L with hle | hle
    · exact hprefix ⟨hs.1, hs.2.trans (max_eq_right hle).le⟩
    · exact fPg ⟨hs.1, hs.2.trans (max_eq_left hle).le⟩
  have hzero : t₀ ∈ S := by
    refine ⟨0, ⟨le_rfl, hδ.le.trans (le_max_left _ _)⟩, ?_⟩
    simp only [mul_zero, add_zero]
  have hdelta : t₀ + v * δ ∈ S :=
    ⟨δ, ⟨hδ.le, le_max_left _ _⟩, rfl⟩
  have hmem {s : ℝ} (hs : s ∈ Icc 0 L) : t₀ + v * s ∈ S :=
    ⟨s, ⟨hs.1, hs.2.trans (le_max_right _ _)⟩, rfl⟩
  have bj3 := hbounds N P hN hP q S hS eMK lsd
  change f (t₀ + v * δ) < f t₀ at aqD
  rcases hv with rfl | rfl
  · have horder : t₀ < t₀ + 1 * δ := by linarith
    have hsign : 0 < (-1 : ℝ) * (f (t₀ + 1 * δ) - f t₀) := by linarith
    intro s hs
    have hb := bj3 t₀ hzero (t₀ + 1 * δ) hdelta horder (-1) (Or.inr rfl) hsign
      (t₀ + 1 * s) (hmem hs)
    change (0.9 : ℝ) ≤ -1 * deriv f (t₀ + 1 * s) ∧
      -1 * deriv f (t₀ + 1 * s) ≤ (1.1 : ℝ) at hb
    change (-1.1 : ℝ) ≤ 1 * deriv f (t₀ + 1 * s) ∧
      1 * deriv f (t₀ + 1 * s) ≤ (-0.9 : ℝ)
    constructor <;> linarith [hb.1, hb.2]
  · have horder : t₀ + (-1) * δ < t₀ := by linarith
    have hsign : 0 < (1 : ℝ) * (f t₀ - f (t₀ + (-1) * δ)) := by linarith
    intro s hs
    have hb := bj3 (t₀ + (-1) * δ) hdelta t₀ hzero horder 1 (Or.inl rfl) hsign
      (t₀ + (-1) * s) (hmem hs)
    change (0.9 : ℝ) ≤ 1 * deriv f (t₀ + (-1) * s) ∧
      1 * deriv f (t₀ + (-1) * s) ≤ (1.1 : ℝ) at hb
    change (-1.1 : ℝ) ≤ (-1) * deriv f (t₀ + (-1) * s) ∧
      (-1) * deriv f (t₀ + (-1) * s) ≤ (-0.9 : ℝ)
    constructor <;> linarith [hb.1, hb.2]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem va4 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
      let L := epsilon⁻¹
      ∃ (e : ℤ → OpenPartialHomeomorph e8 M)
        (A : ℤ → Diffeomorph (𝓡 2) (𝓡 2)
          aZ aZ ∞)
        (D : ℤ → Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
          ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞)
        (m p : ℤ → aZ → ℝ),
        (∀ i ∈ C.shape.active,
          (e i).source = univ ×ˢ Ioo (-L) L ∧
          (e i).target = (C.b9 i).carrier ∧
          ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i)
            (univ ×ˢ Ioo (-L) L) ∧
          ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm
            (C.b9 i).carrier ∧
          (∀ z ∈ univ ×ˢ Ioo (-L) L,
            ((C.b9 i).dD (e i z)).2 = z.2) ∧
          (∀ x ∈ (C.b9 i).carrier,
            ((e i).symm x).2 = ((C.b9 i).dD x).2) ∧
          (∀ z ∈ univ ×ˢ Ioo (-L) L, z.2 ≤ 5 * L / 8 →
            e i z = (C.b9 i).cO z) ∧
          (∀ x ∈ (C.b9 i).carrier,
            ((C.b9 i).dD x).2 ≤ 5 * L / 8 →
              (e i).symm x = (C.b9 i).dD x)) ∧
        (∀ i : ℤ, ∀ z : e8, (D i z).1 = A i z.1) ∧
        (∀ i : ℤ, ∀ q : aZ,
          StrictMono (fun s : ℝ => (D i (q, s)).2)) ∧
        (∀ i : ℤ, ∀ q : aZ,
          m i q < -(3 * L / 16) ∧ p i q < -(9 * L / 32)) ∧
        (∀ i : ℤ, ∀ q : aZ, ∀ s : ℝ,
          s ≤ 11 * L / 16 → D i (q, s) = (A i q, s + m i q)) ∧
        (∀ i : ℤ, ∀ q : aZ, ∀ s : ℝ,
          13 * L / 16 ≤ s → D i (q, s) = (A i q, s + p i q)) ∧
        (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
          ∀ z : e8,
            z.2 ∈ Icc (23 * L / 32) (25 * L / 32) →
              D i z ∈ univ ×ˢ Ioo (-L) (L / 2) ∧
              D i z = (e (i + 1)).symm (e i z) ∧
              e (i + 1) (D i z) = e i z) := by
  classical
  obtain ⟨oB, aqp, cgi, ier⟩ :=
    d9.oQf.{u}
  refine ⟨oB, aqp, cgi, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C hepsilon hsep
  let L : ℝ := epsilon⁻¹
  have aYS : 0 < epsilon := by
    obtain ⟨i, hi⟩ := C.aBj
    rw [← C.aaX i hi]
    exact (C.b9 i).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aYS
  let P : ℤ → OpenPartialHomeomorph e8 M → Prop := fun i e =>
    e.source = (C.b9 i).acG ∧ e.target = (C.b9 i).carrier ∧
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e (C.b9 i).acG ∧
    ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm (C.b9 i).carrier ∧
    (∀ z ∈ (C.b9 i).acG,
      ((C.b9 i).dD (e z)).2 = z.2) ∧
    (∀ x ∈ (C.b9 i).carrier,
      (e.symm x).2 = ((C.b9 i).dD x).2) ∧
    (∀ z ∈ (C.b9 i).acG, z.2 ≤ 5 * (C.b9 i).epsilon⁻¹ / 8 →
      e z = (C.b9 i).cO z) ∧
    (∀ x ∈ (C.b9 i).carrier,
      ((C.b9 i).dD x).2 ≤ 5 * (C.b9 i).epsilon⁻¹ / 8 →
        e.symm x = (C.b9 i).dD x)
  have abp (i : ℤ) :
      ∃ (A : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
        (e : OpenPartialHomeomorph e8 M), P i e ∧
        (i ∈ C.shape.active → i + 1 ∈ C.shape.active →
          ∀ z : e8, z.2 ∈ Icc (11 * L / 16) (13 * L / 16) →
            e z ∈ (C.b9 (i + 1)).carrier ∧
              ((C.b9 (i + 1)).dD (e z)).1 = A z.1) := by
    by_cases hi : i ∈ C.shape.active ∧ i + 1 ∈ C.shape.active
    · have cQ : (C.b9 i).epsilon ≤ oB := by
        simpa only [C.aaX i hi.1] using hepsilon
      have aEn : (C.b9 (i + 1)).epsilon ≤ oB := by
        simpa only [C.aaX (i + 1) hi.2] using hepsilon
      have aiw : (C.b9 i).region ((C.b9 i).epsilon⁻¹ / 2)
          (C.b9 i).epsilon⁻¹ ⊆ (C.b9 (i + 1)).carrier := by
        simpa only [C.aaX i hi.1] using (C.aBY i hi.1 hi.2).1
      obtain ⟨A, e, hes, het, he, hei, hh, hhi, hlo, hli, _, sW, _⟩ :=
        ier (C.b9 i) (C.b9 (i + 1)) cQ aEn aiw
      refine ⟨A, e, ⟨hes, het, he, hei, hh, hhi, hlo, hli⟩, ?_⟩
      intro _ _ z hz
      exact sW z (by simpa only [C.aaX i hi.1] using hz)
    · refine ⟨Diffeomorph.refl (𝓡 2) aZ ∞,
        (C.b9 i).aMz, ?_, ?_⟩
      · refine ⟨rfl, rfl, (C.b9 i).acz,
          (C.b9 i).afX, ?_, ?_, ?_, ?_⟩
        · intro z hz
          exact congrArg Prod.snd ((C.b9 i).aib hz)
        · intro x _
          rfl
        · intro z _ _
          rfl
        · intro x _ _
          rfl
      · intro hi0 hi1
        exact (hi ⟨hi0, hi1⟩).elim
  choose A e he sW using abp
  have hleft : 11 * L / 16 < 23 * L / 32 := by linarith
  have hab : 23 * L / 32 < 25 * L / 32 := by linarith
  have hright : 25 * L / 32 < 13 * L / 16 := by linarith
  obtain ⟨rho, jD, lmP, hrange, hagree, gxR, iet, ieu⟩ :=
    Real.lmQ hleft hab hright
  have bW0 (i : ℤ) :
      ∃ (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          e8 e8 ∞)
        (m p : aZ → ℝ),
        (∀ z : e8, (D z).1 = A i z.1) ∧
        (∀ q : aZ, StrictMono (fun s : ℝ => (D (q, s)).2)) ∧
        (∀ q : aZ, m q < -(3 * L / 16) ∧ p q < -(9 * L / 32)) ∧
        (∀ q : aZ, ∀ s : ℝ,
          s ≤ 11 * L / 16 → D (q, s) = (A i q, s + m q)) ∧
        (∀ q : aZ, ∀ s : ℝ,
          13 * L / 16 ≤ s → D (q, s) = (A i q, s + p q)) ∧
        (i ∈ C.shape.active → i + 1 ∈ C.shape.active →
          ∀ z : e8, z.2 ∈ Icc (23 * L / 32) (25 * L / 32) →
            D z ∈ univ ×ˢ Ioo (-L) (L / 2) ∧
            D z = (e (i + 1)).symm (e i z) ∧ e (i + 1) (D z) = e i z) := by
    by_cases hi : i ∈ C.shape.active ∧ i + 1 ∈ C.shape.active
    · have hqi := he i
      have hqj := he (i + 1)
      dsimp only [P] at hqi hqj
      obtain ⟨hes, het, d71, d72, heh, _, _, _⟩ := hqi
      obtain ⟨iev, fN9, lmR, lmS, lmT, _, _, lmU⟩ := hqj
      have hclosed (z : e8)
          (hz : z.2 ∈ Icc (11 * L / 16) (13 * L / 16)) :
          z ∈ (C.b9 i).acG := by
        change z ∈ univ ×ˢ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹
        rw [C.aaX i hi.1]
        exact ⟨mem_univ _, by linarith [hz.1], by linarith [hz.2]⟩
      have fO (z : e8)
          (hz : z.2 ∈ Icc (11 * L / 16) (13 * L / 16)) :
          ((e (i + 1)).symm (e i z)).1 = A i z.1 := by
        have hb := sW i hi.1 hi.2 z hz
        have hold : e i z ∈ (C.b9 i).carrier :=
          het ▸ (e i).map_source (hes.symm ▸ hclosed z hz)
        have ju := (C.aGi i hi.1 hi.2 ⟨hold, hb.1⟩).2.2.2
        have nW : ((C.b9 (i + 1)).dD (e i z)).2 ≤
            5 * (C.b9 (i + 1)).epsilon⁻¹ / 8 := by
          rw [C.aaX (i + 1) hi.2]
          change ((C.b9 (i + 1)).dD (e i z)).2 ≤ 5 * L / 8
          linarith
        rw [lmU _ hb.1 nW]
        exact hb.2
      have aiw : (C.b9 i).region ((C.b9 i).epsilon⁻¹ / 2)
          (C.b9 i).epsilon⁻¹ ⊆ (C.b9 (i + 1)).carrier := by
        simpa only [C.aaX i hi.1] using (C.aBY i hi.1 hi.2).1
      have adq : (C.b9 i).carrier ∩ (C.b9 (i + 1)).carrier ⊆
          (C.b9 i).region (-(C.b9 i).epsilon⁻¹ / 2) (C.b9 i).epsilon⁻¹ ∩
            (C.b9 (i + 1)).region (-(C.b9 (i + 1)).epsilon⁻¹)
              ((C.b9 (i + 1)).epsilon⁻¹ / 2) := by
        simpa only [C.aaX i hi.1, C.aaX (i + 1) hi.2] using
          C.aGi i hi.1 hi.2
      have ha0 : (C.b9 i).epsilon⁻¹ / 2 < 11 * L / 16 := by
        rw [C.aaX i hi.1]
        change L / 2 < 11 * L / 16
        linarith
      have hb0 : 13 * L / 16 < (C.b9 i).epsilon⁻¹ := by
        rw [C.aaX i hi.1]
        change 13 * L / 16 < L
        linarith
      obtain ⟨r7, _, hh, bxO, _⟩ :=
        (C.b9 i).vbs (C.b9 (i + 1)) (hsep i hi.1)
          aiw adq (e i) (e (i + 1)) (A i) hes het iev fN9
          d71 d72 lmR lmS heh lmT ha0 (by linarith : 11 * L / 16 < 13 * L / 16)
          hb0 fO
      let h : e8 → ℝ := fun z => ((e (i + 1)).symm (e i z)).2
      have hbound (q : aZ) (s : ℝ)
          (hs : s ∈ Icc (11 * L / 16) (13 * L / 16)) : h (q, s) ∈ Ioo (-L) (L / 2) := by
        have hq := (r7 s hs).2.1 (A i q)
        simpa only [Diffeomorph.symm_apply_apply, C.aaX (i + 1) hi.2] using hq
      obtain ⟨D, hD, _, aNG, hret, aec, aeB, _⟩ :=
        Diffeomorph.lmV (A i) h hleft hab hright
          hh bxO rho jD hrange hagree gxR iet ieu
      let m : aZ → ℝ := fun q => h (q, rho (11 * L / 16)) - rho (11 * L / 16)
      let p : aZ → ℝ := fun q => h (q, rho (13 * L / 16)) - rho (13 * L / 16)
      refine ⟨D, m, p, ?_, ?_, ?_, aec, aeB, ?_⟩
      · intro z
        exact congrArg Prod.fst (hD z)
      · intro q
        have hm := strictMono_of_deriv_pos (aNG q)
        simpa only [hD] using hm
      · intro q
        have hm := (hbound q (rho (11 * L / 16))
          ⟨(hrange _).1.le, (hrange _).2.le⟩).2
        have hp := (hbound q (rho (13 * L / 16))
          ⟨(hrange _).1.le, (hrange _).2.le⟩).2
        have cAE := (hrange (11 * L / 16)).1
        have ePj : 25 * L / 32 ≤ rho (13 * L / 16) := by
          have hmono := lmP hright.le
          rw [hagree ⟨hab.le, le_rfl⟩] at hmono
          exact hmono
        dsimp only [m, p]
        constructor <;> linarith
      · intro _ _ z hz
        have hz0 : z.2 ∈ Icc (11 * L / 16) (13 * L / 16) :=
          ⟨hleft.le.trans hz.1, hz.2.trans hright.le⟩
        have hpair : (e (i + 1)).symm (e i z) = (A i z.1, h z) :=
          Prod.ext (fO z hz0) rfl
        have ht : D z = (e (i + 1)).symm (e i z) :=
          (hret z hz).1.trans hpair.symm
        refine ⟨?_, ht, ?_⟩
        · rw [ht]
          exact ⟨mem_univ _, hbound z.1 z.2 hz0⟩
        · rw [ht]
          exact (e (i + 1)).right_inv (fN9.symm ▸ (sW i hi.1 hi.2 z hz0).1)
    · let f : e8 → ℝ := fun z => z.2 - L / 2
      have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f :=
        (contDiff_id.sub contDiff_const).comp_contMDiff contMDiff_snd
      have hpos (q : aZ) (s : ℝ) :
          0 < deriv (fun r : ℝ => f (q, r)) s := by
        change 0 < deriv (fun r : ℝ => r - L / 2) s
        have hd : deriv (fun r : ℝ => r - L / 2) s = 1 :=
          ((hasDerivAt_id s).sub_const (L / 2)).deriv
        rw [hd]
        norm_num
      have hsurj (q : aZ) : Function.Surjective (fun s : ℝ => f (q, s)) := by
        intro s
        exact ⟨s + L / 2, by dsimp [f]; ring⟩
      obtain ⟨D, hD, _⟩ := Diffeomorph.iew (A i) f hf hpos hsurj
      refine ⟨D, fun _ => -(L / 2), fun _ => -(L / 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z
        exact congrArg Prod.fst (hD z)
      · intro q s t hst
        simpa only [hD, f] using sub_lt_sub_right hst (L / 2)
      · intro q
        constructor <;> linarith
      · intro q s _
        simpa only [f, sub_eq_add_neg] using hD (q, s)
      · intro q s _
        simpa only [f, sub_eq_add_neg] using hD (q, s)
      · intro hi0 hi1
        exact (hi ⟨hi0, hi1⟩).elim
  choose D m p hD using bW0
  refine ⟨e, A, D, m, p, ?_, fun i => (hD i).1, fun i => (hD i).2.1,
    fun i => (hD i).2.2.1, fun i => (hD i).2.2.2.1,
    fun i => (hD i).2.2.2.2.1, fun i => (hD i).2.2.2.2.2⟩
  intro i hi
  simpa only [P, d9.acG, C.aaX i hi] using he i
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.d9
theorem oQE :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (N N' : d9 g),
      N.epsilon ≤ oB → N'.epsilon = N.epsilon →
      N.IsSeparating →
      N'.center ∈ closure (N.region 0 N.epsilon⁻¹) →
      N'.center ∉ N.carrier →
      ∃ R : d9 g,
        (R = N' ∨ R = N'.reverse) ∧
        R.btt N' ∧
        N.center ≠ R.center ∧
        (N.carrier ∩ R.carrier).Nonempty ∧
        (N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ R.carrier ∧
          R.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆ N.carrier) ∧
        (N.carrier ∩ R.carrier ⊆
          N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
            R.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2)) ∧
        (∃ s ∈ Ioo (-N.epsilon⁻¹) 0,
          Disjoint R.carrier (N.region (-N.epsilon⁻¹) s)) ∧
        (ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤
            g.edist N.center R.center ∧
          g.edist N.center R.center ≤
            ENNReal.ofReal ((1.01 : ℝ) * N.scale * N.epsilon⁻¹)) := by
  classical
  obtain ⟨bSK, hP, jBU, aAg⟩ := gxT.{u}
  obtain ⟨bFO, hF, _, cW⟩ := lmX.{u}
  obtain ⟨avU, hS, _, jg⟩ :=
    b1i.{u} (α := 1 / 100) (by norm_num)
  let C := Real.sqrt 2 * (Real.pi + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hden : 0 < 1000 * (C + 1) := by positivity
  refine ⟨min bSK (min bFO (min avU (1 / (1000 * (C + 1))))),
    lt_min hP (lt_min hF (lt_min hS (div_pos zero_lt_one hden))),
    (min_le_left _ _).trans jBU, ?_⟩
  intro M _ _ _ _ _ _ g N N' hN hepsilon hsep hy aoF
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := N.epsilon⁻¹
  have hL : 0 < L := inv_pos.mpr N.epsilon_pos
  have hr : 0 < N.scale := N.iO
  have hNP : N.epsilon ≤ bSK := hN.trans (min_le_left _ _)
  have hNF : N.epsilon ≤ bFO :=
    hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNS : N.epsilon ≤ avU :=
    hN.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cQ : N.epsilon ≤ 1 / (1000 * (C + 1)) :=
    hN.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcap : N.epsilon ≤ 1 / 200 := hNP.trans jBU
  have hCL : C ≤ L / 1000 := by
    have h := (le_div_iff₀ hden).mp cQ
    have hCe : C * N.epsilon ≤ 1 / 1000 := by nlinarith [N.epsilon_pos]
    calc
      C ≤ (1 / 1000) / N.epsilon := (le_div_iff₀ N.epsilon_pos).mpr hCe
      _ = L / 1000 := by dsimp only [L]; ring
  have hb : (99 : ℝ) / 100 ≤ Real.sqrt (1 - N.epsilon) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp : Real.sqrt (1 + N.epsilon) ≤ (101 : ℝ) / 100 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  obtain ⟨R, f, atG, hf, hdom, bBU, r7⟩ :=
    aAg N N' hNP hepsilon hy aoF
  have heR : R.epsilon = N.epsilon := by
    rcases atG with rfl | rfl <;> exact hepsilon
  have hrR : R.scale = N'.scale := by rcases atG with rfl | rfl <;> rfl
  have hcR : R.center = N'.center := by rcases atG with rfl | rfl <;> rfl
  have huR : R.carrier = N'.carrier := by rcases atG with rfl | rfl <;> rfl
  have aeG : R.btt N' := by
    rcases atG with rfl | rfl
    · refine ⟨rfl, rfl, rfl, rfl, rfl, 1, Or.inl rfl, ?_⟩
      intro z _
      simp
    · refine ⟨rfl, rfl, rfl, rfl, rfl, -1, Or.inr rfl, ?_⟩
      intro z _
      change N'.cO (z.1, -z.2) = N'.cO (z.1, -1 * z.2)
      simp
  have hc' := (N'.aDr N'.center).mp N'.aay
  have hc := (R.aDr R.center).mp R.aay
  have hinter : (N.carrier ∩ N'.carrier).Nonempty := by
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hy N'.carrier N'.rO hc'.1
    exact ⟨z, hz.1, hz'⟩
  have hratio := (jg N N' hNS (by rw [hepsilon]; exact hNS) hinter).2
  have b5Z : (99 : ℝ) / 100 * N.scale ≤ R.scale := by
    rw [hrR]
    exact ((lt_div_iff₀ N.iO).mp
      (show (99 : ℝ) / 100 < N'.scale / N.scale by
        linarith [(abs_lt.mp hratio).1])).le
  have d74 : R.scale ≤ (101 : ℝ) / 100 * N.scale := by
    rw [hrR]
    exact ((div_lt_iff₀ N.iO).mp
      (show N'.scale / N.scale < (101 : ℝ) / 100 by
        linarith [(abs_lt.mp hratio).2])).le
  have c9h : (9801 : ℝ) / 10000 * N.scale ≤
      R.scale * Real.sqrt (1 - N.epsilon) := by
    calc
      _ = ((99 / 100) * N.scale) * (99 / 100) := by ring
      _ ≤ _ := mul_le_mul b5Z hb (by norm_num) R.iO.le
  have ePl : R.scale * Real.sqrt (1 + N.epsilon) ≤
      (10201 : ℝ) / 10000 * N.scale := by
    calc
      _ ≤ ((101 / 100) * N.scale) * (101 / 100) :=
        mul_le_mul d74 hp (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨a, b, ha, lmY, _, _, _, _, _, hcover⟩ :=
    N.es2 hsep
  obtain ⟨H, hH, lU, aec, aeB, _, hdist⟩ :=
    N.ePm hsep a b ha lmY
  have hout {x : M} (hxK : x ∈ connectedComponent N.center) (hx : x ∉ N.carrier) :
      H x = -L ∨ H x = L := by
    rw [← hcover] at hxK
    rcases hxK with (hxA | hxS) | hxB
    · exact Or.inl (aec x ⟨hxA, hx⟩)
    · exact False.elim (hx (N.abQ hxS))
    · exact Or.inr (aeB x ⟨hxB, hx⟩)
  have hyK : N'.center ∈ connectedComponent N.center :=
    closure_minimal (fun _ hx => N.a86 hx.1)
      isClosed_connectedComponent hy
  have hyH : H N'.center = L := by
    have aKe : N.region 0 N.epsilon⁻¹ ⊆ {x | 0 ≤ H x} := by
      intro x hx
      change 0 ≤ H x
      rw [lU x hx.1]
      exact hx.2.1.le
    have hypos : 0 ≤ H N'.center :=
      closure_minimal aKe (isClosed_le continuous_const hH) hy
    rcases hout hyK aoF with h | h
    · linarith
    · exact h
  have jBV : H R.center = L := by rw [hcR]; exact hyH
  have hRK : R.carrier ⊆ connectedComponent N.center := by
    intro x hx
    have hm := R.a86 hx
    rw [hcR, ← connectedComponent_eq hyK] at hm
    exact hm
  let t := 3 * L / 4
  have ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    change -L < t ∧ t < L
    dsimp only [t]
    constructor <;> linarith
  have oW : ∀ x ∈ R.carrier,
      H x = t ↔ x ∈ range (fun q : aZ => N.cO (q, t)) := by
    intro x hxR
    by_cases hx : x ∈ N.carrier
    · rw [lU x hx]
      constructor
      · intro hs
        refine ⟨(N.dD x).1, ?_⟩
        rw [← hs]
        exact N.an7 hx
      · rintro ⟨q, rfl⟩
        rw [N.aon (q, t) ht]
    · have hne : H x ≠ t := by
        rcases hout (hRK hxR) hx with h | h <;> dsimp only [t] <;> linarith
      refine iff_of_false hne ?_
      rintro ⟨q, hq⟩
      exact hx (hq ▸ N.acj ⟨mem_univ _, ht⟩)
  have abH : ∀ q, f q < 0 := by
    intro q
    have hq := (bBU q).2
    change f q < -(L / 5) at hq
    linarith
  have ao6 := N.oQF R H hH lU ht oW f hf.continuous
    hdom abH r7 (by rw [jBV]; dsimp only [t]; linarith)
  have bj3 (x : M) : ENNReal.ofReal
      ((99 : ℝ) / 100 * N.scale * |H x - L|) ≤ g.edist x R.center := by
    have hd := hdist x R.center
    rw [jBV] at hd
    apply (ENNReal.ofReal_le_ofReal ?_).trans hd
    calc
      _ = N.scale * (99 / 100) * |H x - L| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb N.iO.le) (abs_nonneg _)
  have j4 {x : M} (hx : x ∈ R.carrier) :
      g.edist x R.center ≤
        ENNReal.ofReal ((10211201 : ℝ) / 10000000 * N.scale * L) := by
    have hu := R.dnD hx hc.1
    rw [hc.2, zero_sub, abs_neg, heR] at hu
    have ju : |(R.dD x).2| ≤ L := by
      have hm := (abs_lt.mpr (R.aa3 x hx).2).le
      simpa only [heR] using hm
    apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
    change R.scale * Real.sqrt (1 + N.epsilon) *
      (|(R.dD x).2| + C) ≤ _
    calc
      _ ≤ ((10201 : ℝ) / 10000 * N.scale) * (|(R.dD x).2| + C) :=
        mul_le_mul_of_nonneg_right ePl (add_nonneg (abs_nonneg _) hC.le)
      _ ≤ ((10201 : ℝ) / 10000 * N.scale) * (L + L / 1000) :=
        mul_le_mul_of_nonneg_left (add_le_add ju hCL) (by positivity)
      _ = _ := by ring
  have dRp {x : M} (hx : x ∈ R.carrier) :
      ENNReal.ofReal ((9801 : ℝ) / 10000 * N.scale * |(R.dD x).2|) ≤
        g.edist x R.center := by
    have hdiff : R.aDE x - R.aDE R.center =
        -|(R.dD x).2| := by
      simp only [aDE, if_pos hx, if_pos hc.1, hc.2, abs_zero, sub_zero]
      ring
    have hd := R.ctK x R.center
    rw [hdiff, abs_neg, abs_abs, heR] at hd
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right c9h (abs_nonneg _))).trans hd
  have lmZ {x : M} (hx : x ∈ N.carrier)
      (tW : 3 * L / 4 < (N.dD x).2) :
      g.edist x R.center ≤ ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) := by
    rw [hcR]
    have hu := N.dRq hx hy aoF
    apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
    change N.scale * Real.sqrt (1 + N.epsilon) *
      (L - (N.dD x).2 + C) ≤ _
    calc
      _ ≤ N.scale * Real.sqrt (1 + N.epsilon) * (L / 4 + C) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg N.iO.le (Real.sqrt_nonneg _))
      _ ≤ N.scale * (101 / 100) * (L / 4 + C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp N.iO.le)
          (by positivity)
      _ ≤ N.scale * (101 / 100) * (L / 4 + L / 1000) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hCL) (by positivity)
      _ = _ := by ring
  have vby : R.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) ⊆ N.carrier := by
    intro x hx
    by_contra atQ
    have hbelow : (R.dD x).2 < f (R.dD x).1 := by
      have hfq := (bBU (R.dD x).1).1
      change -(3 * L / 10) < f (R.dD x).1 at hfq
      have hxh : (R.dD x).2 < -L / 2 := hx.2.2
      linarith
    have kH := (ao6 x hx.1).1.mpr hbelow
    have hxH : H x = -L := by
      rcases hout (hRK hx.1) atQ with h | h
      · exact h
      · dsimp only [t] at kH
        linarith
    have hd : ENNReal.ofReal ((198 : ℝ) / 100 * N.scale * L) ≤
        g.edist x R.center := by
      have hs := bj3 x
      rw [hxH, show -L - L = -(2 * L) by ring, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * L)] at hs
      convert hs using 1
      congr 1
      ring
    have hstrict : ENNReal.ofReal ((10211201 : ℝ) / 10000000 * N.scale * L) <
        ENNReal.ofReal ((198 : ℝ) / 100 * N.scale * L) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      nlinarith [mul_pos hr hL]
    exact (not_le_of_gt hstrict) (hd.trans (j4 hx.1))
  have adq : N.carrier ∩ R.carrier ⊆
      N.region (-N.epsilon⁻¹ / 2) N.epsilon⁻¹ ∩
        R.region (-N.epsilon⁻¹) (N.epsilon⁻¹ / 2) := by
    intro x hx
    have aFd : -L / 2 < (N.dD x).2 := by
      by_contra hn
      have ju : H x ≤ -L / 2 := by rw [lU x hx.1]; exact le_of_not_gt hn
      have o8 : 3 * L / 2 ≤ |H x - L| := by
        rw [abs_of_neg (by linarith : H x - L < 0)]
        linarith
      have hd : ENNReal.ofReal ((1485 : ℝ) / 1000 * N.scale * L) ≤
          g.edist x R.center := by
        apply (ENNReal.ofReal_le_ofReal ?_).trans (bj3 x)
        calc
          _ = ((99 : ℝ) / 100 * N.scale) * (3 * L / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left o8 (by positivity)
      have hstrict : ENNReal.ofReal ((10211201 : ℝ) / 10000000 * N.scale * L) <
          ENNReal.ofReal ((1485 : ℝ) / 1000 * N.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [mul_pos hr hL]
      exact (not_le_of_gt hstrict) (hd.trans (j4 hx.2))
    have hNew : (R.dD x).2 < L / 2 := by
      by_contra hn
      have ju : L / 2 ≤ (R.dD x).2 := le_of_not_gt hn
      have habove : f (R.dD x).1 < (R.dD x).2 :=
        (abH _).trans (by linarith)
      have kH := (ao6 x hx.2).2.mpr habove
      rw [lU x hx.1] at kH
      have hu := lmZ hx.1 kH
      have o8 : L / 2 ≤ |(R.dD x).2| :=
        ju.trans (le_abs_self _)
      have hd : ENNReal.ofReal ((49005 : ℝ) / 100000 * N.scale * L) ≤
          g.edist x R.center := by
        apply (ENNReal.ofReal_le_ofReal ?_).trans (dRp hx.2)
        calc
          _ = ((9801 : ℝ) / 10000 * N.scale) * (L / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left o8 (by positivity)
      have hstrict : ENNReal.ofReal ((25351 : ℝ) / 100000 * N.scale * L) <
          ENNReal.ofReal ((49005 : ℝ) / 100000 * N.scale * L) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        nlinarith [mul_pos hr hL]
      exact (not_le_of_gt hstrict) (hd.trans hu)
    refine ⟨⟨hx.1, aFd, (N.aa3 x hx.1).2.2⟩,
      hx.2, ?_, hNew⟩
    simpa only [heR] using (R.aa3 x hx.2).2.1
  have afW := cW N N' hNF hepsilon hy aoF
  refine ⟨R, atG, aeG, ?_, ?_, ?_, adq, ?_, ?_⟩
  · intro akf
    apply aoF
    rw [← hcR, ← akf]
    exact N.abQ N.aay
  · simpa only [huR] using hinter
  · refine ⟨?_, vby⟩
    rw [huR]
    exact afW.1
  · refine ⟨-L / 2, ⟨by linarith, by linarith⟩, Set.disjoint_left.mpr ?_⟩
    intro x hxR hxN
    have hh := (adq ⟨hxN.1, hxR⟩).1.2.1
    have hh' : (N.dD x).2 < -L / 2 := hxN.2.2
    exact (not_lt_of_ge hh.le) hh'
  · rw [hcR]
    exact afW.2
end PoincareMT.d9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem igF {h : ℝ → ℝ}
    (hd : DifferentiableAt ℝ h 0) (hz : h 0 = 0)
    {r : ℝ} (hr : 0 < r) (hp : ∀ t, 0 < t → t < r → 0 < h t) :
    0 ≤ deriv h 0 := by
  apply ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht htr
  have ht0 : 0 < t := ht
  have hht : 0 ≤ h t := (hp t ht0 htr).le
  simpa only [zero_add, hz, sub_zero, smul_eq_mul] using
    mul_nonneg (inv_nonneg.mpr ht0.le) hht
theorem vrJ :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} (A B : d9 g),
        A.epsilon ≤ ε₀ → B.epsilon ≤ ε₀ →
        ∀ s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹,
        (∀ q : aZ, B.cO (q, s) ∈ A.carrier) →
        ∀ f : aZ → ℝ,
        Qp (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
        (∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹) →
        range (fun q => A.cO (q, f q)) =
          range (fun q => B.cO (q, s)) →
        (∀ x ∈ A.carrier ∩ B.carrier,
          s < (B.dD x).2 ↔
            f (A.dD x).1 < (A.dD x).2) →
        ∃ (r : ℝ) (G : Diffeomorph CylModel CylModel
            e8 e8 ∞),
          0 < r ∧
          (∀ p : e8, (G p).2 ≤ 0 ↔ p.2 ≤ 0) ∧
          (∀ p : e8, (G p).2 = 0 ↔ p.2 = 0) ∧
          ∀ t : ℝ, |t| < r →
            s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
            (∀ q : aZ, B.cO (q, s + t) ∈ A.carrier) ∧
            ∀ q : aZ,
              G (q, t) =
                ((A.dD (B.cO (q, s + t))).1,
                  (A.dD (B.cO (q, s + t))).2 -
                    f (A.dD (B.cO (q, s + t))).1) := by
  obtain ⟨ε₀, hε₀, bvP, aC5⟩ := vrK.{u}
  refine ⟨ε₀, hε₀, bvP, ?_⟩
  intro M _ _ _ _ _ _ _ g A B hA hB s hs hc f hf hfd hrange kH
  obtain ⟨R, D, F, hR, hF, axY, ct1, _, bxg, hagree⟩ :=
    aC5 A B hA hB s hs hc
  let h : e8 → ℝ := fun p => (F p).2 - f p.1
  have hh : Qp CylModel 𝓘(ℝ, ℝ) ∞ h :=
    (contMDiff_snd.comp hF).sub (hf.comp contMDiff_fst)
  have hz (q : aZ) : h (q, 0) = 0 := by
    have ha := (hagree 0 (by simpa using hR)).2.2 q
    let z := (D.symm (q, 0)).1
    have hx : B.cO (z, s) ∈ range (fun q => A.cO (q, f q)) := by
      rw [hrange]
      exact mem_range_self z
    obtain ⟨v, hv⟩ := hx
    have hi := congrArg A.dD hv
    rw [A.aib ⟨mem_univ _, hfd v⟩] at hi
    have hFq : F (q, 0) = (v, f v) := by
      simp only [add_zero] at ha
      exact ha.trans hi.symm
    have hvq : v = q := by simpa only [hFq] using ct1 (q, 0)
    dsimp [h]
    rw [hFq, hvq]
    exact sub_self _
  have hp (q : aZ) : 0 < deriv (fun t : ℝ => h (q, t)) 0 := by
    have hdiff :=
      (((hh.comp ((contMDiff_const (c := q)).prodMk contMDiff_id)).contDiff).differentiable
        (by simp)) 0
    have hpos (t : ℝ) (ht0 : 0 < t) (htR : t < R) : 0 < h (q, t) := by
      obtain ⟨ht, hct, ha⟩ := hagree t (by rwa [abs_of_pos ht0])
      let z := (D.symm (q, t)).1
      let x := B.cO (z, s + t)
      have hxA : x ∈ A.carrier := hct z
      have hxB : x ∈ B.carrier := B.acj ⟨mem_univ _, ht⟩
      have hi : B.dD x = (z, s + t) :=
        B.aib ⟨mem_univ _, ht⟩
      have hlt := (kH x ⟨hxA, hxB⟩).mp (by rw [hi]; dsimp; linarith)
      have ha' : F (q, t) = A.dD x := ha q
      rw [← ha', ct1] at hlt
      exact sub_pos.mpr hlt
    have hn := igF hdiff (hz q) hR hpos
    have hdf := (((contMDiff_snd.comp hF).comp
      ((contMDiff_const (c := q)).prodMk contMDiff_id)).contDiff.differentiable (by simp)) 0
    have hd := (hdf.hasDerivAt.sub_const (f q)).deriv
    change deriv (fun t : ℝ => h (q, t)) 0 = deriv (fun t : ℝ => (F (q, t)).2) 0 at hd
    have hne : deriv (fun t : ℝ => h (q, t)) 0 ≠ 0 := hd ▸ bxg q
    exact lt_of_le_of_ne hn hne.symm
  obtain ⟨r, K, hr, dRS, a0F, e95, d8K, igG⟩ :=
    aOB.jD9 h hh hz hp
  refine ⟨min R r, D.trans K, lt_min hR hr, ?_, ?_, ?_⟩
  · intro p
    change (K (D p)).2 ≤ 0 ↔ p.2 ≤ 0
    rw [d8K, axY]
  · intro p
    have hzK := congrArg Prod.snd (a0F (D p).1)
    have cGo := (e95 (D p).1).injective.eq_iff
      (a := (D p).2) (b := 0)
    change (K (D p)).2 = (K ((D p).1, 0)).2 ↔ (D p).2 = 0 at cGo
    rw [hzK, axY] at cGo
    exact cGo
  · intro t ht
    obtain ⟨hts, hct, ha⟩ := hagree t (ht.trans_le (min_le_left _ _))
    refine ⟨hts, hct, ?_⟩
    intro q
    have hDp : D (q, t) = ((D (q, t)).1, t) := by
      apply Prod.ext
      · rfl
      · exact axY (q, t)
    have hFa := ha (D (q, t)).1
    rw [← hDp, D.symm_apply_apply] at hFa
    change K (D (q, t)) = _
    rw [hDp, igG _ _ (ht.trans_le (min_le_right _ _))]
    dsimp only [h]
    have fO : (D (q, t)).1 =
        (A.dD (B.cO (q, s + t))).1 := by
      rw [← hFa, ct1]
    rw [← hDp, hFa, fO]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
theorem vou :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (N P : d9 g), N.epsilon ≤ ε₀ → P.epsilon ≤ ε₀ →
        ∀ (q : aZ) {t₀ v δ : ℝ}, (v = 1 ∨ v = -1) → 0 < δ →
          MapsTo (fun s => P.cO (q, t₀ + v * s)) (Icc 0 δ) N.carrier →
          (N.dD (P.cO (q, t₀ + v * δ))).2 <
            (N.dD (P.cO (q, t₀))).2 →
          ∀ {L : ℝ}, 0 ≤ L →
            (∀ s ∈ Icc 0 (max δ L), t₀ + v * s ∈ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹) →
            MapsTo (fun s => P.cO (q, t₀ + v * s)) (Icc 0 L) N.carrier →
            ∀ s ∈ Icc 0 L,
              (-1.1 : ℝ) ≤ v * deriv
                (fun t => (N.dD (P.cO (q, t))).2) (t₀ + v * s) ∧
              v * deriv (fun t => (N.dD (P.cO (q, t))).2)
                (t₀ + v * s) ≤ (-0.9 : ℝ) := by
  obtain ⟨ε₀, hε₀, cQ, hbounds⟩ := vrN.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g N P hN hP q t₀ v δ hv hδ fPg aqD L _ hdom hprefix
  let S := (fun s : ℝ => t₀ + v * s) '' Icc 0 (max δ L)
  let f := fun t : ℝ => (N.dD (P.cO (q, t))).2
  have hS : IsPreconnected S := isPreconnected_Icc.image _
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  have eMK : S ⊆ Ioo (-P.epsilon⁻¹) P.epsilon⁻¹ := by
    rintro _ ⟨s, hs, rfl⟩
    exact hdom s hs
  have lsd : ∀ t ∈ S, P.cO (q, t) ∈ N.carrier := by
    rintro _ ⟨s, hs, rfl⟩
    rcases le_total δ L with hle | hle
    · exact hprefix ⟨hs.1, hs.2.trans (max_eq_right hle).le⟩
    · exact fPg ⟨hs.1, hs.2.trans (max_eq_left hle).le⟩
  have hzero : t₀ ∈ S := by
    refine ⟨0, ⟨le_rfl, hδ.le.trans (le_max_left _ _)⟩, ?_⟩
    simp only [mul_zero, add_zero]
  have hdelta : t₀ + v * δ ∈ S :=
    ⟨δ, ⟨hδ.le, le_max_left _ _⟩, rfl⟩
  have hmem {s : ℝ} (hs : s ∈ Icc 0 L) : t₀ + v * s ∈ S :=
    ⟨s, ⟨hs.1, hs.2.trans (le_max_right _ _)⟩, rfl⟩
  have bj3 := hbounds N P hN hP q S hS eMK lsd
  change f (t₀ + v * δ) < f t₀ at aqD
  rcases hv with rfl | rfl
  · have horder : t₀ < t₀ + 1 * δ := by linarith
    have hsign : 0 < (-1 : ℝ) * (f (t₀ + 1 * δ) - f t₀) := by linarith
    intro s hs
    have hb := bj3 t₀ hzero (t₀ + 1 * δ) hdelta horder (-1) (Or.inr rfl) hsign
      (t₀ + 1 * s) (hmem hs)
    change (0.9 : ℝ) ≤ -1 * deriv f (t₀ + 1 * s) ∧
      -1 * deriv f (t₀ + 1 * s) ≤ (1.1 : ℝ) at hb
    change (-1.1 : ℝ) ≤ 1 * deriv f (t₀ + 1 * s) ∧
      1 * deriv f (t₀ + 1 * s) ≤ (-0.9 : ℝ)
    constructor <;> linarith [hb.1, hb.2]
  · have horder : t₀ + (-1) * δ < t₀ := by linarith
    have hsign : 0 < (1 : ℝ) * (f t₀ - f (t₀ + (-1) * δ)) := by linarith
    intro s hs
    have hb := bj3 (t₀ + (-1) * δ) hdelta t₀ hzero horder 1 (Or.inl rfl) hsign
      (t₀ + (-1) * s) (hmem hs)
    change (0.9 : ℝ) ≤ 1 * deriv f (t₀ + (-1) * s) ∧
      1 * deriv f (t₀ + (-1) * s) ≤ (1.1 : ℝ) at hb
    change (-1.1 : ℝ) ≤ (-1) * deriv f (t₀ + (-1) * s) ∧
      (-1) * deriv f (t₀ + (-1) * s) ≤ (-0.9 : ℝ)
    constructor <;> linarith [hb.1, hb.2]
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ : ℝ} {x : G.Point} {E : acB G T x}
theorem o2p
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) (D : cmE G T τ x E H) :
    Qn (fun Z => bXh H (H.ahe Z) *
      D.jacobian Z) H.carrier :=
  ((vKD jo j5 H).comp H.dQ8
    (fun Z hZ => ⟨Z, hZ, rfl⟩)).mul (vKE D)
theorem jGy
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (H : alT G T τ x E) (D : cmE G T τ x E H)
    (hbound : ∀ Z ∈ H.carrier,
      bXh H (H.ahe Z) * D.jacobian Z ≤
        Real.rpow (2 : ℝ) (n : ℝ) *
          Real.exp (-G.e9.q8.inner x Z Z)) :
    IntegrableOn (fun Z => bXh H (H.ahe Z) *
      D.jacobian Z) H.carrier D.btp ∧
    IntegrableOn (bXh H) (H.ahe '' H.carrier)
      (m7 (G.slices (T - τ)).abN) ∧
    (∫ Z in H.carrier, bXh H (H.ahe Z) *
      D.jacobian Z ∂D.btp) =
      ∫ q in H.ahe '' H.carrier, bXh H q
        ∂m7 (G.slices (T - τ)).abN := by
  have hsource : IntegrableOn (fun Z => bXh H (H.ahe Z) *
      D.jacobian Z) H.carrier D.btp := by
    apply (vKx D).integrableOn.mono_nonneg
      ((o2p jo j5 H D).aestronglyMeasurable
        D.fNy)
    · exact Eventually.of_forall (fun Z => mul_nonneg
        (o2q H _) (D.lxt Z))
    · filter_upwards [ae_restrict_mem D.fNy] with Z hZ
      exact hbound Z hZ
  have aeF := D.idf (bXh H)
    (jGz jo j5 H)
  exact ⟨hsource, aeF.1.mp hsource, aeF.2⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem ltP {q r : G.Point} (h : q = r)
    (f : G.Point → ℝ) (A : G.Horizontal q) (c : ℝ)
    (hd : ∀ W : G.Horizontal r,
      mvfderiv (gI n) f r W.val =
        G.e9.q8.inner r (h ▸ A) W / c) :
    ∀ W : G.Horizontal q, mvfderiv (gI n) f q W.val =
      G.e9.q8.inner q A W / c := by
  cases h
  exact hd
private theorem gzC (γ : ℝ → G.Point)
    (Y : ∀ r, G.Horizontal (γ r)) (f : G.Point → ℝ) {r s T τ : ℝ} (h : r = s)
    (hr : G.e9.rW (γ r) = T - τ)
    (hs : G.e9.rW (γ s) = T - τ) :
    baM G ⟨γ r, hr⟩ f (Y r) (Y r) =
      baM G ⟨γ s, hs⟩ f (Y s) (Y s) := by
  subst s
  rfl
theorem vKV
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s)
    (hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2)
    (W : G.Horizontal x) :
    let Q := bTq jo j5
      (cIP E Z s hs hpos) W
    (∫ r in 0..s, aIn (E.adZ Z s hs hpos)
      Q.extension Q.extension r) =
      (2 * s) * baM G
        ⟨(E.adZ Z s hs hpos).curve s, hq⟩ (azw G T 0 x)
        (Q.field s) (Q.field s) := by
  let R := E.adZ Z s hs hpos
  let P := cIP E Z s hs hpos
  let Q := bTq jo j5 P W
  let O := range (fun z : aFx G E => E.gamma z.1.1 z.1.2)
  obtain ⟨V, hmem, hV⟩ := lwq jo j5 E Z W hs hpos
  obtain ⟨D⟩ := cgG V
  have aaL (r : ℝ) (hr : r ∈ nU 0 (s ^ 2)) :
      axO V r = Q.field r := by
    have hr' : r ∈ Icc 0 s := by
      simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using hr
    have akt := (E.bIZ Z).out (E.bkW Z) hs hr'
    exact eq_of_heq ((vHd E Z W hs hpos V hV hr akt).trans
      (iju jo j5 E Z W hs hpos hr akt).symm)
  obtain ⟨H, hZH⟩ := eQx E hz
  have hmin := fh2 E hpos hs
    (eQy E ((H.bAB Z).mp hZH))
  have ckH : R.curve (Real.sqrt (s ^ 2)) = E.gamma Z s := by
    rw [Real.sqrt_sq hpos.le]
    exact hpoint
  have hp : R.curve (Real.sqrt (s ^ 2)) ∈ O := ckH.symm ▸ ⟨⟨(Z, s), hz⟩, rfl⟩
  have hd : ∀ V : G.Horizontal (R.curve s),
      mvfderiv (gI n) (azw G T 0 x) (R.curve s) V.val =
        G.e9.q8.inner (R.curve s) (R.zP s) V / (2 * s) :=
    ltP hpoint (azw G T 0 x) (R.zP s)
      (2 * s) (jEI v8 jo j5 E hs hpos hz hpoint)
  have lB : G.e9.rW (R.curve (Real.sqrt (s ^ 2))) = T - s ^ 2 := by
    rw [Real.sqrt_sq hpos.le]
    exact hq
  have ha := vHf E Z W hs hpos hz V hmem hV
  have hi := vKT v8 jo j5 V D hmin
    (vHe E Z W hs hpos V hV)
    (azw G T 0 x) O (eQw E) hp
    (fPO jo j5 E)
    (by simpa only [Real.sqrt_sq hpos.le] using ha)
    (by rw [Real.sqrt_sq hpos.le]; exact hd) lB
  rw [jEN V D Q.extension aaL,
    aaL _ ⟨Real.sqrt_le_sqrt (sq_nonneg s), le_rfl⟩,
    gzC R.curve Q.field (azw G T 0 x)
      (Real.sqrt_sq hpos.le) lB hq, Real.sqrt_zero, Real.sqrt_sq hpos.le] at hi
  exact hi
theorem vKW
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s)
    (hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2)
    (W : G.Horizontal x) :
    let Q := bTq jo j5
      (cIP E Z s hs hpos) W
    G.e9.q8.inner ((E.adZ Z s hs hpos).curve s)
      (bjg Q s) (Q.field s) =
      (2 * s) * baM G
        ⟨(E.adZ Z s hs hpos).curve s, hq⟩ (azw G T 0 x)
        (Q.field s) (Q.field s) := by
  let R := E.adZ Z s hs hpos
  let P := cIP E Z s hs hpos
  let Q : cbg G R.curve (nU 0 (s ^ 2)) :=
    bTq jo j5 P W
  have hzero : Q.field 0 = 0 := ijn jo j5 P W
  have hres : (∫ r in Real.sqrt 0..Real.sqrt (s ^ 2),
      bAC G R Q r (Q.field r)) = 0 := by
    calc
      _ = ∫ r in Real.sqrt 0..Real.sqrt (s ^ 2), (0 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_le_sqrt (sq_nonneg s))
          (fun r hr => jF5 jo j5 P W
            (Ioo_subset_Icc_self hr) (Q.field r))
      _ = 0 := intervalIntegral.integral_zero
  have hg := fh3 R Q Q.extension jo j5
  rw [hres] at hg
  let F : ℝ → ℝ := aIn R Q.extension Q.extension
  let B : ℝ → ℝ := cA2 R Q.extension Q.field
  change (∫ r in Real.sqrt 0..Real.sqrt (s ^ 2), F r) =
    B (Real.sqrt (s ^ 2)) - B (Real.sqrt 0) - 0 at hg
  rw [Real.sqrt_zero, Real.sqrt_sq hpos.le] at hg
  simp only [B, cA2, hzero, sub_zero] at hg
  rw [(G.e9.q8.inner (R.curve 0)
    (as7 G R.curve (nU 0 (s ^ 2))
      Q.field Q.extension 0)).map_zero, sub_zero] at hg
  exact hg.symm.trans (vKV v8 jo j5 E
    hs hpos hz hpoint hq W)
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Matrix.Norms.Elementwise
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vKS {T a b : ℝ} {x y : G.Point}
    {p : zH G T a b x y} (R : agU G p)
    {Y Z : ∀ s, G.Horizontal (R.curve s)}
    (EY : ahK G R.curve (nU a b) Y)
    (EZ : ahK G R.curve (nU a b) Z) :
    ContDiffOn ℝ ∞ (fun s => G.e9.q8.inner (R.curve s) (Y s) (Z s))
      (nU a b) := by
  intro s hs
  have hR := R.smooth.mono R.adn
  have hpair := lvj EY EZ hs
  have h := hpair.comp_contMDiffWithinAt s (contMDiffWithinAt_id.prodMk (hR s hs))
  apply h.contDiffWithinAt.congr_of_mem _ hs
  intro r hr
  dsimp only [Function.comp_def, id_eq]
  rw [EY.agrees r hr, EZ.agrees r hr]
variable {T : ℝ} {x : G.Point}
theorem o2x
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Fin n → G.Horizontal x)
    {Z : G.Horizontal x} {b : ℝ} (hb : (Z, b) ∈ E.domain) (hpos : 0 < b) :
    ContDiffOn ℝ ∞ (dSk E v Z) (Icc 0 b) := by
  let P := cIP E Z b hb hpos
  let Q := fun i => bTq jo j5 P (v i)
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have h := vKS P.adZ (Q i).extension (Q j).extension
  have hC : nU 0 (b ^ 2) = Icc 0 b := by
    simp only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le]
  have hsub : Icc 0 b ⊆ nU 0 (b ^ 2) := by rw [hC]
  apply (h.mono hsub).congr
  intro s hs
  exact lxY jo j5 E v hb hpos (hC.symm ▸ hs) i j
theorem vKB
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (v : Fin n → G.Horizontal x)
    {Z : G.Horizontal x} {b : ℝ} (hb : (Z, b) ∈ E.domain) (hpos : 0 < b) :
    Qn (dbV E v Z) (Icc 0 b) := by
  have h := (o2x jo j5 E v hb hpos).continuousOn
  have hc : Qm (fun A : Matrix (Fin n) (Fin n) ℝ => Real.sqrt (max 0 A.det)) :=
    Real.continuous_sqrt.comp (continuous_const.max continuous_id.matrix_det)
  exact hc.comp_continuousOn h
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vKO (E : acB G T x)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (C : G.Horizontal x ≃ₗ[ℝ] G.Horizontal x) (Z : G.Horizontal x) (s : ℝ) :
    dbV E (fun i => C (b i)) Z s =
      |LinearMap.det C.toLinearMap| * dbV E b Z s := by
  let A := (fQR E Z s).toLinearMap
  let B := ((G.e9.q8.inner (E.gamma Z s)).toBilinForm).comp A A
  exact vKP b B C
theorem vKQ
    (C : G.Horizontal x ≃ₗ[ℝ] G.Horizontal x) : |LinearMap.det C.toLinearMap| ≠ 0 :=
  abs_ne_zero.mpr C.isUnit_det'.ne_zero
theorem vKR
    (E : acB G T x) (b : Module.Basis (Fin n) ℝ (G.Horizontal x))
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s)
    (hz : (Z, s) ∈ aFx G E) :
    ∃ (C : G.Horizontal x ≃ₗ[ℝ] G.Horizontal x)
      (e : Module.Basis (Fin n) ℝ (G.Horizontal (E.gamma Z s))),
      (∀ i j, G.e9.q8.inner (E.gamma Z s) (e i) (e j) =
        if i = j then 1 else 0) ∧ ∀ i, E.differential Z s hs (C (b i)) = e i := by
  obtain ⟨H, hZH⟩ := eQx E hz
  have hbij : Function.Bijective (E.differential Z s hs) := by
    have aBd := (H.bAB Z).mp hZH
    unfold c1m at aBd
    rw [Real.sqrt_sq hpos.le] at aBd
    exact aBd.choose_spec.1
  let D := LinearEquiv.ofBijective (E.differential Z s hs).toLinearMap hbij
  obtain ⟨e, he⟩ := fh7 G (E.gamma Z s)
  let C := (b.equiv e (Equiv.refl (Fin n))).trans D.symm
  refine ⟨C, e, he, ?_⟩
  intro i
  change D (D.symm (b.equiv e (Equiv.refl (Fin n)) (b i))) = e i
  rw [D.apply_symm_apply, Module.Basis.equiv_apply]
  rfl
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
private theorem vKX {q r : G.Point} (h : q = r)
    (v w : G.Horizontal q) :
    G.e9.q8.inner q v w =
      G.e9.q8.inner r (h ▸ v) (h ▸ w) := by
  cases h
  rfl
theorem vKY
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) (b₀ : Module.Basis (Fin n) ℝ (G.Horizontal x))
    (horth : ∀ i j, G.e9.q8.inner x (b₀ i) (b₀ j) =
      if i = j then 1 else 0)
    {Z : G.Horizontal x} {b : ℝ} (hb : (Z, b) ∈ E.domain) (hpos : 0 < b) :
    Tendsto (fun s : ℝ => (s⁻¹) ^ 2 • dSk E b₀ Z s) (𝓝[>] (0 : ℝ))
      (𝓝 ((4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let P := cIP E Z b hb hpos
  let Q := fun i => bTq jo j5 P (b₀ i)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  change Tendsto (fun s => (s⁻¹) ^ 2 * dSk E b₀ Z s i j) _
    (𝓝 (4 * (if i = j then (1 : ℝ) else 0)))
  have hlim := vKN j5 P.adZ (Q i) (Q j)
    (ijn jo j5 P (b₀ i))
    (ijn jo j5 P (b₀ j))
  obtain ⟨hi, hdi⟩ := ijl jo j5 P (b₀ i)
  obtain ⟨hj, hdj⟩ := ijl jo j5 P (b₀ j)
  have hvalue : G.e9.q8.inner (P.adZ.curve 0)
      (bjg (Q i) 0) (bjg (Q j) 0) =
        4 * G.e9.q8.inner x (b₀ i) (b₀ j) := by
    have h := vKX hi
      (bjg (Q i) 0) (bjg (Q j) 0)
    rw [hdi, show hi ▸ bjg (Q j) 0 = (2 : ℝ) • b₀ j from hdj] at h
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    nlinarith only [h]
  rw [hvalue, horth] at hlim
  apply hlim.congr'
  filter_upwards [Ioc_mem_nhdsGT hpos] with s hs
  have hsC : s ∈ nU 0 (b ^ 2) := by
    simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using
      (Ioc_subset_Icc_self hs)
  rw [lxY jo j5 E b₀ hb hpos hsC i j]
  rfl
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vLb
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (aVy : ∀ (T τ : ℝ) (x : G.Point) (E : acB G T x)
      (H : alT G T τ x E), Nonempty (bFL G T τ x E H)) :
    ltA G := by
  intro T x E iE _ cBd τ hτ hle
  obtain ⟨c9D⟩ := aVy T iE x E cBd
  by_cases hne : cBd.carrier.Nonempty
  · have hmin : ∀ Z ∈ cBd.carrier,
        ∃ p : zH G T 0 iE x (cBd.av4 Z), ajV p := by
      intro Z hZ
      obtain ⟨p, _, hp, _⟩ := cBd.c0L Z hZ
      exact ⟨p, hp⟩
    obtain ⟨Hτ, hsub, hmono⟩ := c9D.lxU cBd.carrier Subset.rfl hne
      cBd.rO cBd.rO.measurableSet hmin τ hτ hle
    obtain ⟨Aτ⟩ := aVy T τ x E Hτ
    refine ⟨Hτ, hsub, ?_⟩
    rw [← gAI cBd c9D,
      ← gAI Hτ Aτ]
    have acM : bvK c9D cBd.carrier ≤
        bvK Aτ cBd.carrier := by
      rw [lx3 Hτ Aτ hsub cBd.rO.measurableSet]
      exact hmono
    exact acM.trans (vK7 Hτ Aτ hsub Subset.rfl
      Hτ.rO.measurableSet)
  · obtain ⟨Hτ, hsub⟩ := lwR v8 jo j5 E cBd hτ hle
    obtain ⟨Aτ⟩ := aVy T τ x E Hτ
    refine ⟨Hτ, hsub, ?_⟩
    have hempty : cBd.carrier = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [← gAI cBd c9D,
      ← gAI Hτ Aτ]
    have hzero : bvK c9D cBd.carrier = 0 := by
      simp [bvK, hempty]
    rw [hzero]
    exact vK6 Hτ Aτ Subset.rfl Hτ.rO.measurableSet
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem luo
    (j5 : aaM.{u} n) (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    bIY G (E.path Z s hs hpos)
        (fun t => aQB G (afA G.wC)
          ((E.path Z s hs hpos).curve t)) =
      E.action Z s / 2 -
        (s ^ 3 * afA G.wC ((E.adZ Z s hs hpos).curve s) +
          s * G.e9.q8.inner ((E.adZ Z s hs hpos).curve s)
            ((E.adZ Z s hs hpos).zP s)
            ((E.adZ Z s hs hpos).zP s) / 4) := by
  have h := oYd j5 (E.adZ Z s hs hpos)
    (E.c0O Z s hs hpos) (by
      intro r hr
      apply E.da5 Z s hs hpos r
      simpa only [nU, Real.sqrt_zero] using Ioo_subset_Icc_self hr)
  rw [Real.sqrt_sq hpos.le, ← E.bPp Z s hs hpos] at h
  exact h
theorem vyD
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s)
    (b : Module.Basis (Fin n) ℝ (G.Horizontal (E.gamma Z s)))
    (hb : ∀ i j, G.e9.q8.inner (E.gamma Z s) (b i) (b j) =
      if i = j then 1 else 0) :
    dCk (T := T) (τ₁ := 0) G x (E.gamma Z s) b =
      aQx G T 0 (s ^ 2) x (E.gamma Z s) / s ^ 2 -
        bIY G (E.path Z s hs hpos)
          (fun t => aQB G (afA G.wC)
            ((E.path Z s hs hpos).curve t)) / (s ^ 2 * Real.sqrt (s ^ 2)) -
        afA G.wC (E.gamma Z s) := by
  have hK := luo j5 E hs hpos
  have hS := congrArg (afA G.wC) hpoint
  rw [hS] at hK
  obtain ⟨_, _, _, _, _, hl⟩ := ihY E hz
  rw [E.c0M Z s hs hpos] at hl
  rw [vyz v8 jo j5 E hs hpos hz hpoint b hb,
    ← hl, Real.sqrt_sq hpos.le, hK]
  field_simp [hpos.ne']
  ring
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem ltV
    (j5 : aaM.{u} n) (E : acB G T x)
    {Z : G.Horizontal x} {s : ℝ} (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) :
    IntervalIntegrable (fun t => t * Real.sqrt t *
      ct5 G (E.path Z s hs hpos)
        (fun r => aQB G (afA G.wC)
          ((E.path Z s hs hpos).curve r)) t) MeasureTheory.volume 0 (s ^ 2) := by
  apply luf j5 (E.adZ Z s hs hpos)
    (E.c0O Z s hs hpos)
  intro r hr
  apply E.da5 Z s hs hpos r
  simpa only [nU, Real.sqrt_zero] using Ioo_subset_Icc_self hr
theorem oX5
    (v8 : ao8.{0} n)
    (jo : kD.{0}) (j5 : aaM.{u} n)
    (E : acB G T x) {Z : G.Horizontal x} {s : ℝ}
    (hs : (Z, s) ∈ E.domain) (hpos : 0 < s) (hz : (Z, s) ∈ aFx G E)
    (hpoint : (E.adZ Z s hs hpos).curve s = E.gamma Z s)
    (hq : G.e9.rW ((E.adZ Z s hs hpos).curve s) = T - s ^ 2) :
    ct6 (τ₁ := 0) G x
        ⟨(E.adZ Z s hs hpos).curve s, hq⟩ ≤
      (n : ℝ) / (2 * s ^ 2) -
        afA G.wC ((E.adZ Z s hs hpos).curve s) -
        bIY G (E.path Z s hs hpos)
          (fun t => aQB G (afA G.wC)
            ((E.path Z s hs hpos).curve t)) / (2 * s ^ 2 * Real.sqrt (s ^ 2)) := by
  classical
  let R := E.adZ Z s hs hpos
  let H := ct5 G (E.path Z s hs hpos)
    (fun r => aQB G (afA G.wC)
      ((E.path Z s hs hpos).curve r))
  let q : (G.slices (T - s ^ 2)).Point := ⟨R.curve s, hq⟩
  have hsC : s ∈ nU 0 (s ^ 2) := by
    simpa only [nU, Real.sqrt_zero, Real.sqrt_sq hpos.le] using
      (show s ∈ Icc 0 s from ⟨hpos.le, le_rfl⟩)
  obtain ⟨P, hP, horth, hb⟩ := jEJ R jo j5
  let EP := fun i => Classical.choose (hP i).equation
  obtain ⟨b, hb⟩ := hb s hsC
  let Y := fun i => cA1 (Real.sqrt 0) (Real.sqrt (s ^ 2)) (P i)
  have hY0 (i : Fin n) : Y i 0 = 0 := by
    simp only [Y, cA1, Real.sqrt_zero, sub_self, zero_div, zero_smul]
  have hYs (i : Fin n) : Y i s = b i := by
    simp only [Y, cA1, Real.sqrt_zero, Real.sqrt_sq hpos.le, sub_zero,
      div_self hpos.ne', one_smul, hb i]
  have bg8 : q.val ∈ range (fun z : aFx G E => E.gamma z.1.1 z.1.2) := by
    change R.curve s ∈ _
    rw [show R.curve s = E.gamma Z s from hpoint]
    exact ⟨⟨(Z, s), hz⟩, rfl⟩
  have htrace := jEK x q
    (ih0 jo j5 E q bg8) b (by
      intro i j
      simpa only [hb i, hb j] using horth s hsC i j)
  have hbound (i : Fin n) := ltQ v8 jo j5
    E hs hpos hz hpoint hq (bmN (EP i)) (hY0 i)
  have cIJ : (∫ t in 0..s ^ 2, Real.sqrt t * (Real.sqrt t - Real.sqrt 0) ^ 2 * H t) =
      bIY G (E.path Z s hs hpos)
        (fun t => aQB G (afA G.wC)
          ((E.path Z s hs hpos).curve t)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (sq_nonneg s)
    intro t ht
    simp only [Real.sqrt_zero, sub_zero, Real.sq_sqrt ht.1.le]
    exact mul_right_comm _ _ _ |>.trans (by dsimp only [H]; ring)
  let J := fun i => aIn R (bmN (EP i))
    (bmN (EP i))
  have hsum := jEL R jo j5 P hP EP horth
    (ltV j5 E hs hpos)
  change (∑ i, ∫ r in Real.sqrt 0..Real.sqrt (s ^ 2), J i r) =
    (n : ℝ) / (Real.sqrt (s ^ 2) - Real.sqrt 0) -
      2 * Real.sqrt (s ^ 2) * afA G.wC
        (R.curve (Real.sqrt (s ^ 2))) -
      (∫ t in 0..s ^ 2, Real.sqrt t * (Real.sqrt t - Real.sqrt 0) ^ 2 * H t) /
        (Real.sqrt (s ^ 2) - Real.sqrt 0) ^ 2 at hsum
  rw [cIJ, Real.sqrt_zero, Real.sqrt_sq hpos.le, sub_zero] at hsum
  rw [htrace]
  calc
    _ = ∑ i, baM G q (azw G T 0 x)
        (Y i s) (Y i s) := by simp only [hYs]
    _ ≤ ∑ i, (∫ r in 0..s, aIn R
        (bmN (EP i)) (bmN (EP i)) r) /
          (2 * s) := Finset.sum_le_sum (fun i _ => hbound i)
    _ = (∑ i, ∫ r in 0..s, aIn R
        (bmN (EP i)) (bmN (EP i)) r) /
          (2 * s) := (Finset.sum_div _ _ _).symm
    _ = _ := by
      rw [hsum, Real.sqrt_sq hpos.le]
      field_simp [hpos.ne']
      ring
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T a b : ℝ} {x y : G.Point} {p : zH G T a b x y}
private theorem vx9 {q r : G.Point} (h : q = r)
    (f : G.Point → ℝ) (A : G.Horizontal q) (c : ℝ)
    (hd : ∀ V : G.Horizontal q, mvfderiv (gI n) f q V.val =
      G.e9.q8.inner q A V / c) :
    ∀ V : G.Horizontal r, mvfderiv (gI n) f r V.val =
      G.e9.q8.inner r (h ▸ A) V / c := by
  cases h
  exact hd
private theorem eQC {q r : G.Point} (h : q = r) (A : G.Horizontal q) :
    G.e9.q8.inner r (h ▸ A) (h ▸ A) =
      G.e9.q8.inner q A A := by
  cases h
  rfl
theorem vya
    (v8 : ao8.{0} n)
    (j5 : aaM.{u} n) (hp : ajV p)
    (R : agU G p)
    (U : Set G.Point) (hU : IsOpen U) (hy : y ∈ U)
    (hf : Qi (gI n) (𝓘(ℝ, ℝ)) ∞
      (azw G T a x) U)
    (B : Module.Basis (Fin n) ℝ (G.Horizontal y))
    (hB : ∀ i j, G.e9.q8.inner y (B i) (B j) =
      if i = j then 1 else 0) :
    dCk (T := T) (τ₁ := a) G x y B =
      G.e9.q8.inner (R.curve (Real.sqrt b))
        (R.zP (Real.sqrt b)) (R.zP (Real.sqrt b)) /
          (4 * (Real.sqrt b) ^ 2) := by
  have hpoint : R.curve (Real.sqrt b) = y := by
    rw [R.agrees _ ⟨Real.sqrt_le_sqrt p.ad4.le, le_rfl⟩,
      Real.sq_sqrt (p.akW.trans p.ad4.le), p.aQy]
  have hd := vx9 hpoint (azw G T a x)
    (R.zP (Real.sqrt b)) (2 * Real.sqrt b)
      (luc v8 j5 hp U hU hy hf)
  rw [iig x y B hB
    (hpoint ▸ R.zP (Real.sqrt b)) (2 * Real.sqrt b) hd,
    eQC hpoint]
  congr 1
  ring
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X]
  {time : X → ℝ} {I : mO}
noncomputable def vHv
    (v8 : ao8.{0} n) (jo : kD.{0})
    (j5 : aaM.{u} n)
    (acC : avd.{u} n)
    (G : wN n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    o08 G Q hQ a (atR j5 acC G Q hQ a) where
  lxc := rfl
  bAG := M13.gAx G.e9 Q hQ a
  vHw := M13.lw8 G.e9 Q hQ a
  vHx := M13.ijA G.e9 Q hQ a
  vHy := fun _ => rfl
  ajt_map := by
    intro p
    change (show ahC n from
      mfderiv (gI n) (gI n)
        (M13.gAx G.e9 Q hQ a) p
        (G.e9.ajt p)) = Q • ((1 / Q : ℝ) • G.e9.ajt p)
    rw [M13.ijA]
    simp only [one_div, smul_smul, mul_inv_cancel₀ hQ.ne', one_smul]
  gAy := M13.aB1 G.e9 Q hQ a
  vHA := by
    intro p v
    exact (M13.ijz G.e9 Q hQ a p v).trans
      (M13.ijA G.e9 Q hQ a p v.val).symm
  lxd := M13.dCC G.e9 Q hQ a
  vHB := jGk j5 acC G Q hQ a
  ijD := M13.dCB G.e9 G.slices Q hQ a
  vHC := M13.gAw G.e9 G.slices Q hQ a
  jGl := M13.ijy G.e9 G.slices Q hQ a
  ijE := M13.gAv G.e9 G.slices Q hQ a
  eQ2 := aX8 G.e9 Q hQ a
  vHD := fun _ _ => rfl
  vHE := o09 G.e9 Q hQ a
  bqN := fun _ _ _ _ _ p => bTs j5 acC G Q hQ a p
  vHF := fun _ _ _ _ _ p s => o1a j5 acC G Q hQ a p s
  vHG := fun _ _ _ _ _ p => fiF j5 acC G Q hQ a p
  vHH := by
    intro T τ₁ τ₂ x y p'
    exact ⟨doG j5 acC G Q hQ a p', fun _ => rfl⟩
  vHI := by
    intro T τ₁ τ₂ x y p'
    exact ⟨doG j5 acC G Q hQ a p',
      fQE j5 acC G Q hQ a p'⟩
  vHJ := fun _ _ _ _ _ p => ijF j5 acC G Q hQ a p
  vHK := by
    intro T τ₁ τ₂ x y p'
    let p := doG j5 acC G Q hQ a p'
    have heq := fQE j5 acC G Q hQ a p'
    refine ⟨p, heq, ?_⟩
    have h := fiF j5 acC G Q hQ a p
    rw [heq] at h
    exact h
  vHL := fun _ _ _ _ _ hτ hfinite =>
    o1b j5 acC G Q hQ a hτ hfinite
  density := d9i G
  gxo := fun _ _ _ _ _ _ _ _ => rfl
  density' := d9i (atR j5 acC G Q hQ a)
  vHM := fun _ _ _ _ _ _ _ _ => rfl
  vHN := fun _ _ _ _ hτ _ _ hfinite =>
    o1c j5 acC G Q hQ a hτ hfinite
  gAz := fun _ _ E => ijC j5 acC G Q hQ a jo E
  vHO := fun _ _ E Z s =>
    lxb v8 j5 acC G Q hQ a E
      (ijC j5 acC G Q hQ a jo E) Z s
  vHP := fun _ _ E Z s hs =>
    eQ1 v8 j5 acC G Q hQ a E
      (ijC j5 acC G Q hQ a jo E) Z s hs
  vHQ := fun _ _ _ E H =>
    vHR v8 j5 acC G Q hQ a E
      (ijC j5 acC G Q hQ a jo E) H
  vHS := fun _ _ E Z s =>
    vHT v8 j5 acC G Q hQ a E
      (ijC j5 acC G Q hQ a jo E) Z s
  vHU := fun _ _ _ _ H => jGm H
theorem vwD
    (v8 : ao8.{0} n) (jo : kD.{0})
    (j5 : aaM.{u} n)
    (acC : avd.{u} n)
    (G : wN n X time I) : oXv G :=
  fun Q hQ a => ⟨atR j5 acC G Q hQ a,
    ⟨vHv v8 jo j5 acC G Q hQ a⟩⟩
end PoincareMT.k6
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T : ℝ} {x : G.Point}
theorem vJt
    (E : acB G T x)
    {B : Set (G.Horizontal x)} (hB : Qg B) {K : Set G.Point}
    (hK : ∃ O : Set G.Point, IsOpen O ∧ x ∈ O ∧ O ⊆ K)
    {δ : ℝ} (hδ : 0 < δ) (ko : Icc (T - δ) T ⊆ I.domain)
    {N : Set (G.Horizontal x)} (hN : IsOpen N) (hBN : B ⊆ N)
    {η : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    (hunique : ∀ Z ∈ N, ∀ τ ∈ Ioc 0 η, caV G T τ x E Z) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ ≤ δ ∧
      ∀ τ, 0 < τ → τ < τ₀ →
        ∃ H : alT G T τ x E, B ⊆ H.carrier ∧
          ∀ Z ∈ B, ∀ s ∈ Icc 0 τ, E.gamma Z (Real.sqrt s) ∈ K := by
  obtain ⟨τD, hτD, _, eQ6⟩ :=
    vJv E hB hδ ko
  obtain ⟨τK, hτK, _, w7⟩ := lwT E hB hK hδ ko
  let τ₀ := min η (min τD τK)
  have hτ₀ : 0 < τ₀ := lt_min hη (lt_min hτD hτK)
  have jGt : τ₀ ≤ δ := (min_le_left _ _).trans hηδ
  refine ⟨τ₀, hτ₀, jGt, ?_⟩
  intro τ hτ jGu
  have hτη : τ ≤ η := jGu.le.trans (min_le_left _ _)
  have vJw : τ ≤ τD :=
    jGu.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have vJx : τ ≤ τK :=
    jGu.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨H⟩ := o0I E hτ
    (ko ⟨sub_le_sub_left (jGu.le.trans jGt) T, sub_le_self T hτ.le⟩)
  refine ⟨H, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨hs, hbij⟩ := eQ6 Z hZ τ ⟨hτ, vJw⟩
    exact (H.bAB Z).mpr
      ⟨hs, hbij, N, hN, hBN hZ, fun W hW => hunique W hW τ ⟨hτ, hτη⟩⟩
  · intro Z hZ s hs
    exact (w7 Z hZ s ⟨hs.1, hs.2.trans vJx⟩).2
end PoincareMT.k6
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
open Set Filter TopologicalSpace PoincareMT Manifold IsManifold
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} (hc : ap7 p)
def cSG : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
def b6B (q : cSG × at4 p hc) :
    aLt p hc :=
  ⟨aGL hc ⟨q.1.1, q.1.2.le⟩ q.2.1, by
    rw [eaC, q.2.property, mul_one]
    exact q.1.2⟩
def lIe (a : aLt p hc) :
    cSG × at4 p hc :=
  (⟨(alk hc a.1 : ℝ), a.property⟩, fkI hc a)
theorem wsb (q : cSG × at4 p hc) :
    lIe hc (b6B hc q) = q := by
  apply Prod.ext
  · apply Subtype.ext
    change ((alk hc (aGL hc ⟨q.1.1, q.1.2.le⟩ q.2.1)) : ℝ) = q.1.1
    rw [eaC, q.2.property, mul_one]
    rfl
  · apply Subtype.ext
    change aGL hc
      (alk hc (aGL hc ⟨q.1.1, q.1.2.le⟩ q.2.1))⁻¹
      (aGL hc ⟨q.1.1, q.1.2.le⟩ q.2.1) = q.2.1
    rw [eaC, q.2.property, mul_one, dTA,
      inv_mul_cancel₀ (show (⟨q.1.1, q.1.2.le⟩ : ℝ≥0) ≠ 0 from (show 0 < (⟨q.1.1, q.1.2.le⟩ : ℝ≥0) from q.1.2).ne'),
      c2g]
theorem wsc (a : aLt p hc) :
    b6B hc (lIe hc a) = a := by
  apply Subtype.ext
  change aGL hc (alk hc a.1)
    (aGL hc (alk hc a.1)⁻¹ a.1) = a.1
  rw [dTA, mul_inv_cancel₀ a.property.ne', c2g]
def wsd :
    (cSG × at4 p hc) ≃ aLt p hc where
  toFun := b6B hc
  invFun := lIe hc
  left_inv := wsb hc
  right_inv := wsc hc
variable {hc} {n : ℕ}
  (hne : Nonempty (aLt p hc))
  (hcover : ∀ z : at4 p hc,
    ∃ (d : ar7 hc n) (x : d.Level), (d.aRo x).1 = z)
private theorem pjA (d : ar7 hc n)
    (c : ℝ≥0) (_hcpos : 0 < c)
    (Q : Qh (ℝ × d.Level) (avh n))
    (aao : ∀ y ∈ Q.target, (Q.symm y).1 = (c : ℝ) *
      (alk hc (d.ajB y) : ℝ))
    (hangle : ∀ y ∈ Q.target,
      d.ajB (aai d.potential d.source (1 / 2) (Q.symm y).2) =
        aGL hc (alk hc (d.ajB y))⁻¹ (d.ajB y))
    (q : ℝ × d.Level) (hq : q ∈ Q.source) (hpos : 0 < q.1) :
    aGL hc c (d.ajB (Q q)) =
      aGL hc ⟨q.1, hpos.le⟩
        (d.ajB (aai d.potential d.source (1 / 2) q.2)) := by
  have hr := aao (Q q) (Q.map_source hq)
  have ha := hangle (Q q) (Q.map_source hq)
  rw [Q.left_inv hq] at hr ha
  have jg : (⟨q.1, hpos.le⟩ : ℝ≥0) = c * alk hc (d.ajB (Q q)) :=
    Subtype.ext hr
  have hnonzero : alk hc (d.ajB (Q q)) ≠ 0 := by
    intro hz
    simp only [hz, NNReal.coe_zero, mul_zero] at hr
    linarith
  rw [ha, dTA, jg, mul_assoc, mul_inv_cancel₀ hnonzero, mul_one]
theorem lIf :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ (b6B hc) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  rintro ⟨r, u⟩
  obtain ⟨d, z, hz⟩ := hcover u
  subst u
  let c : ℝ≥0 := ⟨r.1, r.2.le⟩
  have hcpos : 0 < c := r.2
  obtain ⟨Q, hzQ, hQz, cJm, hQ, fON, wse, aao, hangle, _⟩ :=
    d.lIa c hcpos z
  let P : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1))
      (ℝ × d.Level) (avh n) ∞ := {
    toPartialEquiv := Q.toPartialEquiv
    open_source := Q.open_source
    open_target := Q.open_target
    contMDiffOn_toFun := fON
    contMDiffOn_invFun := wse }
  obtain ⟨A, hrA, hA⟩ := Poincare.auM 𝓘(ℝ, ℝ) cSG r
  have hl := d.gDR hc n hcover z
  let B := hl.localInverse
  let K : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n))
      (cSG × at4 p hc) (ℝ × d.Level) ∞ := {
    toPartialEquiv := A.toPartialEquiv.prod B.toPartialEquiv
    open_source := A.open_source.prod B.open_source
    open_target := A.open_target.prod B.open_target
    contMDiffOn_toFun := A.contMDiffOn.prodMap B.contMDiffOn
    contMDiffOn_invFun := A.symm.contMDiffOn.prodMap B.symm.contMDiffOn }
  let e := (d.dilate c hcpos).a74 hne
  have he : e ∈ maximalAtlas (𝓡 (n + 1)) ∞ (aLt p hc) :=
    subset_maximalAtlas ⟨d.dilate c hcpos, rfl⟩
  let C : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1))
      (aLt p hc) (avh n) ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  let R := K.trans (P.trans C.symm)
  have hK : K (r, (d.aRo z).1) = ((c : ℝ), z) := by
    apply Prod.ext
    · exact (hA hrA).symm
    · exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hsource : (r, (d.aRo z).1) ∈ R.source := by
    refine ⟨⟨hrA, hl.localInverse_mem_source⟩, ?_⟩
    change K (r, (d.aRo z).1) ∈ (P.trans C.symm).source
    rw [hK]
    refine ⟨hzQ, ?_⟩
    change Q ((c : ℝ), z) ∈ e.target
    rw [hQz, ar7.eSP]
    exact z.1.2
  refine ⟨R, hsource, ?_⟩
  intro a ha
  have haK : a ∈ K.source := ha.1
  have haQ : K a ∈ Q.source := ha.2.1
  have haC : Q (K a) ∈ e.target := ha.2.2
  have wsf : (K a).1 = a.1.1 := (hA haK.1).symm
  have wsg : (d.aRo (K a).2).1 = a.2 := hl.localInverse_right_inv haK.2
  apply Subtype.ext
  change aGL hc ⟨a.1.1, a.1.2.le⟩ a.2.1 = (e.symm (Q (K a))).1
  rw [ar7.ipa _ hne haC,
    ar7.fTM]
  rw [pjA d c hcpos Q aao hangle (K a) haQ (hQ (K a) haQ).1]
  have kJ : d.ajB (aai d.potential d.source (1 / 2) (K a).2) = a.2.1 :=
    congrArg Subtype.val wsg
  rw [kJ]
  congr 1
  exact Subtype.ext wsf.symm
def wsh :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    (cSG × at4 p hc) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 n), 𝓡 (n + 1)⟯
      aLt p hc := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  exact (lIf hne hcover).diffeomorphOfBijective
    (wsd hc).bijective
private theorem wsi (d : ar7 hc n) :
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ x ∈ d.ajB.source, ∀ v w : avh n,
      (bXD hne hcover).inner ((d.a74 hne).symm x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (d.a74 hne).symm x v)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (d.a74 hne).symm x w) = d.metric.inner x v w := by
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro x hx v w
  let y : d.source := ⟨x, hx⟩
  let C := d.a74 hne
  have hmax : C ∈ maximalAtlas (𝓡 (n + 1)) ∞ (aLt p hc) :=
    subset_maximalAtlas ⟨d, rfl⟩
  have hdiff : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) C.symm x :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt
      (C.open_target.mem_nhds (by rw [d.eSP]; exact hx))).mdifferentiableAt (by simp)
  have hfun : d.bmY = fun z : d.source => C.symm z :=
    funext (d.ipb hne)
  have hderiv (u : avh n) :
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) d.bmY y u =
        mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) C.symm x u := by
    rw [hfun]
    exact congrArg (fun L => L u) (djr d.source C.symm (x := y) hdiff)
  have hm := jMg hne hcover d y v w
  rw [hderiv v, hderiv w, d.ipb hne] at hm
  exact hm.symm
private theorem wsj
    (d : ar7 hc n) (r : cSG) (z : d.Level) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ a b : ℝ, ∀ v w : EuclideanSpace ℝ (Fin n),
      let l := fun z : d.Level => (d.aRo z).1
      (bXD hne hcover).inner (b6B hc (r, l z))
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (b6B hc) (r, l z)
          (a, mfderiv (𝓡 n) (𝓡 n) l z v))
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (b6B hc) (r, l z)
          (b, mfderiv (𝓡 n) (𝓡 n) l z w)) =
            a * b + r.1 ^ 2 * d.eSQ.inner z v w := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  intro a b v w
  let I := 𝓘(ℝ, ℝ).prod (𝓡 n)
  let l := fun z : d.Level => (d.aRo z).1
  let c : ℝ≥0 := ⟨r.1, r.2.le⟩
  have hcpos : 0 < c := r.2
  obtain ⟨Q, hzQ, hQz, cJm, hQ, fON, _, aao, hangle, lIg⟩ :=
    d.lIa c hcpos z
  let e := (d.dilate c hcpos).a74 hne
  have he : e ∈ maximalAtlas (𝓡 (n + 1)) ∞ (aLt p hc) :=
    subset_maximalAtlas ⟨d.dilate c hcpos, rfl⟩
  let i : cSG × d.Level → ℝ × d.Level := Prod.map Subtype.val id
  let j : cSG × d.Level → cSG × at4 p hc := Prod.map id l
  have hi : ContMDiff I I ∞ i := contMDiff_subtype_val.prodMap contMDiff_id
  have hl := d.gDR hc n hcover
  have hj : ContMDiff I I ∞ j := contMDiff_id.prodMap hl.contMDiff
  have hEq : b6B hc ∘ j =ᶠ[𝓝 (r, z)] e.symm ∘ Q ∘ i := by
    have iJ := (hi (r, z)).continuousAt.preimage_mem_nhds (Q.open_source.mem_nhds hzQ)
    filter_upwards [iJ] with u hu
    apply Subtype.ext
    change aGL hc ⟨u.1.1, u.1.2.le⟩ (l u.2).1 = (e.symm (Q (i u))).1
    rw [ar7.ipa _ hne
      (by rw [ar7.eSP]; exact cJm (Q.map_source hu)),
      ar7.fTM,
      pjA d c hcpos Q aao hangle (i u) hu (hQ (i u) hu).1]
    rfl
  have fc8 := (fON.contMDiffAt (Q.open_source.mem_nhds hzQ)).mdifferentiableAt (by simp)
  have cy6 : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm (Q (i (r, z))) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds
      (by rw [ar7.eSP]; exact cJm (Q.map_source hzQ)))).mdifferentiableAt (by simp)
  have hleft := mfderiv_comp (r, z)
    ((lIf hne hcover).mdifferentiable (by simp) (j (r, z)))
    ((hj (r, z)).mdifferentiableAt (by simp))
  have hright := mfderiv_comp (r, z) cy6
    (fc8.comp (r, z) ((hi (r, z)).mdifferentiableAt (by simp)))
  erw [mfderiv_comp (r, z) fc8 ((hi (r, z)).mdifferentiableAt (by simp))] at hright
  have hderiv (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
      mfderiv I (𝓡 (n + 1)) (b6B hc) (r, l z)
        (a, mfderiv (𝓡 n) (𝓡 n) l z v) =
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm (Q ((c : ℝ), z))
        (mfderiv I (𝓡 (n + 1)) Q ((c : ℝ), z) (a, v)) := by
    have hd := congrArg (fun L => L (a, v)) (hEq.mfderiv_eq (I := I) (I' := 𝓡 (n + 1)))
    erw [hleft, hright] at hd
    have hDj : mfderiv I I j (r, z) (a, v) = (a, mfderiv (𝓡 n) (𝓡 n) l z v) := by
      rw [mfderiv_prodMap mdifferentiableAt_id (hl.mdifferentiable (by simp) z), mfderiv_id]
      rfl
    have hDi : mfderiv I I i (r, z) (a, v) = (a, v) := by
      rw [mfderiv_prodMap
        ((Poincare.auM 𝓘(ℝ, ℝ) cSG).mdifferentiable (by simp) r)
        mdifferentiableAt_id, mfderiv_id]
      change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : cSG → ℝ) r a, v) = (a, v)
      rw [bVA]
    change mfderiv I (𝓡 (n + 1)) (b6B hc) (j (r, z))
      (mfderiv I I j (r, z) (a, v)) =
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm (Q (i (r, z)))
        (mfderiv I (𝓡 (n + 1)) Q (i (r, z)) (mfderiv I I i (r, z) (a, v))) at hd
    erw [hDj, hDi] at hd
    exact hd
  have hvalue := hEq.eq_of_nhds
  change b6B hc (r, l z) = e.symm (Q ((c : ℝ), z)) at hvalue
  change (bXD hne hcover).inner (b6B hc (r, l z)) _ _ = _
  erw [hderiv a v, hderiv b w, hvalue]
  have d7 := wsi hne hcover (d.dilate c hcpos)
    (Q ((c : ℝ), z)) (cJm (Q.map_source hzQ))
    (mfderiv I (𝓡 (n + 1)) Q ((c : ℝ), z) (a, v))
    (mfderiv I (𝓡 (n + 1)) Q ((c : ℝ), z) (b, w))
  exact d7.trans (lIg ((c : ℝ), z) hzQ a b v w)
theorem wsk :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    letI := a6R hc n hne hcover
    letI := baU hc n hne hcover
    ∀ q : cSG × at4 p hc,
      ∀ a b : ℝ, ∀ v w : EuclideanSpace ℝ (Fin n),
      (bXD hne hcover).inner (b6B hc q)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (b6B hc) q (a, v))
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (b6B hc) q (b, w)) =
          a * b + q.1.1 ^ 2 * (btO hcover).inner q.2 v w := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let := a6R hc n hne hcover
  let := baU hc n hne hcover
  rintro ⟨r, u⟩ a b v w
  obtain ⟨d, z, hz⟩ := hcover u
  subst u
  have hl := d.gDR hc n hcover z
  obtain ⟨v', hv⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
  obtain ⟨w', hw⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective w
  change mfderiv (𝓡 n) (𝓡 n) (fun z : d.Level => (d.aRo z).1) z v' = v at hv
  change mfderiv (𝓡 n) (𝓡 n) (fun z : d.Level => (d.aRo z).1) z w' = w at hw
  have hm := wsj hne hcover d r z a b v' w'
  dsimp only at hm
  have ace := lIh hcover d z v' w'
  rw [hv, hw] at ace
  rw [hv, hw, ace] at hm
  exact hm
end Poincare.air.alU
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 8
open Set Filter MeasureTheory TopologicalSpace PoincareMT
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology NNReal ENNReal Bundle
namespace PoincareMT.RiemannianMetric
theorem wsO
    {n : ℕ} (g : RiemannianMetric n (Qb ℝ (Fin n)))
    {γ : ℝ → Qb ℝ (Fin n)} {a b C : ℝ} (hC : 0 ≤ C)
    (d7 : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      g.edist (γ s) (γ t) = ENNReal.ofReal (C * |s - t|))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    g.cV (γ t) (deriv γ t) = C := by
  obtain ⟨ow, hsm⟩ := g.erI hC d7
  let δ := min (t - a) (b - t) / 4
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (by norm_num)
  have hδa : 4 * δ ≤ t - a := by dsimp only [δ]; linarith [min_le_left (t - a) (b - t)]
  have hδb : 4 * δ ≤ b - t := by dsimp only [δ]; linarith [min_le_right (t - a) (b - t)]
  let η := fun s : ℝ => γ (δ * s + t)
  have htime (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 2) : δ * s + t ∈ Ioo a b := by
    constructor <;> nlinarith [hs.1, hs.2]
  have hη : g.og η (Ioo (-1 : ℝ) (1 + 1)) := by
    intro s hs
    apply ow.bip δ t s
    exact htime s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hη0 : η 0 = γ t := by simp [η]
  have wsP : DifferentiableAt ℝ γ t :=
    ((contMDiffAt_iff_contDiffAt.mp (hsm.contMDiffAt (isOpen_Ioo.mem_nhds ht))).differentiableAt
      (by simp))
  have hdη : HasDerivAt η (δ • deriv γ t) 0 := by
    have hγd : HasDerivAt γ (deriv γ t) (δ * 0 + t) := by simpa using wsP.hasDerivAt
    have hh := hγd.scomp 0
      (((hasDerivAt_id (0 : ℝ)).const_mul δ).add_const t)
    simpa only [mul_zero, zero_add, mul_one, Function.comp_def, id_eq] using hh
  have hdist : g.edist (η 0) (η 1) = ENNReal.ofReal (C * δ) := by
    rw [d7 _ (htime 0 (by norm_num)) _ (htime 1 (by norm_num))]
    have he : δ * 0 + t - (δ * 1 + t) = -δ := by ring
    rw [he, abs_neg, abs_of_pos hδ]
  have hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η u) = ENNReal.ofReal |s - u| * g.edist (η 0) (η 1) := by
    intro s hs u hu
    rw [d7 _ (htime s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      _ (htime u ⟨by linarith [hu.1], by linarith [hu.2]⟩), hdist,
      add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos hδ,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    ring
  have hn := hη.bxn (by norm_num : (0 : ℝ) < 1)
    (p := η 0) (q := η 1) rfl (by simpa using hdη) hmin
  rw [hdist] at hn
  have hn' := (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) (mul_nonneg hC hδ.le)).mp hn
  rw [hη0] at hn'
  change g.cV (γ t) (δ • deriv γ t) = C * δ at hn'
  have jg : g.cV (γ t) (δ • deriv γ t) = δ * g.cV (γ t) (deriv γ t) := by
    simp only [cV, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  rw [jg] at hn'
  nlinarith [hn']
end PoincareMT.RiemannianMetric
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X} {hc : ap7 p} {n : ℕ}
def eST (hc : ap7 p)
    (x : at4 p hc) (a : AsymptoticCone p hc) :
    at4 p hc :=
  if ha : 0 < alk hc a then fkI hc ⟨a, ha⟩ else x
theorem pjK (x : at4 p hc)
    {a : AsymptoticCone p hc} (ha : 0 < alk hc a) :
    (eST hc x a).1 =
      aGL hc (alk hc a)⁻¹ a := by
  simp only [eST, dif_pos ha, fkI]
theorem wsQ
    (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level), (d.aRo z).1 = x)
    (x : at4 p hc) (γ : ℝ → AsymptoticCone p hc)
    {a b C : ℝ} (hC : 0 ≤ C)
    (d7 : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, dist (γ s) (γ t) = C * |s - t|)
    {t : ℝ} (ht : t ∈ Ioo a b) (hpos : 0 < alk hc (γ t)) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    let r := fun s : ℝ => (alk hc (γ s) : ℝ)
    let θ := fun s : ℝ => eST hc x (γ s)
    ContDiffAt ℝ ∞ r t ∧ ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ θ t ∧
      C ^ 2 = (deriv r t) ^ 2 + (r t) ^ 2 *
        (btO hcover).inner (θ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let : Fact (Module.finrank ℝ (avh n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let r := fun s : ℝ => (alk hc (γ s) : ℝ)
  let θ := fun s : ℝ => eST hc x (γ s)
  let c := alk hc (γ t)
  obtain ⟨d, z, hz⟩ := hcover (fkI hc ⟨γ t, hpos⟩)
  let H := (d.dilate c hpos).ajB
  let g := (d.dilate c hpos).metric
  let β := fun s : ℝ => H.symm (γ s)
  have hunit : d.ajB (aai d.potential d.source (1 / 2) z) =
      aGL hc c⁻¹ (γ t) := congrArg Subtype.val hz
  have hcenter : H (aai d.potential d.source (1 / 2) z) = γ t := by
    rw [d.fTM, hunit, dTA,
      mul_inv_cancel₀ hpos.ne', c2g]
  have hHt : γ t ∈ H.target := hcenter ▸ H.map_source z.1.2
  have hβt : β t = aai d.potential d.source (1 / 2) z := by
    rw [show β t = H.symm (γ t) from rfl, ← hcenter]
    exact H.left_inv z.1.2
  obtain ⟨Q, hzQ, hQz, cJm, hQ, hQs, wsR, hQr, hQθ, lIg⟩ :=
    d.lIa c hpos z
  have hβQ : β t ∈ Q.target := hβt ▸ hQz ▸ Q.map_source hzQ
  have wsT : LipschitzOnWith (Real.toNNReal C) γ (Ioo a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs u hu
    rw [d7 s hs u hu, Real.coe_toNNReal _ hC, Real.dist_eq]
  have d25 : ContinuousAt γ t := wsT.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)
  have jMl : ContinuousAt β t := (H.continuousAt_symm hHt).comp d25
  have iJ : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b ∧ γ s ∈ H.target ∧ β s ∈ Q.target := by
    filter_upwards [isOpen_Ioo.mem_nhds ht, d25 (H.open_target.mem_nhds hHt),
      jMl (Q.open_target.mem_nhds hβQ)] with s hs hH hQ
    exact ⟨hs, hH, hQ⟩
  obtain ⟨a', b', ht', hsub⟩ := iJ.exists_Ioo_subset
  have pjL (s : ℝ) (hs : s ∈ Ioo a' b') (u : ℝ) (hu : u ∈ Ioo a' b') :
      g.edist (β s) (β u) = ENNReal.ofReal (C * |s - u|) := by
    have hh := (d.dilate c hpos).distance (β s) (H.map_target (hsub hs).2.1)
      (β u) (H.map_target (hsub hu).2.1)
    rw [H.right_inv (hsub hs).2.1, H.right_inv (hsub hu).2.1,
      d7 s (hsub hs).1 u (hsub hu).1] at hh
    rw [hh, ENNReal.ofReal_toReal (g.edist_ne_top _ _)]
  have esk := (g.erI hC pjL).2
  have ikV := esk.contMDiffAt (isOpen_Ioo.mem_nhds ht')
  let ψ := fun s : ℝ => Q.symm (β s)
  have lIn : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ ψ t :=
    (wsR.contMDiffAt (Q.open_target.mem_nhds hβQ)).comp t ikV
  have cfw : (fun s : ℝ => (ψ s).1) =ᶠ[𝓝 t] r := by
    filter_upwards [iJ] with s hs
    have hh := hQr (β s) hs.2.2
    have hcone : H (β s) = γ s := H.right_inv hs.2.1
    have hrad := congrArg (fun w => (alk hc w : ℝ)) hcone
    rw [d.fTM, eaC, NNReal.coe_mul] at hrad
    exact hh.trans hrad
  let q := fun w : d.Level => (d.aRo w).1
  have pjM : ContMDiff (𝓡 n) (𝓡 n) ∞ q :=
    (d.gDR hc n hcover).contMDiff
  have lIo : (fun s : ℝ => q (ψ s).2) =ᶠ[𝓝 t] θ := by
    filter_upwards [iJ] with s hs
    have hcone : H (β s) = γ s := H.right_inv hs.2.1
    have ipf : 0 < alk hc (γ s) := by
      rw [← hcone, d.fTM, eaC]
      have hp := (hQ (ψ s) (Q.map_target hs.2.2)).1
      have hh := hQr (β s) hs.2.2
      exact_mod_cast (show 0 < (c : ℝ) * (alk hc (d.ajB (β s)) : ℝ)
        from hh ▸ hp)
    apply Subtype.ext
    rw [pjK x ipf]
    change d.ajB (aai d.potential d.source (1 / 2) (ψ s).2) = _
    rw [hQθ (β s) hs.2.2, ← hcone, d.fTM, eaC,
      dTA]
    congr 1
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (show c ≠ 0 from hpos.ne'), one_mul]
  have lyQ : ContDiffAt ℝ ∞ r t :=
    contMDiffAt_iff_contDiffAt.mp (lIn.fst.congr_of_eventuallyEq cfw.symm)
  have wsU : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ θ t :=
    (pjM.contMDiffAt.comp t lIn.snd).congr_of_eventuallyEq lIo.symm
  refine ⟨lyQ, wsU, ?_⟩
  have jMm := lIn.mdifferentiableAt (by simp)
  let v : ℝ × EuclideanSpace ℝ (Fin n) := mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ψ t 1
  have zQ := lIg (ψ t) (Q.map_target hβQ) v.1 v.1 v.2 v.2
  have wL : (fun s : ℝ => Q (ψ s)) =ᶠ[𝓝 t] β := by
    filter_upwards [iJ] with s hs
    exact Q.right_inv hs.2.2
  have ae65 := ikV.mdifferentiableAt (by simp)
  have fc8 := (hQs.contMDiffAt (Q.open_source.mem_nhds (Q.map_target hβQ))).mdifferentiableAt (by simp)
  have hdβ : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) Q (ψ t) v = deriv β t := by
    have hh := congrArg (fun A : ℝ →L[ℝ] avh n => A 1)
      (wL.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 (n + 1)))
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (Q ∘ ψ) t 1 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 (n + 1)) β t 1 at hh
    rw [mfderiv_comp t fc8 jMm] at hh
    rw [mfderiv_eq_fderiv] at hh
    convert! hh using 1
  have hdr : v.1 = deriv r t := by
    have hh := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1)
      (cfw.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)))
    erw [mfderiv_comp t mdifferentiableAt_fst jMm, mfderiv_fst] at hh
    rw [mfderiv_eq_fderiv] at hh
    convert! hh using 1
  have hdθ : mfderiv (𝓡 n) (𝓡 n) q (ψ t).2 v.2 = mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1 := by
    have hh := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) => A 1)
      (lIo.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n))
    erw [mfderiv_comp t (pjM.mdifferentiable (by simp) _) jMm.snd,
      mfderiv_comp t mdifferentiableAt_snd jMm, mfderiv_snd] at hh
    convert! hh using 1
  have oW := lIh hcover d (ψ t).2 v.2 v.2
  change d.eSQ.inner (ψ t).2 v.2 v.2 =
    (btO hcover).inner (q (ψ t).2)
      (mfderiv (𝓡 n) (𝓡 n) q (ψ t).2 v.2) (mfderiv (𝓡 n) (𝓡 n) q (ψ t).2 v.2) at oW
  rw [hdθ, lIo.eq_of_nhds] at oW
  change g.inner (Q (ψ t)) _ _ = _ at zQ
  simp only [Prod.mk.eta] at zQ
  rw [hdβ, wL.eq_of_nhds, hdr, cfw.eq_of_nhds, ← pow_two] at zQ
  change g.inner (β t) (deriv β t) (deriv β t) =
    (deriv r t) ^ 2 + (r t) ^ 2 * d.eSQ.inner (ψ t).2 v.2 v.2 at zQ
  rw [oW] at zQ
  have oM := g.wsO hC pjL ht'
  have hsq := congrArg (fun u : ℝ => u ^ 2) oM
  have hnonneg : 0 ≤ g.inner (β t) (deriv β t) (deriv β t) := by
    by_cases hv : deriv β t = 0
    · simp [hv]
    · exact (g.pos _ _ hv).le
  rw [RiemannianMetric.cV, Real.sq_sqrt hnonneg] at hsq
  exact hsq.symm.trans zQ
theorem pjN
    (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level), (d.aRo z).1 = x)
    (x y : at4 p hc) (hxy : dist x y < 2)
    (γ : ℝ → AsymptoticCone p hc) (hγ0 : γ 0 = x.1) (hγ1 : γ 1 = y.1)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    let θ := fun s : ℝ => eST hc x (γ s)
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ θ (Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        (btO hcover).cV (θ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1) =
          dist x y * Real.sqrt (1 - dist x y ^ 2 / 4) /
            (1 - t * (1 - t) * dist x y ^ 2) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let θ := fun s : ℝ => eST hc x (γ s)
  let r := fun s : ℝ => (alk hc (γ s) : ℝ)
  let D := dist x y
  have hbound := jMn hc x y hxy γ hγ0 hγ1 hγ
  have mo (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < r t :=
    hbound.1.trans_le (hbound.2 t ht).2
  have d7 (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      dist (γ s) (γ t) = D * |s - t| := by
    rw [hγ s ⟨hs.1.le, hs.2.le⟩ t ⟨ht.1.le, ht.2.le⟩, mul_comm]
  have hlocal (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    wsQ hcover x γ (show 0 ≤ D from dist_nonneg)
      d7 ht (mo t ⟨ht.1.le, ht.2.le⟩)
  refine ⟨fun t ht => (hlocal t ht).2.1.contMDiffWithinAt, ?_⟩
  intro t ht
  obtain ⟨hrs, _, he⟩ := hlocal t ht
  change D ^ 2 = (deriv r t) ^ 2 + (r t) ^ 2 *
    (btO hcover).inner (θ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1) at he
  have hr := mo t ⟨ht.1.le, ht.2.le⟩
  have hr2 : (r t) ^ 2 = 1 - t * (1 - t) * D ^ 2 := (hbound.2 t ⟨ht.1.le, ht.2.le⟩).1
  have iJ : (fun s : ℝ => (r s) ^ 2) =ᶠ[𝓝 t] (fun s => 1 - s * (1 - s) * D ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hbound.2 s ⟨hs.1.le, hs.2.le⟩).1
  have wsV : HasDerivAt (fun s : ℝ => 1 - s * (1 - s) * D ^ 2) ((2 * t - 1) * D ^ 2) t := by
    convert! (((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).mul_const
      (D ^ 2)).const_sub 1 using 1
    simp only [Pi.sub_apply, id_eq]
    ring
  have hdr : 2 * r t * deriv r t = (2 * t - 1) * D ^ 2 := by
    have hd := (hrs.differentiableAt (by simp)).hasDerivAt.pow 2
    have hh := (hd.congr_of_eventuallyEq iJ.symm).unique wsV
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hh
  let N := (btO hcover).cV (θ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hinner : (btO hcover).inner (θ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1) = N ^ 2 := by
    dsimp only [N, RiemannianMetric.cV]
    rw [Real.sq_sqrt]
    by_cases hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) θ t 1 = 0
    · simp [hv]
    · exact ((btO hcover).pos _ _ hv).le
  rw [hinner] at he
  have lP : (r t) ^ 4 * N ^ 2 = D ^ 2 * (1 - D ^ 2 / 4) := by
    have he' := congrArg (fun u : ℝ => u * (r t) ^ 2) he
    have hd' := congrArg (fun u : ℝ => u ^ 2) hdr
    have hr' := congrArg (fun u : ℝ => u * D ^ 2) hr2
    nlinarith only [he', hd', hr']
  have hD : 0 ≤ D := dist_nonneg
  have hdisc : 0 ≤ 1 - D ^ 2 / 4 := by dsimp only [D]; nlinarith [dist_nonneg (x := x) (y := y)]
  have hroot := Real.sq_sqrt hdisc
  have ad7 : N * (r t) ^ 2 = D * Real.sqrt (1 - D ^ 2 / 4) := by
    have hI8 := congrArg (fun u : ℝ => u * D ^ 2) hroot
    have hleft : 0 ≤ N * (r t) ^ 2 := mul_nonneg hN (sq_nonneg _)
    have hright : 0 ≤ D * Real.sqrt (1 - D ^ 2 / 4) := mul_nonneg hD (Real.sqrt_nonneg _)
    nlinarith only [lP, hI8, hleft, hright]
  change N = D * Real.sqrt (1 - D ^ 2 / 4) / (1 - t * (1 - t) * D ^ 2)
  rw [← hr2]
  exact (eq_div_iff (pow_ne_zero 2 hr.ne')).mpr ad7
private theorem lIp {D : ℝ} (hD : 0 ≤ D) (hD2 : D < 2) (t : ℝ) :
    0 < 1 - t * (1 - t) * D ^ 2 := by
  have hdisc : 0 < 1 - D ^ 2 / 4 := by nlinarith
  nlinarith [sq_nonneg ((t - 1 / 2) * D)]
private theorem wsW {D : ℝ} (hD : 0 ≤ D) (hD2 : D < 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.arctan ((2 * s - 1) * D / (2 * Real.sqrt (1 - D ^ 2 / 4))))
      (D * Real.sqrt (1 - D ^ 2 / 4) / (1 - t * (1 - t) * D ^ 2)) t := by
  let k := Real.sqrt (1 - D ^ 2 / 4)
  have hk : 0 < k := Real.sqrt_pos.mpr (by nlinarith)
  have hk2 : k ^ 2 = 1 - D ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hden := lIp hD hD2 t
  have hd := ((((hasDerivAt_id t).const_mul 2).sub_const 1).mul_const D).div_const (2 * k)
  convert! hd.arctan using 1
  change D * k / (1 - t * (1 - t) * D ^ 2) =
    1 / (1 + ((2 * t - 1) * D / (2 * k)) ^ 2) * (2 * 1 * D / (2 * k))
  have hpos : 0 < 1 + ((2 * t - 1) * D / (2 * k)) ^ 2 := by positivity
  field_simp [hk.ne', hden.ne']
  field_simp [show 1 - D ^ 2 * t * (1 - t) ≠ 0 by nlinarith [hden]]
  nlinarith [congrArg (fun u : ℝ => u * D) hk2]
private theorem wsX {D : ℝ} (hD : 0 ≤ D) (hD2 : D < 2) :
    2 * Real.arctan (D / (2 * Real.sqrt (1 - D ^ 2 / 4))) = Real.arccos (1 - D ^ 2 / 2) := by
  let k := Real.sqrt (1 - D ^ 2 / 4)
  have hk : 0 < k := Real.sqrt_pos.mpr (by nlinarith)
  have hk2 : k ^ 2 = 1 - D ^ 2 / 4 := Real.sq_sqrt (by nlinarith)
  have hcos : Real.cos (2 * Real.arctan (D / (2 * k))) = 1 - D ^ 2 / 2 := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    have hpos : 0 < 1 + (D / (2 * k)) ^ 2 := by positivity
    field_simp
    nlinarith [hk2]
  rw [← hcos, Real.arccos_cos]
  · exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (div_nonneg hD (by positivity)))
  · linarith [Real.arctan_lt_pi_div_two (D / (2 * k))]
theorem wsY
    (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level), (d.aRo z).1 = x)
    (x y : at4 p hc) (hxy : dist x y < 2)
    (γ : ℝ → AsymptoticCone p hc) (hγ0 : γ 0 = x.1) (hγ1 : γ 1 = y.1)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    (btO hcover).pathELength (fun s => eST hc x (γ s)) 0 1 =
      ENNReal.ofReal (Real.arccos (1 - dist x y ^ 2 / 2)) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let θ := fun s : ℝ => eST hc x (γ s)
  let D := dist x y
  let f := fun s : ℝ => D * Real.sqrt (1 - D ^ 2 / 4) / (1 - s * (1 - s) * D ^ 2)
  have hD : 0 ≤ D := dist_nonneg
  have hD2 : D < 2 := hxy
  have hf : Continuous f := by
    apply Continuous.div continuous_const
      (continuous_const.sub ((continuous_id.mul (continuous_const.sub continuous_id)).mul continuous_const))
    intro t
    exact (lIp hD hD2 t).ne'
  have hfpos (t : ℝ) : 0 ≤ f t :=
    div_nonneg (mul_nonneg hD (Real.sqrt_nonneg _)) (lIp hD hD2 t).le
  have uj : (btO hcover).pathELength θ 0 1 =
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (f t) := by
    rw [(btO hcover).aUb,
      ← restrict_Ioo_eq_restrict_Icc]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact congrArg ENNReal.ofReal
      ((pjN hcover x y hxy γ hγ0 hγ1 hγ).2 t ht)
  rw [uj, ← ofReal_integral_eq_lintegral_ofReal
    (hf.continuousOn.integrableOn_Icc) (Filter.Eventually.of_forall hfpos)]
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc (0 : ℝ) 1) => wsW hD hD2 t)
    (hf.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at avp
  have akj : (∫ t in Icc (0 : ℝ) 1, f t) = Real.arccos (1 - D ^ 2 / 2) := by
    calc
      _ = Real.arctan (D / (2 * Real.sqrt (1 - D ^ 2 / 4))) -
          Real.arctan (-(D / (2 * Real.sqrt (1 - D ^ 2 / 4)))) := by
        simpa only [mul_one, sub_self, zero_sub, mul_zero, sub_zero, neg_mul, neg_div,
          show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using avp
      _ = 2 * Real.arctan (D / (2 * Real.sqrt (1 - D ^ 2 / 4))) := by rw [Real.arctan_neg]; ring
      _ = _ := wsX hD hD2
  rw [akj]
theorem wsZ
    (hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level), (d.aRo z).1 = x)
    (x y : at4 p hc) (hxy : dist x y < 2)
    (γ : ℝ → AsymptoticCone p hc) (hγ0 : γ 0 = x.1) (hγ1 : γ 1 = y.1)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist x y) :
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    (btO hcover).edist x y ≤ ENNReal.ofReal (Real.arccos (1 - dist x y ^ 2 / 2)) := by
  let := aZX hc n hcover
  let := a4t hc n hcover
  let θ := fun s : ℝ => eST hc x (γ s)
  have hbound := jMn hc x y hxy γ hγ0 hγ1 hγ
  have mo (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < alk hc (γ t) :=
    hbound.1.trans_le (hbound.2 t ht).2
  obtain ⟨P, hP⟩ := pjO hc x y hxy γ hγ0 hγ1 hγ
  have hθP (t : unitInterval) : θ t = P t := by
    apply Subtype.ext
    exact (pjK x (mo t t.property)).trans (hP t).symm
  have pjP : ContinuousOn θ (Icc (0 : ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact P.continuous.congr (fun t => (hθP t).symm)
  have hθ0 : θ 0 = x := (hθP 0).trans P.source
  have hθ1 : θ 1 = y := (hθP 1).trans P.target
  have djv := (pjN hcover x y hxy γ hγ0 hγ1 hγ).1
  have uj := wsY hcover x y hxy γ hγ0 hγ1 hγ
  let g := btO hcover
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : at4 p hc → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : at4 p hc → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace (at4 p hc) := EMetricSpace.ofRiemannianMetric (𝓡 n) _
  let l := 𝓝[Ioo (0 : ℝ) (1 / 2)] 0
  have hl : NeBot l := by
    dsimp only [l]
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
    norm_num
  have hs : Tendsto (fun s : ℝ => s) l (𝓝[Icc (0 : ℝ) 1] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨hs.1.le, by linarith [hs.2]⟩
  have ht : Tendsto (fun s : ℝ => 1 - s) l (𝓝[Icc (0 : ℝ) 1] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hc1 : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
      have hh := (hc1.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) (1 / 2)))
      simpa only [sub_zero] using hh
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have abE : Tendsto (fun s : ℝ => g.edist (θ s) (θ (1 - s))) l (𝓝 (g.edist x y)) := by
    have hh := ((pjP 0 (by norm_num)).tendsto.comp hs).edist
      ((pjP 1 (by norm_num)).tendsto.comp ht)
    rw [hθ0, hθ1] at hh
    convert! hh using 1
  apply le_of_tendsto abE
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : s ≤ 1 - s := by linarith [hs.2]
  have hsub : Icc s (1 - s) ⊆ Ioo (0 : ℝ) 1 := by
    intro u hu
    exact ⟨lt_of_lt_of_le hs.1 hu.1, by linarith [hu.2, hs.1]⟩
  have hdist : g.edist (θ s) (θ (1 - s)) ≤ g.pathELength θ s (1 - s) :=
    Manifold.riemannianEDist_le_pathELength ((djv.of_le (by simp)).mono hsub) rfl rfl hst
  exact hdist.trans ((Manifold.pathELength_mono hs.1.le (by linarith [hs.1])).trans_eq uj)
end Poincare.air.alU
namespace PoincareMT.RiemannianMetric
open Poincare.air.alU
theorem wsD
    {m n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [NoncompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (g : RiemannianMetric m M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) (p : M) :
    letI := g.toMetricSpace
    let hc := g.a4u D hcomplete hsec p
    ∀ hcover : ∀ x : at4 p hc,
      ∃ (d : ar7 hc n) (z : d.Level), (d.aRo z).1 = x,
    letI := aZX hc n hcover
    letI := a4t hc n hcover
    ∀ x y : at4 p hc, dist x y < 2 →
      (btO hcover).edist x y ≤ ENNReal.ofReal (Real.arccos (1 - dist x y ^ 2 / 2)) := by
  let := g.toMetricSpace
  dsimp only
  intro hcover
  let hc := g.a4u D hcomplete hsec p
  let := aZX hc n hcover
  let := a4t hc n hcover
  intro x y hxy
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := g.pjQ D hcomplete hsec p x.1 y.1
  exact wsZ hcover x y hxy γ hγ0 hγ1 hγ
end PoincareMT.RiemannianMetric
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.apL
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
attribute [local instance] bY.aK7 bY.aK8
  bY.aK9
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Ql M]
  {S : akq 3 M} (G : apL S) {q : ℕ → M}
  (L : al3
    (fun _ => afq.a4G (M := M))
    (fun _ => G.aED.shrink.metric)
    (fun k => equivShrink M (q k)) 1)
  (B : G.dGs L)
  {N : Type*} [Qa N]
  [Qc (Qb ℝ (Fin 2)) N] [Qe (𝓡 2) ∞ N]
def eXT
    (e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L.f9.carrier)
    (u : N → ℝ) (k : ℕ) (y : N) : M :=
  G.bwy L (B.subsequence k) (e (y, u y))
variable [T3Space N] [Qd N] [Qf N]
structure fqi
    (h : RiemannianMetric 2 N)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L.f9.carrier)
    (base : N) where
  offset : ℕ
  height : ℕ → N → ℝ
  bYb : ∀ k, Qp (𝓡 2) 𝓘(ℝ, ℝ) ∞ (height k)
  zgo : ∀ k y, height k y ∈ Ioo (-1) 1
  qiN : ∀ k, height k base = 0
  arY : ∀ k y, e (y, height k y) ∈ L.exhaustion (B.subsequence (k + offset))
  qiO : ∀ k y,
    S.potential (G.eXT L B e (height k) (k + offset) y) =
      S.potential (q (L.subsequence (B.subsequence (k + offset))))
  j30 : ∀ k, Qp (𝓡 2) (𝓡 3) ∞
    (G.eXT L B e (height k) (k + offset))
  graph_injective : ∀ k, Injective (G.eXT L B e (height k) (k + offset))
  mmP : ∀ k y, Injective (mfderiv (𝓡 2) (𝓡 3)
    (G.eXT L B e (height k) (k + offset)) y)
  metric : ℕ → RiemannianMetric 2 N
  do4 : ∀ k y (v w : Qj (𝓡 2) y),
    (metric k).inner y v w =
      S.metric.inner (G.eXT L B e (height k) (k + offset) y)
        (mfderiv (𝓡 2) (𝓡 3) (G.eXT L B e (height k) (k + offset)) y v)
        (mfderiv (𝓡 2) (𝓡 3) (G.eXT L B e (height k) (k + offset)) y w)
  zgp : ∀ δ > 0, ∀ᶠ k in atTop,
    (∀ y, |height k y| ≤ δ) ∧ ∀ y (v : Qj (𝓡 2) y),
      |mvfderiv (𝓡 2) (height k) y v| ≤ δ * h.cV y v
  qig : Tendsto (fun k => (metric k).e6.real univ) atTop
    (𝓝 (h.e6.real univ))
namespace fqi
variable {G L B} {h : RiemannianMetric 2 N}
  {e : (N × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ L.f9.carrier}
  {base : N} (A : G.fqi L B h e base)
def map (k : ℕ) : N → M :=
  G.eXT L B e (A.height k) (k + A.offset)
theorem map_base (c3E : e (base, 0) = L.base) (k : ℕ) :
    A.map k base = q (L.subsequence (B.subsequence (k + A.offset))) := by
  change G.bwy L (B.subsequence (k + A.offset))
    (e (base, A.height k base)) = _
  rw [A.qiN, c3E, G.j3S]
end fqi
end PoincareMT.apL
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
theorem jT9
    (S : afB.{u})
    (p : afC S.constants) {theta R : ℝ} (hR : 0 < R)
    (pointwise : ∀ v ∈ Icc 0 theta, ∀ z : cZ,
      ∃ A0 adu aUR Q0 : ℝ, ∃ V : Set cZ,
        0 < A0 ∧ 0 < adu ∧ 0 < aUR ∧ 0 < Q0 ∧ IsOpen V ∧ z ∈ V ∧
        ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
        ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
          ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
          ∀ (F : kW.{u}) (O : adG F),
            O.H ≤ wO (p.i + 1) →
          ∀ prior : apF p F O,
            ayj F → ai7 F →
            aJk p F O nO cutoff →
            (∀ b ∈ abg O ∩ aOG p,
              F.parameters.delta b ≤ cutoff) →
          ∀ (t : ℝ) (hT : t ∈ F.lG),
          ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
            (J : Set ℝ)
            (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
              ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
            (initial : asT F t hT i A),
            atT F
              (O.aUS prior.alW).anT A eta e initial.chart →
          ∀ hzero : (0 : ℝ) ∈ J,
            (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
              HEq (e.forward 0 hzero y) y) →
            0 < F.parameters.h t →
          ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
            |s - v| < aUR → ∀ z' ∈ V,
            let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
            let x := e.forward s hs (initial.chart z')
            let Q := (F.connection base).aF x
            base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
            apl F (abg O ∩ Iio base) nO →
            Q * (base - t) ∈ Icc 0 1 →
            ajR F base x S.setup.epsilon S.setup.C) :
    ∃ A0 adu Q0 : ℝ, 0 < A0 ∧ R < A0 ∧ 0 < adu ∧ adu ≤ 1 / 1000 ∧ 0 < Q0 ∧
      ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ (t : ℝ) (hT : t ∈ F.lG),
        ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
          (J : Set ℝ)
          (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
            ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
          (initial : asT F t hT i A),
          atT F
            (O.aUS prior.alW).anT A eta e initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (e.forward 0 hzero y) y) →
          0 < F.parameters.h t →
        ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
          ∀ z, S.n5.metric.edist 0 z ≤ ENNReal.ofReal R →
          let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
          let x := e.forward s hs (initial.chart z)
          let Q := (F.connection base).aF x
          base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
          Q * (base - t) ∈ Icc 0 1 →
          ajR F base x S.setup.epsilon S.setup.C := by
  classical
  let K : Set (ℝ × cZ) :=
    Icc 0 theta ×ˢ {z | S.n5.metric.edist 0 z ≤ ENNReal.ofReal R}
  have hK : IsCompact K := isCompact_Icc.prod
    (M36.byJ S.n5 hR.le)
  have hlocal (w : K) := pointwise w.val.1 w.property.1 w.val.2
  choose radius accuracy aUR threshold V czB lZo lZp aCi
    hV b0Y transfer using hlocal
  let cover (w : K) : Set (ℝ × cZ) :=
    {s | |s - w.val.1| < aUR w} ×ˢ V w
  have lZq (w : K) : IsOpen (cover w) :=
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).prod (hV w)
  have dqK : K ⊆ ⋃ w : K, cover w := by
    intro w hw
    refine mem_iUnion.mpr ⟨⟨w, hw⟩, ?_, b0Y ⟨w, hw⟩⟩
    simpa only [sub_self, abs_zero, mem_ofPred_eq] using lZp ⟨w, hw⟩
  obtain ⟨T, bdn⟩ := hK.elim_finite_subcover cover lZq dqK
  have hbounds (T : Finset K) :
      ∃ A0 Q0 adu : ℝ, 0 < A0 ∧ R < A0 ∧ 0 < Q0 ∧ 0 < adu ∧ adu ≤ 1 / 1000 ∧
        ∀ w ∈ T, radius w ≤ A0 ∧ threshold w ≤ Q0 ∧ adu ≤ accuracy w := by
    induction T using Finset.induction with
    | empty =>
        refine ⟨R + 1, 1, 1 / 1000, by linarith, by linarith,
          zero_lt_one, by norm_num, le_rfl, ?_⟩
        simp
    | @insert w T _ ih =>
        obtain ⟨A0, Q0, adu, hA0, eUU, hQ0, aqQ, auU, hbound⟩ := ih
        refine ⟨max (radius w) A0, max (threshold w) Q0, min (accuracy w) adu,
          hA0.trans_le (le_max_right _ _), eUU.trans_le (le_max_right _ _),
          hQ0.trans_le (le_max_right _ _), lt_min (lZo w) aqQ,
          (min_le_right _ _).trans auU, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨le_max_left _ _, le_max_left _ _, min_le_left _ _⟩
        · obtain ⟨ha, hq, he⟩ := hbound z hz
          exact ⟨ha.trans (le_max_right _ _), hq.trans (le_max_right _ _),
            (min_le_right _ _).trans he⟩
  obtain ⟨A0, Q0, adu, hA0, eUU, hQ0, aqQ, auU, hbound⟩ := hbounds T
  refine ⟨A0, adu, Q0, hA0, eUU, aqQ, auU, hQ0, ?_⟩
  intro A hA eta jh fXY nO aqL akr
  have j8 (w : T) := transfer w.val A ((hbound w.val w.property).1.trans hA)
    eta jh (fXY.trans (hbound w.val w.property).2.2) nO aqL akr
  choose cutoff lZr _hCutoffLast control using j8
  have ai4 (Z : Finset T) : ∃ d : ℝ, 0 < d ∧ ∀ w ∈ Z, d ≤ cutoff w := by
    induction Z using Finset.induction with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert w Z _ ih =>
        obtain ⟨d, hd, cQ⟩ := ih
        refine ⟨min (cutoff w) d, lt_min (lZr w) hd, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (cQ z hz)
  obtain ⟨d, hd, cQ⟩ := ai4 Finset.univ
  refine ⟨min (p.Delta (Fin.last p.i)) d,
    lt_min (p.cna _) hd, min_le_left _ _, ?_⟩
  intro F O hH prior aGd ab5 next overlap t hT hn i J e initial comparison
    hzero based hh s hs hst hJ z hz
  dsimp only
  intro hBase aAE aN1 auz eLP
  have hsz : (s, z) ∈ K := ⟨hst, hz⟩
  obtain ⟨w, hwT, iwR⟩ := mem_iUnion₂.mp (bdn hsz)
  let wT : T := ⟨w, hwT⟩
  have aix : min (p.Delta (Fin.last p.i)) d ≤ cutoff wT :=
    (min_le_right _ _).trans (cQ wT (Finset.mem_univ _))
  exact control wT F O hH prior aGd ab5 (next.bwg aix)
    (fun b hb => (overlap b hb).trans aix) t hT i J e initial comparison hzero
    based hh s hs hst hJ iwR.1 z iwR.2 hBase
    ((hbound w hwT).2.1.trans aAE) aN1 auz eLP
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem pIP
    {g0 : k5} {G : anL g0}
    {atlas : a4w} {v gamma : ℝ} {z : cZ}
    (N : a6W atlas G v gamma z
      (Icc (-v * (G.connection v).aF z) 0))
    (cQ : gamma ≤ 1 / 1200)
    (hdisjoint : Disjoint N.patch.carrier
      {y | g0.metric.edist 0 y ≤ ENNReal.ofReal (g0.s9.radius + 4)})
    (tO : v * (G.connection v).aF z < 1 + gamma)
    (a : e8) (ha : a.2 ∈ Ioo (-gamma⁻¹) gamma⁻¹)
    (w : aiK a) :
    oP g0.metric N.patch.coordinate a w w ≤
      (51 / 50 : ℝ) ^ 2 * ada 0 a w w := by
  let p := lN.wP.symm (0, a.2)
  have hp : lN.wP p = (0, a.2) :=
    lN.wP.apply_symm_apply (0, a.2)
  have lC : lN.ak1 a.1 p = a := by
    change ((chartAt (EuclideanSpace ℝ (Fin 2)) a.1).symm
      (lN.wP p).1, (lN.wP p).2) = a
    rw [hp]
    apply Prod.ext
    · have h := (chartAt (Qb ℝ (Fin 2)) a.1).left_inv
        (mem_chart_source (Qb ℝ (Fin 2)) a.1)
      simpa only [lN.aLa] using h
    · rfl
  let D := mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (lN.ak1 a.1) p
  obtain ⟨e, he⟩ := lN.fWg a.1 p
  let b : Qb ℝ (Fin 3) := e.symm w
  have hb : D b = w := by
    change mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (lN.ak1 a.1) p (e.symm w) = w
    rw [← he]
    exact e.apply_symm_apply w
  have hN : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      N.patch.coordinate (lN.ak1 a.1 p) := by
    apply (N.patch.av5.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ?_)).mdifferentiableAt (by simp)
    rw [lC]
    exact ⟨mem_univ _, ha⟩
  have hchain := mfderiv_comp p hN
    ((lN.chE a.1 p).mdifferentiableAt (by simp))
  have oq : ada 0 (lN.ak1 a.1 p) (D b) (D b) =
      lN.bJw 0 p b b := by
    dsimp only [D]
    rw [lN.dEI]
    change 2 * (1 - (0 : ℝ)) *
        inner ℝ
          (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
            ((chartAt (Qb ℝ (Fin 2)) a.1).symm
              (lN.wP p).1)
            (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qb ℝ (Fin 2)) a.1).symm
              (lN.wP p).1 (lN.wP b).1))
          (mfderiv (𝓡 2) (𝓡 3) (fun q : aZ => q.1)
            ((chartAt (Qb ℝ (Fin 2)) a.1).symm
              (lN.wP p).1)
            (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qb ℝ (Fin 2)) a.1).symm
              (lN.wP p).1 (lN.wP b).1)) +
        (lN.wP b).2 * (lN.wP b).2 = _
    rw [lN.lRw, lN.dEJ]
    ring
  have hbound := (pIQ N cQ hdisjoint tO
    a.1 a.2 ha b).2
  change g0.metric.inner (N.patch.coordinate (lN.ak1 a.1 p))
      (mfderiv (𝓡 3) (𝓡 3) (N.patch.coordinate ∘ lN.ak1 a.1) p b)
      (mfderiv (𝓡 3) (𝓡 3) (N.patch.coordinate ∘ lN.ak1 a.1) p b) ≤
        (51 / 50 : ℝ) ^ 2 * lN.bJw 0 p b b at hbound
  rw [hchain] at hbound
  change oP g0.metric N.patch.coordinate
    (lN.ak1 a.1 p) (D b) (D b) ≤
      (51 / 50 : ℝ) ^ 2 * lN.bJw 0 p b b at hbound
  rw [← oq, hb, lC] at hbound
  exact hbound
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.je
variable {g0 : k5} {G : anL g0}
  {atlas : a4w} {v gamma : ℝ} {z : cZ}
  (N : a6W atlas G v gamma z
    (Icc (-v * (G.connection v).aF z) 0))
  (cQ : gamma ≤ 1 / 1200)
  (hdisjoint : Disjoint N.patch.carrier
    {y | g0.metric.edist 0 y ≤ ENNReal.ofReal (g0.s9.radius + 4)})
  (tO : v * (G.connection v).aF z < 1 + gamma)
include cQ hdisjoint tO
section fXu
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xBR
    {y : cZ} (hy : y ∈ N.patch.carrier)
    (w : Qj (𝓡 3) y) :
    |mvfderiv (𝓡 3) (fun x => (N.patch.inverse x).2) y w| ≤
      (29 / 20 : ℝ) * g0.metric.cV y w := by
  obtain ⟨⟨q, s⟩, hs, rfl⟩ := N.patch.baW.symm ▸ hy
  let p := lN.wP.symm (0, s)
  have hp : lN.wP p = (0, s) :=
    lN.wP.apply_symm_apply (0, s)
  have hdom : (lN.wP p).2 ∈ Ioo (-gamma⁻¹) gamma⁻¹ := by
    simpa only [hp] using hs.2
  have lC : lN.ak1 q p = (q, s) := by
    change ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm
      (lN.wP p).1, (lN.wP p).2) = _
    rw [hp]
    apply Prod.ext
    · have h := (chartAt (Qb ℝ (Fin 2)) q).left_inv
        (mem_chart_source (Qb ℝ (Fin 2)) q)
      simpa only [lN.aLa] using h
    · rfl
  let f := N.patch.coordinate ∘ lN.ak1 q
  let A := mfderiv (𝓡 3) (𝓡 3) f p
  obtain ⟨e, heA⟩ := N.patch.fmu q hdom
  let v : Qb ℝ (Fin 3) := e.symm w
  have hv : A v = w := by
    change mfderiv (𝓡 3) (𝓡 3) f p (e.symm w) = w
    rw [← heA]
    exact e.apply_symm_apply w
  have d7 := (pIQ N cQ hdisjoint tO
    q s hs.2 v).1
  change (20 / 29 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤ g0.metric.inner (f p) (A v) (A v) at d7
  have hroot : (g0.metric.cV (f p) (A v)) ^ 2 =
      g0.metric.inner (f p) (A v) (A v) :=
    Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ (20 / 29 : ℝ) ^ 2 * ‖v‖ ^ 2).trans d7)
  have hnorm : ‖v‖ ≤ (29 / 20 : ℝ) * g0.metric.cV (f p) (A v) := by
    have hnonneg : 0 ≤ g0.metric.cV (f p) (A v) := Real.sqrt_nonneg _
    nlinarith [norm_nonneg v]
  have mJ : |(lN.wP v).2| ≤ ‖v‖ :=
    PiLp.norm_apply_le v (2 : Fin 3)
  have hdiff : mvfderiv (𝓡 3) (fun x => (N.patch.inverse x).2) (f p) (A v) =
      (lN.wP v).2 := N.patch.lSq q hdom v
  have hbound := (congrArg abs hdiff).trans_le (mJ.trans hnorm)
  rw [hv] at hbound
  change |mvfderiv (𝓡 3) (fun x => (N.patch.inverse x).2)
    (N.patch.coordinate (lN.ak1 q p)) w| ≤
      (29 / 20 : ℝ) * g0.metric.cV
        (N.patch.coordinate (lN.ak1 q p)) w at hbound
  rwa [lC] at hbound
end fXu
theorem xBS
    (p : ℝ → cZ)
    (hp : Qi 𝓘(ℝ, ℝ) (𝓡 3) 1 p (Icc 0 1))
    (himage : MapsTo p (Icc (0 : ℝ) 1) N.patch.carrier) :
    edist (N.patch.inverse (p 0)).2 (N.patch.inverse (p 1)).2 ≤
      ENNReal.ofReal (29 / 20 : ℝ) * g0.metric.pathELength p 0 1 := by
  let : Bundle.RiemannianBundle (Qj (𝓡 3) : cZ → Type _) :=
    ⟨g0.metric.toRiemannianMetric⟩
  have hnorm (x : cZ) (w : Qj (𝓡 3) x) :
      ‖w‖ = g0.metric.cV x w := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hbound (x : cZ) (hx : x ∈ N.patch.carrier) :
      ‖mvfderiv (𝓡 3) (fun y => (N.patch.inverse y).2) x‖ₑ ≤
        ENNReal.ofReal (29 / 20 : ℝ) := by
    apply ContinuousLinearMap.opENorm_le_bound
    intro w
    have hb := ENNReal.ofReal_le_ofReal
      (xBR N cQ hdisjoint tO hx w)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 29 / 20)] at hb
    simpa only [← ofReal_norm, hnorm, Real.norm_eq_abs] using hb
  exact Poincare.eKT
    (M := cZ) (E := Qb ℝ (Fin 3)) (F := ℝ)
    (I := 𝓡 3) (f := fun y => (N.patch.inverse y).2) (s := N.patch.carrier)
    (K := Real.toNNReal (29 / 20 : ℝ))
    (fun x hx => (N.patch.itZ hx).of_le (by simp))
    (fun x hx => by exact hbound x hx) hp himage
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xCB
    (P : aBn.{u}) (S : afB.{u})
    (B : aG5.{u} S.setup.C)
    (p : afC S.constants) (hp : S.avL p)
    {m M R jUt : ℝ} (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (jUu : 0 < jUt) :
    ∃ L d Q0 : ℝ, 1 ≤ L ∧ 2 / m ≤ L ∧ 0 < d ∧ d ≤ m ∧ d ≤ 1 ∧ 0 < Q0 ∧
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ _prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ t ∈ abg O ∩ aOG p,
            F.parameters.delta t ≤ cutoff) →
        ∀ {base Q : ℝ}, base ∈ Ico (wO p.i) O.H → Q0 ≤ Q →
          nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
        ∀ (T : ℝ) (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
          (i : Fin (F.event T hT).w6) (old : bPS F T hT i),
          Q * (base - T) ∈ Icc (0 : ℝ) 1 →
          m ≤ Q / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) →
          Q / (((F.event T hT).vP i).b9.scale⁻¹ ^ 2) ≤ M →
        let N := ((F.event T hT).vP i).b9
        let q := N.scale⁻¹ ^ 2
        let H := Q / q
        let u := -1 + d / (4 * H)
        let c := H * (u + 1 / 2)
        let shift := -(Q * (base - T)) - H / 2
        let phi := fun s : ℝ => -1 / 2 + s / H
        let V := N.region (-R) R
        ∃ hc : c < 0, ∃ (b : ℝ) (_hb : b ∈ Icc (c - 2 * d) c),
          ∃ E : rJ F (F.event T hT).terminal
              (base + shift / Q) Q (Icc b 0) V,
            (∀ s ∈ Icc c 0, phi s ∈ Ioo (-1 : ℝ) 0) ∧
            (∀ s (_hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0)
                (z8 : phi s ∈ Ioo (-1 : ℝ) 0),
              (⟨(base + shift / Q) + s / Q, E.forward s hs'⟩ :
                (t : ℝ) × ((F.event T hT).terminal.carrier → (F.slice t).carrier)) =
                ⟨T + phi s / q, old.cylinder.forward (phi s) z8⟩) ∧
            (∀ s (hs : s ∈ Icc b c), ∀ x ∈ V,
              (F.connection ((base + shift / Q) + s / Q)).aF
                (E.forward s ⟨hs.1, hs.2.trans hc.le⟩ x) ≤ 4 * L * Q ∧
              |(F.connection ((base + shift / Q) + s / Q)).iQ
                (E.forward s ⟨hs.1, hs.2.trans hc.le⟩ x)| ≤ (13 * max (4 * L) 1) * Q ∧
              (F.connection ((base + shift / Q) + s / Q)).agn
                (E.forward s ⟨hs.1, hs.2.trans hc.le⟩ x) ≤ jUt * Q) ∧
            phi b < -1 - 3 * d / (4 * M) := by
  obtain ⟨dFa, lZh, aGb, xGC⟩ :=
    xEU S.apM hR.le
  let A := 2 * (S.n5.s9.radius + 5) + 1
  have hA : 2 * (S.n5.s9.radius + 5) < A := by
    dsimp only [A]
    linarith
  have xGD : S.n5.s9.radius + 5 < A := by
    linarith [S.n5.s9.radius_pos]
  obtain ⟨xGE, xGF, _hetaGeoSmall, xGG⟩ := xGC A hA
  obtain ⟨rate, apU, xGH⟩ := xGI S p hp
  obtain ⟨xGJ, xGK, _hetaRateSmall, c2F⟩ :=
    xGH (1 / 2) (by norm_num) (by norm_num) A xGD
  let eta := min xGE xGJ
  have jh : 0 < eta := lt_min xGF xGK
  obtain ⟨L, d, hL, hmL, hd, hdm, dE8, tO, ddv⟩ :=
    xGL (dqy S B) hm apU
      (by norm_num : (0 : ℝ) < 1 / 2)
  let Q0 := max 128 (max (64 * (M + 4))
    (max B.bo6 (bP8 (4 * L) jUt)))
  have hQ0 : 0 < Q0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨L, d, Q0, hL, hmL, hd, hdm, dE8, hQ0, ?_⟩
  intro nO aqL akr
  obtain ⟨cTp, eco, cCo, anchor⟩ :=
    c2F eta jh (min_le_right _ _) nO aqL akr
  let dmX := B.delta S.setup.n5 S.constants
  let cutoff := min cTp (min dFa dmX)
  have aix : 0 < cutoff := lt_min eco (lt_min lZh (B.avI _ _))
  have cCr : cutoff ≤ cTp := min_le_left _ _
  have iwQ : cutoff ≤ dFa := (min_le_right _ _).trans (min_le_left _ _)
  have bkA : cutoff ≤ dmX := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cutoff, aix, cCr.trans cCo, ?_⟩
  intro F O hH prior aGd aLl next overlap base Q hBase aAE aCi
    auz T hT hnT i old aoM hmH hHM
  let N := ((F.event T hT).vP i).b9
  let q := N.scale⁻¹ ^ 2
  let H := Q / q
  let u := -1 + d / (4 * H)
  let c := H * (u + 1 / 2)
  let shift := -(Q * (base - T)) - H / 2
  let phi := fun s : ℝ => -1 / 2 + s / H
  let V := N.region (-R) R
  have cJ1 : 128 ≤ Q := (le_max_left _ _).trans aAE
  have hQ : 0 < Q := by linarith only [cJ1]
  have aN1 : 64 * (M + 4) ≤ Q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans aAE
  have xGM : B.bo6 ≤ Q :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans aAE
  have bT5 : bP8 (4 * L) jUt ≤ Q :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans aAE
  have lZJ := lZi p hBase hH cJ1 aoM
  have hdelta : F.parameters.delta T ≤ dFa := (overlap T lZJ).trans iwQ
  have cQ : F.parameters.delta T ≤ 1 / 200 :=
    hdelta.trans (aGb.trans (by norm_num))
  have awR : F.n5 = S.setup.n5 := by
    rw [prior.alW, hp.ayk]
  have hC : F.parameters.C = S.setup.C := by rw [prior.C_eq, hp.ayk]
  have lZY : ∀ t ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
      F.parameters.delta t ≤ B.delta S.setup.n5 S.constants := by
    intro t ht
    exact (overlap t ⟨ht.1, ht.2.1, ht.2.2.trans_le hH⟩).trans bkA
  obtain ⟨hc, b, hb, E, z8, yA, hbounds, hstop⟩ :=
    xCb S B p P hm hd hdm dE8 hL hmL tO jUu
      O awR prior.aZ0 hC hBase aN1 xGM aCi aLl
      auz lZY bT5 hT i old cQ aoM hmH hHM hR
  change b ∈ Icc (c - 2 * d) c at hb
  refine ⟨hc, b, hb, E, z8, yA, hbounds, ?_⟩
  rcases hstop with atN | ⟨lZa, _hbirthOld, aAm, hcap⟩
  · exact atN
  exfalso
  let bottom : b ∈ Icc b 0 := ⟨le_rfl, hb.2.trans hc.le⟩
  let birth := (base + shift / Q) + b / Q
  let h := F.parameters.h birth
  let sigma := (c - b) / (Q * h ^ 2)
  let : Nonempty (F.slice birth).carrier := ⟨E.forward b bottom N.center⟩
  obtain ⟨j, y, xGN, fWS⟩ := hcap
  obtain ⟨x, hx, hxy⟩ := xGN
  have pLf : E.forward b bottom x ∈ ((F.event birth aAm).caps j).carrier :=
    hxy.symm ▸ fWS
  have a8C : 0 < H := hm.trans_le hmH
  have lZZ : shift ≤ 0 := by
    dsimp only [shift]
    linarith only [aoM.1, a8C]
  obtain ⟨_hu, _hu34, _hshiftRaw, adr, _hlong⟩ :=
    pJU hm hd hdm dE8 hmH hHM aoM
  have hsum : shift + c = -(Q * (base - T)) + H * u := by
    dsimp only [shift, c]
    ring
  have ko : -(M + 3) ≤ shift + b := by
    change -(M + 3) ≤ -(Q * (base - T)) + H * u - 2 * d at adr
    rw [← hsum] at adr
    linarith only [adr, hb.1]
  have lY8 : 64 * ((M + 3) + 1) ≤ Q := by linarith only [aN1]
  have hscalar := (hbounds b ⟨le_rfl, hb.2⟩ x hx).1
  obtain ⟨_hfloor, cap, initial, comparison, based, dE5, fXL, cJ4⟩ :=
    anchor F O hH prior aGd aLl (next.bwg cCr)
      (fun t ht => (overlap t ht).trans cCr) hBase
      (by linarith only [hM] : 0 ≤ M + 3) lY8 auz lZZ ko E
      (N.cuS (-R) R) hc lZa (zero_lt_one.trans_le hL) ddv
      aAm j x hx pLf hscalar
  have hzero : (0 : ℝ) ∈ Ico 0 (bXI birth (base + shift / Q) h (1 / 2)) :=
    ⟨le_rfl, dE5.1.trans_lt dE5.2⟩
  have gIc := z8 c ⟨le_rfl, hc.le⟩
  have xGO := yA c ⟨le_rfl, hc.le⟩ ⟨hb.2, hc.le⟩ gIc
  have hpoint := congrArg (fun p :
      (t : ℝ) × ((F.event T hT).terminal.carrier → (F.slice t).carrier) =>
        (⟨p.1, p.2 x⟩ : Σ t, (F.slice t).carrier)) xGO
  have xGP := cJ4.trans hpoint
  have pLg : N.epsilon = F.parameters.delta T := (F.event T hT).bTL i
  have aY0 : N.epsilon ≤ dFa := pLg.trans_le hdelta
  have lZ := old.comparison.fVC ⟨gIc.1, gIc.2.le⟩
  rw [if_neg gIc.2.ne] at lZ
  have cmT : acF N.epsilon (phi c)
      (azP old.cylinder N.cO (phi c)) :=
    pLg.symm ▸ lZ
  have z5 : F.n5 = S.n5 :=
    awR.trans S.brb
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq : HEq (O.aUS prior.alW).anT
      S.apM.agW.flow :=
    (Proofs.wI.b2q O prior.alW).trans bjw
  exact xGG F z5 _ oq N old.cylinder aY0 (phi c) gIc gIc cmT
    birth aAm j _ cap initial eta jh (min_le_left _ _) comparison
    hzero (based hzero) sigma dE5 (by linarith only [fXL])
    (E.forward b bottom x) pLf x hx xGP
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {t : ℝ} (hT : t ∈ F.lG)
  [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
theorem iwi
    {y : (F.event t hT).terminal.carrier}
    (hy : y ∈ ((F.event t hT).vP i).b9.region
      (-((F.event t hT).vP i).b9.epsilon⁻¹) 0) :
    (F.event t hT).aaA.inverse y ∈ interior (F.event t hT).acu := by
  let E := F.event t hT
  let V := (E.vP i).b9.region (-(E.vP i).b9.epsilon⁻¹) 0
  let W := E.aBF ∩ E.aaA.map ⁻¹' V
  have hV : IsOpen V := M36.bXK (E.vP i).b9 _ _
  have hW : IsOpen W := E.aaA.agA.continuousOn.isOpen_inter_preimage
    E.aBF_open hV
  have hsub : W ⊆ E.acu := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := E.cSM i hx.2
    have a5m : p = x := by
      calc
        p = E.aaA.inverse (E.aaA.map p) :=
          (E.aaA.tA (E.bjp hp)).symm
        _ = E.aaA.inverse (E.aaA.map x) :=
          congrArg E.aaA.inverse hpx
        _ = x := E.aaA.tA hx.1
    exact a5m ▸ hp
  have l7 : E.aaA.inverse y ∈ E.aBF := by
    exact E.aaA.axZ.subset
      (mem_image_of_mem E.aaA.inverse (mem_univ y))
  have hmap : E.aaA.map (E.aaA.inverse y) = y :=
    E.aaA.z7 (mem_univ y)
  apply interior_maximal hsub hW
  refine ⟨l7, ?_⟩
  change E.aaA.map (E.aaA.inverse y) ∈ V
  rwa [hmap]
theorem eU7 {A : ℝ}
    (initial : asT F t hT i A)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 A)
    (kO : initial.chart x ∉ ((F.event t hT).caps i).carrier) :
    initial.chart x ∈ interior (F.event t hT).at5 ∧
      (F.event t hT).abT.inverse (initial.chart x) ∈
        interior (F.event t hT).acu ∧
      (F.event t hT).aaA.map
        ((F.event t hT).abT.inverse (initial.chart x)) ∈
        ((F.event t hT).vP i).b9.region
          (-((F.event t hT).vP i).b9.epsilon⁻¹) 0 := by
  let E := F.event t hT
  obtain ⟨eta, _, Q, _, _, ace⟩ := initial.fk7
  have abY : Q.map x ∉ closure ((E.ah7 i).at6 ''
      F.n5.metric.ball 0 (F.n5.s9.radius + 4)) := by
    intro hcap
    apply kO
    rw [ace x hx, ← E.b6F i]
    exact mem_image_of_mem (E.atJ i) hcap
  have hin : Q.map x ∈ (E.ah7 i).collapse ''
      (E.vP i).b9.region (-(E.vP i).b9.epsilon⁻¹) 0 := by
    rw [← (E.ah7 i).dqp]
    exact abY
  obtain ⟨y, hy, hyQ⟩ := hin
  have hpoint : initial.chart x = E.abT.map (E.aaA.inverse y) := by
    calc
      initial.chart x = E.atJ i (Q.map x) := ace x hx
      _ = E.atJ i ((E.ah7 i).collapse y) :=
        congrArg (E.atJ i) hyQ.symm
      _ = E.abT.map (E.aaA.inverse y) := E.cJr i y hy
  have aB5 : E.aaA.inverse y ∈ interior E.acu :=
    iwi hT i hy
  have hpre : E.abT.inverse (initial.chart x) = E.aaA.inverse y := by
    rw [hpoint]
    exact E.abT.tA (interior_subset aB5)
  have hpost : initial.chart x ∈ interior E.at5 := by
    rw [hpoint, ← rH.prj E.abT]
    exact mem_image_of_mem E.abT.map aB5
  refine ⟨hpost, hpre.symm ▸ aB5, ?_⟩
  change E.aaA.map (E.abT.inverse (initial.chart x)) ∈ _
  rw [hpre, E.aaA.z7 (mem_univ y)]
  exact hy
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afh1 :
    Qo (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afh2 :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afh3 :
    Qo V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afh4 :
    NormedSpace ℝ V := ContinuousLinearMap.toNormedSpace
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afh5 :
    Qa G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afh6 :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afh7 :
    Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
local notation "U" => (fun j : ℕ =>
  TopologicalSpace.Opens.mk (G.exhaustion.space j) (G.exhaustion.ak0 j))
set_option maxHeartbeats 1000000 in
theorem xPn (P : alX.{u})
    (d K : ℕ → ℝ) (hd : ∀ j, 0 < d j) (hK : ∀ j, 0 < K j)
    (hc : ∀ j, -H.toReal + d j / 4 ∈ acV H)
    (A : ∀ j, ℕ → bY 3 (U j) (Icc (-(H.toReal + d j / 2)) 0))
    (eVu : ∀ j, ∀ᶠ k : ℕ in atTop,
      (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U j,
        |((A j k).connection s).iQ x| ≤ K j) ∧
      ∃ ht : -H.toReal + d j / 4 ∈ Icc (-G.exhaustion.time k) 0,
        ∀ (x : U j) (v w : TangentSpace (𝓡 3) x),
          ((A j k).metric (-H.toReal + d j / 4)).inner x v w =
            (G.embedding k).abL (-H.toReal + d j / 4) ht x.val
              (mfderiv (𝓡 3) (𝓡 3)
                (Subtype.val : U j → G.limit.rS.carrier) x v)
              (mfderiv (𝓡 3) (𝓡 3)
                (Subtype.val : U j → G.limit.rS.carrier) x w)) :
    ∃ j : ℕ → ℕ, (∀ m, closure (G.exhaustion.space m) ⊆ G.exhaustion.space (j m)) ∧
      ∃ N : ℕ → ℕ, ∃ q : ∀ m, Fin (N m + 1) → closure (G.exhaustion.space m),
        ∃ R ρ : ∀ m, Fin (N m + 1) → ℝ,
          ∃ Φ : ∀ m, Fin (N m + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E (U (j m)) ∞,
            (∀ m i, 0 < ρ m i ∧ 2 * ρ m i < R m i ∧
              (Φ m i).source = Metric.ball 0 (R m i) ∧ (Φ m i 0).val = (q m i).val) ∧
            (∀ m, closure (G.exhaustion.space m) ⊆
              ⋃ i, (fun z : E => (Φ m i z).val) '' Metric.ball 0 (ρ m i)) ∧
            (∀ m i z, z ∈ Metric.ball 0 (R m i) →
              (Φ m i z).val = (extChartAt (𝓡 3) (q m i).val).symm
                ((extChartAt (𝓡 3) (q m i).val) (q m i).val + z)) ∧
            let Ω := fun m i =>
              Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball (0 : E) (ρ m i)
            let f := fun m i k (p : ℝ × E) =>
              ((A (j m) k).metric (p.1 + (-H.toReal + d (j m) / 4))).c7
                (Φ m i) p.2
            ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ B : ∀ m, Fin (N m + 1) → ℝ × E → V,
              (∀ m i, ContDiffOn ℝ ∞ (B m i) (Ω m i)) ∧
              (∀ m i order C, IsCompact C → C ⊆ Ω m i → TendstoUniformlyOn
                (fun k => iteratedFDeriv ℝ order (f m i (σ k)))
                (iteratedFDeriv ℝ order (B m i)) atTop C) ∧
              (∀ m i p, p ∈ Ω m i →
                Tendsto (fun k => f m i (σ k) p) atTop (𝓝 (B m i p))) ∧
              (∀ m i p, p ∈ Ω m i → ∀ v w, B m i p v w = B m i p w v) ∧
              ∀ m i, ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ ∀ p ∈ Ω m i, ∀ v : E,
                a * ‖v‖ ^ 2 ≤ B m i p v v ∧ B m i p v v ≤ b * ‖v‖ ^ 2 := by
  classical
  choose j hj N q R ρ Φ z4 hcover hmap qO using
    fun m => xPo G P d K hd hK hc m
  let label := b2o N
  obtain ⟨σ, hσ, B, hB, hconv, hpoint, hsymm, afR⟩ :=
    xN7 G (fun n => j (label n).1)
      (fun n => d (j (label n).1)) (fun n => K (j (label n).1))
      (fun n => R (label n).1 (label n).2) (fun n => ρ (label n).1 (label n).2)
      (fun n => hd (j (label n).1)) (fun n => hK (j (label n).1))
      (fun n => (z4 (label n).1 (label n).2).1)
      (fun n => (z4 (label n).1 (label n).2).2.1)
      (fun n => hc (j (label n).1)) (fun n => Φ (label n).1 (label n).2)
      (fun n => (z4 (label n).1 (label n).2).2.2.1)
      (fun n => qO (label n).1 (label n).2)
      (fun n => A (j (label n).1)) (fun n => eVu (j (label n).1))
  have hdomain (m : ℕ) (i : Fin (N m + 1)) :
      Ioo (-((3 * d (j (label (Nat.pair m i.val)).1) / 4) / 2)) 0 ×ˢ
          Metric.ball (0 : E) (ρ (label (Nat.pair m i.val)).1 (label (Nat.pair m i.val)).2) =
        Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball (0 : E) (ρ m i) :=
    congrArg (fun li : Σ m, Fin (N m + 1) =>
      Ioo (-((3 * d (j li.1) / 4) / 2)) 0 ×ˢ Metric.ball (0 : E) (ρ li.1 li.2))
      (jTm N m i)
  refine ⟨j, hj, N, q, R, ρ, Φ, z4, hcover, hmap, σ, hσ,
    (fun m i => B (Nat.pair m i.val)), ?_, ?_, ?_, ?_, ?_⟩
  · intro m i
    simpa only [hdomain m i] using hB (Nat.pair m i.val)
  · intro m i order C hC hCΩ
    have transport := congrArg (fun li : Σ m, Fin (N m + 1) =>
      C ⊆ Ioo (-((3 * d (j li.1) / 4) / 2)) 0 ×ˢ Metric.ball (0 : E) (ρ li.1 li.2) →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ order (fun p : ℝ × E =>
          ((A (j li.1) (σ k)).metric (p.1 + (-H.toReal + d (j li.1) / 4))).c7
            (Φ li.1 li.2) p.2)) (iteratedFDeriv ℝ order (B (Nat.pair m i.val))) atTop C)
      (jTm N m i)
    exact (transport.mp (hconv (Nat.pair m i.val) order C hC)) hCΩ
  · intro m i p hp
    have transport := congrArg (fun li : Σ m, Fin (N m + 1) =>
      p ∈ Ioo (-((3 * d (j li.1) / 4) / 2)) 0 ×ˢ Metric.ball (0 : E) (ρ li.1 li.2) →
        Tendsto (fun k =>
          ((A (j li.1) (σ k)).metric (p.1 + (-H.toReal + d (j li.1) / 4))).c7
            (Φ li.1 li.2) p.2) atTop (𝓝 (B (Nat.pair m i.val) p)))
      (jTm N m i)
    exact (transport.mp (hpoint (Nat.pair m i.val) p)) hp
  · intro m i p hp v w
    have h := hsymm (Nat.pair m i.val) p
    simp only [hdomain m i] at h
    exact h hp v w
  · intro m i
    simpa only [hdomain m i] using afR (Nat.pair m i.val)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afi3 :
    Qo (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afi4 :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afi5 :
    Qo V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afi6 :
    NormedSpace ℝ V := ContinuousLinearMap.toNormedSpace
theorem xNP
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    {T d R ρ a : ℝ} (hd : 0 < d) (hc : -T + d / 4 ≤ 0)
    (hρ : 0 < ρ) (hρR : ρ < R) (ha : 0 < a)
    (A : ℕ → bY 3 M (Icc (-(T + d / 2)) 0))
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E M ∞)
    (hsource : Φ.source = Metric.ball 0 R)
    (B : ℝ × E → V)
    (hB : ContDiffOn ℝ ∞ B (Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 ρ))
    (hsymm : ∀ p ∈ Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 ρ,
      ∀ v w, B p v w = B p w v)
    (jG : ∀ p ∈ Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 ρ,
      ∀ v, a * ‖v‖ ^ 2 ≤ B p v v)
    (qO : ∀ m C, IsCompact C →
      C ⊆ Ioo (-((3 * d / 4) / 2)) 0 ×ˢ Metric.ball 0 ρ → TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m (fun p : ℝ × E =>
          ((A k).metric (p.1 + (-T + d / 4))).c7 Φ p.2))
        (iteratedFDeriv ℝ m B) atTop C) :
    let W := fun _ : Unit => Metric.ball (0 : E) ρ
    let hW : ∀ i, IsOpen (W i) := fun _ => Metric.isOpen_ball
    letI : Nonempty (W ()) := ⟨⟨0, Metric.mem_ball_self hρ⟩⟩
    letI := (hW ()).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := (hW ()).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
    ∃ F : bY 3 (Piece W ()) (Ioo (-T - d / 8) (-T + d / 4)),
      -T ∈ Ioo (-T - d / 8) (-T + d / 4) ∧
      ∀ t ∈ Ioo (-T - d / 8) (-T + d / 4), ∀ (x : Piece W ()) v w,
        (F.metric t).inner x v w = B (t - (-T + d / 4), x) v w := by
  classical
  let W := fun _ : Unit => Metric.ball (0 : E) ρ
  let hW : ∀ i, IsOpen (W i) := fun _ => Metric.isOpen_ball
  let : Nonempty (W ()) := ⟨⟨0, Metric.mem_ball_self hρ⟩⟩
  let : ∀ i, Nonempty (Piece W i) := fun _ => ⟨⟨0, Metric.mem_ball_self hρ⟩⟩
  let := (hW ()).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (hW ()).isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 3) (n := ∞)
  let J := Ioo (-((3 * d / 4) / 2)) 0
  let c := -T + d / 4
  have ht0 : -d / 4 ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨g0, hg0⟩ := adN.gxE W hW
    (fun _ z => B (-d / 4, z)) (fun z => B (-d / 4, z)) ()
    (hB.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht0, hz⟩))
    (fun _ z hz v w => hsymm (-d / 4, z) ⟨ht0, hz⟩ v w)
    (fun _ _ _ _ => tendsto_const_nhds)
    (fun z hz => ⟨a, ha, Eventually.of_forall fun _ v => jG (-d / 4, z) ⟨ht0, hz⟩ v⟩)
  obtain ⟨g, hg, hcoeff, _hg0⟩ := pGn W hW () ht0
    (fun _ => B) B hB (fun _ t ht z hz v w => hsymm (t, z) ⟨ht, hz⟩ v w)
    (fun _ _ _ _ _ _ => tendsto_const_nhds)
    (fun t ht z hz => ⟨a, ha, Eventually.of_forall fun _ v => jG (t, z) ⟨ht, hz⟩ v⟩)
    g0 hg0
  let e : Piece W () → M := fun x => Φ x
  have he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := by
    intro x
    have hx : (x : E) ∈ Φ.source := by
      rw [hsource]
      exact Metric.ball_subset_ball hρR.le x.property
    exact (Poincare.bHw (𝓡 3) (W ()) (hW ()) ∞ x).comp
      (𝓡 3) M (Φ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx)
  have iJ (z : E) (hz : z ∈ W ()) :
      adN.aeT W hW e =ᶠ[𝓝 z] Φ := by
    filter_upwards [(hW ()).mem_nhds hz] with y hy
    exact adN.a6H W hW e ⟨y, hy⟩
  have hmap : (fun s : ℝ => s + c) '' J ⊆ Icc (-(T + d / 2)) 0 := by
    rintro _ ⟨s, hs, rfl⟩
    dsimp [J, c] at hs ⊢
    constructor <;> linarith [hs.1, hs.2]
  have hne : J.Nontrivial := by
    exact ⟨-d / 4, ht0, -d / 8, ⟨by linarith, by linarith⟩, by linarith⟩
  let A' : ℕ → bY 3 M J := fun k => (A k).translate c hmap ordConnected_Ioo hne
  have adD (k : ℕ) : EqOn
      (fun p : ℝ × E => ((A k).metric (p.1 + c)).c7 Φ p.2)
      (fun p : ℝ × E => ((A' k).metric p.1).c7
        (adN.aeT W hW e) p.2) (J ×ˢ W ()) := by
    intro p hp
    have hn := iJ p.2 hp.2
    change ((A k).metric (p.1 + c)).c7 Φ p.2 =
      ((A k).metric (p.1 + c)).c7
        (adN.aeT W hW e) p.2
    unfold RiemannianMetric.c7
    rw [hn.self_of_nhds, hn.mfderiv_eq]
  have l2n : ∀ m C, IsCompact C → C ⊆ J ×ˢ W () → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (fun p : ℝ × E =>
        ((A' k).metric p.1).c7
          (adN.aeT W hW e) p.2))
      (iteratedFDeriv ℝ m B) atTop C := by
    intro m C hC hCΩ
    exact (qO m C hC hCΩ).congr (Eventually.of_forall fun k =>
      (Poincare.Analysis.Calculus.baA
        (isOpen_Ioo.prod (hW ())) (adD k) m).mono hCΩ)
  obtain ⟨aGh, cbN⟩ := adN.ivl W hW
    isOpen_Ioo A' () (fun _ => e) (fun _ => he) g hg B hcoeff l2n
  let l2o := Ioo (-T - d / 8) (-T + d / 4)
  have pOs : (fun t : ℝ => t + -c) '' l2o ⊆ J := by
    rintro _ ⟨t, ht, rfl⟩
    dsimp [l2o, J, c] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  have l2p : l2o.Nontrivial := by
    exact ⟨-T, ⟨by linarith, by linarith⟩, -T + d / 8,
      ⟨by linarith, by linarith⟩, by linarith⟩
  let F := aGh.translate (-c) pOs ordConnected_Ioo l2p
  refine ⟨F, ⟨by linarith, by linarith⟩, ?_⟩
  intro t ht x v w
  change (aGh.metric (t + -c)).inner x v w = B (t - c, x) v w
  rw [cbN]
  simpa only [sub_eq_add_neg] using hcoeff (t + -c) (pOs ⟨t, ht, rfl⟩) x v w
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afie :
    Qo (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afif :
    NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance finiteEndpointOldBilinAdd :
    Qo V := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afig :
    NormedSpace ℝ V := ContinuousLinearMap.toNormedSpace
private theorem xPy (B B0 : V)
    (hsymm : ∀ v w, B v w = B w v) (l2j : ∀ v w, B0 v w = B0 w v)
    (acM : ∀ v, ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ) * B0 v v ≤ B v v ∧ B v v ≤ (1 + δ) * B0 v v) : B = B0 := by
  have hdiag (v : E) : B v v = B0 v v := by
    have cQ (e : ℝ) (he : 0 < e) :
        B v v ≤ B0 v v + e ∧ B0 v v ≤ B v v + e := by
      let δ := min (1 / 2) (e / (|B0 v v| + 1))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have l2k : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hprod : δ * (|B0 v v| + 1) ≤ e :=
        (le_div_iff₀ (by positivity : 0 < |B0 v v| + 1)).mp (min_le_right _ _)
      have yJ : δ * B0 v v ≤ e :=
        (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (B0 v v)]) hδ.le).trans hprod
      obtain ⟨hl, hu⟩ := acM v δ hδ l2k
      constructor <;> nlinarith
    exact le_antisymm (le_of_forall_pos_le_add fun e he => (cQ e he).1)
      (le_of_forall_pos_le_add fun e he => (cQ e he).2)
  ext v w
  have hsum := hdiag (v + w)
  simp only [map_add, add_apply] at hsum
  rw [hsymm w v, l2j w v] at hsum
  linarith [hdiag v, hdiag w]
private theorem xPz
    {M : Type u} [Qa M] [Qc E M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (φ : E → M) (z v w : E) :
    g.c7 φ z v w = g.c7 φ z w v :=
  g.symm _ _ _
variable {S : aew.{u}} {H : ℝ≥0∞}
  (G : ab9 S (acV H))
private local instance afih :
    Qa G.limit.carrier.carrier := G.limit.carrier.topologicalSpace
private local instance afii :
    Qc E G.limit.carrier.carrier := G.limit.carrier.chartedSpace
private local instance afij :
    Qe (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
variable (j : ℕ)
local notation "U" => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j)
theorem pOd
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {t : ℝ} (ht : t ∈ acV H)
    (g : ℕ → RiemannianMetric 3 U)
    (yA : ∀ᶠ k : ℕ in atTop,
      ∃ htk : t ∈ Icc (-G.exhaustion.time (σ k)) 0,
        ∀ (x : U) (v w : Qj (𝓡 3) x),
          (g k).inner x v w = (G.embedding (σ k)).abL t htk x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) x w))
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E U ∞) (z : E) (B : V)
    (hconv : ∀ v w, Tendsto (fun k => (g k).c7 Φ z v w)
      atTop (𝓝 (B v w))) :
    B = ((G.limit.flow.metric t).atF
      (Subtype.val : U → G.limit.rS.carrier)
      (Poincare.auM (𝓡 3) U)).c7 Φ z := by
  let g0 := (G.limit.flow.metric t).atF
    (Subtype.val : U → G.limit.rS.carrier)
    (Poincare.auM (𝓡 3) U)
  let B0 := g0.c7 Φ z
  have hsymm (v w : E) : B v w = B w v := by
    apply tendsto_nhds_unique (hconv v w)
    have heq : (fun k => (g k).c7 Φ z v w) =
        fun k => (g k).c7 Φ z w v := by
      funext k
      exact (g k).symm _ _ _
    rw [heq]
    exact hconv w v
  have l2j (v w : E) : B0 v w = B0 w v := xPz g0 Φ z v w
  apply xPy B B0 hsymm l2j
  intro v δ hδ l2k
  have htail := hσ.tendsto_atTop.eventually
    (l1V G
      (isCompact_singleton (x := (Φ z).val)) t ht hδ l2k)
  have hbounds : ∀ᶠ k in atTop,
      (1 - δ) * B0 v v ≤ (g k).c7 Φ z v v ∧
        (g k).c7 Φ z v v ≤ (1 + δ) * B0 v v := by
    filter_upwards [htail, yA] with k hk hr
    obtain ⟨htk, hr⟩ := hr
    have h := hk.2.2 (Φ z).val (mem_singleton _)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → G.limit.rS.carrier) (Φ z)
        (mfderiv (𝓡 3) (𝓡 3) Φ z v)) htk
    rw [← hr (Φ z) (mfderiv (𝓡 3) (𝓡 3) Φ z v)
      (mfderiv (𝓡 3) (𝓡 3) Φ z v)] at h
    exact h
  exact ⟨ge_of_tendsto (hconv v v) (hbounds.mono fun _ h => h.1),
    le_of_tendsto (hconv v v) (hbounds.mono fun _ h => h.2)⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je wI
theorem xJE
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ (nO rho : ℝ), 0 < nO →
      nO ≤ p.r (Fin.last p.i) → 0 < rho →
      ∀ params : dqM S p rho,
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
          ∀ (F : kW.{u}) (O : adG F),
            a4C p nO cutoff F O →
            ∀ (T : ℝ), 0 < T → T ∈ F.vO →
              T ∈ abg O → wO p.i ≤ T →
              ∀ (x : (F.slice T).carrier), auT F T x →
                ∀ (r : ℝ), 0 < r → r ≤ p.setup.epsilon →
                  ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
                    ((F.metric T).ball x r),
                    (∀ hs y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 hs y) y) →
                    (∀ s hs y, y ∈ (F.metric T).ball x r →
                      (F.connection (T + s / 1)).iQ
                        (test.forward s hs y) ≤ r⁻¹ ^ 2) →
                    ∀ b ∈ Icc (-T) 0,
                    ∀ U : TopologicalSpace.Opens (F.slice T).carrier,
                      Qg (U : Set (F.slice T).carrier) → x ∈ U →
                    ∀ e : rJ F (F.slice T) T 1 (Icc b 0) U,
                      (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) →
                      b < -3 * params.bXV →
                        ENNReal.ofReal (k * r ^ 3) ≤
                          m7 (F.metric T) ((F.metric T).ball x r) := by
  let g0 := wO (p.i - 1) / 8
  have aeH : 0 < wO (p.i - 1) :=
    (by norm_num : (0 : ℝ) < 1 / 32).trans_le (bro _)
  have hg0 : 0 < g0 := div_pos aeH (by norm_num)
  obtain ⟨cnM, dFc, l0P⟩ := pMu P S p hp hg0
  let B := max 1 (bcJ S)
  have hB : 1 ≤ B := le_max_left _ _
  have baZ : bcJ S ≤ B := le_max_right _ _
  obtain ⟨uniform⟩ := pL9 P.towI p hB
  let k := min cnM (uniform.kappa / 8)
  have hk : 0 < k := lt_min dFc (div_pos uniform.aqS (by norm_num))
  refine ⟨k, hk, ?_⟩
  intro nO rho aqL akr jD params
  obtain ⟨cutoff, aix, hlast, hscalar, common⟩ :=
    xJF P.towI S p hp aqL akr jD params
  refine ⟨cutoff, aix, hlast, ?_⟩
  intro F O inputs T hT hTF hTO hTi x mo r hr c2t test agZ kq
    b hb U hcompact hx e jUS aoM
  have fYq : T ≤ wO (p.i + 1) := hTO.2.le.trans inputs.b62.2
  rcases l0P F O inputs.old inputs.amQ inputs.a6U
      T hT hTF hTi hTO.2.le fYq x mo r hr c2t test agZ kq with
    hold | beh
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_left cnM (uniform.kappa / 8)) (pow_nonneg hr.le 3))).trans hold
  · obtain ⟨V, hV, cze, hconnected, b', hb', f, xJG, birth, a, ha,
      xJH, dUU⟩ := beh
    obtain ⟨H⟩ := pLP P.towI hT hTF x hr test agZ kq
    obtain ⟨_caps, l0Q, l0R⟩ := common F O inputs
    obtain ⟨bnb, barrier⟩ := l0R T r hT hTF x H hTi hTO.2.le
      b hb U hcompact hx e jUS aoM
    let P44 : aqZ.{u} :=
      { curvature := P.m04, a4h := P.m13.a4h }
    have aOs : 2 * g0 ≤ wO (p.i - 1) / 2 := by
      dsimp only [g0]
      linarith only [aeH]
    have xJI : wO p.i - (2 * g0) / 2 < T + a / 1 := by
      linarith only [xJH]
    have z9 := pLH P.towI P44 S p hp
      hB baZ params.c_pos aqL akr hscalar aOs uniform
      inputs H hTO hTi hr c2t bnb barrier hb' ha V hV cze hconnected
      f xJG birth dUU xJI l0Q
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_right cnM (uniform.kappa / 8)) (pow_nonneg hr.le 3))).trans z9
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
open PoincareMT.je wI
theorem xJJ
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ (nO rho : ℝ), 0 < nO →
      nO ≤ p.r (Fin.last p.i) → 0 < rho →
      ∀ params : dqM S p rho,
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
          ∀ (F : kW.{u}) (O : adG F)
            (_inputs : a4C p nO cutoff F O),
            ∀ (T : ℝ) (hT : 0 < T) (hTF : T ∈ F.vO),
              T ∈ abg O → wO p.i ≤ T →
              ∀ (x : (F.slice T).carrier), auT F T x →
                ∀ (r : ℝ), 0 < r → r ≤ p.setup.epsilon →
                  ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
                    ((F.metric T).ball x r),
                    (∀ hs y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 hs y) y) →
                    (∀ s hs y, y ∈ (F.metric T).ball x r →
                      (F.connection (T + s / 1)).iQ
                        (test.forward s hs y) ≤ r⁻¹ ^ 2) →
                    ∀ H : cJ5 T hT hTF x r,
                      fYb H rho params.bXV params.cvc →
                        ENNReal.ofReal (k * r ^ 3) ≤
                          m7 (F.metric T) ((F.metric T).ball x r) := by
  let g0 := wO (p.i - 1) / 8
  have aeH : 0 < wO (p.i - 1) :=
    (by norm_num : (0 : ℝ) < 1 / 32).trans_le (bro _)
  have hg0 : 0 < g0 := div_pos aeH (by norm_num)
  obtain ⟨cnM, dFc, l0P⟩ := pMu P S p hp hg0
  let B := max 1 (bcJ S)
  have hB : 1 ≤ B := le_max_left _ _
  have baZ : bcJ S ≤ B := le_max_right _ _
  obtain ⟨uniform⟩ := pL9 P.towI p hB
  let k := min cnM (uniform.kappa / 8)
  have hk : 0 < k := lt_min dFc (div_pos uniform.aqS (by norm_num))
  refine ⟨k, hk, ?_⟩
  intro nO rho aqL akr jD params
  obtain ⟨cutoff, aix, hlast, hscalar, common⟩ :=
    l0i P.towI S p hp aqL akr jD params
  refine ⟨cutoff, aix, hlast, ?_⟩
  intro F O inputs T hT hTF hTO hTi x mo r hr c2t test agZ kq H safe
  have fYq : T ≤ wO (p.i + 1) := hTO.2.le.trans inputs.b62.2
  rcases l0P F O inputs.old inputs.amQ inputs.a6U
      T hT hTF hTi hTO.2.le fYq x mo r hr c2t test agZ kq with
    hold | beh
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_left cnM (uniform.kappa / 8)) (pow_nonneg hr.le 3))).trans hold
  · obtain ⟨U, hU, hcompact, hconnected, b, hb, e, dFg, birth, a, ha,
      aoM, dUU⟩ := beh
    obtain ⟨_caps, l0Q, l0R⟩ := common F O inputs
    obtain ⟨bnb, barrier⟩ := l0R T r hT hTF x H hTi hTO.2.le safe
    let P44 : aqZ.{u} :=
      { curvature := P.m04, a4h := P.m13.a4h }
    have aOs : 2 * g0 ≤ wO (p.i - 1) / 2 := by
      dsimp only [g0]
      linarith only [aeH]
    have lXU : wO p.i - (2 * g0) / 2 < T + a / 1 := by
      linarith only [aoM]
    have z9 := pLH P.towI P44 S p hp
      hB baZ params.c_pos aqL akr hscalar aOs uniform
      inputs H hTO hTi hr c2t bnb barrier hb ha U hU hcompact hconnected
      e dFg birth dUU lXU l0Q
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_right cnM (uniform.kappa / 8)) (pow_nonneg hr.le 3))).trans z9
theorem pMv
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p) :
    ∃ k : ℝ, 0 < k ∧ ∀ (nO rho : ℝ), 0 < nO →
      nO ≤ p.r (Fin.last p.i) → 0 < rho →
      ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          a4C p nO cutoff F O →
          ∀ (T : ℝ), 0 < T → T ∈ F.vO →
            T ∈ abg O → wO p.i ≤ T →
            ∀ (x : (F.slice T).carrier), auT F T x →
              ∀ (r : ℝ), 0 < r → r ≤ p.setup.epsilon → rho ≤ r →
                ∀ test : rJ F (F.slice T) T 1 (Icc (-r ^ 2) 0)
                  ((F.metric T).ball x r),
                  (∀ hs y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 hs y) y) →
                  (∀ s hs y, y ∈ (F.metric T).ball x r →
                    (F.connection (T + s / 1)).iQ
                      (test.forward s hs y) ≤ r⁻¹ ^ 2) →
                  ENNReal.ofReal (k * r ^ 3) ≤
                    m7 (F.metric T) ((F.metric T).ball x r) := by
  obtain ⟨k, hk, volume⟩ := xJJ P S p hp
  refine ⟨k, hk, ?_⟩
  intro nO rho aqL akr jD
  obtain ⟨params⟩ := jUT S p jD
  obtain ⟨cutoff, aix, hlast, z9⟩ := volume nO rho aqL akr jD params
  refine ⟨cutoff, aix, hlast, ?_⟩
  intro F O inputs T hT hTF hTO hTi x mo r hr c2t abo test agZ kq
  obtain ⟨H⟩ := pLP P.towI hT hTF x hr test agZ kq
  obtain ⟨safe⟩ := xIC P.towI H inputs.amQ hr test agZ kq
    jD abo params.cvc params.jUU params.l0S
  exact z9 F O inputs T hT hTF hTO hTi x mo r hr c2t test agZ kq H safe
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
section Family
variable (S : afB.{u})
  (B : aG5.{u} S.setup.C) (p : afC S.constants)
  (F : ℕ → kW.{u}) (O : ∀ k, adG (F k))
  (W : ∀ k, al9 (F k)) (H : ∀ k, apc (W k))
  (base Q r A aGF tau K L R rho : ℕ → ℝ) (N : ℕ → ℕ)
  (center : ∀ k, ((F k).slice (base k)).carrier)
  (data : ∀ k j, j ≤ k → bGn S B p (O k) (H k)
    (base k) (Q k) (r k) (A j) (aGF j) (tau j) (K j) (L j)
    ((j : ℝ) + 1) (R j) (rho j) (N j) (center k))
local notation "M" => (fun k : ℕ => Poincare.atD E (center k))
local notation "gPhysical" => (fun k : ℕ =>
  M13.ado (kW.metric (F k) (base k)) (Q k)
    (rJ.iO (bGn.original (data k 0 (Nat.zero_le k)))))
local notation "gSource" => (fun k : ℕ =>
  RiemannianMetric.aFF (gPhysical k) (center k))
local notation "point" => (fun k : ℕ => (Subtype.mk (center k) mem_connectedComponent : M k))
theorem xqf
    (P : aBn.{u})
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold (𝓡 3) ∞ X] [T3Space X] [ConnectedSpace X] [SecondCountableTopology X]
    (g : RiemannianMetric 3 X) (D : aO g) (hg : mC g)
    (nu : ℕ → ℕ) (hnu : StrictMono nu) (kB : ∀ j, 0 < tau j)
    (hA : ∀ s : ℝ, 0 < s → ∃ j, s ≤ A j)
    (V : ℕ → Set X) (hV : ∀ k, IsOpen (V k)) (hmono : Monotone V)
    (hconnected : ∀ k, IsConnected (V k)) (hcover : (⋃ k, V k) = univ)
    (hcompact : ∀ j, IsCompact (closure (V j))) (pX : X) (hpX : ∀ j, pX ∈ V j)
    (f : ∀ k : ℕ, X → Poincare.atD E (center (nu k)))
    (apj : ∀ k, Topology.IsOpenEmbedding (fun x : V k => f k x) ∧
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (f k) (V k))
    (hbase : ∀ k, f k pX = point (nu k))
    (c : ℕ → PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (e : ∀ k, ℕ → E → M (nu k)) (bound : ℕ → ℝ)
    (hbound : letI : ∀ k, MetricSpace (M k) :=
        fun k => bT2 (gPhysical k) (center k)
      ∀ k i z, z ∈ (c i).target → dist (point (nu k)) (e k i z) ≤ bound i)
    (akM : letI : ∀ k, MetricSpace (M k) :=
        fun k => bT2 (gPhysical k) (center k)
      ∀ i C, IsCompact C → C ⊆ (c i).target → TendstoUniformlyOn
        (fun k z => dist (f k ((c i).symm z)) (e k i z)) (fun _ => 0) atTop C)
    (qO : ∀ i m C, IsCompact C → C ⊆ (c i).target → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m
        ((gSource (nu k)).c7 (f k ∘ (c i).symm)))
      (iteratedFDeriv ℝ m (g.c7 (c i).symm)) atTop C)
    (hfloor : ∀ k, (r k)⁻¹ ^ 2 ≤ Q k)
    (bm6 : ∀ k, (F k).parameters.epsilon = S.setup.epsilon)
    (hC : ∀ k, (F k).parameters.C = S.setup.C)
    (axr : ∀ k, apl (F k) (Ico 0 (base k)) (r k))
    {Z : ℕ → Type} [∀ n, TopologicalSpace (Z n)] [∀ n, ChartedSpace E (Z n)]
    [∀ n, IsManifold (𝓡 3) ∞ (Z n)]
    (pFQ : ℕ → ℝ) (GG : ∀ n, bY 3 (Z n) (Icc (-pFQ n) 0))
    (qG : ∀ n, Z n → X)
    (hfinite : lWs pFQ GG qG g V hV) :
    ∃ K0 : ℝ, 1 ≤ K0 ∧ ∀ x, D.iQ x ≤ K0 := by
  classical
  obtain ⟨J, lambda, aaY, available, j, hj, _htarget, _hprojection, _hpoint,
    d7, phi, _hphi, hsource, xg, agZ⟩ :=
    xqg S B p F O W H base Q r A aGF tau K L R rho N
      center data nu V pX f hnu kB hA hV hmono hcompact hpX apj hbase c aJM
      e bound hbound akM
  let raw := fun k => nu (lambda k)
  let selected := fun k => data (raw k) (J k) (available k)
  let source := fun k => bJz
    (F (raw k)) (base (raw k)) (Q (raw k)) (A (J k)) (center (raw k))
  let flow := fun k => (selected k).flow
  have c0W := xqh g (fun k => (flow k).metric 0)
    (fun k => gSource (raw k)) V hV hmono hcover j hj d7 phi hsource
    (fun k => f (lambda k)) xg c
    (fun i m C hC hCi => (qO i m C hC hCi).seq_tendstoUniformlyOn
      lambda aaY.tendsto_atTop)
  have hscalar : D.aF pX = 1 :=
    xqi S B p (fun k => F (raw k)) (fun k => O (raw k))
      (fun k => W (raw k)) (fun k => H (raw k)) (base ∘ raw) (Q ∘ raw) (r ∘ raw)
      (A ∘ J) (aGF ∘ J) (tau ∘ J) (K ∘ J) (L ∘ J) (fun k => (J k : ℝ) + 1)
      (R ∘ J) (rho ∘ J) (N ∘ J) (fun k => center (raw k)) selected
      g D V pX hpX phi hsource agZ c aJM c0W
  let physical := fun k => cu4 (H (raw k)) (source k)
    (selected k).time (selected k).cylinder
  have xqj := fun k => xqk (selected k)
  let domains : ℕ → Opens X := fun k => ⟨V k, hV k⟩
  let : ∀ k, ConnectedSpace (domains k) :=
    fun k => isConnected_iff_connectedSpace.mp (hconnected k)
  obtain ⟨s, delta, _hs, _hcover, hdelta, _htime, flows, hm, _hcharts,
    _hcompat, a4A, hop, _hambient⟩ := hfinite
  let : ChartedSpace E (ULift.{u} X) := Poincare.Manifold.aMS E X
  let : IsManifold (𝓡 3) ∞ (ULift.{u} X) := Poincare.Manifold.aTa (𝓡 3) X
  let d := Poincare.Manifold.bdh (𝓡 3) X
  let : ConnectedSpace (ULift.{u} X) := d.toHomeomorph.connectedSpace_iff.mpr inferInstance
  let : SecondCountableTopology (ULift.{u} X) := d.toHomeomorph.isEmbedding.secondCountableTopology
  let : MeasurableSpace (ULift.{u} X) := borel _
  let : BorelSpace (ULift.{u} X) := ⟨rfl⟩
  let gL := g.atF d d.isLocalDiffeomorph
  let DL : aO gL := gL.abj
  let UL := fun k => bT3 d d.isLocalDiffeomorph (domains k)
  obtain ⟨hgL, xql, FL, hmL, xqm, xqo, xqp⟩ :=
    xqq.{u} g hg domains delta hdelta flows hm hop a4A
  let : ∀ k, ConnectedSpace (UL k) := xql
  let VL : ℕ → Set (ULift.{u} X) := fun k => ULift.down ⁻¹' V k
  obtain ⟨hVL, xqr, xqs, xqt, hpL⟩ :=
    xqu.{u} V hV hmono hcompact hcover pX hpX
  let ewY := fun k => d.toPartialDiffeomorph.trans (phi k)
  let cL := fun i => d.toPartialDiffeomorph.trans (c i)
  obtain ⟨lrT, _hmapsL, xqv⟩ :=
    xqw.{u} g
      (fun k => (flow k).metric 0) phi c c0W
  have xqx (k : ℕ) : (ewY k).source = VL k := by
    rw [lrT, hsource k]
  have xqy (x : ULift.{u} X) : ∃ i, x ∈ (cL i).source := by
    obtain ⟨i, hi⟩ := aJM x.down
    refine ⟨i, ?_⟩
    rw [(pFR.{u} g (c i)).1]
    exact hi
  have a0E := xqe S
    (fun k => F (raw k)) (fun k => (F (raw k)).slice (base (raw k)))
    (base ∘ raw) (Q ∘ raw) (tau ∘ J) (r ∘ raw) (fun k => kB (J k))
    source (fun k => (selected k).point) physical flow xqj gL DL hgL
    VL hVL xqr xqt xqs (ULift.up pX) hpL ewY xqx cL xqy xqv
    (fun k => hfloor (raw k)) (fun k => bm6 (raw k))
    (fun k => hC (raw k)) (fun k => axr (raw k))
  have hepsilon : 0 < 2 * S.setup.epsilon := mul_pos (by norm_num) S.setup.epsilon_pos
  have kF : S.setup.epsilon ≤ S.aiz.aLZ / 2 :=
    S.aiz.fXb.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cQ : 2 * S.setup.epsilon ≤ S.aiz.aLZ := by linarith
  have eHM : 2 * S.setup.epsilon ≤ 1 / 200 :=
    S.aiz.fmR.trans S.aiz.fXa
  have xqz : DL.aF (ULift.up pX) ≠ 0 := by
    rw [(pFS.{u} D DL (ULift.up pX)).1, hscalar]
    exact one_ne_zero
  obtain ⟨K0, hK0, eUP⟩ := xpX
    (cQE := S.aiz.aLZ) (epsilon := 2 * S.setup.epsilon)
    (A := 4 * max 1 S.setup.C) (H := 2) S.aiz.lWt
    hepsilon cQ eHM (by positivity) DL P.m04 hgL (xqp DL)
    (ULift.up pX) xqz UL delta hdelta FL hmL xqm xqo a0E
  refine ⟨K0, hK0, fun x => ?_⟩
  rw [← (pFS.{u} D DL (ULift.up x)).2]
  exact eUP (ULift.up x)
end Family
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter Metric TopologicalSpace Poincare.Gluing
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
section Family
variable (S : afB.{u})
  (B : aG5.{u} S.setup.C) (p : afC S.constants)
  (F : ℕ → kW.{u}) (obs : ∀ k, adG (F k))
  (W : ∀ k, al9 (F k)) (H : ∀ k, apc (W k))
  (base Q r A aGF tau K L R rho : ℕ → ℝ) (N : ℕ → ℕ)
  (center : ∀ k, ((F k).slice (base k)).carrier)
  (data : ∀ k j, j ≤ k → bGn S B p (obs k) (H k)
    (base k) (Q k) (r k) (A j) (aGF j) (tau j) (K j) (L j)
    ((j : ℝ) + 1) (R j) (rho j) (N j) (center k))
  (jD : ∀ j, 0 < rho j)
local notation "label" => b2o N
local notation "U" => (fun n => aYc (rho (Sigma.fst (label n))))
local notation "Uset" => (fun n => (U n : Set E))
local notation "hU" => (fun n => TopologicalSpace.Opens.isOpen (U n))
local notation "M" => (fun k : ℕ => Poincare.atD E (center k))
local notation "gPhysical" => (fun k : ℕ =>
  M13.ado (kW.metric (F k) (base k)) (Q k)
    (rJ.iO (bGn.original (data k 0 (Nat.zero_le k)))))
local notation "g" => (fun k : ℕ =>
  RiemannianMetric.aFF (gPhysical k) (center k))
local notation "e" => (fun (k j : ℕ) (hjk : j ≤ k) => bGn.maps (data k j hjk))
local notation "total" => (fun k n => btV jD e k
  (Sigma.fst (label n)) (Sigma.snd (label n)))
local notation "f0" => (fun n k => RiemannianMetric.c7 (g k)
  (adN.aeT Uset hU (total k n)))
local notation "src" => (fun (j : ℕ) (a : {k : ℕ // j ≤ k}) =>
  bJz (F (Subtype.val a)) (base (Subtype.val a)) (Q (Subtype.val a))
    (A j) (center (Subtype.val a)))
local notation "flow" => (fun (j : ℕ) (a : {k : ℕ // j ≤ k}) =>
  bGn.flow (data (Subtype.val a) j (Subtype.property a)))
local notation "chart" => (fun (j : ℕ) (a : {k : ℕ // j ≤ k}) =>
  ewZ.chart
    (bGn.cover (data (Subtype.val a) j (Subtype.property a))))
set_option maxHeartbeats 800000 in
theorem xq1
    (P : aBn.{u}) (kB : ∀ j, 0 < tau j)
    (atx : ∀ j, 2 * rho j < R j)
    (cQ : ∀ j s, |s| ≤ 2 * rho j →
      ((13 * max (4 * L j / 3) 1) * s ^ 2) *
        Real.exp (max 1 ((13 * max (4 * L j / 3) 1) * s ^ 2)) ≤ 3)
    (hQ : Tendsto Q atTop atTop)
    {sigma : ℕ → ℕ} (oO : StrictMono sigma)
    (B0 : ℕ → E → Bilin) (aG6 : ℕ → ℝ × E → Bilin)
    (hB0 : ∀ n, ContDiffOn ℝ ∞ (B0 n) (U n))
    (aec : ∀ n, ContDiffOn ℝ ∞ (aG6 n)
      (Ioo (-(tau (label n).1 / 2)) 0 ×ˢ (U n : Set E))) :
    letI : ∀ k, MetricSpace (M k) :=
      fun k => bT2 (gPhysical k) (center k)
    letI : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
    letI : ∀ n, ChartedSpace E (U n) :=
      fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ n, IsManifold (𝓡 3) ∞ (U n) :=
      fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton
    letI : ∀ n, LocallyCompactSpace (U n) := fun n => (U n).isOpen.locallyCompactSpace
    ∀ (_hzero : ∀ n C, IsCompact C → C ⊆ U n → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ 0 (f0 n (sigma k)))
      (iteratedFDeriv ℝ 0 (B0 n)) atTop C)
    (_hnegative : ∀ n m C, IsCompact C →
      C ⊆ Ioo (-(tau (label n).1 / 2)) 0 ×ˢ (U n : Set E) → TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ m (brn (label n).1
        (fun a => (src (label n).1 a : Type u)) (flow (label n).1)
        (fun a => chart (label n).1 a (label n).2) (f0 n) (sigma k)))
      (iteratedFDeriv ℝ m (aG6 n)) atTop C)
    (G : ∀ n, bY 3 (U n) (Icc (-(tau (label n).1 / 4)) 0))
    (_hcoeff : ∀ n t, t ∈ Icc (-(tau (label n).1 / 4)) 0 → ∀ (x : U n) v w,
      ((G n).metric t).inner x v w =
        (if t < 0 then aG6 n (t, x) else B0 n x) v w)
    (D : ∀ n n', C(U n × U n', ℝ))
    (hD : ∀ n n', TendstoLocallyUniformly
      (fun k z => dist (total (sigma k) n z.1) (total (sigma k) n' z.2)) (D n n') atTop),
    let c := fun n => cCl (rho 0) (rho (label n).1) / 2
    ∃ he : ∀ k n, LipschitzWith (3 / 2 : ℝ≥0) (total k n),
    ∃ hc : ∀ n, 0 < c n,
    ∃ jG : ∀ k n x y, c n * dist x y ≤ dist (total k n x) (total k n y),
    ∃ ho : ∀ k n, Topology.IsOpenEmbedding (total k n),
    ∃ hconn : ∀ k (x : M k) s, IsPreconnected (ball x s),
    let hpoint := fun n n' x y =>
      (hD n n').tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y))
    let overlap := adN.a7W hpoint (fun _ => (3 / 2 : ℝ≥0))
      (fun k => he (sigma k)) c hc (fun k => jG (sigma k))
      (fun k => ho (sigma k)) (fun k => hconn (sigma k))
    ∀ hO : buN Uset hU overlap,
    letI := atE Uset hU overlap
    letI := aQU Uset hU overlap hO
    ∀ (gQ : RiemannianMetric 3 (Quotient overlap.setoid))
    (_hterminal : ∀ n (x : U n) v w, B0 n x v w = gQ.inner (overlap.include n x)
      (mfderiv (𝓡 3) (𝓡 3) (overlap.include n) x v)
      (mfderiv (𝓡 3) (𝓡 3) (overlap.include n) x w))
    (V : ℕ → Set (Quotient overlap.setoid)) (hV : ∀ m, IsOpen (V m))
    (_hconnected : ∀ m, IsConnected (V m))
    (_hcompact : ∀ m, IsCompact (closure (V m)))
    (_hnested : ∀ m, closure (V m) ⊆ V (m + 1))
    (_hexhaust : (⋃ m, V m) = univ),
    lWs (fun n => tau (label n).1 / 4)
      G overlap.include gQ V hV := by
  classical
  let : ∀ k, MetricSpace (M k) :=
    fun k => bT2 (gPhysical k) (center k)
  let : ∀ n, Nonempty (U n) := fun n => ⟨bDq (jD (label n).1)⟩
  let : ∀ n, ChartedSpace E (U n) :=
    fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ n, IsManifold (𝓡 3) ∞ (U n) :=
    fun n => (U n).isOpen.isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ n, LocallyCompactSpace (U n) := fun n => (U n).isOpen.locallyCompactSpace
  dsimp only
  intro hzero abH G hcoeff D hD
  let c := fun n => cCl (rho 0) (rho (label n).1) / 2
  let cyl := fun (j : ℕ) (a : {k : ℕ // j ≤ k}) => (data a.val j a.property).cylinder
  have aMv (j : ℕ) (i : Fin (N j + 1)) :
      ∀ᶠ a in Filter.comap (Subtype.val : {k : ℕ // j ≤ k} → ℕ) atTop,
        cCj S B p (obs a.val) (H a.val) (src j a) (cyl j a) (flow j a)
          (nO := r a.val) (L := L j) (eta := 1) (chart j a i) :=
    Filter.Eventually.of_forall (fun a => (data a.val j a.property).good i)
  have hUR (n : ℕ) : (U n : Set E) ⊆ Metric.ball 0 (R (label n).1) :=
    Metric.ball_subset_ball (by linarith [jD (label n).1, atx (label n).1])
  have apj := jTh jD e
    (fun k j hjk i => ((data k j hjk).geometry i).1)
    (fun k j hjk i => ((data k j hjk).geometry i).2)
  have c0R := lWz jD e
    (fun k j hjk => (data k j hjk).distances)
  have he (k n : ℕ) : LipschitzWith (3 / 2 : ℝ≥0) (total k n) := by
    apply LipschitzWith.of_dist_le_mul
    exact fun x y => (c0R.2 k (label n).1 (label n).2 x y).2
  have hc : ∀ n, 0 < c n := fun n => c0R.1 (label n).1
  have jG : ∀ k n x y, c n * dist x y ≤ dist (total k n x) (total k n y) :=
    fun k n x y => (c0R.2 k (label n).1 (label n).2 x y).1
  have ho : ∀ k n, Topology.IsOpenEmbedding (total k n) :=
    fun k n => (apj k (label n).1 (label n).2).1
  have hconn (k : ℕ) (x : M k) (s : ℝ) : IsPreconnected (ball x s) :=
    (fXc (gPhysical k) (center k) x s).2.2
  have hsmooth (k n : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (total k n) := by
    change letI := (U n).isOpen.isOpenEmbedding_subtypeVal.singletonChartedSpace
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (total k n)
    rw [fbg]
    exact (apj k (label n).1 (label n).2).2
  have yA (n : ℕ) (a : {k : ℕ // (label n).1 ≤ k}) :
      EqOn (f0 n a.val) (((flow (label n).1 a).metric 0).c7
        (chart (label n).1 a (label n).2).chart) (U n) := by
    let : ChartedSpace E (U n) := (U n).instChartedSpace
    dsimp only
    rw [ech jD e a.property]
    exact gHu U (g a.val)
      ((flow (label n).1 a).metric 0)
      ((data a.val (label n).1 a.property).geometry (label n).2).2.contMDiff
      (chart (label n).1 a (label n).2).chart
      ((chart (label n).1 a (label n).2).smooth.mono (hUR n))
      ((data a.val (label n).1 a.property).jTd (label n).2)
  let physical : ∀ k, M k → ((F k).slice (base k + 0 / Q k)).carrier :=
    fun k z => by simpa only [zero_div, add_zero] using z.val
  have yP (n : ℕ) (a : {k : ℕ // (label n).1 ≤ k})
      (ha : cCj S B p (obs a.val) (H a.val)
        (src (label n).1 a) (cyl (label n).1 a) (flow (label n).1 a)
        (nO := r a.val) (L := L (label n).1) (eta := 1)
        (chart (label n).1 a (label n).2)) (x : U n) :
      physical a.val (total a.val n x) =
        (H a.val).history.forward (base a.val + 0 / Q a.val)
          (ha.htime 0 ⟨neg_nonpos.mpr (kB (label n).1).le, le_rfl⟩)
          ((cyl (label n).1 a).forward 0 ⟨neg_nonpos.mpr (kB (label n).1).le, le_rfl⟩
            ((chart (label n).1 a (label n).2).chart x.val).val) := by
    dsimp only
    rw [ech jD e a.property]
    exact xrB (data a.val (label n).1 a.property)
      ⟨neg_nonpos.mpr (kB (label n).1).le, le_rfl⟩ (label n).2 x
  refine ⟨he, hc, jG, ho, hconn, ?_⟩
  intro hO
  exact xrC U total D oO
    (fun n n' x y => (hD n n').tendstoLocallyUniformlyOn.tendsto_at (mem_univ (x, y)))
    (fun _ => (3 / 2 : ℝ≥0)) he c hc jG ho hconn hsmooth S B p
    (fun n => (label n).1) (fun n => tau (label n).1) (fun n => R (label n).1)
    (fun n => L (label n).1) (fun _ => 1) (fun n => kB (label n).1) hUR
    F base Q r (fun _ a => obs a.val) (fun _ a => W a.val) (fun _ a => H a.val)
    (fun _ a => (F a.val).slice (base a.val))
    (fun n => src (label n).1) (fun n => cyl (label n).1) (fun n => flow (label n).1)
    (fun n a => chart (label n).1 a (label n).2)
    (fun n => aMv (label n).1 (label n).2)
    (fun n a => (data a.val (label n).1 a.property).metric)
    physical yP f0 P (fun n => rho (label n).1) (fun n => jD (label n).1)
    (fun _ => rfl) (fun n => atx (label n).1) (fun n => cQ (label n).1)
    g (fun _ _ _ _ => rfl) yA hQ B0 aG6 hB0 aec hzero abH G hcoeff hO
end Family
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.ae2
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {U : Set M}
theorem l7w
    (Q : ae2 U) (side : Bool)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hclosed : IsClosed (Q.aN3 side a)) : IsClosed (Q.aN3 side b) := by
  let K := Q.coordinate '' (univ ×ˢ Icc (min a b) (max a b))
  have hK : Qg K := Q.aOz
    (lt_min ha.1 hb.1) (max_lt ha.2 hb.2)
  have hKU : K ⊆ U := Q.eSt
    (lt_min ha.1 hb.1) (max_lt ha.2 hb.2)
  have hAU : Q.aN3 side a ⊆ U :=
    fun _ hx => ((Q.bDv side ha).mp hx).1
  apply Q.jWu side hb (hclosed.union hK.isClosed)
    (union_subset hAU hKU)
  intro x hx
  by_cases hxa : x ∈ Q.aN3 side a
  · exact Or.inl hxa
  · right
    have hx' := (Q.bDv side hb).mp hx
    have hnot : ¬ (if side then a ≤ (Q.inverse x).2 else (Q.inverse x).2 ≤ a) :=
      fun h => hxa ((Q.bDv side ha).mpr ⟨hx'.1, h⟩)
    refine ⟨Q.inverse x, ⟨mem_univ _, ?_⟩, Q.z7 hx'.1⟩
    cases side
    · exact ⟨(min_le_left _ _).trans (le_of_lt (lt_of_not_ge hnot)),
        hx'.2.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans hx'.2,
        (le_of_lt (lt_of_not_ge hnot)).trans (le_max_left _ _)⟩
theorem pWa
    (Q P : ae2 U) (side : Bool)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hclosed : IsClosed (Q.aN3 side a)) :
    ∃ bcM : Bool, IsClosed (P.aN3 bcM (1 / 2)) ∧
      ∃ b ∈ Ioo (0 : ℝ) 1, Q.tail side b ⊆ P.aN3 bcM (1 / 2) := by
  have kF : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have gI8 : P.asu ⊆ U := by
    rintro x ⟨z, hz, rfl⟩
    exact P.dpf ⟨mem_univ _, hz.2 ▸ kF⟩
  obtain ⟨δ, hδ, nW, tW, _, _⟩ :=
    Q.cSx (P.l4G kF) gI8
  have aBe : δ ∈ Ioo (0 : ℝ) 1 := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  have fn8 : 1 - δ ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hδ.1, hδ.2]
  let c : ℝ := if side then δ else 1 - δ
  have hc : c ∈ Ioo (0 : ℝ) 1 := by
    cases side
    · exact fn8
    · exact aBe
  have hmid : P.asu ⊆ Q.aN3 side c := by
    intro x hx
    apply (Q.bDv side hc).mpr
    refine ⟨gI8 hx, ?_⟩
    cases side
    · exact le_of_not_gt (fun h => disjoint_left.mp tW
        ((Q.a3d true fn8).mpr ⟨gI8 hx, h⟩) hx)
    · exact le_of_not_gt (fun h => disjoint_left.mp nW
        ((Q.a3d false aBe).mpr ⟨gI8 hx, h⟩) hx)
  obtain ⟨bcM, hnew, _, w7⟩ := Q.pSl P side hc
    (Q.l7w side ha hc hclosed) hmid
  exact ⟨bcM, hnew, w7⟩
end PoincareMT.ae2
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem l7D
    (N P : d9 g) (hN : N.epsilon ≤ 1 / 200)
    (hP : P.epsilon ≤ 1 / 200) (hcenter : P.center ∈ N.carrier)
    (q : aZ) :
    N.cO (q, (N.dD P.center).2) ∈ P.carrier := by
  let z := N.dD P.center
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 P.center hcenter).2
  have jU : N.cO (z.1, z.2) = P.center := by
    rw [Prod.eta, N.aif hcenter]
  have hscalar : |N.scale ^ 2 * N.connection.aF P.center - 1| < 1 / 2 :=
    N.iAr N.connection hN hcenter
  have hnormal := P.fkn N.connection
  have jg : N.scale ≤ 2 * P.scale := by
    have hu := mul_le_mul_of_nonneg_left (abs_lt.mp hscalar).2.le (sq_nonneg P.scale)
    have hid : P.scale ^ 2 * (N.scale ^ 2 * N.connection.aF P.center - 1) =
        N.scale ^ 2 - P.scale ^ 2 := by
      calc
        _ = N.scale ^ 2 * (P.scale ^ 2 * N.connection.aF P.center) -
            P.scale ^ 2 := by ring
        _ = _ := by rw [hnormal, mul_one]
    rw [hid] at hu
    nlinarith [N.iO, P.iO]
  have yT : Real.sqrt (1 + N.epsilon) * Real.sqrt 2 ≤ 2 := by
    have hsq : (Real.sqrt (1 + N.epsilon) * Real.sqrt 2) ^ 2 =
        (1 + N.epsilon) * 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.epsilon_pos]),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [N.aiJ]
  have hdiam : g.edist P.center (N.cO (q, z.2)) ≤
      ENNReal.ofReal ((4 * Real.pi) * P.scale) := by
    have hh := N.eQk z.1 q hz
    rw [jU] at hh
    apply hh.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      N.scale * Real.sqrt (1 + N.epsilon) * Real.sqrt 2 * Real.pi ≤
          (2 * Real.pi) * N.scale := by
        nlinarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left yT N.iO.le) Real.pi_pos.le]
      _ ≤ (4 * Real.pi) * P.scale := by
        nlinarith [mul_le_mul_of_nonneg_left jg (by positivity : 0 ≤ 2 * Real.pi)]
  by_contra hout
  have clJ := (P.aDr P.center).mp P.aay
  have izo : P.center ∈ P.region (-P.epsilon⁻¹ / 2) (P.epsilon⁻¹ / 2) := by
    refine ⟨clJ.1, ?_, ?_⟩ <;> rw [clJ.2]
    · simpa only [neg_div] using neg_neg_of_pos (half_pos (inv_pos.mpr P.epsilon_pos))
    · exact half_pos (inv_pos.mpr P.epsilon_pos)
  have jG := P.l4V izo hout
  have fTi := P.iO
  have hreal : P.scale * P.epsilon⁻¹ / 4 ≤ (4 * Real.pi) * P.scale :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (jG.trans hdiam)
  have hinv : (200 : ℝ) ≤ P.epsilon⁻¹ := by
    have hi := one_div_le_one_div_of_le P.epsilon_pos hP
    norm_num at hi
    simpa only [one_div] using hi
  have abo := mul_le_mul_of_nonneg_left hinv P.iO.le
  have hpi := mul_lt_mul_of_pos_right Real.pi_lt_four P.iO
  nlinarith [P.iO]
end PoincareMT.d9
namespace PoincareMT.av6
end PoincareMT.av6
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
private theorem ydq {s t X Y G R : ℝ}
    (hs : 0 < s) (jg : t ^ 2 ≤ 2 * s ^ 2) (hY : 0 ≤ Y)
    (hlo : (199 / 200 : ℝ) * s ^ 2 * X ≤ G)
    (hhi : G ≤ (201 / 200 : ℝ) * t ^ 2 * Y)
    (b59 : (9 / 25 : ℝ) * Y ≤ R) (b1x : R ≤ (7 / 50 : ℝ) * X) : Y = 0 := by
  have hcomp : s ^ 2 * ((199 / 200 : ℝ) * X) ≤
      s ^ 2 * ((201 / 100 : ℝ) * Y) := by
    nlinarith [mul_le_mul_of_nonneg_right jg hY]
  have hXY := (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp hcomp
  linarith
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem jXG
    (N N' : d9 g) (hε : N.epsilon ≤ 1 / 200)
    (hε' : N'.epsilon ≤ 1 / 200) {x : M} (hx : x ∈ N.carrier)
    (hx' : x ∈ N'.carrier) : N'.scale ^ 2 ≤ 2 * N.scale ^ 2 := by
  have hl := (abs_lt.mp
    (N.iAH N.connection hε hx)).1
  have hu := (abs_lt.mp
    (N'.iAH N.connection hε' hx')).2
  have hl' : (2 / 3 : ℝ) ≤ N.scale ^ 2 * N.connection.aF x := by linarith
  have hu' : N'.scale ^ 2 * N.connection.aF x ≤ (4 / 3 : ℝ) := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hl' (sq_nonneg N'.scale)
  have h₂ := mul_le_mul_of_nonneg_left hu' (sq_nonneg N.scale)
  nlinarith
theorem ydr
    (N N' : d9 g) (hε : N.epsilon ≤ 1 / 200)
    (hε' : N'.epsilon ≤ 1 / 200) {a : ℝ}
    (ha : a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹) (q : aZ)
    (hx : N'.cO (q, a) ∈ N.carrier) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2)
      (fun p : aZ => (N.dD (N'.cO (p, a))).1) q) := by
  let D := N.connection
  let A := mfderiv (𝓡 2) (𝓡 2)
    (fun p : aZ => (N.dD (N'.cO (p, a))).1) q
  have jg := N.jXG N' hε hε' hx
    (N'.acj ⟨mem_univ _, ha⟩)
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    let x := N'.cO (q, a)
    let z := N.dD x
    let w : Qj (𝓡 3) x :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO (q, a) (v, 0)
    let u : aiK z :=
      mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) N.dD x w
    let X := ada 0 z u u
    let Y := ada 0 (q, a) (v, 0) (v, 0)
    have hz : z ∈ N.acG := N.aa3 x hx
    have hq : (q, a) ∈ N'.acG := ⟨mem_univ _, ha⟩
    have hu : u.1 = 0 := by
      have h := N.pfz N' ha q hx v
      change A v = u.1 at h
      exact h.symm.trans hv
    have hmap : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u = w :=
      N.c1h hx w
    have cIF : N.cO z = x := N.aif hx
    have hX : 0 ≤ X := by
      change 0 ≤ ada 0 z u u
      rw [← b6z z u u]
      by_cases hu' : u = 0
      · simp [hu']
      · exact (a6J.pos z u hu').le
    have hY : 0 ≤ Y := by
      change 0 ≤ ada 0 (q, a) (v, 0) (v, 0)
      rw [← b6z (q, a) (v, 0) (v, 0)]
      by_cases hv' : (v, (0 : ℝ)) = (0 : aiK (q, a))
      · simp [hv']
      · exact (a6J.pos (q, a) (v, 0) hv').le
    have fCZ := (N.bAA hz.2 u).1
    change (1 - N.epsilon) * N.scale ^ 2 * X ≤
      g.inner (N.cO z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z u) at fCZ
    rw [hmap, cIF] at fCZ
    have lFH := (N'.bAA hq.2 (v, 0)).2
    change g.inner x w w ≤ (1 + N'.epsilon) * N'.scale ^ 2 * Y at lFH
    have hlo : (199 / 200 : ℝ) * N.scale ^ 2 * X ≤ g.inner x w w := by
      nlinarith [mul_le_mul_of_nonneg_right hε (mul_nonneg (sq_nonneg N.scale) hX)]
    have hhi : g.inner x w w ≤ (201 / 200 : ℝ) * N'.scale ^ 2 * Y := by
      nlinarith [mul_le_mul_of_nonneg_right hε' (mul_nonneg (sq_nonneg N'.scale) hY)]
    have cIy := N.jXH D hε z hz u
    rw [hmap, cIF] at cIy
    have aIm : X = u.2 ^ 2 := by
      simp [X, ada, hu, pow_two]
    have b1x : D.e4 x w w ≤ (7 / 50 : ℝ) * X := by
      change |D.e4 x w w - (1 / 2 : ℝ) * (X - u.2 ^ 2)| ≤
        (7 / 50 : ℝ) * X at cIy
      rw [sub_eq_zero.mpr aIm, mul_zero, sub_zero] at cIy
      exact (le_abs_self _).trans cIy
    have d8L := N'.jXH D hε' (q, a) hq (v, 0)
    change |D.e4 x w w - (1 / 2 : ℝ) * (Y - (0 : ℝ) ^ 2)| ≤
      (7 / 50 : ℝ) * Y at d8L
    have b59 : (9 / 25 : ℝ) * Y ≤ D.e4 x w w := by
      have h := (abs_le.mp d8L).1
      norm_num at h
      linarith
    have d6g : Y = 0 := ydq N.iO
      jg hY hlo hhi b59 b1x
    by_contra aZy
    have ioh : (v, (0 : ℝ)) ≠ (0 : aiK (q, a)) := by
      intro hh
      exact aZy (congrArg Prod.fst hh)
    have hp := a6J.pos (q, a) (v, 0) ioh
    exact hp.ne' ((b6z (q, a) (v, 0) (v, 0)).trans d6g)
  let : FiniteDimensional ℝ (Qj (𝓡 2) q) := by
    unfold TangentSpace
    infer_instance
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj⟩
theorem pWo
    (N N' : d9 g) (hε : N.epsilon ≤ 1 / 200)
    (hε' : N'.epsilon ≤ 1 / 200) {a : ℝ}
    (ha : a ∈ Ioo (-N'.epsilon⁻¹) N'.epsilon⁻¹)
    (hmem : ∀ q : aZ, N'.cO (q, a) ∈ N.carrier) :
    ∃ e : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞,
      ∀ q : aZ,
        e q = (N.dD (N'.cO (q, a))).1 := by
  let f : aZ → aZ :=
    fun q => (N.dD (N'.cO (q, a))).1
  have hf : Qp (𝓡 2) (𝓡 2) ∞ f := by
    have hc : Qp (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : aZ => N.dD (N'.cO (q, a))) := by
      intro q
      exact (N.afX.contMDiffAt
        (N.rO.mem_nhds (hmem q))).comp q (N'.dRR ha q)
    exact contMDiff_fst.comp hc
  have hlocal : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f := by
    apply Poincare.cd8 hf
    intro q
    exact N.ydr N' hε hε' ha q (hmem q)
  let : SimplyConnectedSpace aZ := Poincare.Topology.dbA 0
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qb ℝ (Fin 2)) aZ
  have hcover := isLocalHomeomorph_iff_isCoveringMap.mp hlocal.isLocalHomeomorph
  have hbij := Poincare.Topology.d2q hcover
  exact ⟨hlocal.diffeomorphOfBijective hbij, fun _ => rfl⟩
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ae2
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  {U : Set M} (Q : ae2 U)
theorem pWh {D : Set e8}
    (hD : D ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    (hclosed : IsClosed (Q.coordinate '' D)) :
    IsProperMap (fun z : D => Q.coordinate z.val) := by
  let f : D → U := fun z => ⟨Q.coordinate z.val, Q.dpf (hD z.property)⟩
  have hf : Qm f :=
    (Q.av5.continuousOn.mono hD).domRestrict.subtype_mk _
  have hg : Qm (fun x : U => Q.inverse x.val) :=
    Q.yF.continuousOn.domRestrict
  have hcomp : (fun x : U => Q.inverse x.val) ∘ f = (Subtype.val : D → e8) := by
    funext z
    exact Q.tA (hD z.property)
  have hfemb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp hf hg (hcomp ▸ Topology.IsEmbedding.subtypeVal)
  have hemb : Topology.IsEmbedding (fun z : D => Q.coordinate z.val) :=
    Topology.IsEmbedding.subtypeVal.comp hfemb
  have hrange : range (fun z : D => Q.coordinate z.val) = Q.coordinate '' D := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  exact (show Topology.IsClosedEmbedding (fun z : D => Q.coordinate z.val) from
    ⟨hemb, hrange ▸ hclosed⟩).isProperMap
private theorem yb5 (side : Bool) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) {X : Set M} (hX : IsClosed X)
    (nZ : (Q.tail side a ∩ X).Nonempty)
    (kO : Disjoint (Q.tail side a) (frontier X)) : Q.tail side a ⊆ X := by
  have hsub : Q.tail side a ⊆ interior X ∪ Xᶜ := by
    intro x hx
    by_cases hxX : x ∈ X
    · exact Or.inl ((mem_interior_iff_notMem_frontier hxX).mpr
        (fun h => disjoint_left.mp kO hx h))
    · exact Or.inr hxX
  have ddL : (Q.tail side a ∩ interior X).Nonempty := by
    obtain ⟨x, hx, hxX⟩ := nZ
    exact ⟨x, hx, (mem_interior_iff_notMem_frontier hxX).mpr
      (fun h => disjoint_left.mp kO hx h)⟩
  have hdis : Disjoint (interior X) Xᶜ :=
    disjoint_left.mpr fun _ hx hn => hn (interior_subset hx)
  exact ((Q.bJe side ha).isPreconnected.subset_left_of_subset_union
    isOpen_interior hX.isOpen_compl hdis hsub ddL).trans interior_subset
end PoincareMT.ae2
namespace PoincareMT.av6
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} {K : aRs E}
theorem l7y (e : av6 K)
    {X : Set (E.extended.slice T).carrier} (hX : IsClosed X)
    (cW : Qg (frontier X))
    (iG : auu (E.extended.metric T) X)
    (n : ℕ) (htail : Subtype.val '' e.tail n ⊆ X) :
    ∃ (side : Bool) (a : ℝ) (k : ℕ), a ∈ Ioo (0 : ℝ) 1 ∧ n ≤ k ∧
      iG.cylinder.aN3 side a ⊆ X ∧
      IsClosed (iG.cylinder.aN3 side a) ∧
      IsProperMap (fun z : (univ ×ˢ if side then Ico a 1 else Ioc 0 a) =>
        iG.cylinder.coordinate z.val) ∧
      ∀ m : ℕ, k ≤ m → Subtype.val '' e.tail m ⊆ iG.cylinder.tail side a := by
  let dTp : auu (E.extended.metric T) (Subtype.val '' e.tail n) :=
    { iG with aCA := htail.trans iG.aCA }
  obtain ⟨side, kH⟩ := e.izf n dTp
  obtain ⟨a, ha, hfalse, aRU, _, _⟩ :=
    iG.cylinder.cSx cW
      (hX.frontier_subset.trans iG.aCA)
  have aRG (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1)
      (kO : Disjoint (iG.cylinder.tail side b) (frontier X)) :
      iG.cylinder.tail side b ⊆ X := by
    obtain ⟨k, hnk, hk⟩ := kH b hb
    obtain ⟨x, hx⟩ := (e.ec2 k).nonempty
    have hxX := htail (image_mono (e.nested hnk) hx)
    exact iG.cylinder.yb5 side hb hX
      ⟨x, hk k le_rfl hx, hxX⟩ kO
  cases side
  · have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
    have hb : a / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ha.1, ha.2]
    have hsub : iG.cylinder.aN3 false (a / 2) ⊆ X := by
      intro x hx
      have hx' := (iG.cylinder.bDv false hb).mp hx
      exact aRG a ha1 hfalse ((iG.cylinder.a3d false ha1).mpr
        ⟨hx'.1, lt_of_le_of_lt hx'.2 (by linarith [ha.1])⟩)
    have hclosed := iG.cylinder.jWu false hb hX iG.aCA hsub
    obtain ⟨k, hnk, hk⟩ := kH (a / 2) hb
    refine ⟨false, a / 2, k, hb, hnk, hsub, hclosed, ?_, hk⟩
    exact iG.cylinder.pWh
      (fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans_lt hb.2⟩) hclosed
  · have ha1 : 1 - a ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ha.1, ha.2]
    have hb : 1 - a / 2 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ha.1, ha.2]
    have hsub : iG.cylinder.aN3 true (1 - a / 2) ⊆ X := by
      intro x hx
      have hx' := (iG.cylinder.bDv true hb).mp hx
      exact aRG (1 - a) ha1 aRU ((iG.cylinder.a3d true ha1).mpr
        ⟨hx'.1, lt_of_lt_of_le (by linarith [ha.1]) hx'.2⟩)
    have hclosed := iG.cylinder.jWu true hb hX iG.aCA hsub
    obtain ⟨k, hnk, hk⟩ := kH (1 - a / 2) hb
    refine ⟨true, 1 - a / 2, k, hb, hnk, hsub, hclosed, ?_, hk⟩
    exact iG.cylinder.pWh
      (fun _ hz => ⟨hz.1, hb.1.trans_le hz.2.1, hz.2.2⟩) hclosed
end PoincareMT.av6
end
end
section
open Set Topology
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T} (horn : apt E epsilon)
theorem ydZ (a : ℝ) :
    IsClosed (Subtype.val '' {x : horn.carrier | a ≤ horn.dFr x}) := by
  exact horn.aoL.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_le continuous_const horn.pOY)
theorem yd0
    {K : Set (E.extended.slice T).carrier} (hK : Qg K) (hne : K.Nonempty)
    (hKH : K ⊆ horn.carrier \ horn.aa4) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      K ⊆ Subtype.val '' {x : horn.carrier | a ≤ horn.dFr x} := by
  let L : Set horn.carrier := Subtype.val ⁻¹' K
  have hL : Qg L := horn.aoL.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have dEB : L.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, (hKH hx).1⟩, hx⟩
  obtain ⟨x, hx, hmin⟩ := hL.exists_isMinOn dEB horn.pOY.continuousOn
  have hxpos : 0 < horn.dFr x := by
    apply lt_of_le_of_ne (horn.coordinate.symm x).2.property.1
    intro heq
    apply (hKH hx).2
    rw [horn.cKb]
    refine ⟨((horn.coordinate.symm x).1, 0), ⟨mem_univ _, rfl⟩, ?_⟩
    have hp := horn.jVD x
    change horn.parameterization ((horn.coordinate.symm x).1,
      horn.dFr x) = x.val at hp
    change 0 = horn.dFr x at heq
    rwa [← heq] at hp
  refine ⟨horn.dFr x, hxpos, (horn.coordinate.symm x).2.property.2, ?_⟩
  intro y hy
  exact ⟨⟨y, (hKH hy).1⟩, hmin hy, rfl⟩
theorem yd1 {a : ℝ}
    (ha1 : a < 1) :
    IsPreconnected ((horn.carrier \ horn.aa4) \
      Subtype.val '' {x : horn.carrier | a ≤ horn.dFr x}) := by
  have heq : (horn.carrier \ horn.aa4) \
      Subtype.val '' {x : horn.carrier | a ≤ horn.dFr x} =
      horn.parameterization '' (univ ×ˢ Ioo (0 : ℝ) a) := by
    ext x
    constructor
    · rintro ⟨hxH, hxY⟩
      obtain ⟨⟨q, t⟩, ⟨_, ht0, ht1⟩, rfl⟩ :=
        horn.gIU ▸ hxH
      have hta : t < a := by
        by_contra h
        apply hxY
        refine ⟨horn.coordinate (q, ⟨t, ht0.le, ht1⟩), ?_, horn.aLn _⟩
        change a ≤ horn.dFr (horn.coordinate (q, ⟨t, ht0.le, ht1⟩))
        simpa only [dFr, Homeomorph.symm_apply_apply] using le_of_not_gt h
      exact ⟨(q, t), ⟨mem_univ _, ht0, hta⟩, rfl⟩
    · rintro ⟨⟨q, t⟩, ⟨_, ht0, hta⟩, rfl⟩
      refine ⟨horn.gIU.symm ▸
        (show horn.parameterization (q, t) ∈
          horn.parameterization '' (univ ×ˢ Ioo (0 : ℝ) 1) from
          ⟨(q, t), ⟨mem_univ _, ht0, hta.trans ha1⟩, rfl⟩), ?_⟩
      rintro ⟨x, hx, heq⟩
      have jU : x = horn.coordinate (q, ⟨t, ht0.le, hta.trans ha1⟩) :=
        Subtype.ext (heq.trans (horn.aLn (q, ⟨t, ht0.le, hta.trans ha1⟩)).symm)
      rw [jU] at hx
      have hle : a ≤ t := by simpa [dFr] using hx
      exact (not_le_of_gt hta) hle
  rw [heq]
  let : Ql aZ := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  apply (isPreconnected_univ.prod isPreconnected_Ioo).image
  apply horn.chV.continuousOn.mono
  exact fun _ hz => ⟨mem_univ _, (neg_lt_zero.mpr horn.bm3).trans hz.2.1,
    hz.2.2.trans ha1⟩
theorem pW2 {delta : ℝ} (N : aIR E delta)
    (hdelta : delta < 1 / 2) (hN : N.carrier ⊆ horn.carrier) :
    (N.atU hdelta).IsSeparating := by
  have hNi : N.carrier ⊆ horn.carrier \ horn.aa4 := by
    intro x hx
    refine ⟨hN hx, ?_⟩
    exact fun hb => horn.l4x hb
      (N.rO.subset_interior_iff.mpr hN hx)
  obtain ⟨a, ha0, ha1, hSa⟩ := horn.yd0
    N.ctY ⟨N.center, N.aay⟩
      (N.abQ.trans hNi)
  let Y := Subtype.val '' {x : horn.carrier | a ≤ horn.dFr x}
  have hYU : Y ⊆ horn.gI3 := by
    rintro x ⟨y, hy, rfl⟩
    rw [show (horn.gI3 : Set _) = horn.carrier \ horn.aa4 from rfl,
      horn.gIU]
    exact ⟨((horn.coordinate.symm y).1, (horn.coordinate.symm y).2),
      ⟨mem_univ _, ha0.trans_le hy, (horn.coordinate.symm y).2.property.2⟩,
      horn.jVD y⟩
  let : SimplyConnectedSpace horn.gI3 := horn.xZI
  exact (N.atU hdelta).pR8
    horn.gI3 (horn.ydZ a) hYU
      (horn.yd1 ha1) hNi hSa
end PoincareMT.apt
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGo
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  {G : uO.{u}} {E : awo G T}
  (N : aIR E (F.parameters.delta T))
  (hscalar : (E.extended.connection T).aF N.center =
    (F.parameters.h T)⁻¹ ^ 2)
include I hscalar in
theorem ybK : N.scale = F.parameters.h T := by
  have hh := F.parameters.h_pos T I.a6V.le
  have hn := (N.atU I.jXu).fkn
    (E.extended.connection T)
  change N.scale ^ 2 * (E.extended.connection T).aF N.center = 1 at hn
  rw [hscalar] at hn
  have hcancel : (F.parameters.h T)⁻¹ ^ 2 * (F.parameters.h T) ^ 2 = 1 := by
    field_simp
  have hsq : N.scale ^ 2 = (F.parameters.h T) ^ 2 := by
    calc
      N.scale ^ 2 = N.scale ^ 2 * ((F.parameters.h T)⁻¹ ^ 2 * (F.parameters.h T) ^ 2) := by rw [hcancel, mul_one]
      _ = (F.parameters.h T) ^ 2 := by rw [← mul_assoc, hn, one_mul]
  exact (sq_eq_sq₀ N.iO.le hh.le).mp hsq
include hscalar in
theorem ybL :
    Disjoint N.carrier {x | (E.extended.connection T).aF x ≤ I.rho⁻¹ ^ 2} := by
  have hh := F.parameters.h_pos T I.a6V.le
  have hδ : F.parameters.delta T < 1 / 200 :=
    I.gJG.trans_lt F.aj5.eUB
  have hhρ : F.parameters.h T < I.rho / 2 := by
    have h := mul_lt_mul_of_pos_left hδ I.rho_pos
    linarith [I.l6O, I.rho_pos]
  have hinv : 2 * I.rho⁻¹ < (F.parameters.h T)⁻¹ := by
    calc
      2 * I.rho⁻¹ = (I.rho / 2)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ < (F.parameters.h T)⁻¹ :=
        (inv_lt_inv₀ (div_pos I.rho_pos (by norm_num)) hh).mpr hhρ
  have oW : I.rho⁻¹ ^ 2 < (F.parameters.h T)⁻¹ ^ 2 / 2 := by
    have ybN := inv_pos.mpr I.rho_pos
    have l7m := inv_pos.mpr hh
    nlinarith [sq_pos_of_pos ybN]
  apply disjoint_left.mpr
  intro x hx nW
  have h := (N.iAq hδ.le hx).1
  rw [hscalar] at h
  exact (not_lt_of_ge nW) (oW.trans h)
end PoincareMT.aGo
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aGO
open alE.Terminal.Gluing a11 alE
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
include B in
set_option maxHeartbeats 1200000 in
theorem yhA (P : eyc.{u})
    (σ : Ico H.reference.kQ T) (lZ : T - (F.parameters.h T) ^ 2 < σ.1)
    {ι : Type u} [Fintype ι]
    (J : ι → aPV F.aj5 (N.limit.extension.extended.metric T))
    (R : ∀ i, aCQ F.n5 (J i))
    (U : Opens (N.limit.extension.extended.slice T).carrier) (hU : Nonempty U)
    (hd : Pairwise (fun i j => Disjoint
      ((J i).aAn : Set (N.limit.extension.extended.slice T).carrier) (J j).aAn))
    (hc : ∀ i, Disjoint (U : Set (N.limit.extension.extended.slice T).carrier)
      (J i).b9.lK)
    (ach : Pairwise (fun i j => Disjoint (J i).b9.carrier (J j).b9.carrier))
    (hUn : ∀ i, (U : Set (N.limit.extension.extended.slice T).carrier) ∩
      (J i).b9.carrier = (J i).aAn)
    (cW : frontier (U : Set (N.limit.extension.extended.slice T).carrier) ⊆
      ⋃ i, (J i).b9.lK)
    (hcompact : Qg (closure (U : Set (N.limit.extension.extended.slice T).carrier)))
    (lP : {x | N.limit.arD x ≤ I.rho⁻¹ ^ 2} ⊆ U)
    (htime : ∀ i, (J i).time = T)
    (hdelta : ∀ i, (J i).b9.epsilon = F.parameters.delta T)
    (jg : ∀ i, (J i).b9.scale = F.parameters.h T)
    (cuts : ∀ i, bk1 (J i).b9)
    (ana : closure (U : Set (N.limit.extension.extended.slice T).carrier) =
      boZ (N.limit.extension.extended.connection T) I.rho \
        ⋃ i, (cuts i).tail)
    (dFJ : I.bjz.Nonempty)
    (ν : ι → aIR N.limit.extension (F.parameters.delta T))
    (iAX : ∀ i, (J i).b9 = (ν i).atU
      ((hdelta i) ▸ (J i).b9.aiJ)) :
    Nonempty (cKg I) := by
  let C := vY J R U hU hd hc
  let g := bUi J R U hU hd hc
  let : Nonempty C.carrier := l8y J R U hU hd hc
  let : CompactSpace C.carrier := ygs J R U hU hd hc hcompact cW
    (fun i => (hUn i).symm.subset.trans inter_subset_left)
    (fun i x hx => (hUn i).subset ⟨hx.1, (J i).b9.bW9 (-1) 1 hx.2⟩)
  have hC : Qg (univ : Set C.carrier) := isCompact_univ
  have hRP : chd C :=
    yfJ J R U hU hd hc ach hUn
      (B.ybE N.limit)
  have hp : b4s g.abj T :=
    (bpd.pYl g.abj T).mp
      (yfd J R U hU hd hc (N.limit.extension.extended.connection T) T
        (Terminal.pVT H N.limit) htime)
  obtain ⟨b, hb, O, hO, ab5, _hmax, aBT⟩ :=
    P.x95 g g.abj T I.a6V.le hp
  have bX0 : (⟨C, g⟩ : bln.{u}) = ajG.family F T C O T := by
    rw [ajG.cnY F T C O le_rfl, hO]
  let E := B.iAW σ lZ J R U hU hd hc ach hUn cW
    hcompact lP htime hdelta jg (ajG.family F T C O)
    (fun t ht => (ajG.bA9 F T C O ht).symm) bX0
  let W := bpd.dFI I C O E
  let compat := B.l8S σ lZ J R U hU hd hc
    ach hUn cW hcompact lP htime hdelta jg O bX0
  let A := bpd.extension I C O W hC hRP hb aBT compat
  have hT : T ∈ A.extended.lG := mem_insert _ _
  let hpost : Nonempty (A.extended.slice T).carrier :=
    bpd.b2v I C O T I.a6V.le
  have edp : ∀ i, Nonempty (bPS A.extended T hT i) :=
    B.yhr σ lZ J R U hU hd hc ach hUn cW
      hcompact lP htime hdelta jg O bX0 hC hRP hb aBT ν iAX hT
  refine ⟨⟨{
    extension := A
    jXf := bpd.l8j I C O W hC hRP hb aBT compat
    b6G := b
    jNo := hb
    azJ := rfl
    eV4 := hT
    gJE := .nonempty hpost
      (B.ygL σ lZ J R U hU hd hc ach hUn cW hcompact lP
        htime hdelta jg O bX0 hC hRP hb aBT cuts ana dFJ hT)
    pVc := ⟨fun _ => hpost, fun _ => dFJ⟩
    pVd := ?_
    pVe := fun h => (dFJ.ne_empty h).elim
    fot := bpd.fot I C O W hC hRP hb aBT compat
    admissible := bpd.yhB I C O E hC hRP hb aBT
      compat edp
    amQ := bpd.yhC I C O W hC hRP hb aBT compat ab5
    bMs := A.extended.bMs
    dVf := fun t _ ht => bpd.dVf I C O W hC hRP hb aBT
      compat t ht
    fUi := bpd.fUi I C O W hC hRP hb aBT compat
  }⟩⟩
  constructor
  · intro h
    exact (dFJ.ne_empty h).elim
  · intro h
    let := h
    exact (isEmptyElim (Classical.choice hpost))
end PoincareMT.aGO
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT
theorem wAX (predecessors : aBn.{u}) :
    ff2.{u} := by
  refine ⟨fun S => ?_⟩
  exact Proofs.wI.yhY predecessors S
    (Proofs.wI.yhZ predecessors S)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped PoincareMT.dFs
set_option maxSynthPendingDepth 16
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
theorem gFa
    {n : ℕ} {M N : Type*} [Qa M] [Qa N] [T2Space N]
    [Qc (Qb ℝ (Fin n)) M]
    [Qc (Qb ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
    {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ v w : Qj (𝓡 n) y,
      g.inner y v w = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v)
        (mfderiv (𝓡 n) (𝓡 n) f y w))
    {x : M} (hx : x ∈ U) :
    D.iQ x = D'.iQ (f x) / Q := by
  have hlocal := D.bj7
    (M13.aol D' Q hQ) hU hf d7 hx
  exact hlocal.trans (M13.b4W h
    (M13.ado h Q hQ) (Diffeomorph.refl (𝓡 n) N ∞)
    Q hQ (M13.aNS h Q hQ) D'
    (M13.aol D' Q hQ) (f x))
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
private theorem xVd :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (h : RiemannianMetric 3 E3) (Dh : aO h),
      (∀ r : ℕ, r ≤ 2 → ∀ i j : Fin 3,
        ‖iteratedFDeriv ℝ r (fun y => h.inner y (afE i)
            (afE j)) 0 -
          iteratedFDeriv ℝ r (fun y => aPd.inner y
            (afE i) (afE j)) 0‖ < delta) →
      |Dh.iQ 0 -
        aPd.abj.iQ 0| < 1 := by
  classical
  let g := aPd
  let D := g.abj
  let Data := (h : RiemannianMetric 3 E3) × aO h
  let J := fun p : Data => p.1.enf 0 afE
  let L := Filter.comap J (𝓝 (g.enf 0 afE))
  have hJ : Tendsto J L (𝓝 (g.enf 0 afE)) :=
    tendsto_comap
  have qO (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) :
      Tendsto (fun p : Data => iteratedFDeriv ℝ r
        (fun y => p.1.inner y (afE i)
          (afE j)) 0) L
        (𝓝 (iteratedFDeriv ℝ r (fun y => g.inner y (afE i)
          (afE j)) 0)) := by
    let k : Fin 3 := ⟨r, by omega⟩
    exact ((continuous_apply j).tendsto _).comp
      (((continuous_apply i).tendsto _).comp (((continuous_apply k).tendsto _).comp hJ))
  have hnorm := aO.e9j
    (fun p : Data => p.2) D 0 afE qO
  obtain ⟨delta, hdelta, hbound⟩ := (Metric.nhds_basis_ball.comap J).mem_iff.mp
    (hnorm (Metric.ball_mem_nhds (D.iQ 0) zero_lt_one))
  refine ⟨delta, hdelta, ?_⟩
  intro h Dh hj
  have lZ : J ⟨h, Dh⟩ ∈ Metric.ball
      (g.enf 0 afE) delta := by
    rw [Metric.mem_ball, dist_pi_lt_iff hdelta]
    intro r
    rw [dist_pi_lt_iff hdelta]
    intro i
    rw [dist_pi_lt_iff hdelta]
    intro j
    simpa only [dist_eq_norm, J, RiemannianMetric.enf] using
      hj r.val (by omega) i j
  simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hbound lZ
private theorem xVe
    (h g : RiemannianMetric 3 E3) (r : ℕ) (i j : Fin 3) :
    ‖iteratedFDeriv ℝ r (fun x => h.inner x (afE i)
        (afE j)) 0 -
      iteratedFDeriv ℝ r (fun x => g.inner x (afE i)
        (afE j)) 0‖ ≤
      ‖iteratedFDeriv ℝ r h.jd 0 -
        iteratedFDeriv ℝ r g.jd 0‖ := by
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hs (k : RiemannianMetric 3 E3) : ContDiffAt ℝ ∞
      (fun x => k.inner x (afE i) (afE j)) 0 :=
    ((k.afL 0).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  rw [← iteratedFDeriv_sub_apply ((hs h).of_le hr) ((hs g).of_le hr),
    ← iteratedFDeriv_sub_apply ((h.afL 0).of_le hr)
      ((g.afL 0).of_le hr)]
  let B := fun x => h.jd x - g.jd x
  have hB : ContDiffAt ℝ ∞ B 0 :=
    (h.afL 0).sub (g.afL 0)
  have hb (a : Fin 3) : ‖afE a‖ = 1 := by
    simp only [afE, Module.Basis.reindex_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.norm_eq_one]
  have fO := norm_iteratedFDeriv_clm_apply_const
    (c := afE i) hB hr
  have kJ := norm_iteratedFDeriv_clm_apply_const
    (c := afE j)
    (hB.clm_apply (contDiffAt_const (c := afE i))) hr
  simp only [hb, one_mul] at fO kJ
  exact kJ.trans fO
private noncomputable def exL {tau : ℝ} (kB : tau ∈ Ioc (-1) 0) :
    E3 ≃L[ℝ] V :=
  (RiemannianMetric.alu 2).symm.trans
    (exG tau (lt_of_le_of_lt kB.2 zero_lt_one))
private noncomputable def l3D
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) (z : ℝ) : E3 → (F.slice (t + tau / (N.scale⁻¹ ^ 2))).carrier :=
  fun y => N.alC.forward tau kB
    (N.cO ((chartAt E2 q).symm ((0, z) + exL kB y).1,
      ((0, z) + exL kB y).2))
private theorem xVf
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) (z : ℝ) {x : E3}
    (hx : ((0, z) + exL kB x).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (l3D N kB q z) x := by
  let p : V := (0, z) + exL kB x
  let w : e8 := ((chartAt E2 q).symm p.1, p.2)
  have hmem : N.cO w ∈ N.carrier := by
    let a : axX epsilon := (w.1, ⟨w.2, hx⟩)
    simpa only [N.cO_eq a, a] using (N.coordinate a).property
  have hc := N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ w.1, hx⟩)
  have hf := (N.alC.aa6 tau kB).contMDiffAt
    (N.rO.mem_nhds hmem)
  have ha : ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞
      (fun y => (0, z) + exL kB y) x :=
    (contDiffAt_const.add (exL kB).contDiff.contDiffAt).contMDiffAt
  have lC : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun y => ((chartAt E2 q).symm ((0, z) + exL kB y).1,
        ((0, z) + exL kB y).2)) x :=
    (byl q p).comp x ha
  exact hf.comp x (hc.comp x lC)
private theorem xVg
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (q : aZ) {z : ℝ} (hz : z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    {h : RiemannianMetric 3 E3} (Dh : aO h)
    (heq : h.jd =ᶠ[𝓝 0] ddN N kB q z) :
    Dh.iQ 0 = (1 - tau) *
      F.aPX (N.alC.aaF tau kB (N.cO (q, z))) /
        (N.scale⁻¹ ^ 2) := by
  let Q := N.scale⁻¹ ^ 2
  let a := 1 - tau
  let f := l3D N kB q z
  let U : Set E3 := {x | ((0, z) + exL kB x).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp (continuous_const.add (exL kB).continuous))
  have h0U : 0 ∈ U := by simpa only [U, mem_ofPred_eq, map_zero, add_zero] using hz
  obtain ⟨W, hW, hWo, h0W⟩ := mem_nhds_iff.mp (heq.and (hU.mem_nhds h0U))
  have hf : Qi (𝓡 3) (𝓡 3) ∞ f W := fun x hx =>
    (xVf N kB q z (hW hx).2).contMDiffWithinAt
  have hm : ∀ x ∈ W, ∀ v w : Qj (𝓡 3) x,
      h.inner x v w = (Q / a) * (F.metric (t + tau / Q)).inner (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
    intro x hx v w
    change h.jd x v w = _
    rw [(hW hx).1]
    rfl
  have hQ : 0 < Q := sq_pos_of_pos (inv_pos.mpr N.iO)
  have ha : 0 < a := by dsimp only [a]; linarith [kB.2]
  have hzero : f 0 = N.alC.forward tau kB (N.cO (q, z)) := by
    simp only [f, l3D, map_zero, add_zero,
      Poincare.Geometry.Riemannian.akh.a9O]
  have hnorm := gFa Dh (F.connection (t + tau / Q))
    (div_pos hQ ha) hWo hf hm h0W
  rw [hzero] at hnorm
  change Dh.iQ 0 = a * (F.connection (t + tau / Q)).iQ
    (N.alC.forward tau kB (N.cO (q, z))) / Q
  rw [hnorm]
  field_simp
theorem pQq :
    ∃ l8 K : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧ 0 < K ∧
      ∀ {F : uO.{u}} {t epsilon : ℝ},
        ∀ N : zS F t epsilon, epsilon ≤ l8 →
          ∀ {tau : ℝ} (kB : tau ∈ Ioc (-1) 0), ∀ x ∈ N.carrier,
            |F.aPX (N.alC.aaF tau kB x)| ≤ K * (N.scale⁻¹ ^ 2) := by
  obtain ⟨delta, hdelta, aYI⟩ := xVd
  obtain ⟨l8, hpos, cQ, d64⟩ :=
    pP2.{u} hdelta
  let m := aPd.abj.iQ 0
  let K := |m| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨l8, K, hpos, cQ, hK, ?_⟩
  intro F t epsilon N hN tau kB x hx
  let q := (N.dD x).1
  let z := (N.dD x).2
  have hz : z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := N.aa3 x hx
  have jU : N.cO (q, z) = x := N.dD_right x hx
  obtain ⟨h, Dh, heq, qO⟩ := d64 N hN kB q hz
  have lZ := aYI h Dh (fun r hr i j =>
    (xVe h aPd r i j).trans_lt
      (qO r (by omega)))
  have hnorm : |Dh.iQ 0| < K := by
    have htri := abs_add_le (Dh.iQ 0 - m) m
    dsimp only [K]
    have cmT : |Dh.iQ 0 - m| < 1 := lZ
    have heq' : Dh.iQ 0 - m + m = Dh.iQ 0 := by ring
    rw [heq'] at htri
    linarith
  have jg := xVg N kB q hz Dh heq
  rw [jU] at jg
  have hQ : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  have ha : 1 ≤ 1 - tau := by linarith [kB.2]
  rw [jg, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - tau),
    abs_of_pos hQ] at hnorm
  have hh := (div_lt_iff₀ hQ).mp hnorm
  nlinarith [abs_nonneg (F.aPX (N.alC.aaF tau kB x))]
theorem pQr
    {F : uO.{u}} (ajQ : da2 F)
    {M q eta : ℝ} (hM : 0 < M) (hq : 0 < q) (jh : 0 < eta)
    (abo : Real.exp (4 + M / (2 * eta)) / eta ≤ q)
    (p : F.point) (hscalar : F.scalar p ≤ M * q) :
    (F.connection p.1).agn p.2 ≤ eta * q := by
  have hp : p.1 ∈ F.interval := (F.aXf p.1).mp ⟨p.2⟩
  rcases ajQ with ⟨_, ab5⟩ | hnonneg
  · obtain ⟨_, htime, _, ab5⟩ := ab5 p.1 hp
    by_contra hnot
    have hnu : eta * q < (F.connection p.1).agn p.2 := lt_of_not_ge hnot
    have xVh : 0 < (F.connection p.1).agn p.2 :=
      (mul_pos jh hq).trans hnu
    have ap3 : Real.exp (4 + M / (2 * eta)) ≤ eta * q := by
      simpa only [mul_comm] using (div_le_iff₀ jh).mp abo
    have hlog : 4 + M / (2 * eta) <
        Real.log ((F.connection p.1).agn p.2) := by
      have hh := Real.log_lt_log (Real.exp_pos (4 + M / (2 * eta)))
        (ap3.trans_lt hnu)
      simpa only [Real.log_exp] using hh
    have fnP : 0 ≤ Real.log (1 + p.1) := Real.log_nonneg (by linarith)
    have aaj := ab5 p.2 xVh
    have hcoef : 0 < M / (2 * eta) := by positivity
    have hprod := mul_lt_mul_of_pos_right hnu hcoef
    have cOF := mul_lt_mul_of_pos_left
      (show M / (2 * eta) < Real.log ((F.connection p.1).agn p.2) - 3
        by linarith) (show 0 < 2 * (F.connection p.1).agn p.2 by positivity)
    have hcancel : 2 * (eta * q * (M / (2 * eta))) = M * q := by
      field_simp
    have bqZ : 0 ≤ 2 * (F.connection p.1).agn p.2 * Real.log (1 + p.1) :=
      mul_nonneg (by positivity) fnP
    nlinarith
  · rw [(hnonneg.1 p.1 hp p.2).2]
    exact (mul_pos jh hq).le
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
private theorem xUU
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) {tau : ℝ} (kB : tau ∈ Ioc (-1) 0)
    (hscalar : N.scale⁻¹ ^ 2 / 2 <
      F.scalar (N.alC.aaF tau kB N.center))
    {r : ℝ} (hr : 0 < r)
    (kq : |F.aPX (N.alC.aaF tau kB N.center)| ≤ r⁻¹ ^ 2) :
    r ≤ 4 * N.scale := by
  let p := N.alC.aaF tau kB N.center
  have htrace := (F.connection p.1).b82 p.2
  have hR : F.scalar p ≤ 3 * r⁻¹ ^ 2 := by
    exact htrace.trans (by
      norm_num only [Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans kq) (by norm_num))
  have hbound : N.scale⁻¹ ^ 2 / 2 < 3 * r⁻¹ ^ 2 := hscalar.trans_le hR
  have hm := mul_lt_mul_of_pos_left hbound
    (mul_pos (sq_pos_of_pos N.iO) (sq_pos_of_pos hr))
  have hleft : (N.scale ^ 2 * r ^ 2) * (N.scale⁻¹ ^ 2 / 2) = r ^ 2 / 2 := by
    field_simp [N.iO.ne']
  have hright : (N.scale ^ 2 * r ^ 2) * (3 * r⁻¹ ^ 2) = 3 * N.scale ^ 2 := by
    field_simp [hr.ne']
  rw [hleft, hright] at hm
  nlinarith [N.iO]
theorem pQn :
    ∃ exK : ℝ, 0 < exK ∧ exK ≤ 1 / 200 ∧
      ∀ {F : uO.{u}} {t epsilon : ℝ},
        ∀ N : zS F t epsilon, epsilon ≤ exK →
          ∀ {tau : ℝ} (kB : tau ∈ Ioc (-1) 0), -(1 / 2 : ℝ) ≤ tau →
            chx F
              (N.alC.aaF tau kB N.center) bMH 1 := by
  obtain ⟨exK, hpos, cQ, hscalar⟩ :=
    pP8.{u}
  refine ⟨exK, hpos, cQ, ?_⟩
  intro F t epsilon N hN tau kB kF
  have lrw : N.center ∈ N.carrier :=
    N.abQ N.aay
  have hR := hscalar N hN kB N.center lrw
  let p := N.alC.aaF tau kB N.center
  have hQ : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  have hnorm : (3 / 4 : ℝ) < (1 - tau) * F.scalar p / (N.scale⁻¹ ^ 2) := by
    simpa only [bee, dif_pos kB, mul_div_assoc] using hR.2.1
  have ad7 := (lt_div_iff₀ hQ).mp hnorm
  have xUV : N.scale⁻¹ ^ 2 / 2 < F.scalar p := by
    have j4 : (1 - tau) * F.scalar p ≤ (3 / 2 : ℝ) * F.scalar p :=
      mul_le_mul_of_nonneg_right (by linarith) hR.1.le
    linarith
  intro r hr _hr1 _htime e aro kq
  have hzero : (0 : ℝ) ∈ Ioc (-r ^ 2) 0 := ⟨by nlinarith [sq_pos_of_pos hr], le_rfl⟩
  have hcenter : p.2 ∈ (F.metric p.1).ball p.2 r := by
    change (F.metric p.1).edist p.2 p.2 < ENNReal.ofReal r
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr hr
  have af3 := kq 0 hzero p.2 hcenter
  rw [aro hzero p.2 hcenter] at af3
  have bn5 := xUU N kB xUV hr af3
  exact xUO N (hN.trans cQ) kB kF hr bn5
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.M32
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t2Space d5.t3Space
theorem xUY :
    ∃ gIZ : ℝ, 0 < gIZ ∧ gIZ ≤ 1 / 200 ∧
      ∀ {M : ℕ → Type u} [∀ k, Qa (M k)]
        [∀ k, Qc (Qb ℝ (Fin 3)) (M k)]
        [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, Qd (M k)]
        [∀ k, Qf (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
        [∀ k, SecondCountableTopology (M k)]
        {F : ℕ → uO.{u}} {T : ℕ → ℝ}
        (H : ∀ k, zX (F k) (T k) (M k))
        (Q : ∀ k, arM (H k))
        (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
        (hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
        (hdiv : Tendsto (fun k =>
          ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
        {J : Set ℝ} (G : ab9
          (a10 H Q x hpos hdiv) J) {a : ℝ},
        a ∈ J → a < 0 → ∀ {bA4 bMJ : ℝ}, 0 < bA4 → 0 < bMJ →
        (∀ k, (H k).r₀⁻¹ ^ 2 < bA4) → (∀ k, (H k).constant ≤ bMJ) →
        (∀ k, (H k).epsilon ≤ gIZ) →
        (∀ k, T k + a / (a10 H Q x hpos hdiv).scale k ∉
          (H k).chU) →
      ∀ {C : Type v} [Qa C] [T2Space C] [Ql C]
        [Qc (Qb ℝ (Fin 2)) C] [Qe (𝓡 2) ∞ C]
        (gC : RiemannianMetric 2 C)
        (dQ : (C × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ G.limit.carrier.carrier),
        (∀ (z : C × ℝ) (v w : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) z),
          (G.limit.flow.metric a).inner (dQ z)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z v)
            (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) dQ z w) =
            gC.inner z.1 v.1 w.1 + v.2 * w.2) →
      ∀ {K : Set G.limit.carrier.carrier}, Qg K →
        (∀ z ∈ K, 0 < (G.limit.flow.connection a).aF z) →
        ∀ᶠ k in atTop, ∃ hak : a ∈ Icc (-G.exhaustion.time k) 0,
          K ⊆ G.exhaustion.space k ∧ ∀ z ∈ K,
            ∃ N : zS
              ((a10 H Q x hpos hdiv).flow (G.subsequence k))
              (((a10 H Q x hpos hdiv).base (G.subsequence k)).1 +
                a / (a10 H Q x hpos hdiv).scale (G.subsequence k))
              ((H (G.subsequence k)).epsilon),
              N.center = bQa G k a hak z := by
  obtain ⟨imV, exm, xUZ, hcap⟩ := xUp.{u, v}
  obtain ⟨xU0, lZC, _hComponentSmall, xO⟩ :=
    xUr.{u, v}
  refine ⟨min imV xU0, lt_min exm lZC,
    (min_le_left _ _).trans xUZ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H Q x hpos hdiv J G a ha cJU bA4 bMJ
    _hKcut ddO aix hconstant hepsilon l7 C _ _ _ _ _ gC dQ ad7 K hK mo
  let S := a10 H Q x hpos hdiv
  have hf : Qn (G.limit.flow.connection a).aF K :=
    (G.limit.flow.atH a ha).continuous.continuousOn
  obtain ⟨b, hb, hbound⟩ := hK.exists_forall_le' hf mo
  let m := b / 2
  have hm : 0 < m := by dsimp [m]; positivity
  filter_upwards [hcap G ha gC dQ ad7 hK mo ddO,
    xO G ha dQ.toHomeomorph hK mo ddO,
    iyD G ha hK hm,
    (S.bts.comp G.ahP.tendsto_atTop).eventually
      (eventually_ge_atTop (bA4 / m))] with k hc hcomp hs jg
  change bA4 / m ≤ S.scale (G.subsequence k) at jg
  obtain ⟨hak, hsource, hc⟩ := hc
  obtain ⟨_, _, hcomp⟩ := hcomp
  obtain ⟨_, _, hs⟩ := hs
  refine ⟨hak, hsource, ?_⟩
  intro z hz
  have hq : 0 < S.scale (G.subsequence k) := S.aez (G.subsequence k)
  have abK : m < (S.flow (G.subsequence k)).scalar
      ((G.embedding k).aaF a hak z) / S.scale (G.subsequence k) := by
    have hb' : b = 2 * m := by dsimp [m]; ring
    linarith [(abs_lt.mp (hs z hz)).1, hbound z hz]
  have loC : bA4 < (S.flow (G.subsequence k)).scalar
      ((G.embedding k).aaF a hak z) := by
    have hKq : bA4 ≤ m * S.scale (G.subsequence k) := by
      have h := (div_le_iff₀ hm).mp jg
      nlinarith
    have h := (lt_div_iff₀ hq).mp abK
    nlinarith
  have xU1 : T (G.subsequence k) + a / S.scale (G.subsequence k) <
      T (G.subsequence k) := by linarith [div_neg_of_neg_of_pos cJU hq]
  have ae8 := xU2
    (H (G.subsequence k)) (Q (G.subsequence k)).extension xU1
    (l7 (G.subsequence k)) (bQa G k a hak z)
    ((aix (G.subsequence k)).trans loC).le
  cases ae8 with
  | b9 N hcenter => exact ⟨N, hcenter⟩
  | cap N oQ xU3 aeS lP =>
    exact (hc z hz N (oQ.trans_le ((hepsilon _).trans (min_le_left _ _)))
      (xU3.trans (hconstant _)) aeS lP).elim
  | component N an4 => exact ((hcomp z hz).1 _ (hconstant _) N an4).elim
  | round N an4 =>
    exact ((hcomp z hz).2 _ ((hepsilon _).trans (min_le_right _ _)) N an4).elim
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
private theorem xRQ
    {M : Type u} [Qa M]
    [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {U K : Set M} (C : ae2 U) (hU : IsOpen U) (hKU : K ⊆ U)
    (hint : (interior K).Nonempty) (cW : frontier K ⊆ C.asu) :
    ¬ Qg K := by
  let a := affineHomeomorph (2 : ℝ) (-1) (by norm_num)
  have ha : a '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    change affineHomeomorph (2 : ℝ) (-1) _ '' Ioo (0 : ℝ) 1 = _
    convert affineHomeomorph_image_Ioo (2 : ℝ) (-1) 0 1 (by norm_num) using 1
    norm_num
  let b : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
    ((a.image (Ioo (0 : ℝ) 1)).trans (Homeomorph.setCongr ha)).trans
      (orderIsoIooNegOneOne ℝ).symm.toHomeomorph
  let half : Ioo (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  let rho : U ≃ₜ aZ × ℝ :=
    C.homeomorph.symm.trans ((Homeomorph.refl aZ).prodCongr b)
  apply pO3 hU hKU rho hint
    (a := b half)
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨⟨q, t⟩, ⟨_, ht⟩, hpoint⟩ := cW hx
  have ht' : t = (1 / 2 : ℝ) := ht
  subst t
  have apV : C.homeomorph (q, half) = x := by
    apply Subtype.ext
    exact (C.aLn (q, half)).trans hpoint
  have yQ : C.homeomorph.symm x = (q, half) := by
    rw [← apV, C.homeomorph.symm_apply_apply]
  change b (C.homeomorph.symm x).2 = b half
  rw [yQ]
theorem pO4 :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      l8 ≤ 1 / (64 * Real.pi) ∧
      ∀ {F : uO.{u}} {T epsilon : ℝ}
        (E : awo F T) (A : aKf.{u}),
        0 < epsilon → epsilon ≤ l8 → epsilon ≤ A.l8 →
        ∀ (horn : apt E epsilon)
          (N : zS E.extended T epsilon),
          N.center ∈ horn.carrier →
          N.cO '' (univ ×ˢ Icc (-(32 * Real.pi)) (32 * Real.pi)) ⊆
            horn.carrier →
          ∀ K : Set (E.extended.slice T).carrier, K ⊆ horn.carrier →
            (interior K).Nonempty → frontier K ⊆ N.lK → ¬ Qg K := by
  obtain ⟨aLZ, hpos₁, bXb, l2V, aeF⟩ :=
    xRR.{u}
  obtain ⟨a9d, hpos₂, _, ajU⟩ := xRS.{u}
  refine ⟨min aLZ a9d, lt_min hpos₁ hpos₂,
    (min_le_left _ _).trans bXb, (min_le_left _ _).trans l2V, ?_⟩
  intro F T epsilon E A aqp he hA horn N hcenter ad6 K hK hint cW
  have he₁ : epsilon ≤ aLZ := he.trans (min_le_left _ _)
  have kF : epsilon < 1 / 2 := (he₁.trans bXb).trans_lt (by norm_num)
  let P := atU N kF
  obtain ⟨C⟩ := ajU E A aqp (he.trans (min_le_right _ _)) hA horn
  have cTB : horn.carrier ⊆ C.iG.carrier := C.aCA
  have hC : C.iG.epsilon ≤ aLZ := by
    rw [C.aaX]
    exact he₁
  have hPU : P.bTF (32 * Real.pi) ⊆ C.iG.carrier :=
    ad6.trans cTB
  obtain ⟨e, _, _, _, _, aaW, heU⟩ := aeF C.iG P hC he₁
    (cTB hcenter) hPU
  have hKU : e '' K ⊆ C.iG.carrier := by
    rw [← heU]
    exact image_mono (hK.trans cTB)
  have hint' : (interior (e '' K)).Nonempty := by
    rw [← e.image_interior]
    exact hint.image e
  have arA : frontier (e '' K) ⊆ C.iG.cylinder.asu := by
    rw [← e.image_frontier, ← aaW]
    exact image_mono cW
  intro hcompact
  exact xRQ C.iG.cylinder
    C.iG.rO hKU hint' arA (hcompact.image e.continuous)
private theorem xRT
    {F : uO.{u}} {t epsilon : ℝ}
    (N : zS F t epsilon) (kF : epsilon < 1 / 2)
    (cQ : epsilon ≤ 1 / (64 * Real.pi)) :
    N.cO '' (univ ×ˢ Icc (-(32 * Real.pi)) (32 * Real.pi)) ⊆
      (F.metric t).ball N.center
        ((66 * Real.pi + 1) / Real.sqrt ((F.connection t).aF N.center)) := by
  let P := atU N kF
  have hr : 32 * Real.pi < P.epsilon⁻¹ := by
    have hbound : 64 * Real.pi ≤ epsilon⁻¹ := by
      simpa only [one_div, inv_inv] using inv_anti₀ N.epsilon_pos cQ
    change 32 * Real.pi < epsilon⁻¹
    linarith [Real.pi_pos]
  intro y hy
  have hyP : y ∈ P.bTF (32 * Real.pi) := hy
  have o7 := P.bAR hr hyP
  have ju : |(P.dD y).2| ≤ 32 * Real.pi := by
    obtain ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩ := hyP
    have hdomain : (q, a) ∈ P.acG :=
      ⟨mem_univ _, by constructor <;> linarith [ha.1, ha.2]⟩
    rw [P.aib hdomain]
    exact abs_le.mpr ha
  have hdist := P.lFO o7
    P.aay
  let : Bundle.RiemannianBundle
      (Qj (𝓡 3) : (F.slice t).carrier → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  have hcomm : (F.metric t).edist P.center y = (F.metric t).edist y P.center :=
    Manifold.riemannianEDist_comm
  have j4 : (F.metric t).edist N.center y ≤
      ENNReal.ofReal ((66 * Real.pi) * N.scale) := by
    change (F.metric t).edist P.center y ≤ _
    rw [hcomm]
    apply hdist.trans
    apply ENNReal.ofReal_le_ofReal
    change (2 * Real.pi + 2 * |(P.dD y).2|) * N.scale ≤ _
    nlinarith [mul_le_mul_of_nonneg_right ju N.iO.le]
  have jg : N.scale =
      (Real.sqrt ((F.connection t).aF N.center))⁻¹ := by
    rw [N.bII, neg_div, Real.rpow_neg N.aiy.le, Real.sqrt_eq_rpow]
  have hstrict : (66 * Real.pi) * N.scale < (66 * Real.pi + 1) * N.scale := by
    nlinarith [N.iO]
  have aao : (66 * Real.pi + 1) * N.scale =
      (66 * Real.pi + 1) / Real.sqrt ((F.connection t).aF N.center) := by
    rw [jg, div_eq_mul_inv]
  change (F.metric t).edist N.center y < ENNReal.ofReal _
  apply j4.trans_lt
  rw [← aao]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (mul_pos (by positivity) N.iO)).mpr hstrict
theorem xRU :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      l8 ≤ 1 / (64 * Real.pi) ∧
      ∀ {M : ℕ → Type u} [∀ k, Qa (M k)]
        [∀ k, Qc (Qb ℝ (Fin 3)) (M k)]
        [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, Qd (M k)]
        [∀ k, Qf (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
        [∀ k, SecondCountableTopology (M k)]
        {F : ℕ → uO.{u}} {T : ℕ → ℝ}
        (H : ∀ k, zX (F k) (T k) (M k))
        (Q : ∀ k, arM (H k))
        (x : ∀ k, ((Q k).extension.extended.slice (T k)).carrier)
        (_hpos : ∀ k, 0 < ((Q k).extension.extended.connection (T k)).aF (x k))
        (_hdiv : Tendsto (fun k =>
          ((Q k).extension.extended.connection (T k)).aF (x k)) atTop atTop)
        (_hM04 : kD.{u}) (A : aKf.{u})
        {K B : ℝ} {accuracy : ℕ → ℝ},
        0 < K → 0 < B → (∀ k, (H k).r₀⁻¹ ^ 2 < K) →
        (∀ k, (H k).awW = B) →
        (∀ k, accuracy k ≤ l8) → (∀ k, accuracy k ≤ A.l8) →
        ∀ horn : ∀ k, apt (Q k).extension (accuracy k),
          (∀ k, x k ∈ (horn k).carrier) →
          (∀ k, ∀ y ∈ (horn k).aa4,
            ((Q k).extension.extended.connection (T k)).aF y ≤ K) →
          ∀ N : ∀ k, zS (Q k).extension.extended (T k) (accuracy k),
            (∀ k, (N k).center = x k) →
            ∀ᶠ k : ℕ in atTop, ∀ K0 : Set ((Q k).extension.extended.slice (T k)).carrier,
              K0 ⊆ (horn k).carrier → (interior K0).Nonempty →
              frontier K0 ⊆ (N k).lK → ¬ Qg K0 := by
  obtain ⟨l8, cqN, fgu, pO5, l2W⟩ :=
    pO4.{u}
  refine ⟨l8, cqN, fgu, pO5, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H Q x hpos hdiv jo A K B accuracy
    hK hB aix hconstant cQ hA horn hx fq N hcenter
  have ahJ := gIW H Q x hpos hdiv
    jo hK hB aix hconstant horn hx fq
    (66 * Real.pi + 1) (by positivity)
  filter_upwards [ahJ] with k hk
  have kF : accuracy k < 1 / 2 := ((cQ k).trans fgu).trans_lt (by norm_num)
  have ad6 : (N k).cO ''
      (univ ×ˢ Icc (-(32 * Real.pi)) (32 * Real.pi)) ⊆ (horn k).carrier := by
    apply subset_trans ?_ hk
    intro y hy
    have hball := xRT (N k) kF
      ((cQ k).trans pO5) hy
    change ((Q k).extension.extended.metric (T k)).edist (N k).center y <
      ENNReal.ofReal ((66 * Real.pi + 1) /
        Real.sqrt (((Q k).extension.extended.connection (T k)).aF
          (N k).center)) at hball
    change ((Q k).extension.extended.metric (T k)).edist (x k) y <
      ENNReal.ofReal ((66 * Real.pi + 1) /
        Real.sqrt (((Q k).extension.extended.connection (T k)).aF (x k)))
    simpa only [hcenter k] using hball
  apply l2W (Q k).extension A (N k).epsilon_pos (cQ k) (hA k) (horn k) (N k)
  · rw [hcenter k]
    exact hx k
  · exact ad6
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aEd
theorem fn5 {M : Type*} [Qa M]
    (e : M ≃ₜ M) {U : Set M} (hfix : ∀ x, x ∉ U → e x = x) : e '' U = U := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    by_contra hn
    have he : e x = x := e.injective (hfix (e x) hn)
    exact hn (he.symm ▸ hx)
  · intro x hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    by_contra hn
    have he := hfix (e.symm x) hn
    rw [e.apply_symm_apply] at he
    exact hn (he ▸ hx)
end PoincareMT.aEd
namespace PoincareMT.aaz
theorem pRF :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active,
          ∃ (e : M ≃ₜ M) (K : Set M), Qg K ∧ K ⊆ C.aeA ∧
            (∀ x, x ∉ K → e x = x) ∧
            e '' (C.aeA : Set M) = C.aeA ∧
            e '' (C.b9 i).lK = (C.b9 j).lK := by
  obtain ⟨ε₀, hε₀, cQ, sO⟩ := d9.l4v.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε
  let R (i j : ℤ) : Prop :=
    ∃ (e : M ≃ₜ M) (K : Set M), Qg K ∧ K ⊆ C.aeA ∧
      (∀ x, x ∉ K → e x = x) ∧
      e '' (C.b9 i).lK = (C.b9 j).lK
  have hrefl (i : ℤ) : R i i :=
    ⟨Homeomorph.refl M, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl, by simp⟩
  have hsymm {i j : ℤ} (h : R i j) : R j i := by
    obtain ⟨e, K, hK, hKU, hfix, hs⟩ := h
    refine ⟨e.symm, K, hK, hKU, ?_, ?_⟩
    · intro x hx
      exact (congrArg e.symm (hfix x hx)).symm.trans (e.symm_apply_apply x)
    · rw [← hs]
      exact e.symm_image_image _
  have adx {i j k : ℤ} (hij : R i j) (hjk : R j k) : R i k := by
    obtain ⟨e, K, hK, hKU, a4o, he⟩ := hij
    obtain ⟨f, L, hL, hLU, byU, hf⟩ := hjk
    refine ⟨e.trans f, K ∪ L, hK.union hL, union_subset hKU hLU, ?_, ?_⟩
    · intro x hx
      change f (e x) = x
      rw [a4o x (fun h => hx (Or.inl h)), byU x (fun h => hx (Or.inr h))]
    · change (f ∘ e) '' (C.b9 i).lK = (C.b9 k).lK
      exact (Set.image_image (⇑f) (⇑e) _).symm.trans (by rw [he, hf])
  have hsub (i : ℤ) (hi : i ∈ C.shape.active) :
      (C.b9 i).carrier ⊆ (C.aeA : Set M) :=
    fun x hx => mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩
  have hadj (i : ℤ) (hi : i ∈ C.shape.active) (hi' : i + 1 ∈ C.shape.active) :
      R i (i + 1) := by
    have he := C.aaX i hi
    have he' := C.aaX (i + 1) hi'
    have iy8 : 0 < ε⁻¹ := inv_pos.mpr (he ▸ (C.b9 i).epsilon_pos)
    let a : ℝ := (3 / 4 : ℝ) * ε⁻¹
    have ha : a ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
      rw [he]
      dsimp [a]
      constructor <;> linarith
    have hmem (q : aZ) : (C.b9 i).cO (q, a) ∈
        (C.b9 (i + 1)).carrier := by
      apply (C.aBY i hi hi').1
      refine ⟨(C.b9 i).acj ⟨mem_univ _, ha⟩, ?_⟩
      rw [(C.b9 i).aib ⟨mem_univ _, ha⟩]
      change a ∈ Ioo (ε⁻¹ / 2) ε⁻¹
      dsimp [a]
      constructor <;> linarith
    obtain ⟨e, K, hK, hKU, hfix, _, hs⟩ := sO
      (C.b9 (i + 1)) (C.b9 i) (he'.symm ▸ hε) (he.symm ▸ hε) ha hmem
    exact ⟨e, K, hK, hKU.trans (union_subset (hsub _ hi') (hsub _ hi)), hfix, hs⟩
  have hle (i j : ℤ) (hi : i ∈ C.shape.active) (hj : j ∈ C.shape.active)
      (hij : i ≤ j) : R i j := by
    have hn : ∀ n : ℕ, i + (n : ℤ) ∈ C.shape.active → R i (i + (n : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using fun _ => hrefl i
      | succ n ih =>
        intro hn
        have hmid : i + (n : ℤ) ∈ C.shape.active :=
          C.shape.cIw.out hi hn ⟨by omega, by omega⟩
        have hnext : i + (n : ℤ) + 1 ∈ C.shape.active := by simpa [add_assoc] using hn
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          adx (ih hmid) (hadj (i + (n : ℤ)) hmid hnext)
    have heq : i + ((j - i).toNat : ℤ) = j := by omega
    simpa only [heq] using hn (j - i).toNat (heq.symm ▸ hj)
  intro i hi j hj
  have hR : R i j := by
    obtain hij | hji := le_total i j
    · exact hle i j hi hj hij
    · exact hsymm (hle j i hj hi hji)
  obtain ⟨e, K, hK, hKU, hfix, hs⟩ := hR
  exact ⟨e, K, hK, hKU, hfix,
    aEd.fn5 e (fun x hx => hfix x (fun h => hx (hKU h))), hs⟩
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.a5T
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M]
  {F : uO.{u}} {T : ℝ}
noncomputable def ase (R : a5T F T M)
    (t : ℝ) (ht : t ∈ Ico R.kQ T) :
    Diffeomorph (𝓡 3) (𝓡 3) M (F.slice t).carrier ∞ where
  toFun := R.forward t ht
  invFun := R.inverse t ht
  left_inv := R.tA t ht
  right_inv := R.z7 t ht
  contMDiff_toFun := R.aa6 t ht
  contMDiff_invFun := R.yF t ht
theorem jWB (R : a5T F T M)
    (t : ℝ) (ht : t ∈ Ico R.kQ T) :
    ame (R.flow.metric t) (F.metric t) (R.ase t ht) 1 := by
  intro x v w
  change (F.metric t).inner (R.forward t ht x)
    (mfderiv (𝓡 3) (𝓡 3) (R.forward t ht) x v)
    (mfderiv (𝓡 3) (𝓡 3) (R.forward t ht) x w) = 1 * (R.flow.metric t).inner x v w
  simpa only [one_mul] using R.amg t ht x v w
variable [Qd M] [Qf M] [T3Space M]
noncomputable def jWC (R : a5T F T M)
    (t : ℝ) (ht : t ∈ Ico R.kQ T) {C : ℝ}
    (N : aBD (F.metric t) (F.connection t) C) :
    aBD (R.flow.metric t) (R.flow.connection t) C :=
  N.boV (R.jWB t ht)
    (Homothety.b4U _ _ _ 1 (by norm_num)
      (R.jWB t ht)) (R.flow.connection t)
theorem l5b (R : a5T F T M)
    (t : ℝ) (ht : t ∈ Ico R.kQ T) {C : ℝ}
    (N : aBD (F.metric t) (F.connection t) C) {x : M}
    (hx : R.forward t ht x ∈ N.carrier) :
    (R.jWC t ht N).carrier = connectedComponent x := by
  change R.ase t ht ⁻¹' N.carrier = connectedComponent x
  have hc := connectedComponent_eq (N.arX ▸ hx)
  rw [N.arX, hc]
  exact (M48.preimage_connectedComponent (R.ase t ht).toHomeomorph
    (R.forward t ht x)).trans (congrArg connectedComponent (R.tA t ht x))
end PoincareMT.a5T
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aho
theorem x53 {t T R S : ℝ}
    (ht : t < T) (hR : 0 < R) (hRS : R < S) :
    t - R⁻¹ < T - S⁻¹ := by
  have hinv : S⁻¹ < R⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt hR hRS
  linarith
theorem pTM {t T R S : ℝ}
    (ht : t < T) (hR : 0 < R) (hRS : R < S)
    {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0) :
    T + s / S ∈ Ioc (T - S⁻¹) T ∧
      (T + s / S ≤ t → (T + s / S - t) * R ∈ Ioc (-1 : ℝ) 0) ∧
      t + ((T + s / S - t) * R) / R = T + s / S := by
  have hS : 0 < S := hR.trans hRS
  have lB : T + s / S ∈ Ioc (T - S⁻¹) T := by
    refine ⟨?_, ?_⟩
    · have h := div_lt_div_of_pos_right hs.1 hS
      simp only [neg_div, one_div] at h
      linarith
    · have h := div_nonpos_of_nonpos_of_nonneg hs.2 hS.le
      linarith
  refine ⟨lB, ?_, ?_⟩
  · intro htime
    have hstart := (x53 ht hR hRS).trans lB.1
    have nW : -1 / R < T + s / S - t := by
      simp only [neg_div, one_div]
      linarith
    exact ⟨(div_lt_iff₀ hR).mp nW,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htime) hR.le⟩
  · rw [mul_div_cancel_right₀ _ hR.ne']
    ring
end PoincareMT.aho
namespace PoincareMT.zS
theorem izL {F : uO.{u}}
    {t ε : ℝ} (N : zS F t ε) :
    N.scale⁻¹ ^ 2 = (F.connection t).aF N.center := by
  have jg : N.scale = (Real.sqrt ((F.connection t).aF N.center))⁻¹ := by
    rw [N.bII, neg_div, Real.rpow_neg N.aiy.le,
      Real.sqrt_eq_rpow]
  rw [jg, inv_inv, Real.sq_sqrt N.aiy.le]
end PoincareMT.zS
namespace PoincareMT.zX
end PoincareMT.zX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.zX
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x5b
    (H : zX F T M) (g9 : kD.{u})
    {A : Set (H.aej g9)} (hA : Qg A)
    {ε δ l u : ℝ} (hε : 0 < ε) (cQ : ε ≤ 1 / 10000000000000)
    (hεδ : 2 * ε ≤ δ) (aqE : δ < 1 / 2) (hl : 0 < l) (hu : 0 < u)
    (aed : (32 + 6 * (2000000000004 : ℝ) ^ 2) * ε ^ 2 < δ ^ 2) :
    ∀ᶠ t in 𝓝[<] T,
      ∀ N : d9 ((H.am8 g9).metric t),
        N.epsilon = ε → N.carrier ⊆ A →
        l ≤ N.connection.aF N.center →
        N.connection.aF N.center ≤ u →
        ∀ (s : ℝ) (q : aZ),
          MapsTo (fun z : ℝ => z + s) (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-ε⁻¹) ε⁻¹) →
          ∃ K : d9 (H.awp g9),
            K.epsilon = δ ∧ K.connection = H.agV g9 ∧
            K.center = N.cO (q, s) ∧
            K.lK = range (fun p : aZ => N.cO (p, s)) ∧
            K.carrier = N.region (-δ⁻¹ + s) (δ⁻¹ + s) ∧
            ∀ a b : ℝ, -δ⁻¹ ≤ a → b ≤ δ⁻¹ →
              K.region a b = N.region (a + s) (b + s) := by
  obtain ⟨t₀, _, ht₀, mK⟩ :=
    H.x6J g9 hA hε
      (by linarith) hl hu
  filter_upwards [Ioo_mem_nhdsLT ht₀,
    H.x6H g9 hA hε cQ hl]
    with t ht hscalar
  intro N hNe hNA hql hqu s q hsub
  have hδ : 0 < δ := (by linarith : 0 < 2 * ε).trans_le hεδ
  have hs : s ∈ Ioo (-ε⁻¹) ε⁻¹ := by
    simpa only [zero_add] using hsub
      (show (0 : ℝ) ∈ Ioo (-δ⁻¹) δ⁻¹ from
        ⟨neg_neg_of_pos (inv_pos.mpr hδ), inv_pos.mpr hδ⟩)
  have hy : N.cO (q, s) ∈ N.carrier :=
    N.acj ⟨mem_univ _, by simpa only [hNe] using hs⟩
  obtain ⟨hQ, hscalar⟩ := hscalar N hNe hNA hql
  obtain ⟨hR, aNQ, fHS⟩ := hscalar _ hy
  obtain ⟨_, hsmooth, bound, hbound, nQ⟩ :=
    mK t ⟨ht.1.le, ht.2⟩ N hNe hNA hql hqu
  simp only [H.ec6, H.jWv]
    at hsmooth nQ
  let Q := (H.agV g9).aF N.center
  let R := (H.agV g9).aF (N.cO (q, s))
  let B : abl := fun z v w => Q *
    oP (H.awp g9) N.cO z v w
  have lZ := cuD.x3J
    hε hεδ (div_pos hR hQ).le aNQ (by norm_num) fHS s hsmooth
    (fun z hz => (nQ z hz).trans (by nlinarith : bound ≤ 4 * ε ^ 2)) hsub aed
  have hsub' : MapsTo (fun z : ℝ => 1 * z + s)
      (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) := by
    simpa only [one_mul, hNe] using hsub
  have bb3 : (fun z v w => R / Q * cuD.pullback s B z v w) =
      (fun z v w => R * bF2.pullback 1 s
        (oP (H.awp g9) N.cO) z v w) := by
    funext z v w
    dsimp only [aiK, TangentSpace] at v w ⊢
    simp only [cuD.pullback, B, bF2.pullback,
      cuD.space, bF2.space, one_mul]
    rw [← mul_assoc, div_mul_cancel₀ _ hQ.ne']
    simp only [Prod.eta]
    exact congrArg (fun a : ℝ => R * oP (H.awp g9)
      N.cO (z.1, a + s) v w) (one_mul z.2).symm
  change acF δ 0
    (fun z v w => R / Q * cuD.pullback s B z v w) at lZ
  rw [bb3] at lZ
  have adD := N.paS (s := s) hsub'
    (H.awp g9) R lZ
  let K := N.fSB (by norm_num : (0 : ℝ) < 1) s hsub'
    (H.awp g9) (H.agV g9) hδ aqE q hR adD
  refine ⟨K, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact N.paU _ _ _ _ _ _ _ _ _ _
  · simpa only [one_mul] using
      N.paT (by norm_num : (0 : ℝ) < 1) s hsub'
        (H.awp g9) (H.agV g9) hδ aqE q hR adD
  · intro a b ha hb
    simpa only [one_mul] using
      N.x4R (by norm_num : (0 : ℝ) < 1) s hsub'
        (H.awp g9) (H.agV g9) hδ aqE q hR adD ha hb
end PoincareMT.zX
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ae2
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem jWt (side : Bool) (a : ℝ) :
    Qp CylModel CylModel ∞
      (fun z : e8 => (z.1, cb6 side a z.2)) := by
  cases side
  · exact contMDiff_fst.prodMk (contMDiff_const.mul (contMDiff_const.sub contMDiff_snd))
  · exact contMDiff_fst.prodMk (contMDiff_const.add (contMDiff_const.mul contMDiff_snd))
theorem pSh (side : Bool) (a : ℝ) :
    Qp CylModel CylModel ∞
      (fun z : e8 => (z.1, dqY side a z.2)) := by
  cases side
  · exact contMDiff_fst.prodMk
      (contMDiff_const.sub (contMDiff_snd.mul contMDiff_const))
  · exact contMDiff_fst.prodMk
      ((contMDiff_snd.sub contMDiff_const).mul contMDiff_const)
theorem x0w (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (-r) 1, cb6 side a t ∈ Ioo (0 : ℝ) 1 := by
  let r := min a (1 - a) / 2
  have hr : 0 < r := div_pos (lt_min ha.1 (sub_pos.mpr ha.2)) (by norm_num)
  have hra : r < a := by dsimp [r]; linarith [min_le_left a (1 - a), ha.1]
  have ium : r < 1 - a := by dsimp [r]; linarith [min_le_right a (1 - a), ha.2]
  refine ⟨r, hr, fun t ht => ?_⟩
  cases side
  · change 0 < a * (1 - t) ∧ a * (1 - t) < 1
    refine ⟨mul_pos ha.1 (sub_pos.mpr ht.2), ?_⟩
    have h := mul_lt_mul_of_pos_left ht.1 ha.1
    have har := mul_lt_mul_of_pos_right ha.2 hr
    nlinarith
  · change 0 < a + (1 - a) * t ∧ a + (1 - a) * t < 1
    constructor
    · have h := mul_lt_mul_of_pos_left ht.1 (sub_pos.mpr ha.2)
      have hmr := mul_lt_mul_of_pos_right (show 1 - a < 1 by linarith [ha.1]) hr
      nlinarith
    · have h := mul_lt_mul_of_pos_left ht.2 (sub_pos.mpr ha.2)
      nlinarith
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] {U : Set M}
noncomputable def x0x (Q : ae2 U) (hU : IsOpen U)
    (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Qh e8 M where
  toFun := Q.c25 side a
  invFun x := ((Q.inverse x).1, dqY side a (Q.inverse x).2)
  source := {z | cb6 side a z.2 ∈ Ioo (0 : ℝ) 1}
  target := U
  map_source' z hz := Q.dpf ⟨mem_univ _, hz⟩
  map_target' x hx := by
    change cb6 side a (dqY side a (Q.inverse x).2) ∈ Ioo (0 : ℝ) 1
    rw [l4J side ha]
    exact (Q.auh x hx).2
  left_inv' z hz := by
    have hdom : (z.1, cb6 side a z.2) ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨mem_univ _, hz⟩
    change ((Q.inverse (Q.coordinate (z.1, cb6 side a z.2))).1,
      dqY side a (Q.inverse (Q.coordinate (z.1, cb6 side a z.2))).2) = z
    rw [Q.tA hdom, pR5 side ha]
  right_inv' x hx := by
    change Q.coordinate ((Q.inverse x).1,
      cb6 side a (dqY side a (Q.inverse x).2)) = x
    rw [l4J side ha]
    exact Q.z7 hx
  open_source := isOpen_Ioo.preimage (jWt side a).continuous.snd
  open_target := hU
  continuousOn_toFun := Q.av5.continuousOn.comp
    (jWt side a).continuous.continuousOn (fun z hz => ⟨mem_univ _, hz⟩)
  continuousOn_invFun := (pSh side a).continuous.comp_continuousOn
    Q.yF.continuousOn
theorem x0y
    (Q : ae2 U) (hU : IsOpen U)
    (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (Q.x0x hU side ha).MDifferentiable CylModel (𝓡 3) := by
  constructor
  · exact (Q.av5.comp (jWt side a).contMDiffOn
      (fun z hz => ⟨mem_univ _, hz⟩)).mdifferentiableOn (by simp)
  · exact ((pSh side a).comp_contMDiffOn
      Q.yF).mdifferentiableOn (by simp)
theorem pSi (Q : ae2 U) (hU : IsOpen U)
    (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (z : e8) (hz : z.2 ∈ Ico (0 : ℝ) 1) :
    Function.Bijective (mfderiv CylModel (𝓡 3) (Q.c25 side a) z) :=
  (Q.x0y hU side ha).mfderiv_bijective
    (l4I side ha hz)
theorem pSj (Q : ae2 U)
    (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ Qi CylModel (𝓡 3) ∞
      (Q.c25 side a) (univ ×ˢ Ioo (-r) 1) := by
  obtain ⟨r, hr, hmap⟩ := x0w side ha
  exact ⟨r, hr, Q.av5.comp (jWt side a).contMDiffOn
    (fun z hz => ⟨mem_univ _, hmap z.2 hz.2⟩)⟩
end PoincareMT.ae2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare
open PoincareMT
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
def bDJ :
    PartialDiffeomorph CylModel (𝓡 3) e8 E3 ∞ := by
  let : Nonempty aZ :=
    (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0 : ℝ) ≤ 1)).coe_sort
  let : Nonempty a4O :=
    ⟨bBi (Classical.choice inferInstance, 0)⟩
  let e := a4O.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
  let d : PartialDiffeomorph (𝓡 3) (𝓡 3) a4O E3 ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := by
      intro y hy
      apply (ContMDiffWithinAt.subtypeVal_comp_iff a4O e.symm e.target y).mp
      apply contMDiffWithinAt_id.congr
      · intro z hz
        exact e.right_inv hz
      · exact e.right_inv hy }
  exact bBi.toPartialDiffeomorph.trans d
@[simp] theorem mx2 (p : e8) :
    bDJ p = (bBi p : E3) := rfl
@[simp] theorem afwi : bDJ.source = univ := by
  ext p
  simp [bDJ, PartialDiffeomorph.trans,
    Diffeomorph.toPartialDiffeomorph]
@[simp] theorem qBP :
    bDJ.target = {0}ᶜ := by
  ext p
  simp [bDJ, PartialDiffeomorph.trans,
    Diffeomorph.toPartialDiffeomorph, a4O,
    PartialDiffeomorph.toOpenPartialHomeomorph]
theorem z1g
    (c : Qh e8 E3)
    (hc : Qi CylModel (𝓡 3) ∞ c c.source)
    (hci : Qi (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ)
    (hsource : (univ : Set aZ) ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hzero : ∀ q : aZ, c (q, 0) = (q : E3))
    (mo : ∀ (q : aZ) (t : ℝ), 0 < t → t < δ → 1 < ‖c (q, t)‖)
    (R : ℝ) (hR : 0 < R) :
    ∃ (η : ℝ) (D : Diffeomorph CylModel CylModel
        e8 e8 ∞),
      0 < η ∧ η < δ ∧ η < R ∧
      (∀ p, |p.2| < η → (bBi (D p) : E3) = c p) ∧
      (∀ p, R ≤ |p.2| → D p = p) := by
  let C : PartialDiffeomorph CylModel (𝓡 3) e8 E3 ∞ := {
    toPartialEquiv := c.toPartialEquiv
    open_source := c.open_source
    open_target := c.open_target
    contMDiffOn_toFun := hc
    contMDiffOn_invFun := hci }
  let d := C.trans bDJ.symm
  have cSI (q : aZ) : (q, (0 : ℝ)) ∈ c.source :=
    hsource ⟨mem_univ _, by constructor <;> linarith⟩
  have a8z (q : aZ) : (q, (0 : ℝ)) ∈ d.source := by
    refine ⟨cSI q, ?_⟩
    change c (q, 0) ∈ bDJ.target
    rw [qBP, hzero]
    exact ne_zero_of_mem_unit_sphere q
  have iIy (p : e8) : d p = bDJ.symm (c p) := rfl
  have hd0 (q : aZ) : d (q, 0) = (q, 0) := by
    rw [iIy, hzero]
    have hh := bDJ.toPartialEquiv.left_inv
      (show (q, (0 : ℝ)) ∈ bDJ.source by simp)
    change bDJ.symm (bDJ (q, 0)) = (q, 0) at hh
    rw [mx2, iJU] at hh
    exact hh
  have hnorm (p : e8) (hp : p ∈ d.source) :
      Real.exp (d p).2 = ‖c p‖ := by
    have hi := bDJ.toPartialEquiv.right_inv hp.2
    change bDJ (bDJ.symm (c p)) = c p at hi
    rw [← iIy] at hi
    have hn := congrArg norm hi
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hn
  have akF (q : aZ) : 0 < deriv (fun t : ℝ => (d (q, t)).2) 0 := by
    apply aOB.z1k d
      (fun q => congrArg Prod.snd (hd0 q)) q
      (d.isLocalDiffeomorphAt _ _ _ (a8z q)) hδ
    intro t ht htδ
    have hp : (q, t) ∈ d.source := by
      refine ⟨hsource ⟨mem_univ _, by constructor <;> linarith⟩, ?_⟩
      change c (q, t) ∈ bDJ.target
      rw [qBP]
      exact norm_pos_iff.mp (zero_lt_one.trans (mo q t ht htδ))
    apply (Real.exp_lt_exp).mp
    rw [Real.exp_zero, hnorm (q, t) hp]
    exact mo q t ht htδ
  obtain ⟨r, D, hr, hrR, hlocal, hout⟩ :=
    aOB.z1l d d.source d.open_source
      d.contMDiffOn (Diffeomorph.refl _ _ _) a8z hd0 akF R hR
  refine ⟨min r (δ / 2), D, lt_min hr (half_pos hδ),
    (min_le_right _ _).trans_lt (half_lt_self hδ),
    (min_le_left _ _).trans_lt hrR, ?_, ?_⟩
  · intro p hp
    obtain ⟨hs, heq⟩ := hlocal p (hp.trans_le (min_le_left _ _))
    rw [heq]
    exact bDJ.toPartialEquiv.right_inv hs.2
  · intro p hp
    exact hout p hp
end Poincare
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem adsf :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ → D.epsilon = C.epsilon →
          ∀ {a : ℝ}, a ∈ Ioo (-D.tZ.epsilon⁻¹) D.tZ.epsilon⁻¹ →
          (∀ q : aZ, D.tZ.cO (q, a) ∈ C.j9.carrier) →
          ∃ e f : M ≃ₜ M, e '' C.carrier = C.carrier ∧ f '' D.carrier = D.carrier ∧
            e '' C.aa4 =
              range (fun q : aZ => D.tZ.cO (q, a)) ∧
            f '' D.aa4 =
              range (fun q : aZ => D.tZ.cO (q, a)) ∧
            C.vQ ⊆ e '' C.vQ := by
  obtain ⟨ε₀, hε₀, cQ, r7⟩ := d9.lFE.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hC hDC a ha sO
  obtain ⟨t, ht, eyh⟩ := C.l7R
  obtain ⟨h, hh, hdom, heq⟩ := r7 C.j9 C.tZ
    (C.afa.trans_le hC) (C.aA0.trans_le hC) ht eyh
  obtain ⟨j, hj, l7T, jeq⟩ := r7 C.j9 D.tZ
    (C.afa.trans_le hC)
    ((D.aA0.trans hDC).trans_le hC) ha sO
  obtain ⟨r, hr, hrN, hbound⟩ := C.j9.bPw h hh hdom
  obtain ⟨s, hs, hsN, fZV⟩ := C.j9.bPw j hj l7T
  obtain ⟨b, hb, hbB, a0p⟩ :=
    C.tZ.bPw (fun _ => t) continuous_const (fun _ => ht)
  obtain ⟨d, hd, hdB, aHQ⟩ :=
    D.tZ.bPw (fun _ => a) continuous_const (fun _ => ha)
  let B := C.tZ.bv1 hb hbB (fun _ => t) continuous_const a0p
  let H := C.j9.bv1 hr hrN h hh hbound
  let J := C.j9.bv1 hs hsN j hj fZV
  let e := (B.trans H.symm).trans J
  let f := D.tZ.bv1 hd hdB (fun _ => a) continuous_const aHQ
  have auH {x : M} (hx : x ∉ C.j9.carrier) : H x = x :=
    C.j9.bXx hr hrN h hh hbound
      (fun hxK => hx (C.j9.bAR hrN hxK))
  have iAA {x : M} (hx : x ∉ C.j9.carrier) : H.symm x = x := by
    apply H.injective
    rw [H.apply_symm_apply, auH hx]
  have bXY {x : M} (hx : x ∉ C.j9.carrier) : J x = x :=
    C.j9.bXx hs hsN j hj fZV
      (fun hxK => hx (C.j9.bAR hsN hxK))
  have a4o : EqOn e id C.carrierᶜ := by
    intro x hx
    have fZW : B x = x := C.tZ.bXx hb hbB _ continuous_const
      a0p (fun hxK => hx (C.aEz
        (C.tZ.bAR hbB hxK)))
    have arW : x ∉ C.j9.carrier := fun arW => hx (C.aoh arW)
    change J (H.symm (B x)) = x
    rw [fZW, iAA arW, bXY arW]
  have byU : EqOn f id D.carrierᶜ := by
    intro x hx
    exact D.tZ.bXx hd hdB _ continuous_const aHQ
      (fun hxK => hx (D.aEz
        (D.tZ.bAR hdB hxK)))
  have ewN : e '' C.carrier = C.carrier := by
    have hi := a4o.image_eq_self
    rw [e.image_compl] at hi
    exact compl_injective hi
  have dal : f '' D.carrier = D.carrier := by
    have hi := byU.image_eq_self
    rw [f.image_compl] at hi
    exact compl_injective hi
  have a8c : B '' C.aa4 =
      range (fun q : aZ => C.tZ.cO (q, t)) := by
    rw [C.ar5]
    exact C.tZ.b1S hb hbB _ continuous_const a0p
  have bUh : H '' C.j9.lK =
      range (fun q => C.j9.cO (q, h q)) :=
    C.j9.b1S hr hrN h hh hbound
  have bQh : J '' C.j9.lK =
      range (fun q => C.j9.cO (q, j q)) :=
    C.j9.b1S hs hsN j hj fZV
  have l7U : H.symm '' (B '' C.aa4) = C.j9.lK := by
    rw [a8c, heq, ← bUh]
    exact H.toEquiv.symm_image_image C.j9.lK
  refine ⟨e, f, ewN, dal, ?_, ?_, ?_⟩
  · change (J ∘ (H.symm ∘ B)) '' C.aa4 = _
    rw [image_comp, image_comp, l7U, bQh, ← jeq]
  · rw [D.ar5]
    exact D.tZ.b1S hd hdB _ continuous_const aHQ
  · intro x hx
    obtain ⟨y, hy, hBy⟩ := C.l7V
      hb hbB (fun _ => t) continuous_const a0p eyh hx
    have arW : x ∉ C.j9.carrier := Set.disjoint_left.mp C.byD hx
    refine ⟨y, hy, ?_⟩
    change J (H.symm (B y)) = x
    rw [hBy, iAA arW, bXY arW]
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem lE4 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ → C.j9.IsSeparating := by
  obtain ⟨ε₀, hε₀, cQ, hagree⟩ := d9.nmZ.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hC
  obtain ⟨a, ha, sO⟩ := C.l7R
  exact (hagree C.j9 C.tZ (C.afa.trans_le hC)
    (C.aA0.trans_le hC) ha sO).1.mp C.gI4
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem rWw :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
          closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆
            C.tZ.bTF ((0.75 : ℝ) * C.epsilon⁻¹) := by
  obtain ⟨ε₀, hε₀, cQ, w7⟩ :=
    d9.pfr.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε
  have kS : (closure (C.j9.reversed.region
      (C.j9.reversed.epsilon⁻¹ / 2) C.j9.reversed.epsilon⁻¹) ∩
        C.tZ.lK).Nonempty := by
    refine ⟨C.tZ.center, ?_, C.tZ.aay⟩
    have fq : C.tZ.center ∈ C.aa4 :=
      C.ar5.symm ▸ C.tZ.aay
    simpa only [d9.a26, d9.b1u,
      C.afa, neg_div] using C.aUy fq
  have h := w7 C.j9.reversed C.tZ
    (by simpa only [d9.a26, C.afa] using hε)
    (by rw [d9.a26, C.afa, C.aA0]) kS
  simpa only [d9.a26, d9.b1u,
    C.afa, C.aA0, neg_div] using h
theorem ntd :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ → ∀ a : ℝ, a < C.epsilon⁻¹ →
          Qg (C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a)) ∧
            C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) a) ⊆ C.carrier := by
  obtain ⟨ε₀, hε₀, cQ, w7⟩ := rWw.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε a ha
  have hr : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  have hrad : (0.75 : ℝ) * C.epsilon⁻¹ < C.tZ.epsilon⁻¹ := by
    rw [C.aA0]
    linarith
  have abH := w7 C hε
  have adsW : Qg
      (closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2))) :=
    (C.tZ.dDv hrad).of_isClosed_subset isClosed_closure abH
  have adsX : closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ⊆
      C.carrier := abH.trans
    ((C.tZ.bAR hrad).trans C.aEz)
  let b := max a (-C.epsilon⁻¹ / 2)
  let K := C.j9.cO '' (univ ×ˢ Icc (-C.epsilon⁻¹ / 2) b)
  have hlo : -C.j9.epsilon⁻¹ < -C.epsilon⁻¹ / 2 := by
    rw [C.afa]
    linarith
  have hhi : b < C.j9.epsilon⁻¹ := by
    rw [C.afa]
    exact max_lt ha (by linarith)
  have hK : Qg K := C.j9.aOz hlo hhi
  have hKsub : K ⊆ C.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    exact C.aoh (C.j9.acj
      ⟨mem_univ _, hlo.trans_le hz.2.1, hz.2.2.trans_lt hhi⟩)
  have hreg : C.j9.region (-C.epsilon⁻¹) a ⊆
      C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2) ∪ K := by
    intro x hx
    by_cases hax : (C.j9.dD x).2 < -C.epsilon⁻¹ / 2
    · exact Or.inl ⟨hx.1, hx.2.1, hax⟩
    · exact Or.inr ⟨C.j9.dD x,
        ⟨mem_univ _, le_of_not_gt hax, hx.2.2.le.trans (le_max_left _ _)⟩,
        C.j9.aif hx.1⟩
  have hclosure : closure (C.j9.region (-C.epsilon⁻¹) a) ⊆
      closure (C.j9.region (-C.epsilon⁻¹) (-C.epsilon⁻¹ / 2)) ∪ K := by
    simpa only [closure_union, hK.isClosed.closure_eq] using closure_mono hreg
  refine ⟨C.aCB.union
    ((adsW.union hK).of_isClosed_subset isClosed_closure hclosure), ?_⟩
  exact union_subset C.a3e
    (hclosure.trans (union_subset adsX hKsub))
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem l7s (C D : nJ g)
    (nZ : (D.aa4 ∩ C.carrier).Nonempty)
    (aso : ¬ D.aa4 ⊆ C.carrier) :
    (frontier C.carrier ∩ D.aa4).Nonempty := by
  by_contra h
  have hconn : IsConnected D.aa4 :=
    D.ar5.symm ▸ D.tZ.e9t
  let : Ql D.aa4 := isConnected_iff_connectedSpace.mp hconn
  have hdis : Disjoint (frontier C.carrier) D.aa4 :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  have hclopen := isClopen_preimage_val C.rO hdis
  obtain ⟨x, hxD, hxC⟩ := nZ
  have kL := hclopen.eq_univ ⟨⟨x, hxD⟩, hxC⟩
  apply aso
  intro y hy
  have hmem : (⟨y, hy⟩ : D.aa4) ∈ Subtype.val ⁻¹' C.carrier := by
    rw [kL]
    exact mem_univ _
  exact hmem
theorem rWs :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qd M] [Qf M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ (C D : nJ g), C.epsilon ≤ ε₀ →
          (D.aa4 ∩ C.carrier).Nonempty →
          (¬ D.aa4 ⊆ C.carrier) →
          ∃ x : M, x ∈ frontier C.carrier ∧
            x ∈ frontier C.j9.carrier ∧
            x ∈ closure (C.j9.region (C.epsilon⁻¹ / 2) C.epsilon⁻¹) ∧
            x ∈ D.tZ.lK := by
  obtain ⟨ε₀, hε₀, cQ, afW⟩ :=
    rWk.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C D hε nZ aso
  obtain ⟨x, hx, hxD⟩ := C.l7s D nZ aso
  exact ⟨x, hx, C.gJN hx, afW C hε hx,
    D.ar5 ▸ hxD⟩
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT
theorem ae6.aduQ (shape : ae6) :
    {i | i ∈ shape.active ∧ (i - 1 ∉ shape.active ∨ i + 1 ∉ shape.active)}.Finite := by
  cases shape with
  | finite a b =>
    apply ((finite_singleton b).insert a).subset
    intro i hi
    simp only [ae6.active, mem_ofPred_eq, mem_Icc] at hi
    simp only [mem_insert_iff, mem_singleton_iff]
    omega
  | forward a =>
    apply (finite_singleton a).subset
    intro i hi
    simp only [ae6.active, mem_ofPred_eq, mem_Ici] at hi
    simp only [mem_singleton_iff]
    omega
  | backward b =>
    apply (finite_singleton b).subset
    intro i hi
    simp only [ae6.active, mem_ofPred_eq, mem_Iic] at hi
    simp only [mem_singleton_iff]
    omega
  | aD7 => simp [ae6.active]
namespace aaz
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε)
local notation "slab(" N ")" => d9.cO N ''
  (Set.prod univ (Icc (-(3 / 4 : ℝ) * (d9.epsilon N)⁻¹)
    ((3 / 4 : ℝ) * (d9.epsilon N)⁻¹)))
theorem adtU
    (w7 : ∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
      (C.b9 i).region (ε⁻¹ / 2) ε⁻¹ ⊆ slab(C.b9 (i + 1)) ∨
      (C.b9 (i + 1)).region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ slab(C.b9 i)) :
    frontier (C.aeA : Set M) ⊆
      ⋃ i : {i // i ∈ C.shape.active}, closure (C.b9 i.1).carrier := by
  obtain ⟨i₀, hi₀⟩ := C.aBj
  have aqp : 0 < ε := C.aaX i₀ hi₀ ▸ (C.b9 i₀).epsilon_pos
  have hinv := inv_pos.mpr aqp
  let r : ℝ := (7 / 8 : ℝ) * ε⁻¹
  let core : Set M := ⋃ i : {i // i ∈ C.shape.active}, (C.b9 i.1).region (-r) r
  let ends : Set ℤ :=
    {i | i ∈ C.shape.active ∧ (i - 1 ∉ C.shape.active ∨ i + 1 ∉ C.shape.active)}
  have rP : ends.Finite := C.shape.aduQ
  have lP : closure core ⊆ (C.aeA : Set M) :=
    d9.adtZ (fun i : {i // i ∈ C.shape.active} => C.b9 i.1)
      (fun i => C.aaX i.1 i.2) (by dsimp [r]; positivity)
      (by dsimp [r]; linarith)
  have hcover : (C.aeA : Set M) ⊆ core ∪ ⋃ i ∈ ends, (C.b9 i).carrier := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    rcases C.lE7 w7 i.2 hxi with
      ⟨j, hj, hxj⟩ | ⟨aeH, _⟩ | ⟨hnext, _⟩
    · apply Or.inl
      apply mem_iUnion.mpr
      refine ⟨⟨j, hj⟩, ?_⟩
      obtain ⟨z, hz, rfl⟩ := hxj
      have he := C.aaX j hj
      have nW := hz.2.1
      have tW := hz.2.2
      rw [he] at nW tW
      have aVF : z ∈ (C.b9 j).acG := by
        refine ⟨mem_univ _, ?_⟩
        rw [he]
        constructor <;> linarith
      refine ⟨(C.b9 j).acj aVF, ?_⟩
      rw [(C.b9 j).aib aVF]
      dsimp [r]
      constructor <;> linarith
    · exact Or.inr (mem_iUnion₂.mpr ⟨i.1, ⟨i.2, Or.inl aeH⟩, hxi⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i.1, ⟨i.2, Or.inr hnext⟩, hxi⟩)
  intro x hx
  have hout : x ∉ (C.aeA : Set M) := (C.aeA.isOpen.frontier_eq ▸ hx).2
  have hc := closure_mono hcover (frontier_subset_closure hx)
  rw [closure_union, rP.closure_biUnion] at hc
  rcases hc with hc | hc
  · exact (hout (lP hc)).elim
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hc
    exact mem_iUnion.mpr ⟨⟨i, hi.1⟩, hxi⟩
end aaz
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.aaz
variable {M : Type*} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qd M] [Qf M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {ε : ℝ}
theorem aduE
    (C : aaz g ε) {b : ℤ} (hb : b ∈ C.shape.active)
    {p : M} (hp : p ∈ closure ((C.b9 b).region (ε⁻¹ / 2) ε⁻¹))
    (aKQ : p ∉ C.aeA) {i : ℤ} (hi : i ∈ C.shape.active) (hib : i ≤ b) :
    (C.b9 i).region 0 ε⁻¹ ⊆
      connectedComponentIn (C.b9 i).lKᶜ p := by
  have hεi := C.aaX i hi
  have hεb := C.aaX b hb
  rcases eq_or_lt_of_le hib with rfl | hib
  · simpa only [hεi] using
      (C.b9 i).rWR
        (by simpa only [hεi] using hp)
  have aaD : Ioc i b ⊆ C.shape.active := by
    intro j hj
    exact C.shape.cIw.out hi hb ⟨hj.1.le, hj.2⟩
  have hT := C.jXE
    (show (Ioc i b).Nonempty from ⟨b, hib, le_rfl⟩) inferInstance aaD
  have hεpos : 0 < ε := hεi ▸ (C.b9 i).epsilon_pos
  obtain ⟨c, hc, kO⟩ := C.fhQ hi (Finset.Ioc i b)
    (fun j hj => ⟨aaD (Finset.mem_Ioc.mp hj), (Finset.mem_Ioc.mp hj).1⟩)
    (b := 0) (neg_lt_zero.mpr (inv_pos.mpr hεpos))
  have hdisjoint : Disjoint (⋃ j ∈ Ioc i b, (C.b9 j).carrier)
      ((C.b9 i).region (-ε⁻¹) c) := by
    apply disjoint_left.mpr
    intro x hx arW
    rcases mem_iUnion.mp hx with ⟨j, hx⟩
    rcases mem_iUnion.mp hx with ⟨hj, hx⟩
    exact disjoint_left.mp (kO j (Finset.mem_Ioc.mpr hj)) hx arW
  have hnext : i + 1 ∈ Ioc i b := ⟨by omega, by omega⟩
  have aiw : (C.b9 i).region (ε⁻¹ / 2) ε⁻¹ ⊆
      ⋃ j ∈ Ioc i b, (C.b9 j).carrier := by
    intro x hx
    exact mem_iUnion.mpr ⟨i + 1, mem_iUnion.mpr ⟨hnext,
      (C.aBY i hi (aaD hnext)).1 hx⟩⟩
  have hpT : p ∈ closure (⋃ j ∈ Ioc i b, (C.b9 j).carrier) := by
    apply closure_mono (s := (C.b9 b).region (ε⁻¹ / 2) ε⁻¹) _ hp
    intro x hx
    exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨⟨hib, le_rfl⟩, hx.1⟩⟩
  have hpN : p ∉ (C.b9 i).carrier := by
    intro hpN
    exact aKQ (mem_iUnion.mpr ⟨⟨i, hi⟩, hpN⟩)
  simpa only [hεi] using (C.b9 i).aduF
    hT.isPreconnected (by simpa only [hεi] using hc.1)
    (by simpa only [hεi] using hdisjoint)
    (by simpa only [hεi] using aiw) hpT hpN
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem ac8j :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
      [Qc (Qb ℝ (Fin 3)) M]
      [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon) (b : ℤ),
      C.shape = ae6.backward b → epsilon ≤ oB →
      (closure ((C.b9 (b - 1)).region (epsilon⁻¹ / 2) epsilon⁻¹) ⊆
          (C.b9 b).carrier ∧
        closure ((C.b9 b).region
            (-epsilon⁻¹) (-epsilon⁻¹ / 2)) ⊆ (C.b9 (b - 1)).carrier) →
      (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
        ((C.b9 (i + 1)).center ∈
              closure ((C.b9 i).region 0 epsilon⁻¹) ∧
            (C.b9 (i + 1)).center ∉ (C.b9 i).carrier) ∨
          ((C.b9 i).center ∈
              closure ((C.b9 (i + 1)).region (-epsilon⁻¹) 0) ∧
            (C.b9 i).center ∉ (C.b9 (i + 1)).carrier)) →
      (C.b9 b).IsSeparating := by
  obtain ⟨dbc, hMpos, gxS, afW⟩ :=
    jBT.{u}
  obtain ⟨dB1, a8C, _, cmf⟩ :=
    d9.i6K.{u}
  refine ⟨min dbc dB1, lt_min hMpos a8C,
    (min_le_left _ _).trans gxS, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C b hshape oQ aG2 bcq
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := epsilon⁻¹
  let N := C.b9 b
  let R := C.b9 (b - 1)
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let V : Set M := ⋃ i ∈ Iic (b - 1), (C.b9 i).carrier
  let G : M → ℝ := fun x =>
    if x ∈ N.carrier then (N.dD x).2 else -L
  have heM : epsilon ≤ dbc := oQ.trans (min_le_left _ _)
  have heH : epsilon ≤ dB1 := oQ.trans (min_le_right _ _)
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ≤ b := by
    rw [hshape]
    rfl
  have hb : b ∈ C.shape.active := (aaD b).mpr le_rfl
  have j8T : b - 1 ∈ C.shape.active := (aaD (b - 1)).mpr (by omega)
  have hNe : N.epsilon = epsilon := C.aaX b hb
  have hRe : R.epsilon = epsilon := C.aaX (b - 1) j8T
  have aqp : 0 < epsilon := hNe ▸ N.epsilon_pos
  have hL : 0 < L := inv_pos.mpr aqp
  have ggB (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have hNU : N.carrier ⊆ U := ggB b hb
  have hRU : R.carrier ⊆ U := ggB (b - 1) j8T
  have aWl (x : M) (hx : x ∈ N.carrier) :
      G x = (N.dD x).2 := by
    simp only [G, if_pos hx]
  have anQ (x : M) (hx : x ∉ N.carrier) : G x = -L := by
    simp only [G, if_neg hx]
  change closure (R.region (L / 2) L) ⊆ N.carrier ∧
    closure (N.region (-L) (-L / 2)) ⊆ R.carrier at aG2
  let restrict (s : ae6) (hs : s.active.Nonempty)
      (hsub : s.active ⊆ C.shape.active) : aaz g epsilon := {
    shape := s
    b9 := C.b9
    axq := C.axq
    selected := fun i hi => C.selected i (hsub hi)
    aBj := hs
    aaX := fun i hi => C.aaX i (hsub hi)
    boJ := by
      intro i hi j hj hij
      exact C.boJ (hsub hi) (hsub hj) hij
    aX5 := fun i hi hn => C.aX5 i (hsub hi) (hsub hn)
    aBY := fun i hi hn =>
      C.aBY i (hsub hi) (hsub hn)
    aGi := fun i hi hn =>
      C.aGi i (hsub hi) (hsub hn)
    bcp := fun i hi j hj hij =>
      C.bcp i (hsub hi) j (hsub hj) hij
    bkI := fun i hi hn =>
      C.bkI i (hsub hi) (hsub hn) }
  have hfinite (j : ℤ) (hjb : j ≤ b) :
      Qn G (⋃ i ∈ Icc j b, (C.b9 i).carrier) := by
    let Cj := restrict (.finite j b) ⟨j, le_rfl, hjb⟩
      (fun i hi => (aaD i).mpr hi.2)
    let Uj : Set M := ⋃ i ∈ Icc j b, (C.b9 i).carrier
    let P : ℤ → Prop := fun i => ∃ F : M → ℝ,
      Qn F Uj ∧
      (∀ x ∈ (C.b9 i).carrier, F x = ((C.b9 i).dD x).2) ∧
      (∀ x ∈ Uj, x ∉ (C.b9 i).carrier → F x = -L ∨ F x = L) ∧
      (∀ x ∈ ⋃ k ∈ Icc j i, (C.b9 k).carrier,
        x ∉ (C.b9 i).carrier → F x = -L)
    have rSG (i : ℤ) (hi : i ∈ Icc j b) : (C.b9 i).carrier ⊆ Uj :=
      fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
    have hbase : P j := by
      refine ⟨fun x => if x ∈ (C.b9 j).carrier then
        ((C.b9 j).dD x).2 else L, ?_, ?_, ?_, ?_⟩
      · exact (Cj.eFl rfl).1
      · intro x hx
        simp only [if_pos hx]
      · intro x _ hx
        exact Or.inr (if_neg hx)
      · intro x hx atQ
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
        have hkj : k = j := le_antisymm hk.2 hk.1
        exact False.elim (atQ (by simpa only [hkj] using hxk))
    have nqH (i : ℤ) (hi : i ∈ Icc j b) (hn : i + 1 ∈ Icc j b)
        (h : P i) : P (i + 1) := by
      obtain ⟨F, hFc, aL7, ayo, edU⟩ := h
      have hiC : i ∈ C.shape.active := (aaD i).mpr hi.2
      have hnC : i + 1 ∈ C.shape.active := (aaD (i + 1)).mpr hn.2
      have hei := C.aaX i hiC
      have hen := C.aaX (i + 1) hnC
      have hNi : (C.b9 i).epsilon ≤ dB1 := by
        rw [hei]
        exact heH
      have aiw :
          (C.b9 i).region ((C.b9 i).epsilon⁻¹ / 2) (C.b9 i).epsilon⁻¹ ⊆
            (C.b9 (i + 1)).carrier := by
        simpa only [hei] using (C.aBY i hiC hnC).1
      have adq : (C.b9 i).carrier ∩ (C.b9 (i + 1)).carrier ⊆
          (C.b9 i).region (-(C.b9 i).epsilon⁻¹ / 2) (C.b9 i).epsilon⁻¹ ∩
            (C.b9 (i + 1)).region (-(C.b9 i).epsilon⁻¹)
              ((C.b9 i).epsilon⁻¹ / 2) := by
        simpa only [hei] using C.aGi i hiC hnC
      let ekQ : M → ℝ := fun x => if x ∈ (C.b9 (i + 1)).carrier then
        ((C.b9 (i + 1)).dD x).2
        else if F x < 3 * L / 4 then -L else L
      refine ⟨ekQ, ?_, ?_, ?_, ?_⟩
      · have hc := cmf (C.b9 i) (C.b9 (i + 1)) hNi
          (hen.trans hei.symm) aiw adq Uj (rSG i hi) (rSG (i + 1) hn)
          F hFc aL7 (by simpa only [hei] using ayo)
        simpa only [ekQ, L, hei] using hc
      · intro x hx
        simp only [ekQ, if_pos hx]
      · intro x _ hx
        dsimp only [ekQ]
        rw [if_neg hx]
        by_cases hf : F x < 3 * L / 4
        · exact Or.inl (if_pos hf)
        · exact Or.inr (if_neg hf)
      · intro x hx atQ
        obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
        have cIE : k ≠ i + 1 := by
          intro hki
          exact atQ (by simpa only [hki] using hxk)
        have afCo : k ≤ i + 1 := hk.2
        have hki : k ≤ i := by omega
        have nqI : x ∈ ⋃ k ∈ Icc j i, (C.b9 k).carrier :=
          mem_iUnion₂.mpr ⟨k, ⟨hk.1, hki⟩, hxk⟩
        have hbelow : F x < 3 * L / 4 := by
          by_cases ajL : x ∈ (C.b9 i).carrier
          · have beQ : ((C.b9 i).dD x).2 ∈ Ioo (-L) L := by
              simpa only [hei] using ((C.b9 i).aa3 x ajL).2
            have kF : ((C.b9 i).dD x).2 ≤ L / 2 := by
              by_contra h
              have hs : L / 2 < ((C.b9 i).dD x).2 :=
                lt_of_not_ge h
              exact atQ ((C.aBY i hiC hnC).1
                ⟨ajL, hs, beQ.2⟩)
            rw [aL7 x ajL]
            linarith only [kF, hL]
          · rw [edU x nqI ajL]
            linarith only [hL]
        simp only [ekQ, if_neg atQ, if_pos hbelow]
    have hexists (i : ℤ) (hi : i ∈ Icc j b) : P i := by
      refine Int.leInduction (m := j) (motive := fun k _ => k ≤ b → P k)
        (fun _ => hbase) ?_ i hi.1 hi.2
      intro k hjk ih hkb
      exact nqH k ⟨hjk, by omega⟩ ⟨by omega, hkb⟩ (ih (by omega))
    obtain ⟨F, hFc, aL7, _, edU⟩ := hexists b ⟨hjb, le_rfl⟩
    apply hFc.congr
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · rw [aWl x hxN]
      exact (aL7 x hxN).symm
    · rw [anQ x hxN]
      exact (edU x hx hxN).symm
  have hUopen : IsOpen U :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
  have hGc : Qn G U := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    have hjb : j ≤ b := (aaD j).mp hj
    have nqJ : IsOpen (⋃ i ∈ Icc j b, (C.b9 i).carrier) :=
      isOpen_iUnion fun i => isOpen_iUnion fun _ => (C.b9 i).rO
    exact (hfinite j hjb).continuousAt
      (nqJ.mem_nhds (mem_iUnion₂.mpr ⟨j, ⟨le_rfl, hjb⟩, hxj⟩))
  have hzero (x : M) : G x = 0 ↔ x ∈ N.lK := by
    constructor
    · intro hx
      by_cases hxN : x ∈ N.carrier
      · apply (N.aDr x).mpr
        exact ⟨hxN, (aWl x hxN).symm.trans hx⟩
      · rw [anQ x hxN] at hx
        linarith only [hL, hx]
    · intro hx
      obtain ⟨hxN, hh⟩ := (N.aDr x).mp hx
      exact (aWl x hxN).trans hh
  let lZ7 := restrict (.backward (b - 1)) ⟨b - 1, by
    change b - 1 ≤ b - 1
    exact le_rfl⟩ (by
    intro i hi
    apply (aaD i).mpr
    change i ≤ b - 1 at hi
    omega)
  have a80 : frontier V ⊆ closure (R.region 0 L) := by
    have hf := afW lZ7 heM (by
      intro i hi hn
      change i ≤ b - 1 at hi
      change i + 1 ≤ b - 1 at hn
      exact bcq i ((aaD i).mpr (by omega))
        ((aaD (i + 1)).mpr (by omega)))
    exact hf
  have hVU : V ⊆ U := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact ggB i ((aaD i).mpr (by change i ≤ b - 1 at hi; omega)) hxi
  have abC (A : d9 g) (heA : A.epsilon = epsilon)
      {c d : ℝ} (hc : -L < c) (hd : d < L) :
      IsClosed (A.cO '' (univ ×ˢ Icc c d)) ∧
        A.cO '' (univ ×ˢ Icc c d) ⊆ A.carrier := by
    constructor
    · exact (A.aOz (by rw [heA]; exact hc)
        (by rw [heA]; exact hd)).isClosed
    · rintro x ⟨z, hz, rfl⟩
      apply A.acj
      refine ⟨mem_univ _, ?_, ?_⟩ <;> rw [heA]
      · exact hc.trans_le hz.2.1
      · exact hz.2.2.trans_lt hd
  let Kp := R.cO '' (univ ×ˢ Icc (0 : ℝ) (L / 2))
  have hKp := abC R hRe (c := 0) (d := L / 2)
    (by linarith only [hL]) (by linarith only [hL])
  have nqK : R.region 0 L ⊆ Kp ∪ R.region (L / 2) L := by
    intro x hx
    by_cases hh : (R.dD x).2 ≤ L / 2
    · exact Or.inl ⟨R.dD x,
        ⟨mem_univ _, hx.2.1.le, hh⟩, R.an7 hx.1⟩
    · exact Or.inr ⟨hx.1, lt_of_not_ge hh, hx.2.2⟩
  have nqL : closure (R.region 0 L) ⊆ U := by
    intro x hx
    have hh := closure_mono nqK hx
    rw [closure_union, hKp.1.closure_eq] at hh
    exact hh.elim (fun h => hRU (hKp.2 h)) (fun h => hNU (aG2.1 h))
  have gf4 : closure V ⊆ U := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    exact hx.elim (fun h => hVU h) (fun h => nqL (a80 h))
  let Km := N.cO '' (univ ×ˢ Icc (-L / 2) (0 : ℝ))
  have hKm := abC N hNe (c := -L / 2) (d := 0)
    (by linarith only [hL]) (by linarith only [hL])
  have nqM : N.region (-L) 0 ⊆ N.region (-L) (-L / 2) ∪ Km := by
    intro x hx
    by_cases hh : (N.dD x).2 < -L / 2
    · exact Or.inl ⟨hx.1, hx.2.1, hh⟩
    · exact Or.inr ⟨N.dD x,
        ⟨mem_univ _, le_of_not_gt hh, hx.2.2.le⟩, N.an7 hx.1⟩
  have nqN : closure (N.region (-L) 0) ⊆ U := by
    intro x hx
    have hh := closure_mono nqM hx
    rw [closure_union, hKm.1.closure_eq] at hh
    exact hh.elim (fun h => hRU (aG2.2 h)) (fun h => hNU (hKm.2 h))
  have nqO : IsConnected U := by
    apply IsConnected.biUnion_of_chain C.aBj
    · rw [hshape]
      exact ordConnected_Iic
    · intro i _
      exact (C.b9 i).aNT
    · intro i hi hn
      change i + 1 ∈ C.shape.active at hn
      change ((C.b9 i).carrier ∩ (C.b9 (i + 1)).carrier).Nonempty
      exact C.aX5 i hi hn
  have i6L : U ⊆ connectedComponent N.center :=
    nqO.subset_connectedComponent (hNU (N.abQ
      N.aay))
  let D := connectedComponent N.center \ N.lK
  let A : Set M := U ∩ G ⁻¹' Iio 0
  have hAopen : IsOpen A := hGc.isOpen_inter_preimage hUopen isOpen_Iio
  have hAD : A ⊆ D := by
    intro x hx
    refine ⟨i6L hx.1, ?_⟩
    intro hxS
    exact (ne_of_lt hx.2) ((hzero x).mpr hxS)
  have egD : A ⊆ N.region (-L) 0 ∪ V := by
    intro x hx
    by_cases hxN : x ∈ N.carrier
    · left
      have hh : (N.dD x).2 ∈ Ioo (-L) L := by
        simpa only [hNe] using (N.aa3 x hxN).2
      refine ⟨hxN, hh.1, ?_⟩
      rw [← aWl x hxN]
      exact hx.2
    · right
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx.1
      have hib : i ≤ b := (aaD i).mp hi
      have hine : i ≠ b := by
        intro h
        exact hxN (by simpa only [h] using hxi)
      exact mem_iUnion₂.mpr ⟨i, show i ∈ Iic (b - 1) from by
        change i ≤ b - 1
        omega, hxi⟩
  have d7n : closure A ⊆ U := by
    intro x hx
    have hh := closure_mono egD hx
    rw [closure_union] at hh
    exact hh.elim (fun h => nqN h) (fun h => gf4 h)
  have nqP : closure A ∩ D ⊆ A := by
    intro x hx
    have hxU := d7n hx.1
    have hle : G x ≤ 0 := by
      by_contra h
      have hpos : 0 < G x := lt_of_not_ge h
      obtain ⟨y, hypos, hyA⟩ := (mem_closure_iff.mp hx.1)
        (U ∩ G ⁻¹' Ioi 0) (hGc.isOpen_inter_preimage hUopen isOpen_Ioi) ⟨hxU, hpos⟩
      exact lt_asymm (show G y < 0 from hyA.2) (show 0 < G y from hypos.2)
    refine ⟨hxU, ?_⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact False.elim (hx.2.2 ((hzero x).mp heq))
  let q := (N.dD N.center).1
  have hpoint (t : ℝ) (ht : t ∈ Ioo (-L) L) :
      N.cO (q, t) ∈ U ∧ G (N.cO (q, t)) = t := by
    have htN : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [hNe]
      exact ht
    have hxN := N.acj
      (show (q, t) ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from ⟨mem_univ _, htN⟩)
    refine ⟨hNU hxN, ?_⟩
    rw [aWl _ hxN, N.aon (q, t) htN]
  let m := N.cO (q, -L / 2)
  let p := N.cO (q, L / 2)
  obtain ⟨hmU, hmG⟩ := hpoint (-L / 2)
    ⟨by linarith only [hL], by linarith only [hL]⟩
  obtain ⟨hpU, hpG⟩ := hpoint (L / 2)
    ⟨by linarith only [hL], by linarith only [hL]⟩
  have hmA : m ∈ A := by
    refine ⟨hmU, ?_⟩
    change G m < 0
    rw [hmG]
    linarith only [hL]
  have hmD : m ∈ D := hAD hmA
  have hpD : p ∈ D := by
    refine ⟨i6L hpU, ?_⟩
    intro hpS
    have hz := (hzero p).mpr hpS
    rw [hpG] at hz
    linarith only [hL, hz]
  have adg0 : p ∉ A := by
    intro hpA
    have hh : G p < 0 := hpA.2
    rw [hpG] at hh
    linarith only [hL, hh]
  change D.Nonempty ∧ ¬ IsConnected D
  refine ⟨⟨m, hmD⟩, ?_⟩
  intro hD
  exact adg0 (hD.isPreconnected.subset_of_closure_inter_subset
    hAopen ⟨m, hmD, hmA⟩ nqP hpD)
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem aaz.kxv :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ {epsilon : ℝ} (C : aaz g epsilon) {a b : ℤ},
      C.shape = ae6.finite a b → epsilon ≤ oB →
        let L := epsilon⁻¹
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∃ F : ℤ → M → ℝ,
          ∀ i ∈ C.shape.active,
            ContinuousOn (F i) U ∧
            (∀ x ∈ (C.b9 i).carrier,
              F i x = ((C.b9 i).dD x).2) ∧
            (∀ x ∈ U, x ∉ (C.b9 i).carrier →
              F i x = -L ∨ F i x = L) := by
  obtain ⟨oB, hpos, hcap, cmf⟩ :=
    d9.i6K.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C a b hshape oQ
  classical
  let L := epsilon⁻¹
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  let P : ℤ → Prop := fun i => ∃ F : M → ℝ,
    ContinuousOn F U ∧
    (∀ x ∈ (C.b9 i).carrier, F x = ((C.b9 i).dD x).2) ∧
    (∀ x ∈ U, x ∉ (C.b9 i).carrier → F x = -L ∨ F x = L)
  change ∃ F : ℤ → M → ℝ, ∀ i ∈ C.shape.active,
    ContinuousOn (F i) U ∧
    (∀ x ∈ (C.b9 i).carrier, F i x = ((C.b9 i).dD x).2) ∧
    (∀ x ∈ U, x ∉ (C.b9 i).carrier → F i x = -L ∨ F i x = L)
  have aaD (i : ℤ) : i ∈ C.shape.active ↔ i ∈ Icc a b := by
    rw [hshape]
    rfl
  have hNU (i : ℤ) (hi : i ∈ C.shape.active) : (C.b9 i).carrier ⊆ U :=
    fun _ hx => mem_iUnion₂.mpr ⟨i, hi, hx⟩
  have hbase : P a := by
    refine ⟨fun x => if x ∈ (C.b9 a).carrier then
      ((C.b9 a).dD x).2 else L, ?_, ?_, ?_⟩
    · exact (C.eFl hshape).1
    · intro x hx
      simp only [if_pos hx]
    · intro x _ hx
      exact Or.inr (if_neg hx)
  have nqH (i : ℤ) (hi : i ∈ C.shape.active)
      (hn : i + 1 ∈ C.shape.active) (h : P i) : P (i + 1) := by
    obtain ⟨F, hFc, aL7, ayo⟩ := h
    have hei := C.aaX i hi
    have hen := C.aaX (i + 1) hn
    have hNi : (C.b9 i).epsilon ≤ oB := by
      rw [hei]
      exact oQ
    have aiw :
        (C.b9 i).region ((C.b9 i).epsilon⁻¹ / 2) (C.b9 i).epsilon⁻¹ ⊆
          (C.b9 (i + 1)).carrier := by
      simpa only [hei] using (C.aBY i hi hn).1
    have adq : (C.b9 i).carrier ∩ (C.b9 (i + 1)).carrier ⊆
        (C.b9 i).region (-(C.b9 i).epsilon⁻¹ / 2) (C.b9 i).epsilon⁻¹ ∩
          (C.b9 (i + 1)).region (-(C.b9 i).epsilon⁻¹)
            ((C.b9 i).epsilon⁻¹ / 2) := by
      simpa only [hei] using C.aGi i hi hn
    let G : M → ℝ := fun x => if x ∈ (C.b9 (i + 1)).carrier then
      ((C.b9 (i + 1)).dD x).2
      else if F x < 3 * L / 4 then -L else L
    refine ⟨G, ?_, ?_, ?_⟩
    · have hc := cmf (C.b9 i) (C.b9 (i + 1)) hNi
        (hen.trans hei.symm) aiw adq U (hNU i hi) (hNU (i + 1) hn)
        F hFc aL7 (by simpa only [hei] using ayo)
      simpa only [G, L, hei] using hc
    · intro x hx
      simp only [G, if_pos hx]
    · intro x _ hx
      dsimp only [G]
      rw [if_neg hx]
      by_cases hf : F x < 3 * L / 4
      · exact Or.inl (if_pos hf)
      · exact Or.inr (if_neg hf)
  have hexists (i : ℤ) (hi : i ∈ C.shape.active) : P i := by
    have dsC := (aaD i).mp hi
    refine Int.leInduction (m := a) (motive := fun j _ => j ≤ b → P j)
      (fun _ => hbase) ?_ i dsC.1 dsC.2
    intro j haj ih hjb
    have hj : j ∈ C.shape.active := (aaD j).mpr ⟨haj, by omega⟩
    have hjn : j + 1 ∈ C.shape.active := (aaD (j + 1)).mpr ⟨by omega, hjb⟩
    exact nqH j hj hjn (ih (by omega))
  refine ⟨fun i => if hi : i ∈ C.shape.active then
    (hexists i hi).choose else fun _ => 0, ?_⟩
  intro i hi
  simpa only [dif_pos hi] using (hexists i hi).choose_spec
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qa M]
  [Qc (Qb ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem adiY
    [Qd M] [Qf M] [T3Space M] (N : d9 g)
    {q : aZ} {s : ℝ} (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (v : Qj (𝓡 2) q) :
    g.cV (N.cO (q, s))
      (N.scale⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.cO (q, s) (v, 0)) ≤
      2 * (norm : Qb ℝ (Fin 3) → ℝ)
        (mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => p.1) q v) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let w : Qb ℝ (Fin 3) :=
    mfderiv (𝓡 2) (𝓡 3) (fun p : aZ => p.1) q v
  have h := (abs_le.mp (N.jB3
    (z := (q, s)) hs (v, 0))).2
  have oq : ada 0 (q, s) (v, 0) (v, 0) = 2 * ‖w‖ ^ 2 := by
    simp only [ada, sub_zero, mul_one, zero_mul, add_zero]
    change 2 * inner ℝ w w = 2 * ‖w‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  rw [oq] at h
  have hnorm : g.inner (N.cO (q, s))
      (N.scale⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.cO (q, s) (v, 0))
      (N.scale⁻¹ • mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.cO (q, s) (v, 0)) ≤ (2 * ‖w‖) ^ 2 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    change N.scale⁻¹ * (N.scale⁻¹ * oP g N.cO
      (q, s) (v, 0) (v, 0)) ≤ _
    have cQ := mul_le_mul_of_nonneg_right N.aiJ.le (sq_nonneg ‖w‖)
    dsimp only [azh] at h
    nlinarith
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hnorm⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem adhy :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M} {epsilon : ℝ},
      ∀ (C : aaz g epsilon), epsilon ≤ oB →
      let L := epsilon⁻¹
      ∃ (e : ℤ → OpenPartialHomeomorph e8 M)
        (A : ℤ → Diffeomorph (𝓡 2) (𝓡 2)
          aZ aZ ∞)
        (D : ℤ → Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ))
          ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞)
        (m p : ℤ → aZ → ℝ),
        (∀ i ∈ C.shape.active,
          (e i).source = univ ×ˢ Ioo (-L) L ∧
          (e i).target = (C.b9 i).carrier ∧
          ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e i)
            (univ ×ˢ Ioo (-L) L) ∧
          ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (e i).symm
            (C.b9 i).carrier ∧
          (∀ z ∈ univ ×ˢ Ioo (-L) L,
            ((C.b9 i).dD (e i z)).2 = z.2) ∧
          (∀ x ∈ (C.b9 i).carrier,
            ((e i).symm x).2 = ((C.b9 i).dD x).2) ∧
          (∀ z ∈ univ ×ˢ Ioo (-L) L, z.2 ≤ 5 * L / 8 →
            e i z = (C.b9 i).cO z) ∧
          (∀ x ∈ (C.b9 i).carrier,
            ((C.b9 i).dD x).2 ≤ 5 * L / 8 →
              (e i).symm x = (C.b9 i).dD x)) ∧
        (∀ i : ℤ, ∀ z : e8, (D i z).1 = A i z.1) ∧
        (∀ i : ℤ, ∀ q : aZ,
          StrictMono (fun s : ℝ => (D i (q, s)).2)) ∧
        (∀ i : ℤ, ∀ q : aZ,
          m i q < -(3 * L / 16) ∧ p i q < -(9 * L / 32)) ∧
        (∀ i : ℤ, ∀ q : aZ, ∀ s : ℝ,
          s ≤ 11 * L / 16 → D i (q, s) = (A i q, s + m i q)) ∧
        (∀ i : ℤ, ∀ q : aZ, ∀ s : ℝ,
          13 * L / 16 ≤ s → D i (q, s) = (A i q, s + p i q)) ∧
        (∀ i ∈ C.shape.active, i + 1 ∈ C.shape.active →
          ∀ z : e8,
            z.2 ∈ Icc (23 * L / 32) (25 * L / 32) →
              D i z ∈ univ ×ˢ Ioo (-L) (L / 2) ∧
              D i z = (e (i + 1)).symm (e i z) ∧
              e (i + 1) (D i z) = e i z) := by
  classical
  obtain ⟨oB, aqp, cgi, ier⟩ :=
    d9.oQf.{u}
  refine ⟨oB, aqp, cgi, ?_⟩
  intro M _ _ _ _ _ _ g epsilon C hepsilon
  let L : ℝ := epsilon⁻¹
  have aYS : 0 < epsilon := by
    obtain ⟨i, hi⟩ := C.aBj
    rw [← C.aaX i hi]
    exact (C.b9 i).epsilon_pos
  have hL : 0 < L := inv_pos.mpr aYS
  let P : ℤ → OpenPartialHomeomorph e8 M → Prop := fun i e =>
    e.source = (C.b9 i).acG ∧ e.target = (C.b9 i).carrier ∧
    ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e (C.b9 i).acG ∧
    ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ e.symm (C.b9 i).carrier ∧
    (∀ z ∈ (C.b9 i).acG,
      ((C.b9 i).dD (e z)).2 = z.2) ∧
    (∀ x ∈ (C.b9 i).carrier,
      (e.symm x).2 = ((C.b9 i).dD x).2) ∧
    (∀ z ∈ (C.b9 i).acG, z.2 ≤ 5 * (C.b9 i).epsilon⁻¹ / 8 →
      e z = (C.b9 i).cO z) ∧
    (∀ x ∈ (C.b9 i).carrier,
      ((C.b9 i).dD x).2 ≤ 5 * (C.b9 i).epsilon⁻¹ / 8 →
        e.symm x = (C.b9 i).dD x)
  have abp (i : ℤ) :
      ∃ (A : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
        (e : OpenPartialHomeomorph e8 M), P i e ∧
        (i ∈ C.shape.active → i + 1 ∈ C.shape.active →
          ∀ z : e8, z.2 ∈ Icc (11 * L / 16) (13 * L / 16) →
            e z ∈ (C.b9 (i + 1)).carrier ∧
              ((C.b9 (i + 1)).dD (e z)).1 = A z.1) := by
    by_cases hi : i ∈ C.shape.active ∧ i + 1 ∈ C.shape.active
    · have cQ : (C.b9 i).epsilon ≤ oB := by
        simpa only [C.aaX i hi.1] using hepsilon
      have aEn : (C.b9 (i + 1)).epsilon ≤ oB := by
        simpa only [C.aaX (i + 1) hi.2] using hepsilon
      have aiw : (C.b9 i).region ((C.b9 i).epsilon⁻¹ / 2)
          (C.b9 i).epsilon⁻¹ ⊆ (C.b9 (i + 1)).carrier := by
        simpa only [C.aaX i hi.1] using (C.aBY i hi.1 hi.2).1
      obtain ⟨A, e, hes, het, he, hei, hh, hhi, hlo, hli, _, sW, _⟩ :=
        ier (C.b9 i) (C.b9 (i + 1)) cQ aEn aiw
      refine ⟨A, e, ⟨hes, het, he, hei, hh, hhi, hlo, hli⟩, ?_⟩
      intro _ _ z hz
      exact sW z (by simpa only [C.aaX i hi.1] using hz)
    · refine ⟨Diffeomorph.refl (𝓡 2) aZ ∞,
        (C.b9 i).aMz, ?_, ?_⟩
      · refine ⟨rfl, rfl, (C.b9 i).acz,
          (C.b9 i).afX, ?_, ?_, ?_, ?_⟩
        · intro z hz
          exact congrArg Prod.snd ((C.b9 i).aib hz)
        · intro x _
          rfl
        · intro z _ _
          rfl
        · intro x _ _
          rfl
      · intro hi0 hi1
        exact (hi ⟨hi0, hi1⟩).elim
  choose A e he sW using abp
  have hleft : 11 * L / 16 < 23 * L / 32 := by linarith
  have hab : 23 * L / 32 < 25 * L / 32 := by linarith
  have hright : 25 * L / 32 < 13 * L / 16 := by linarith
  obtain ⟨rho, jD, lmP, hrange, hagree, gxR, iet, ieu⟩ :=
    Real.lmQ hleft hab hright
  have bW0 (i : ℤ) :
      ∃ (D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          e8 e8 ∞)
        (m p : aZ → ℝ),
        (∀ z : e8, (D z).1 = A i z.1) ∧
        (∀ q : aZ, StrictMono (fun s : ℝ => (D (q, s)).2)) ∧
        (∀ q : aZ, m q < -(3 * L / 16) ∧ p q < -(9 * L / 32)) ∧
        (∀ q : aZ, ∀ s : ℝ,
          s ≤ 11 * L / 16 → D (q, s) = (A i q, s + m q)) ∧
        (∀ q : aZ, ∀ s : ℝ,
          13 * L / 16 ≤ s → D (q, s) = (A i q, s + p q)) ∧
        (i ∈ C.shape.active → i + 1 ∈ C.shape.active →
          ∀ z : e8, z.2 ∈ Icc (23 * L / 32) (25 * L / 32) →
            D z ∈ univ ×ˢ Ioo (-L) (L / 2) ∧
            D z = (e (i + 1)).symm (e i z) ∧ e (i + 1) (D z) = e i z) := by
    by_cases hi : i ∈ C.shape.active ∧ i + 1 ∈ C.shape.active
    · have hqi := he i
      have hqj := he (i + 1)
      dsimp only [P] at hqi hqj
      obtain ⟨hes, het, d71, d72, heh, _, _, _⟩ := hqi
      obtain ⟨iev, fN9, lmR, lmS, lmT, _, _, lmU⟩ := hqj
      have hclosed (z : e8)
          (hz : z.2 ∈ Icc (11 * L / 16) (13 * L / 16)) :
          z ∈ (C.b9 i).acG := by
        change z ∈ univ ×ˢ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹
        rw [C.aaX i hi.1]
        exact ⟨mem_univ _, by linarith [hz.1], by linarith [hz.2]⟩
      have fO (z : e8)
          (hz : z.2 ∈ Icc (11 * L / 16) (13 * L / 16)) :
          ((e (i + 1)).symm (e i z)).1 = A i z.1 := by
        have hb := sW i hi.1 hi.2 z hz
        have hold : e i z ∈ (C.b9 i).carrier :=
          het ▸ (e i).map_source (hes.symm ▸ hclosed z hz)
        have ju := (C.aGi i hi.1 hi.2 ⟨hold, hb.1⟩).2.2.2
        have nW : ((C.b9 (i + 1)).dD (e i z)).2 ≤
            5 * (C.b9 (i + 1)).epsilon⁻¹ / 8 := by
          rw [C.aaX (i + 1) hi.2]
          change ((C.b9 (i + 1)).dD (e i z)).2 ≤ 5 * L / 8
          linarith
        rw [lmU _ hb.1 nW]
        exact hb.2
      have aiw : (C.b9 i).region ((C.b9 i).epsilon⁻¹ / 2)
          (C.b9 i).epsilon⁻¹ ⊆ (C.b9 (i + 1)).carrier := by
        simpa only [C.aaX i hi.1] using (C.aBY i hi.1 hi.2).1
      have adq : (C.b9 i).carrier ∩ (C.b9 (i + 1)).carrier ⊆
          (C.b9 i).region (-(C.b9 i).epsilon⁻¹ / 2) (C.b9 i).epsilon⁻¹ ∩
            (C.b9 (i + 1)).region (-(C.b9 (i + 1)).epsilon⁻¹)
              ((C.b9 (i + 1)).epsilon⁻¹ / 2) := by
        simpa only [C.aaX i hi.1, C.aaX (i + 1) hi.2] using
          C.aGi i hi.1 hi.2
      have ha0 : (C.b9 i).epsilon⁻¹ / 2 < 11 * L / 16 := by
        rw [C.aaX i hi.1]
        change L / 2 < 11 * L / 16
        linarith
      have hb0 : 13 * L / 16 < (C.b9 i).epsilon⁻¹ := by
        rw [C.aaX i hi.1]
        change 13 * L / 16 < L
        linarith
      obtain ⟨r7, _, hh, bxO, _⟩ :=
        (C.b9 i).adiT
          (C.b9 (i + 1)) aiw adq (e i) (e (i + 1)) (A i) hes het iev fN9
          d71 d72 lmR lmS heh lmT ha0 (by linarith : 11 * L / 16 < 13 * L / 16)
          hb0 fO
      let h : e8 → ℝ := fun z => ((e (i + 1)).symm (e i z)).2
      have hbound (q : aZ) (s : ℝ)
          (hs : s ∈ Icc (11 * L / 16) (13 * L / 16)) : h (q, s) ∈ Ioo (-L) (L / 2) := by
        have hq := (r7 s hs).2.1 (A i q)
        simpa only [Diffeomorph.symm_apply_apply, C.aaX (i + 1) hi.2] using hq
      obtain ⟨D, hD, _, aNG, hret, aec, aeB, _⟩ :=
        Diffeomorph.lmV (A i) h hleft hab hright
          hh bxO rho jD hrange hagree gxR iet ieu
      let m : aZ → ℝ := fun q => h (q, rho (11 * L / 16)) - rho (11 * L / 16)
      let p : aZ → ℝ := fun q => h (q, rho (13 * L / 16)) - rho (13 * L / 16)
      refine ⟨D, m, p, ?_, ?_, ?_, aec, aeB, ?_⟩
      · intro z
        exact congrArg Prod.fst (hD z)
      · intro q
        have hm := strictMono_of_deriv_pos (aNG q)
        simpa only [hD] using hm
      · intro q
        have hm := (hbound q (rho (11 * L / 16))
          ⟨(hrange _).1.le, (hrange _).2.le⟩).2
        have hp := (hbound q (rho (13 * L / 16))
          ⟨(hrange _).1.le, (hrange _).2.le⟩).2
        have cAE := (hrange (11 * L / 16)).1
        have ePj : 25 * L / 32 ≤ rho (13 * L / 16) := by
          have hmono := lmP hright.le
          rw [hagree ⟨hab.le, le_rfl⟩] at hmono
          exact hmono
        dsimp only [m, p]
        constructor <;> linarith
      · intro _ _ z hz
        have hz0 : z.2 ∈ Icc (11 * L / 16) (13 * L / 16) :=
          ⟨hleft.le.trans hz.1, hz.2.trans hright.le⟩
        have hpair : (e (i + 1)).symm (e i z) = (A i z.1, h z) :=
          Prod.ext (fO z hz0) rfl
        have ht : D z = (e (i + 1)).symm (e i z) :=
          (hret z hz).1.trans hpair.symm
        refine ⟨?_, ht, ?_⟩
        · rw [ht]
          exact ⟨mem_univ _, hbound z.1 z.2 hz0⟩
        · rw [ht]
          exact (e (i + 1)).right_inv (fN9.symm ▸ (sW i hi.1 hi.2 z hz0).1)
    · let f : e8 → ℝ := fun z => z.2 - L / 2
      have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f :=
        (contDiff_id.sub contDiff_const).comp_contMDiff contMDiff_snd
      have hpos (q : aZ) (s : ℝ) :
          0 < deriv (fun r : ℝ => f (q, r)) s := by
        change 0 < deriv (fun r : ℝ => r - L / 2) s
        have hd : deriv (fun r : ℝ => r - L / 2) s = 1 :=
          ((hasDerivAt_id s).sub_const (L / 2)).deriv
        rw [hd]
        norm_num
      have hsurj (q : aZ) : Function.Surjective (fun s : ℝ => f (q, s)) := by
        intro s
        exact ⟨s + L / 2, by dsimp [f]; ring⟩
      obtain ⟨D, hD, _⟩ := Diffeomorph.iew (A i) f hf hpos hsurj
      refine ⟨D, fun _ => -(L / 2), fun _ => -(L / 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z
        exact congrArg Prod.fst (hD z)
      · intro q s t hst
        simpa only [hD, f] using sub_lt_sub_right hst (L / 2)
      · intro q
        constructor <;> linarith
      · intro q s _
        simpa only [f, sub_eq_add_neg] using hD (q, s)
      · intro q s _
        simpa only [f, sub_eq_add_neg] using hD (q, s)
      · intro hi0 hi1
        exact (hi ⟨hi0, hi1⟩).elim
  choose D m p hD using bW0
  refine ⟨e, A, D, m, p, ?_, fun i => (hD i).1, fun i => (hD i).2.1,
    fun i => (hD i).2.2.1, fun i => (hD i).2.2.2.1,
    fun i => (hD i).2.2.2.2.1, fun i => (hD i).2.2.2.2.2⟩
  intro i hi
  simpa only [P, d9.acG, C.aaX i hi] using he i
end PoincareMT.aaz
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem rRb
    (hS : ca5) (hD : cgn)
    {M : Type u} [Qa M] [Qc E3 M]
    [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (ggz : C1.aqJ = bkU.bcw)
    (eFk : C2.aqJ = bkU.euclidean)
    (hcompact : Qg (C1.carrier ∪ C2.carrier)) :
    Nonempty (aDp .boG
      (C1.carrier ∪ C2.carrier)) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let U : TopologicalSpace.Opens M :=
    ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
  obtain ⟨C⟩ := adgz
    hS hD C1 C2 ggz eFk hcompact
  obtain ⟨e, _⟩ := C.rPe
  let : Ql vG := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  have hconnected : Ql U :=
    C.surjective.connectedSpace C.aHq.isLocalHomeomorph.continuous
  exact aDp.kwk
    .boG U hcompact (isConnected_iff_connectedSpace.mpr hconnected)
    e ⟨C⟩
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem adeK
    (hS : ca5) (hD : cgn)
    {M : Type u} [Qa M] [Qc E3 M]
    [Qe (𝓡 3) ∞ M] [Qd M] [Qf M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C1 C2 : bnP g)
    (P1 : PoincareMT.ata M C1.puncture C1.carrier)
    (P2 : PoincareMT.ata M C2.puncture C2.carrier)
    (hcompact : Qg (C1.carrier ∪ C2.carrier))
    (d : e6v C1 C2 P2) :
    Nonempty (aDp .boG
      (C1.carrier ∪ C2.carrier)) := by
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let U : TopologicalSpace.Opens M :=
    ⟨C1.carrier ∪ C2.carrier, C1.rO.union C2.rO⟩
  obtain ⟨C⟩ := e6v.adeE hS hD P1 d
  obtain ⟨e, _⟩ := C.rPe
  let : Ql vG := by
    apply isConnected_iff_connectedSpace.mp
    exact isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
  have hconnected : Ql U :=
    C.surjective.connectedSpace C.aHq.isLocalHomeomorph.continuous
  exact aDp.kwk
    .boG U hcompact (isConnected_iff_connectedSpace.mpr hconnected)
    e ⟨C⟩
end PoincareMT.M25.abJ
end
